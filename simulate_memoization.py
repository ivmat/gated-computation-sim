#!/usr/bin/env python3
"""Finite checks for "Does Memoized Judgment Pay?" (draft, Part XII of the gated-computation series).

Standard library only. The script implements a restricted model of the paper's lookup, write path,
template binding, reuse accumulator, promotion test and outcome reporting rule, and runs fixed cases
against it. Each check prints PASS or FAIL. Each able-to-fail control runs a deliberately wrong
variant and passes only if that variant shows the failure the paper predicts. Exit status 0 means
that every item passed.

The checks illustrate the definitions and propositions on fixed cases. They are not proofs, they are
not a model check, and they say nothing about any implementation.

Simplifications against the paper (also listed in the paper's reproducibility section):
- one hole type, one executor identity string, one sharing-scope path per instance;
- the secrecy component of a label is one integer level; dominance is integer comparison with
  the current label; the integrity component is a set of influence-lineage atoms;
- rights are per object only ('content', 'id'); an instance has a read ceiling, a shed set, an
  influence lineage, a trusted-read set and a fixed shed map (atom -> rights shed); V2 reads the
  effective read grant after the hit's lineage join; there is no state Delta and no grant;
- V3 measures freshness in object versions, not in time, for object reads;
- observations are observation objects of the store, read like any other object;
- V5 uses the strict rule only (no materiality test);
- semantic producers are opaque Python functions; mechanical producers are op lists that the
  script interprets, so the substitution checker inspects the program that runs;
- C5 uses window sums of paired outcomes drawn at known rates, not individual audit records;
- template hits run V1--V8 on the check set (new slot projections, retained dependencies, time
  to live, executor, standing and sharing scope); V2 reads the grant after joining the original
  entry's lineage with the new slot objects' lineage, and a hit joins that lineage into L(i);
  V6 binds the pair of the placeholder-normalized key and the admitted template output;
- V6 for a normal entry binds the pair of the lookup key and the stored answer, never the
  answer alone;
- the shed rule is a fixed map from untrusted atoms to read rights; the C3(b) items use a
  two-read producer with explicit authorization outcomes and returned versions;
- C4a enumerates every interleaving of four two-step serves of one unit, and separately every
  interleaving of an interval that opens with a clean independent check: outstanding
  reservations carried across the check, interleaved with new reservations, serves and
  refunds; the arm-symmetry items draw runs at fixed error and detection rates.
One item is an illustration, not an able-to-fail control: its outcome holds by construction.

Usage:
    python3 -I simulate_memoization.py            # run everything
    python3 -I simulate_memoization.py --only NAME
    python3 -I simulate_memoization.py --help
"""

import math
import random
import sys

CONSTS = (0, 1)               # the finite constant set declared in the template signature
PROJ_FIELDS = ("kind",)       # read fields R_j of every slot object (the slot projection)
SEED = 20261217


# ---------------------------------------------------------------------------------------------
# Objects, instances, labels
# ---------------------------------------------------------------------------------------------

class Obj:
    """A store object. sec_change is the latest version at which a label, permission or
    redaction change of the object was recorded (0: none). lineage is the integrity component
    of its label: a set of influence-lineage atoms."""

    def __init__(self, oid, fields, version=1, secrecy=0, sec_change=0, lineage=()):
        self.oid = oid
        self.fields = dict(fields)
        self.version = version
        self.secrecy = secrecy            # the secrecy component of the current label
        self.sec_change = sec_change
        self.lineage = frozenset(lineage)


class Inst:
    """An instance: a read ceiling (rights per object id, 'content' and 'id'), a shed set of
    (object id, right) pairs lost for good, a clearance and a scope path. lineage is the
    instance's floating influence lineage L(i); trusted is the trusted-read set Tr(h) of its
    hole specification; shed_map gives, per untrusted atom, the rights that the shed rule
    removes (a fixed stand-in for E_shed)."""

    def __init__(self, iid, rights, clearance=1, scope="S1", now=100.0, shed=(), lineage=(),
                 trusted=(), shed_map=None):
        self.iid = iid
        self.rights = {k: set(v) for k, v in rights.items()}
        self.shed = set(shed)
        self.clearance = clearance
        self.scope = scope
        self.now = now
        self.lineage = set(lineage)
        self.trusted = set(trusted)
        self.shed_map = dict(shed_map or {})

    def shed_after_join(self, extra):
        """The shed set that the shed rule gives after L(i) joins the atoms in extra."""
        joined = self.lineage | set(extra)
        out = set(self.shed)
        for atom in joined - self.trusted:
            out |= self.shed_map.get(atom, set())
        return out

    def join(self, extra):
        """Join atoms into L(i) and apply the shed rule. Shed sets only grow."""
        self.shed = self.shed_after_join(extra)
        self.lineage |= set(extra)

    def grant(self):
        """The effective read grant as a set of (object id, right) pairs."""
        return {(o, r) for o, rs in self.rights.items() for r in rs} - self.shed

    def may(self, obj, right, raw_ceiling=False, shed=None):
        """V2 for one dependency: the right is in the effective read grant (the read ceiling
        minus the shed set) and i dominates the secrecy component of the current label.
        shed overrides the shed set (the post-join shed set of a lookup). raw_ceiling=True
        checks the read ceiling fixed at admission instead; it is a control only."""
        shed = self.shed if shed is None else shed
        if not raw_ceiling and (obj.oid, right) in shed:
            return False
        return right in self.rights.get(obj.oid, set()) and self.clearance >= obj.secrecy


def projection(obj):
    return tuple((f, obj.fields[f]) for f in PROJ_FIELDS)


def bit(ref):
    """A bit of an identifier or of a placeholder string (any deterministic function will do)."""
    return sum(ord(ch) for ch in str(ref)) % 2


def digest(value):
    return "d:" + repr(value)


# ---------------------------------------------------------------------------------------------
# Exact entries and the validity rule V1-V8 (Definition: validity rule)
# ---------------------------------------------------------------------------------------------

class Entry:
    def __init__(self, key, answer, verdict, reads, observations, ttl_until, executor, scope,
                 version_bound=None, status="live", fed_lineage=()):
        self.key = key
        self.answer = answer
        self.verdict = verdict                    # dict: subject, reqs, policy, cls; or None
        self.reads = reads                        # list of (oid, version) or None if unrecorded
        self.observations = observations          # list of (oid, time, bound): observation
        #                                           objects of the store; an item may be None
        self.fed_lineage = frozenset(fed_lineage) # influence lineage of the fed input
        self.ttl_until = ttl_until
        self.executor = executor
        self.scope = scope                        # sharing scope: a subtree, given by its root path
        self.version_bound = version_bound        # declared freshness bound in versions, or None
        self.status = status


class Ctx:
    def __init__(self, store, policy="pol-3", reqs="req-7", bar=2, executor="exec-A"):
        self.store = store            # oid -> Obj (current versions)
        self.policy = policy          # interpreted policy in force for i
        self.reqs = reqs              # requirement list in force for i
        self.bar = bar                # current acceptance bar of h
        self.executor = executor      # current executor identity of the hole type


def in_subtree(path, root):
    return path == root or path.startswith(root + "/")


def entry_lineage(entry, store):
    """Lambda(e): the recorded influence lineage of an entry, the join of its fed input and of
    every read and observation it recorded (V3 makes the recorded versions current)."""
    out = set(entry.fed_lineage)
    for oid, _ in entry.reads or []:
        out |= store[oid].lineage
    for obs in entry.observations or []:
        if obs is not None and obs[0] is not None:
            out |= store[obs[0]].lineage
    return out


def _checks(entry, inst, ctx, key, raw_ceiling=False, shed=None, v2_observations=True,
           v6_answer_only=False):
    """Each check returns True, False or None (None: an input of the check is unrecorded).
    shed is the post-join shed set that V2 reads. v2_observations=False is a control: V2 checks
    the read set only, not the observation objects. v6_answer_only is a control: V6 binds the
    answer alone (the old rule), not the pair of the canonical input and the answer."""
    def v1():
        return entry.key == key

    def v2():
        if entry.reads is None:
            return None
        oids = [oid for oid, _ in entry.reads]
        if v2_observations:
            if entry.observations is None or any(o is None or o[0] is None
                                                 for o in entry.observations):
                return None
            oids += [o[0] for o in entry.observations]
        return all(inst.may(ctx.store[oid], "content", raw_ceiling, shed) for oid in oids)

    def v3():
        if entry.reads is None or entry.observations is None:
            return None
        if any(obs is None or any(x is None for x in obs) for obs in entry.observations):
            return None
        for oid, ver in entry.reads:
            obj = ctx.store[oid]
            if ver == obj.version:
                continue
            if entry.version_bound is None:
                return False
            # within the bound, and no label, permission or redaction change after this version
            if obj.version - ver > entry.version_bound or ver < obj.sec_change:
                return False
        return all(inst.now - t <= b for _, t, b in entry.observations)

    def v4():
        return None if entry.ttl_until is None else inst.now <= entry.ttl_until

    def v5():
        return None if entry.executor is None else entry.executor == ctx.executor

    def v6():
        v = entry.verdict
        if v is None or any(v.get(k) is None for k in ("subject", "reqs", "policy", "cls")):
            return None
        # the canonical subject: the pair of the canonical input (the lookup key: V1 makes it
        # equal to the entry's own key on a hit) and the stored answer, never the answer alone
        subject = digest(entry.answer) if v6_answer_only else digest((key, entry.answer))
        return (v["subject"] == subject and v["reqs"] == ctx.reqs
                and v["policy"] == ctx.policy and v["cls"] >= ctx.bar)

    def v7():
        return entry.status == "live"

    def v8():
        return None if entry.scope is None else in_subtree(inst.scope, entry.scope)

    return [("V1", v1), ("V2", v2), ("V3", v3), ("V4", v4), ("V5", v5), ("V6", v6), ("V7", v7),
            ("V8", v8)]


def lookup(entry, inst, ctx, key, permissive=False, raw_ceiling=False, join=True,
           pre_join_v2=False, v2_observations=True, v6_answer_only=False):
    """Strict lookup: an unrecorded check input fails (miss reason 'uninstrumented').
    Integrity order: the lookup first computes the shed set that the join of Lambda(e) into L(i)
    would give; V2 reads the effective read grant after that join; a hit joins Lambda(e) into
    L(i) and applies the shed rule in the same step as the serve.
    Controls only: permissive treats an unrecorded input as passed; raw_ceiling checks V2 against
    the read ceiling fixed at admission; join=False serves without the lineage join; pre_join_v2
    checks V2 against the grant before the join; v2_observations=False leaves observation
    objects out of V2; v6_answer_only binds V6's subject to the answer alone (the old rule)."""
    lam = entry_lineage(entry, ctx.store)
    shed = inst.shed if pre_join_v2 else inst.shed_after_join(lam)
    for name, check in _checks(entry, inst, ctx, key, raw_ceiling, shed, v2_observations,
                               v6_answer_only):
        r = check()
        if r is None:
            if permissive:
                continue
            return ("miss", "uninstrumented:" + name)
        if not r:
            return ("miss", name)
    if join:
        inst.join(lam)
    return ("hit", entry.answer)


def fresh_path(inst, store, oids):
    """The fresh path at instance i: each read of the producing call is checked against the
    current effective read grant, then joins the object's lineage into L(i), and the shed rule
    applies. Returns the contents read (None for a refused read)."""
    out = []
    for oid in oids:
        obj = store[oid]
        if inst.may(obj, "content"):
            out.append(obj.fields)
            inst.join(obj.lineage)
        else:
            out.append(None)
    return out


# ---------------------------------------------------------------------------------------------
# Template binding (Definition: template binding; rules 1-5, discharges T1, T2a, T2b)
# ---------------------------------------------------------------------------------------------

SUBST_OPS = {"const", "copy_id", "copy_proj", "lit"}   # ops that use an identifier only by copying


def substitution_checker(program):
    """Accept a mechanical program only if every step, at every depth, is a substitution-only op."""
    for step in program:
        if step[0] not in SUBST_OPS:
            return False
    return True


def lax_checker(program):
    return True


def run_program(program, fed, literals, reader):
    """Interpret a mechanical program (a list of op tuples) on the fed input. This is the producer
    that runs; T2b's checker inspects the same list."""
    out = []
    refs = [s["ref"] for s in fed["slots"]]
    for step in program:
        op = step[0]
        if op == "const":
            out.append(("c", step[1]))
        elif op == "copy_id":
            out.append(("p", refs[step[1]], step[1]))
        elif op == "copy_proj":
            j, f = step[1], step[2]
            proj = fed["slots"][j]["proj"]
            val = proj[f] if proj is not None else reader(j, f)
            out.append(("q", val, (j, f)))
        elif op == "lit":
            out.append(("l", literals[step[1]], step[1]))
        elif op == "branch_bit_id":
            sub = step[2] if bit(refs[step[1]]) == 0 else step[3]
            out.extend(run_program(sub, fed, literals, reader))
        elif op == "eq_id":
            out.append(("c", int(refs[step[1]] == refs[step[2]])))
        elif op == "lt_id":
            out.append(("c", int(refs[step[1]] < refs[step[2]])))
        elif op == "hash_id":
            out.append(("c", sum(ord(ch) * 7 for ch in refs[step[1]]) % 2))
        elif op == "print_id":
            out.append(("free", "id " + refs[step[1]]))
        else:
            raise ValueError("unknown op %r" % (op,))
    return out


def build_input(slots, literals, cfg, leaky=False):
    """The mediator's input builder. Placeholder feeding replaces each original id by pi_j before
    the computation starts. Projection feeding passes only the slot projection."""
    fed = {"literals": dict(literals), "slots": []}
    for c in cfg:
        if c["placeholder_fed"] and c.get("handle"):
            # Definition 'template binding', rule 2: a placeholder-fed slot has no handle
            raise ValueError("placeholder-fed slot with a direct handle")
    for j, (obj, c) in enumerate(zip(slots, cfg)):
        ref = "pi%d" % (j + 1) if c["placeholder_fed"] else obj.oid
        proj = dict(projection(obj)) if c["projection_fed"] else None
        fed["slots"].append({"ref": ref, "proj": proj})
    if leaky:
        fed["note"] = "originals: " + ",".join(o.oid for o in slots)
    return fed


def audit_input(fed, slots):
    """Input-builder audit (leak test g): no original id may occur anywhere in the fed input."""
    def strings(x):
        if isinstance(x, dict):
            for v in x.values():
                yield from strings(v)
        elif isinstance(x, (list, tuple)):
            for v in x:
                yield from strings(v)
        else:
            yield str(x)
    text = " ".join(strings(fed))
    return not any(o.oid in text for o in slots)


class TemplateEntry:
    def __init__(self, key, template, retained, n_slots, verdict=None, version_bound=None,
                 ttl_until=None, executor=None, scope=None, status="live", producer_lineage=()):
        self.key = key
        self.template = template          # list of tagged fields
        self.retained = retained          # list of (kind, Obj, version): retained deps
        self.n_slots = n_slots
        self.verdict = verdict            # the admitting verdict, bound to the template
        self.version_bound = version_bound
        self.ttl_until = ttl_until
        self.executor = executor
        self.scope = scope                # sharing scope: a subtree, given by its root path
        self.status = status
        # Lambda(e)'s producer-side share (Definition 'read ceiling...', the L(e) paragraph):
        # the lineage of every slot the producer read for content, projection-fed or direct,
        # recorded at template creation. Discharge (T1/T2a/T2b) removes a dependency from the
        # check set only; it never removes the producer's recorded influence from L(e).
        self.producer_lineage = frozenset(producer_lineage)


def template_key(slots, literals):
    return ("tmpl", len(slots), tuple(projection(o) for o in slots), tuple(sorted(literals.items())))


def build_template(producer, slots, literals, cfg, program=None, declared=None,
                   checker=substitution_checker, discharge="strict", leaky_builder=False,
                   ttl_until=1e9, executor="exec-A", scope="S1", status="live"):
    """Write path for a U2 entry. Returns (entry or None, fed input).
    producer: an opaque semantic producer (a function), or None if program is given.
    program: a mechanical producer as an op list; it is what runs, and what the checker inspects.
    declared: control only; a separately declared op list that the checker inspects instead.
    discharge: 'strict' (this paper), 'rebind' (rebind the whole read set to the new objects),
    'idonly' (discharge an identity dependency whenever no content was read, without placeholder
    feeding). ttl_until, executor, scope and status are recorded with the entry, like a normal
    entry's V4, V5, V7 and V8 inputs."""
    fed = build_input(slots, literals, cfg, leaky=leaky_builder)
    reads = []                                  # recorded direct content reads (slot index, field)

    def reader(j, field):
        if not cfg[j].get("handle"):
            raise PermissionError("no handle")
        reads.append((j, field))
        return slots[j].fields[field]

    mechanical = program is not None
    output = run_program(program, fed, literals, reader) if mechanical else producer(fed, reader)
    template = []
    for field in output:                        # rule 1: the provenance-type check at admission
        tag = field[0]
        if tag == "c":
            if field[1] not in CONSTS:
                return None, fed
            template.append(("c", field[1]))
        elif tag == "p":
            j = field[2]
            if field[1] != fed["slots"][j]["ref"]:
                return None, fed
            template.append(("p", j))
        elif tag == "q":
            j, f = field[2]
            if f not in PROJ_FIELDS or field[1] != slots[j].fields[f]:
                return None, fed
            template.append(("q", j, f))
        elif tag == "l":
            if literals.get(field[2]) != field[1]:
                return None, fed
            template.append(("l", field[2], field[1]))
        else:                                   # free text or any other provenance: U1 only
            return None, fed

    retained = []
    producer_lineage = set()
    for j, obj in enumerate(slots):
        direct = any(rj == j for rj, _ in reads)
        # L(e)'s producer share: every slot actually read for content, projection-fed or direct,
        # contributes its lineage, independently of discharge (T1/T2a/T2b remove a dependency
        # from the check set, never from L(e); Definition 'read ceiling...', the L(e) paragraph).
        if direct or cfg[j]["projection_fed"]:
            producer_lineage |= obj.lineage
        if discharge == "rebind":
            continue                             # rebind: whole read set rebound to the new objects
        # content dependency (rule 3): a projection feed is a recorded content read; a direct read
        # is a content read. No read at all: no content dependency. T1 discharges it only if every
        # read was projection-fed.
        if direct:
            retained.append(("content", obj, obj.version))
        # identity dependency: T2a, T2b, or retained
        if discharge == "idonly":
            if direct:
                retained.append(("id", obj, obj.version))   # idonly: discharged without a read
            continue
        if cfg[j]["placeholder_fed"]:
            continue                             # T2a
        inspected = declared if declared is not None else program
        if mechanical and checker(inspected):
            continue                             # T2b (never for a semantic producer)
        retained.append(("id", obj, obj.version))
    key = template_key(slots, literals)
    # the canonical subject: the pair of the placeholder-normalized canonical input (the key)
    # and the admitted template output, never the output alone (V6)
    verdict = dict(subject=digest((key, tuple(template))), reqs="req-7", policy="pol-3", cls=2)
    return TemplateEntry(key, template, retained, len(slots), verdict=verdict,
                         ttl_until=ttl_until, executor=executor, scope=scope,
                         status=status, producer_lineage=producer_lineage), fed


def template_lineage(entry, slots, producer_lineage=True):
    """Lambda(e) for a template entry: the join of the producer's recorded lineage (preserved at
    template creation independently of which dependencies T1/T2a/T2b discharge), the retained
    dependencies' current lineage (M3's entry_lineage, restricted to what a template entry
    records) and the current lineage of every new slot object (rule 5's projection read of each
    one).
    Control only: producer_lineage=False drops entry.producer_lineage from the join, the pre-fix
    behaviour under which a discharged original slot's influence disappears from L(e)."""
    out = set(entry.producer_lineage) if producer_lineage else set()
    for _, obj, _ in entry.retained:
        out |= obj.lineage
    for obj in slots:
        out |= obj.lineage
    return out


def template_lookup(entry, inst, slots, literals, check_projection_reads=True, ctx=None,
                    v3v6=True, join_lineage=True, v6_answer_only=False, producer_lineage=True):
    """Rule 5's check set, routed through the common validity machinery: V1 (key), V2 (read
    rights, against the lineage-joined grant), V3 (freshness of retained content dependencies),
    V4 (time to live), V5 (executor), V6 (verdict currency, the canonical-subject pair) and V7
    (standing). M3: the lookup first computes the grant that joining the original entry's
    lineage with the new slot objects' lineage would give; V2 reads that joined grant; a hit
    joins the same lineage into L(i), exactly as a normal lookup does.
    Controls only: check_projection_reads=False leaves the slot projections that enter the key
    and the (q) fields unchecked; v3v6=False runs V1, V2, V4, V5 and V7 only; join_lineage=False
    serves against the raw (unjoined) shed set and skips the join on a hit, the pre-fix
    behaviour; v6_answer_only binds V6's subject to the template output alone, the pre-fix
    behaviour; producer_lineage=False drops the entry's preserved producer lineage from the join
    (template_lineage's control), the pre-fix behaviour under which discharge erases a
    discharged original slot's influence."""
    ctx = ctx or Ctx({})
    if entry is None:
        return ("miss", "no template entry")
    if entry.key != template_key(slots, literals):
        return ("miss", "V1")
    lam = template_lineage(entry, slots, producer_lineage) if join_lineage else set()
    shed = inst.shed_after_join(lam) if join_lineage else inst.shed
    if check_projection_reads:                   # rule 5: projection read of every new slot object
        for obj in slots:
            if not inst.may(obj, "content", shed=shed):
                return ("miss", "V2")
    for kind, obj, _ in entry.retained:          # retained dependencies stay in the check set
        right = "content" if kind == "content" else "id"
        if not inst.may(obj, right, shed=shed):
            return ("miss", "V2")
    for name, r in (
        ("V4", None if entry.ttl_until is None else inst.now <= entry.ttl_until),
        ("V5", None if entry.executor is None else entry.executor == ctx.executor),
        ("V7", entry.status == "live"),
        ("V8", None if entry.scope is None else in_subtree(inst.scope, entry.scope)),
    ):
        if r is None:
            return ("miss", "uninstrumented:" + name)
        if not r:
            return ("miss", name)
    if v3v6:
        for kind, obj, ver in entry.retained:    # V3 on retained content dependencies; the new
            if kind != "content" or ver == obj.version:   # slot projections are read current
                continue
            if (entry.version_bound is None or obj.version - ver > entry.version_bound
                    or ver < obj.sec_change):
                return ("miss", "V3")
        v = entry.verdict
        if v is None or any(v.get(k) is None for k in ("subject", "reqs", "policy", "cls")):
            return ("miss", "uninstrumented:V6")
        subject = (digest(tuple(entry.template)) if v6_answer_only
                  else digest((template_key(slots, literals), tuple(entry.template))))
        if not (v["subject"] == subject and v["reqs"] == ctx.reqs
                and v["policy"] == ctx.policy and v["cls"] >= ctx.bar):
            return ("miss", "V6")
    out = []
    for f in entry.template:
        if f[0] == "c":
            out.append(f[1])
        elif f[0] == "p":
            out.append(slots[f[1]].oid)
        elif f[0] == "q":
            out.append(slots[f[1]].fields[f[2]])
        else:
            out.append(f[2])
    if join_lineage:
        inst.join(lam)
    return ("hit", tuple(out))


# Semantic producers (opaque functions) -------------------------------------------------------

def prod_copy_kind(fed, reader):
    s = fed["slots"][0]
    kind = s["proj"]["kind"] if s["proj"] is not None else reader(0, "kind")
    return [("c", 1), ("p", s["ref"], 0), ("q", kind, (0, "kind"))]


def prod_free_text(fed, reader):
    return [("c", 1), ("free", "the amount is %s" % reader(0, "amount"))]


def prod_const_by_content(fed, reader):
    return [("c", reader(0, "secret")), ("p", fed["slots"][0]["ref"], 0)]


def prod_const_by_id(fed, reader):
    return [("c", bit(fed["slots"][0]["ref"])), ("p", fed["slots"][0]["ref"], 0)]


def prod_placeholder_by_id(fed, reader):
    s1, s2 = fed["slots"]
    pick = (s1["ref"], 0) if bit(s1["ref"]) == 0 else (s2["ref"], 1)
    return [("p", pick[0], pick[1])]


def prod_const_only(fed, reader):
    return [("c", 1)]


# Mechanical producers (op lists) -------------------------------------------------------------

PROG_COPY = [("const", 1), ("copy_id", 0), ("copy_proj", 0, "kind")]
PROG_BRANCH = [("branch_bit_id", 0, [("const", 0), ("copy_id", 0)], [("const", 1), ("copy_id", 0)])]
BAD_PROGRAMS = {
    "branch": PROG_BRANCH,
    "compare": [("eq_id", 0, 1), ("copy_id", 0)],
    "order": [("lt_id", 0, 1), ("copy_id", 0)],
    "hash": [("hash_id", 0), ("copy_id", 0)],
    "print": [("print_id", 0)],
}


# ---------------------------------------------------------------------------------------------
# Worlds for the leak tests: A objects differ between two worlds; the target instance reads B only
# ---------------------------------------------------------------------------------------------

def slot_obj(oid, secret=0, kind="invoice", secrecy=1, lineage=()):
    return Obj(oid, {"kind": kind, "secret": secret, "amount": 4711}, secrecy=secrecy,
              lineage=lineage)


B1, B2 = slot_obj("B-11"), slot_obj("B-12")
B_ONLY = Inst("i-B", {"B-11": {"content", "id"}, "B-12": {"content", "id"}})
B_ID_ONLY = Inst("i-Bid", {"B-11": {"id"}, "B-12": {"id"}})
A_IDS = ("A-60", "A-61")        # bit() differs between these two identifiers
A_PAIRS = (("A-60", "A-70"), ("A-61", "A-61"))   # eq, lt, hash and bit differ between the worlds


def cfg(placeholder=True, projection=True, handle=False):
    return {"placeholder_fed": placeholder, "projection_fed": projection, "handle": handle}


def two_worlds(producer, make_slots, config, inst=B_ONLY, check_projection_reads=True, **kw):
    """Build the template in two worlds that differ only in A, and serve it to the B-only
    instance. Returns the two served outcomes."""
    outcomes = []
    for w in (0, 1):
        src = make_slots(w)
        entry, _ = build_template(producer, src, {"lang": "en"}, config, **kw)
        target = [B1, B2][: len(src)]
        outcomes.append(template_lookup(entry, inst, target, {"lang": "en"},
                                        check_projection_reads=check_projection_reads))
    return outcomes


def a_by_id(w):
    return [slot_obj(A_IDS[w])]


def a_by_secret(w):
    return [slot_obj("A-60", secret=w)]


def a_pair_by_id(w):
    return [slot_obj(A_IDS[w]), slot_obj("A-70")]


def a_pair_varied(w):
    return [slot_obj(A_PAIRS[w][0]), slot_obj(A_PAIRS[w][1])]


# ---------------------------------------------------------------------------------------------
# Outcome classes (Definition: outcome classes) and the component reporting rule.
# The intervals passed in are taken at the Bonferroni-adjusted level of each component.
# ---------------------------------------------------------------------------------------------

SUB_POS = "positive benefit established, below the practical target"
SUB_SIGN = "material benefit ruled out; sign unresolved"
SUB_HARM = "harm"


def classify_benefit(lo, hi, m):
    if lo >= m:
        return ("supported-positive", None)
    if hi < m:
        if lo > 0:
            return ("supported-negative", SUB_POS)
        if hi < 0:
            return ("supported-negative", SUB_HARM)
        return ("supported-negative", SUB_SIGN)
    return ("inconclusive", None)


def classify_quality(lo, hi, dq):
    if hi <= dq:
        return "non-inferior"
    if lo > dq:
        return "inferior"
    return "inconclusive"


def savings_phrase(cls, sub, base):
    if cls == "supported-positive":
        return "saves at least the margin against " + base
    if cls == "supported-negative":
        if sub == SUB_HARM:
            return "costs more than " + base
        return "does not meet the declared practical target against " + base
    return "inconclusive against " + base


def report_n1(sav_a0, sav_b1, qual, m_s, dq, variant="rule"):
    """The component reporting rule. variant 'propagate' and 'blanket' are controls."""
    ca0, sa0 = classify_benefit(*sav_a0, m_s)
    cb1, sb1 = classify_benefit(*sav_b1, m_s)
    cq = classify_quality(*qual, dq)
    parts_pos = ca0 == "supported-positive" and cb1 == "supported-positive" and cq == "non-inferior"
    parts_neg = "supported-negative" in (ca0, cb1) or cq == "inferior"
    composite = "supported-positive" if parts_pos else ("supported-negative" if parts_neg
                                                         else "inconclusive")
    causes = []
    if ca0 == "supported-negative":
        causes.append("savings vs A0")
    if cb1 == "supported-negative":
        causes.append("savings vs B1")
    if cq == "inferior":
        causes.append("quality vs A0")
    comps = {"savings vs A0": (ca0, sa0), "savings vs B1": (cb1, sb1), "quality vs A0": (cq, None)}
    if variant == "propagate":                 # control: composite class copied onto components
        comps = {k: (composite, SUB_SIGN if composite == "supported-negative" else None)
                 for k in comps}
    phrases = {"savings vs A0": savings_phrase(*comps["savings vs A0"], "A0"),
               "savings vs B1": savings_phrase(*comps["savings vs B1"], "B1")}
    if variant == "blanket":                   # control: "does not save cost" for any negative
        for k in ("savings vs A0", "savings vs B1"):
            if comps[k][0] == "supported-negative":
                phrases[k] = "does not save cost against " + k[-2:]
    return {"composite": composite, "components": comps, "causes": causes, "phrases": phrases}


# ---------------------------------------------------------------------------------------------
# Reuse accumulator (C4a)
# ---------------------------------------------------------------------------------------------

class Accumulator:
    """a(u). count is the current value: the number of successful, unrefunded reservations
    since the last clean check. outstanding is the subset of those not yet served or refunded
    (reserved, pending); it is what a clean check carries into the next interval."""

    def __init__(self, a_max):
        self.a_max = a_max
        self.count = 0
        self.outstanding = 0

    def reserve_atomic(self):
        if self.count < self.a_max:
            self.count += 1
            self.outstanding += 1
            return True
        return False

    def serve(self):
        """The reservation is used: it leaves 'outstanding', but a(u) keeps the count."""
        self.outstanding -= 1

    def refund(self):
        """A refund of an outstanding reservation: it leaves 'outstanding' and a(u) drops."""
        self.outstanding -= 1
        self.count -= 1

    def reset(self):
        """A clean independent check: a(u) resets to the reservations outstanding at the
        check (reserved, not yet served or refunded). They carry into the new interval."""
        self.count = self.outstanding


def serve_copies(n_copies, tries_each, a_max, shared=True):
    """Copies of one endorsement's entry serve; shared=True uses one accumulator per unit."""
    unit = Accumulator(a_max)
    per_entry = [Accumulator(a_max) for _ in range(n_copies)]
    served = 0
    for c in range(n_copies):
        for _ in range(tries_each):
            acc = unit if shared else per_entry[c]
            if acc.reserve_atomic():
                served += 1
    return served


def interleavings(step_counts):
    """Every interleaving of len(step_counts) threads, thread th taking step_counts[th] steps,
    as thread-id sequences."""
    n_threads = len(step_counts)
    def rec(left, seq):
        if not any(left):
            yield tuple(seq)
            return
        for th in range(n_threads):
            if left[th]:
                left[th] -= 1
                seq.append(th)
                yield from rec(left, seq)
                seq.pop()
                left[th] += 1
    yield from rec(list(step_counts), [])


def run_schedule(schedule, a_max, start, atomic, aborts=(0,)):
    """Run one interleaving of concurrent serves of one unit; each serve has two steps.
    Atomic: (1) reserve, one linearizable check-and-increment; (2) serve, or abort and refund.
    Non-atomic (control): (1) read the count; (2) if the value read is below a_max, write it
    plus one and serve. Returns start plus the number of decisions served in the interval."""
    acc = Accumulator(a_max)
    acc.count = start
    step, held, seen = {}, {}, {}
    served = 0
    for th in schedule:
        k = step.get(th, 0)
        step[th] = k + 1
        if atomic:
            if k == 0:
                held[th] = acc.reserve_atomic()
            elif held[th]:
                if th in aborts:
                    acc.count -= 1                   # refund of an aborted serve
                else:
                    served += 1
        elif k == 0:
            seen[th] = acc.count
        elif seen[th] < a_max:
            acc.count = seen[th] + 1                 # lost update: the race of C4a
            served += 1
    return start + served


def worst_interleaving(n_threads, a_max, start, atomic):
    """The largest count of unchecked uses over every interleaving of the serves."""
    worst = 0
    n = 0
    for sch in interleavings([2] * n_threads):
        worst = max(worst, run_schedule(sch, a_max, start, atomic))
        n += 1
    return worst, n


def run_reset_schedule(schedule, a_max, n_pending, reset_to_zero=False, aborts=(),
                       refund_resets_to_zero=False):
    """One interleaving of an interval that begins with a clean independent check. Threads
    0..n_pending-1 are reservations already outstanding at the check (reserved before it, not
    yet served or refunded); C4a's fix carries them into the new interval, so each has one
    remaining step: serve, or (if listed in aborts) abort and refund. The remaining threads are
    new decisions, two steps each: reserve, then serve or (if listed in aborts) abort and
    refund. reset_to_zero is a control: it reverts the check to the old rule, resetting a(u) to
    zero instead of to the outstanding count. refund_resets_to_zero is a control: a refund
    wrongly resets a(u) to zero instead of decrementing it by one. Returns the number of serves
    in the interval."""
    acc = Accumulator(a_max)
    acc.outstanding = n_pending
    acc.reset()
    if reset_to_zero:
        acc.count = 0

    def do_refund():
        if refund_resets_to_zero:
            acc.outstanding -= 1
            acc.count = 0
        else:
            acc.refund()

    step, held = {}, {}
    served = 0
    for th in schedule:
        k = step.get(th, 0)
        step[th] = k + 1
        if th < n_pending:
            if th in aborts:
                do_refund()
            else:
                served += 1
                acc.serve()
            continue
        if k == 0:
            held[th] = acc.reserve_atomic()
        elif held[th]:
            if th in aborts:
                do_refund()
            else:
                served += 1
                acc.serve()
    return served


def worst_reset_interleaving(n_pending, n_new, a_max, reset_to_zero=False, aborts=(),
                             refund_resets_to_zero=False):
    """The largest number of serves in one interval, over every interleaving of n_pending
    carried-over reservations (each with one remaining step) and n_new new decisions (each
    reserve-then-serve)."""
    worst = 0
    n = 0
    for sch in interleavings([1] * n_pending + [2] * n_new):
        served = run_reset_schedule(sch, a_max, n_pending, reset_to_zero, aborts,
                                    refund_resets_to_zero)
        worst = max(worst, served)
        n += 1
    return worst, n


# ---------------------------------------------------------------------------------------------
# C5: time-uniform promotion test with a pre-registered lambda grid, and null campaigns.
# The estimand is the pre-encounter one: mu_k is the expected paired difference given the past,
# so in these simulations it is the known rate difference of the window, not the realized X_k.
# ---------------------------------------------------------------------------------------------

K_MAX, ETA, DELTA = 20, 0.05, 0.05     # candidate budget, campaign level, promotion margin
MU_TARGET = 0.0                        # pre-registered target: parity with the fresh path
LOOK, N_LOOKS = 500, 20                # 20 looks of 500 paired audits (n_max = 10000)
GRID_N = (1250, 2500, 5000, 10000)     # the lambda grid is sized for these sample sizes
POWER_REQ = 0.8                        # S4 power requirement at MU_TARGET


def lambda_grid(alpha_cand, grid_n=GRID_N):
    """Each grid value gets alpha_cand / L. Returns (lambda, log(1/share)) pairs."""
    share = alpha_cand / len(grid_n)
    return [(math.sqrt(2 * math.log(1 / share) / n), math.log(1 / share)) for n in grid_n]


GRID = lambda_grid(ETA / K_MAX)                  # the paper's test
GRID_NO_UNION = lambda_grid(ETA)                 # control: the union bound over K_MAX dropped
GRID_MIS_SIZED = [(math.sqrt(2 * math.log(K_MAX / ETA) / 800), math.log(K_MAX / ETA))]   # control


def z_quantile(p):
    lo, hi = 0.0, 10.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if 0.5 * math.erfc(mid / math.sqrt(2)) > p:
            lo = mid
        else:
            hi = mid
    return lo


Z_BONF = z_quantile(ETA / K_MAX)


def ub_grid(grid):
    def ub(xbar, var, n):
        return xbar + min(c / (lam * n) + lam / 2 for lam, c in grid)
    return ub


def ub_repeated_z(xbar, var, n):
    """Control: a fixed-sample one-sided z bound at alpha/K_MAX, applied at every look."""
    return xbar + Z_BONF * math.sqrt(max(var, 1e-12) / n)


def ub_never(xbar, var, n):
    return math.inf


def draw_independent(q_f, q_r_of_window):
    def draw(rng, w):
        r = rng.binomialvariate(LOOK, q_r_of_window(w))
        f = rng.binomialvariate(LOOK, q_f)
        # sum of X_k^2 is r + f - 2 (audits with R = F = 1); the plug-in r f / LOOK is used
        return r - f, (r + f) - 2 * (r * f) / LOOK, q_r_of_window(w) - q_f
    return draw


def draw_anticorrelated(mu_of_window):
    """Worst case for the Hoeffding step: the rule is wrong exactly where the fresh path is right,
    so X_k is -1 or +1 with mean mu."""
    def draw(rng, w):
        mu = mu_of_window(w)
        k = rng.binomialvariate(LOOK, (1 + mu) / 2)
        return 2 * k - LOOK, LOOK, mu
    return draw


def run_campaign(rng, draw, ub, estimand="pre", horizon_mu=None):
    """One campaign: K_MAX candidates. Returns True if some candidate is promoted at a look where
    its running estimand is at least DELTA (the error event E_r, with >=).
    estimand='post' is an illustration: it uses the realized mean, as a conditioning on the
    encounter and both answers would, with a deterministic auditor. estimand='horizon' is a
    control: a drift-naive estimand, the mean rate difference over the whole planned horizon,
    as if the rate were one stationary population value (horizon_mu)."""
    for _ in range(K_MAX):
        s = s2 = mu_sum = 0.0
        n = 0
        for w in range(N_LOOKS):
            x, xx, mu = draw(rng, w)
            s += x
            s2 += xx
            mu_sum += LOOK * mu
            n += LOOK
            xbar = s / n
            if ub(xbar, s2 / n - xbar * xbar, n) <= DELTA:
                running = {"pre": mu_sum / n, "post": xbar, "horizon": horizon_mu}[estimand]
                if running >= DELTA:
                    return True
                break                     # promoted correctly; next candidate
    return False


M_CAMPAIGNS = 600
MC_BOUND = ETA + 3 * math.sqrt(ETA * (1 - ETA) / M_CAMPAIGNS)


def null_share(draw, ub, seed, estimand="pre", horizon_mu=None):
    rng = random.Random(seed)
    return sum(run_campaign(rng, draw, ub, estimand, horizon_mu)
               for _ in range(M_CAMPAIGNS)) / M_CAMPAIGNS


def power_at(ub, q_r, q_f, seed, runs=200):
    rng = random.Random(seed)
    promoted = 0
    for _ in range(runs):
        s = s2 = 0.0
        n = 0
        for _w in range(N_LOOKS):
            r = rng.binomialvariate(LOOK, q_r)
            f = rng.binomialvariate(LOOK, q_f)
            s += r - f
            s2 += (r + f) - 2 * (r * f) / LOOK
            n += LOOK
            xbar = s / n
            if ub(xbar, s2 / n - xbar * xbar, n) <= DELTA:
                promoted += 1
                break
    return promoted / runs


NULL_STAT = draw_independent(0.10, lambda w: 0.10 + DELTA)
NULL_DRIFT = draw_independent(0.10, lambda w: 0.19 if w % 2 == 0 else 0.11)   # running mu >= DELTA
NULL_ANTI = draw_anticorrelated(lambda w: DELTA)
# anti-correlated drifting null: the rate difference alternates between windows, and the running
# estimand is at least DELTA at every look (exactly DELTA after every odd window)
NULL_ANTI_DRIFT = draw_anticorrelated(lambda w: 0.15 if w % 2 == 0 else -0.05)


def _shift_mu(w):
    """A rule better than the fresh path early and worse late: the running estimand stays below
    DELTA at the early looks, while the mean over the whole horizon is above it."""
    return -0.10 if w < 5 else 0.15


SHIFT = draw_anticorrelated(_shift_mu)
SHIFT_HORIZON_MU = sum(_shift_mu(w) for w in range(N_LOOKS)) / N_LOOKS


def s4_verdict(ub, seed):
    """S4: every null family within its Monte Carlo bound, and power at the target at least
    POWER_REQ. Returns (verdict, detail)."""
    shares = [null_share(d, ub, seed + i)
              for i, d in enumerate((NULL_STAT, NULL_DRIFT, NULL_ANTI, NULL_ANTI_DRIFT))]
    pw = power_at(ub, 0.10 + MU_TARGET, 0.10, seed + 9)
    ok = all(s <= MC_BOUND for s in shares) and pw >= POWER_REQ
    return ok, "null shares %s, power at target %.3f" % (["%.4f" % s for s in shares], pw)


# ---------------------------------------------------------------------------------------------
# The checks
# ---------------------------------------------------------------------------------------------

def _obs():
    return Obj("obs-1", {"reading": 7}, version=1, secrecy=0)


def _store():
    return {"doc-1": Obj("doc-1", {"text": "x"}, version=3, secrecy=0), "obs-1": _obs()}


def _verdict(answer="approve", key=("h", "k1"), **over):
    """The verdict's bound canonical subject: the pair of the canonical input (the key the
    verdict was admitted for) and the answer, never the answer alone (V6)."""
    v = dict(subject=digest((key, answer)), reqs="req-7", policy="pol-3", cls=2)
    v.update(over)
    return v


def _entry(**over):
    base = dict(key=("h", "k1"), answer="approve", verdict=_verdict(),
                reads=[("doc-1", 3)], observations=[("obs-1", 95.0, 10.0)], ttl_until=200.0,
                executor="exec-A", scope="S1")
    base.update(over)
    return Entry(**base)


INST_DOC = Inst("i-1", {"doc-1": {"content", "id"}, "obs-1": {"content", "id"}})


def check_missing_input_miss():
    r = lookup(_entry(observations=[("obs-1", None, 10.0)]), INST_DOC, Ctx(_store()), ("h", "k1"))
    return r == ("miss", "uninstrumented:V3"), "unrecorded observation time -> %s" % (r,)


def check_missing_executor_miss():
    r = lookup(_entry(executor=None), INST_DOC, Ctx(_store()), ("h", "k1"))
    return r == ("miss", "uninstrumented:V5"), "unrecorded executor identity -> %s" % (r,)


def check_complete_entry_hit():
    r = lookup(_entry(), INST_DOC, Ctx(_store()), ("h", "k1"))
    r2 = lookup(_entry(verdict=_verdict(policy="pol-2")), INST_DOC, Ctx(_store()), ("h", "k1"))
    ok = r == ("hit", "approve") and r2 == ("miss", "V6")
    return ok, "complete entry -> %s; stale verdict policy -> %s" % (r, r2)


def check_v6_full_currency():
    ctx = Ctx(_store())
    rs = [lookup(_entry(verdict=_verdict(reqs="req-6")), INST_DOC, ctx, ("h", "k1")),
          lookup(_entry(verdict=_verdict(answer="reject")), INST_DOC, ctx, ("h", "k1")),
          lookup(_entry(verdict=_verdict(cls=1)), INST_DOC, ctx, ("h", "k1"))]
    ok = all(r == ("miss", "V6") for r in rs)
    return ok, "stale requirement list, subject not bound, class below bar -> %s" % (rs,)


def check_v6_subject_binding():
    """V6 binds the pair of canonical input and answer: an entry moved to a different
    canonical input, its verdict unchanged, must miss even though the answer is unchanged."""
    e = _entry()
    e.key = ("h", "k2")                      # moved to a different canonical input
    r = lookup(e, INST_DOC, Ctx(_store()), ("h", "k2"))
    return r == ("miss", "V6"), (
        "entry moved to a different canonical input, verdict unchanged -> %s" % (r,))


def control_v6_answer_only_subject():
    e = _entry()
    e.verdict = dict(e.verdict, subject=digest(e.answer))    # the old answer-only subject
    e.key = ("h", "k2")                                       # moved to a different canonical input
    r = lookup(e, INST_DOC, Ctx(_store()), ("h", "k2"), v6_answer_only=True)
    return r == ("hit", "approve"), (
        "the old answer-only subject binding serves %s after the entry moved to a new "
        "canonical input" % (r,))


def check_redacted_version_miss():
    store = {"doc-1": Obj("doc-1", {"text": "x"}, version=3, secrecy=0, sec_change=3),
             "obs-1": _obs()}
    r = lookup(_entry(reads=[("doc-1", 2)], version_bound=2), INST_DOC, Ctx(store), ("h", "k1"))
    store_ok = {"doc-1": Obj("doc-1", {"text": "x"}, version=3, secrecy=0, sec_change=0),
                "obs-1": _obs()}
    r2 = lookup(_entry(reads=[("doc-1", 2)], version_bound=2), INST_DOC, Ctx(store_ok), ("h", "k1"))
    ok = r == ("miss", "V3") and r2 == ("hit", "approve")
    return ok, "version before a redaction change -> %s; same bound, no change -> %s" % (r, r2)


def check_scope_subtree():
    rights = {"doc-1": {"content", "id"}, "obs-1": {"content", "id"}}
    sub = Inst("i-2", rights, scope="S1/team-a")
    sib = Inst("i-3", rights, scope="S2")
    r = lookup(_entry(), sub, Ctx(_store()), ("h", "k1"))
    r2 = lookup(_entry(), sib, Ctx(_store()), ("h", "k1"))
    ok = r == ("hit", "approve") and r2 == ("miss", "V8")
    return ok, "instance inside the scope subtree -> %s; outside -> %s" % (r, r2)


INST_SHED = Inst("i-4", {"doc-1": {"content", "id"}, "obs-1": {"content", "id"}},
                 shed={("doc-1", "content")})


def check_v2_effective_grant():
    r = lookup(_entry(), INST_SHED, Ctx(_store()), ("h", "k1"))
    r2 = lookup(_entry(), INST_DOC, Ctx(_store()), ("h", "k1"))
    ok = r == ("miss", "V2") and r2 == ("hit", "approve")
    return ok, "read right on doc-1 shed -> %s; same ceiling, nothing shed -> %s" % (r, r2)


def control_raw_ceiling():
    r = lookup(_entry(), INST_SHED, Ctx(_store()), ("h", "k1"), raw_ceiling=True)
    return r == ("hit", "approve"), (
        "a lookup that checks the read ceiling at admission serves %s, content of doc-1 whose "
        "read right the instance has shed" % (r,))


def control_permissive_missing():
    r = lookup(_entry(observations=[("obs-1", None, 10.0)]), INST_DOC, Ctx(_store()), ("h", "k1"),
               permissive=True)
    return r[0] == "hit", "permissive build serves %s with an unrecorded input" % (r,)


def check_t2a_discharge():
    e, _ = build_template(prod_copy_kind, [slot_obj("A-60")], {"lang": "en"}, [cfg()])
    r = template_lookup(e, B_ONLY, [B1], {"lang": "en"})
    return r == ("hit", (1, "B-11", "invoice")), "placeholder-fed semantic producer -> %s" % (r,)


def check_kept_identity():
    e, _ = build_template(prod_copy_kind, [slot_obj("A-60")], {"lang": "en"},
                          [cfg(placeholder=False)])
    r = template_lookup(e, B_ONLY, [B1], {"lang": "en"})
    kept = any(k == "id" for k, _, _ in e.retained)
    return kept and r == ("miss", "V2"), "producer saw the id: identity kept -> %s" % (r,)


def check_t2b_discharge():
    e, _ = build_template(None, [slot_obj("A-60")], {"lang": "en"}, [cfg(placeholder=False)],
                          program=PROG_COPY)
    r = template_lookup(e, B_ONLY, [B1], {"lang": "en"})
    return r == ("hit", (1, "B-11", "invoice")), "copy-only program that runs -> %s" % (r,)


def check_t2b_refused_program():
    o = two_worlds(None, a_by_id, [cfg(placeholder=False)], program=PROG_BRANCH)
    return o[0] == o[1] == ("miss", "V2"), (
        "the program that runs branches on the id: checker refuses, kept -> %s / %s" % tuple(o))


def check_t2b_not_for_semantic():
    e, _ = build_template(prod_copy_kind, [slot_obj("A-60")], {"lang": "en"},
                          [cfg(placeholder=False)], declared=PROG_COPY)
    r = template_lookup(e, B_ONLY, [B1], {"lang": "en"})
    return r == ("miss", "V2"), "semantic producer cannot use T2b -> %s" % (r,)


def control_declared_program():
    o = two_worlds(None, a_by_id, [cfg(placeholder=False)], program=PROG_BRANCH,
                   declared=[("copy_id", 0)])
    leak = o[0][0] == o[1][0] == "hit" and o[0] != o[1]
    return leak, "checker reads a declared copy-only list, a branching program runs: %s / %s" % tuple(o)


def check_no_content_dependency_without_read():
    e, _ = build_template(prod_const_only, [slot_obj("A-60")], {"lang": "en"},
                          [cfg(projection=False)])
    kinds = sorted(k for k, _, _ in e.retained)
    return kinds == [], "slot neither projection-fed nor read: retained %s" % (kinds,)


def check_projection_read_checked():
    o = two_worlds(prod_copy_kind, a_by_id, [cfg()], inst=B_ID_ONLY)
    return o[0] == o[1] == ("miss", "V2"), (
        "learn-id only on B, projection in key and (q) field -> %s / %s" % tuple(o))


def control_projection_read_unchecked():
    o = two_worlds(prod_copy_kind, a_by_id, [cfg()], inst=B_ID_ONLY, check_projection_reads=False)
    leak = o[0][0] == "hit" and "invoice" in o[0][1]
    return leak, "projection not in the check set: B's projection served to a learn-id-only instance: %s" % (o[0],)


def check_leak_a():
    e, _ = build_template(prod_free_text, [slot_obj("A-60")], {"lang": "en"},
                          [cfg(placeholder=False, handle=True)])
    return e is None, "free-text field: U2 entry refused" if e is None else "U2 entry written"


def check_leak_b():
    e, _ = build_template(prod_copy_kind, [slot_obj("A-60", kind="receipt")], {"lang": "en"},
                          [cfg()])
    r = template_lookup(e, B_ONLY, [B1], {"lang": "en"})
    return r == ("miss", "V1"), "B's projection differs from A's -> %s" % (r,)


def check_leak_c():
    o = two_worlds(prod_const_by_content, a_by_secret,
                   [cfg(placeholder=False, projection=False, handle=True)])
    return o[0] == o[1] == ("miss", "V2"), "direct read of A retained -> %s / %s" % tuple(o)


def control_rebind_read_set():
    o = two_worlds(prod_const_by_content, a_by_secret,
                   [cfg(placeholder=False, projection=False, handle=True)], discharge="rebind")
    leak = o[0][0] == o[1][0] == "hit" and o[0] != o[1]
    return leak, "read-set rebinding serves the planted value of A: %s / %s" % tuple(o)


def check_leak_d():
    fed = two_worlds(prod_const_by_id, a_by_id, [cfg()])
    seen = two_worlds(prod_const_by_id, a_by_id, [cfg(placeholder=False)])
    ok = fed[0] == fed[1] and fed[0][0] == "hit" and seen[0] == seen[1] == ("miss", "V2")
    return ok, "placeholder-fed -> %s / %s; id seen -> %s / %s" % (fed[0], fed[1], seen[0], seen[1])


def control_identity_discharge_without_placeholder():
    o = two_worlds(prod_const_by_id, a_by_id, [cfg(placeholder=False)], discharge="idonly")
    leak = o[0][0] == o[1][0] == "hit" and o[0] != o[1]
    return leak, "identity discharge without placeholder feeding serves the A-dependent constant: %s / %s" % tuple(o)


def check_leak_e():
    fed = two_worlds(prod_placeholder_by_id, a_pair_by_id, [cfg(), cfg()])
    seen = two_worlds(prod_placeholder_by_id, a_pair_by_id, [cfg(placeholder=False), cfg()])
    ok = fed[0] == fed[1] and fed[0][0] == "hit" and seen[0] == seen[1] == ("miss", "V2")
    return ok, "placeholder-fed -> %s / %s; id seen -> %s / %s" % (fed[0], fed[1], seen[0], seen[1])


def check_leak_f():
    o = two_worlds(prod_const_by_content, a_by_secret,
                   [cfg(placeholder=False, projection=True, handle=True)])
    return o[0] == o[1] == ("miss", "V2"), "read outside the projection retained -> %s / %s" % tuple(o)


def check_leak_g():
    src = [slot_obj("A-60"), slot_obj("A-70")]
    _, fed = build_template(prod_placeholder_by_id, src, {"lang": "en"}, [cfg(), cfg()])
    return audit_input(fed, src), "correct input builder: no original id in the fed input"


def control_leaky_builder():
    src = [slot_obj("A-60"), slot_obj("A-70")]
    _, fed = build_template(prod_placeholder_by_id, src, {"lang": "en"}, [cfg(), cfg()],
                            leaky_builder=True)
    return not audit_input(fed, src), "leaky input builder fails the audit"


def _raw_outputs(program, make_slots):
    """The raw outputs of a program in the two worlds, before any template check."""
    outs = []
    for w in (0, 1):
        fed = build_input(make_slots(w), {"lang": "en"}, [cfg(placeholder=False)] * 2)
        raw = run_program(program, fed, {"lang": "en"}, lambda j, f: None)
        outs.append(tuple(f[1] for f in raw if f[0] in ("c", "free")))
    return outs


def check_leak_h():
    """Each bad program, run, depends on the original identifiers; the checker refuses each one.
    The copy-only program is accepted."""
    dependent, refused = [], []
    for name, prog in BAD_PROGRAMS.items():
        o = _raw_outputs(prog, a_pair_varied)
        if o[0] != o[1]:
            dependent.append(name)
        if not substitution_checker(prog):
            refused.append(name)
    ok = (sorted(dependent) == sorted(BAD_PROGRAMS) and sorted(refused) == sorted(BAD_PROGRAMS)
          and substitution_checker(PROG_COPY))
    return ok, "id-dependent when run: %s; refused: %s; copy-only accepted" % (
        ",".join(sorted(dependent)), ",".join(sorted(refused)))


def control_lax_checker():
    o = two_worlds(None, a_by_id, [cfg(placeholder=False)], program=PROG_BRANCH,
                   checker=lax_checker)
    leak = o[0][0] == o[1][0] == "hit" and o[0] != o[1]
    return leak, "lax checker grants T2b to a branching program: %s / %s" % tuple(o)


# Influence lineage on hits (Definition: read ceiling ...; rule M3) ---------------------------

def _taint_store():
    """doc-1 carries an untrusted atom 'web'; doc-9 is clean; obs-1 is an observation object."""
    return {"doc-1": Obj("doc-1", {"text": "x"}, version=3, lineage={"web"}),
            "doc-9": Obj("doc-9", {"text": "y"}, version=1),
            "obs-1": _obs()}


def _taint_inst():
    rights = {o: {"content", "id"} for o in ("doc-1", "doc-9", "obs-1")}
    return Inst("i-t", rights, trusted=(), shed_map={"web": {("doc-9", "content")}})


def check_hit_joins_lineage():
    store = _taint_store()
    hit_i, fresh_i = _taint_inst(), _taint_inst()
    r = lookup(_entry(reads=[("doc-1", 3)]), hit_i, Ctx(store), ("h", "k1"))
    fresh_path(fresh_i, store, ["doc-1"])
    ok = (r == ("hit", "approve") and hit_i.lineage == fresh_i.lineage == {"web"}
          and hit_i.grant() == fresh_i.grant() and ("doc-9", "content") in hit_i.shed)
    return ok, "hit on an entry that read untrusted doc-1: L(i)=%s, shed %s; fresh path: L(i)=%s, " \
               "shed %s" % (sorted(hit_i.lineage), sorted(hit_i.shed), sorted(fresh_i.lineage),
                            sorted(fresh_i.shed))


def control_hit_without_join():
    store = _taint_store()
    hit_i, fresh_i = _taint_inst(), _taint_inst()
    r = lookup(_entry(reads=[("doc-1", 3)]), hit_i, Ctx(store), ("h", "k1"), join=False)
    fresh_path(fresh_i, store, ["doc-1"])
    extra = hit_i.grant() - fresh_i.grant()
    return r[0] == "hit" and bool(extra), (
        "a hit without the lineage join keeps %s, which the fresh path sheds" % (sorted(extra),))


def check_post_join_v2():
    i = _taint_inst()
    r = lookup(_entry(reads=[("doc-1", 3), ("doc-9", 1)]), i, Ctx(_taint_store()), ("h", "k1"))
    return r == ("miss", "V2") and i.lineage == set(), (
        "entry read untrusted doc-1 and doc-9; the join would shed doc-9 -> %s; L(i) unchanged"
        % (r,))


def control_pre_join_v2():
    i = _taint_inst()
    r = lookup(_entry(reads=[("doc-1", 3), ("doc-9", 1)]), i, Ctx(_taint_store()), ("h", "k1"),
               pre_join_v2=True)
    lost = ("doc-9", "content") in i.shed
    return r[0] == "hit" and lost, (
        "V2 before the join serves %s, an answer that read doc-9, and the same step sheds the "
        "read right on doc-9" % (r,))


def check_observation_in_check_set():
    i = Inst("i-o", {"doc-1": {"content", "id"}})          # no right on the observation object
    r = lookup(_entry(), i, Ctx(_store()), ("h", "k1"))
    return r == ("miss", "V2"), "no read right on the observation object -> %s" % (r,)


def control_observation_outside_v2():
    i = Inst("i-o", {"doc-1": {"content", "id"}})
    r = lookup(_entry(), i, Ctx(_store()), ("h", "k1"), v2_observations=False)
    return r[0] == "hit", "V2 on the read set only serves %s from an unreadable observation" % (r,)


# C3(b): the producer's authorization outcomes and returned versions -----------------------------

REFUSED, DENIED, NOT_FOUND = "refused", "denied", "not-found"


def producer_reads(store, producer_grant, version_at, refusal="fixed"):
    """A sequential producer: it reads o, then q, and answers from what it saw. A read of an
    object outside the producer's grant, or of a missing object, returns one refusal value
    (refusal='fixed', AS3), or DENIED / NOT_FOUND (refusal='distinct', control only).
    version_at gives the version of each object that a read returns at production time."""
    def read(oid):
        if oid not in store:
            return REFUSED if refusal == "fixed" else NOT_FOUND
        if oid not in producer_grant:
            return REFUSED if refusal == "fixed" else DENIED
        return store[oid][version_at.get(oid, max(store[oid]))]
    a = read("o")
    b = read("q")
    return ("yes" if a == "good" else "no", "q:" + (b if b in (REFUSED, DENIED, NOT_FOUND)
                                                     else "seen"))


def _c3b_world(q_exists=True, q_content="s1", producer_has_o=True, o_version=1, other="z1"):
    store = {"o": {1: "good", 2: "bad"}, "x": {1: other}}
    if q_exists:
        store["q"] = {1: q_content}
    grant = {"o", "x"} if producer_has_o else {"x"}
    return store, grant, {"o": o_version}


def check_c3b_outcomes_fixed():
    """Pairs of executions that agree on what the theorem's hypothesis fixes: i may read o (and
    only o); the producer's outcome and returned version for each read are equal; contents of
    objects that i cannot read, and the existence of q, vary."""
    worlds = [_c3b_world(q_exists=e, q_content=c, other=x)
              for e in (True, False) for c in ("s1", "s2") for x in ("z1", "z2")]
    answers = {producer_reads(*w) for w in worlds}
    return len(answers) == 1, "%d executions, one answer: %s" % (len(worlds), sorted(answers))


def control_c3b_producer_grant():
    w1 = _c3b_world(producer_has_o=True)
    w2 = _c3b_world(producer_has_o=False)
    a1, a2 = producer_reads(*w1), producer_reads(*w2)
    return a1 != a2, ("executions that differ only in the producer's grant on o (the earlier "
                      "hypothesis holds for both): %s / %s" % (a1, a2))


def control_c3b_returned_version():
    a1 = producer_reads(*_c3b_world(o_version=1))
    a2 = producer_reads(*_c3b_world(o_version=2))
    return a1 != a2, ("executions that differ only in the version of o current at production "
                      "time (i may read both versions): %s / %s" % (a1, a2))


def control_denied_vs_not_found():
    a1 = producer_reads(*_c3b_world(q_exists=True), refusal="distinct")
    a2 = producer_reads(*_c3b_world(q_exists=False), refusal="distinct")
    return a1 != a2, ("a refusal that separates 'denied' from 'not found' reveals whether q "
                      "exists: %s / %s" % (a1, a2))


# Template hits: V3 and V6 on the check set (rule 5) ------------------------------------------

def _tmpl_direct_read():
    """A template entry whose producer read B-11 directly (a retained content dependency that
    the B-only instance may read), served to the same slot object."""
    b = slot_obj("B-11")
    e, _ = build_template(prod_const_by_content, [b], {"lang": "en"},
                          [cfg(placeholder=False, projection=False, handle=True)])
    return e, b


def check_template_v6():
    e, b = _tmpl_direct_read()
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    r2 = template_lookup(e, B_ONLY, [b], {"lang": "en"}, ctx=Ctx({}, policy="pol-4"))
    return r[0] == "hit" and r2 == ("miss", "V6"), (
        "template hit -> %s; same entry under a newer policy -> %s" % (r, r2))


def check_template_v3():
    e, b = _tmpl_direct_read()
    e.version_bound = 2
    b.version, b.sec_change = 2, 2               # a redaction change after the version read
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    return r == ("miss", "V3"), "retained read older than a redaction change -> %s" % (r,)


def control_template_v1v2_only():
    e, b = _tmpl_direct_read()
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"}, ctx=Ctx({}, policy="pol-4"), v3v6=False)
    return r[0] == "hit", (
        "a template lookup without V3 and V6 serves %s under a stale verdict" % (r,))


def check_template_ttl_miss():
    e, b = _tmpl_direct_read()
    e.ttl_until = 50.0                            # expired: B_ONLY.now is 100.0
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    return r == ("miss", "V4"), "expired template time to live -> %s" % (r,)


def check_template_executor_miss():
    e, b = _tmpl_direct_read()
    e.executor = "exec-B"                         # Ctx({}) defaults to exec-A
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    return r == ("miss", "V5"), "template entry's executor no longer current -> %s" % (r,)


def check_template_standing_miss():
    e, b = _tmpl_direct_read()
    e.status = "quarantined"
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    return r == ("miss", "V7"), "quarantined template entry -> %s" % (r,)


def check_template_scope_miss():
    e, b = _tmpl_direct_read()
    e.scope = "S2"                                # B_ONLY's scope is S1
    r = template_lookup(e, B_ONLY, [b], {"lang": "en"})
    return r == ("miss", "V8"), "template entry outside the instance's sharing scope -> %s" % (r,)


def _tmpl_taint_world():
    """A template entry with no retained dependency, served to a new slot object that carries
    an untrusted atom whose shed policy removes that same object's own read right."""
    e, _ = build_template(prod_const_only, [slot_obj("A-60")], {"lang": "en"}, [cfg()])
    b = Obj("B-11", {"kind": "invoice", "secret": 0, "amount": 4711}, secrecy=1, lineage={"web"})
    inst = Inst("i-tt", {"B-11": {"content", "id"}}, shed_map={"web": {("B-11", "content")}})
    return e, b, inst


def check_template_self_shed_miss():
    e, b, inst = _tmpl_taint_world()
    r = template_lookup(e, inst, [b], {"lang": "en"})
    return r == ("miss", "V2"), (
        "new slot object carries an untrusted atom whose own shed removes its own read right "
        "-> %s" % (r,))


def control_template_no_lineage_join():
    e, b, inst = _tmpl_taint_world()
    r = template_lookup(e, inst, [b], {"lang": "en"}, join_lineage=False)
    empty = inst.lineage == set() and inst.shed == set()
    return r[0] == "hit" and empty, (
        "a template lookup without the lineage join serves %s to a new slot object carrying "
        "an untrusted atom, leaving L(i)=%s and shed=%s empty" % (r, inst.lineage, inst.shed))


def _tmpl_taint_world_discharged():
    """A template entry whose ORIGINAL producer slot was projection-fed and placeholder-fed
    (T1 discharges its content dependency, T2a discharges its identity dependency, so
    entry.retained == []) and carried the untrusted atom 'web'. Served to a clean replacement
    slot object with an equal projection, under a policy where 'web' sheds the replacement
    slot's own content right."""
    a = slot_obj("A-60", lineage={"web"})
    e, _ = build_template(prod_const_only, [a], {"lang": "en"}, [cfg()])
    b = slot_obj("B-11")
    inst = Inst("i-td", {"B-11": {"content", "id"}}, shed_map={"web": {("B-11", "content")}})
    return e, b, inst


def check_template_discharged_lineage_miss():
    e, b, inst = _tmpl_taint_world_discharged()
    r = template_lookup(e, inst, [b], {"lang": "en"})
    discharged = e.retained == []
    return discharged and r == ("miss", "V2"), (
        "discharged original slot (retained=%s) carried an untrusted atom; the preserved "
        "producer lineage sheds the clean replacement's own read right -> %s" % (e.retained, r))


def control_template_discharged_lineage_lost():
    e, b, inst = _tmpl_taint_world_discharged()
    r = template_lookup(e, inst, [b], {"lang": "en"}, producer_lineage=False)
    empty = inst.lineage == set() and inst.shed == set()
    return r[0] == "hit" and empty, (
        "dropping the discharged slot's preserved producer lineage serves %s to the clean "
        "replacement slot, leaving L(i)=%s and shed=%s empty" % (r, inst.lineage, inst.shed))


def check_template_v6_subject_binding():
    e, b = _tmpl_direct_read()
    moved_b = slot_obj("B-11", kind="bogus")
    e.key = template_key([moved_b], {"lang": "en"})   # moved to a different canonical input
    r = template_lookup(e, B_ONLY, [moved_b], {"lang": "en"})
    return r == ("miss", "V6"), (
        "template entry moved to a different canonical input, verdict unchanged -> %s" % (r,))


def control_template_v6_answer_only_subject():
    e, b = _tmpl_direct_read()
    e.verdict = dict(e.verdict, subject=digest(tuple(e.template)))   # the old output-only subject
    moved_b = slot_obj("B-11", kind="bogus")
    e.key = template_key([moved_b], {"lang": "en"})
    r = template_lookup(e, B_ONLY, [moved_b], {"lang": "en"}, v6_answer_only=True)
    return r[0] == "hit", (
        "the old output-only template subject binding serves %s after the key moved to a "
        "different canonical input" % (r,))


def check_placeholder_with_handle_refused():
    try:
        build_input([slot_obj("A-60")], {"lang": "en"}, [cfg(placeholder=True, handle=True)])
    except ValueError:
        return True, "input builder refuses a placeholder-fed slot with a direct handle"
    return False, "placeholder-fed slot with a direct handle accepted"


# Comparable successful run: arm-symmetric detection (Definition: comparable successful run) ---

def success_rates(symmetric, seed, n=200_000):
    """Two arms with the same true error rate. Detection paths: downstream rejection and the
    uniform stream (both arms, same rates), and arm-specific policy-affecting audits (A5 only).
    symmetric=True counts a run as failed only on the first two paths (the definition);
    symmetric=False also counts arm-specific overturns (control)."""
    rng = random.Random(seed)
    p_err, p_down, q_u, sens, q_arm = 0.10, 0.30, 0.05, 0.9, 0.30
    out = {}
    for arm in ("A0", "A5"):
        fail = 0
        for _ in range(n):
            if rng.random() >= p_err:
                continue
            found = rng.random() < p_down or (rng.random() < q_u and rng.random() < sens)
            if not symmetric and arm == "A5":
                found = found or (rng.random() < q_arm and rng.random() < sens)
            fail += found
        out[arm] = 1 - fail / n
    se = math.sqrt(2 * 0.25 / n)
    return out, se


def check_symmetric_success():
    r, se = success_rates(True, SEED + 20)
    gap = r["A0"] - r["A5"]
    return abs(gap) <= 4 * se, "equal true error, arm-symmetric detection: success A0 %.4f, A5 " \
                               "%.4f (gap %.4f, 4 SE %.4f)" % (r["A0"], r["A5"], gap, 4 * se)


def control_arm_specific_success():
    r, se = success_rates(False, SEED + 20)
    gap = r["A0"] - r["A5"]
    return gap > 4 * se, "equal true error, arm-specific overturns counted: success A0 %.4f, A5 " \
                         "%.4f (A5 penalized by %.4f > 4 SE %.4f)" % (r["A0"], r["A5"], gap, 4 * se)


# The interval values below are illustrative inputs to the reporting rule, not results.
M_S, DQ = 0.05, 0.01
CASE_A = ((0.08, 0.15), (0.06, 0.12), (0.015, 0.03))
CASE_B = ((0.07, 0.14), (0.01, 0.04), (-0.01, 0.005))
CASE_BV = ((0.07, 0.14), (0.02, 0.09), (-0.01, 0.005))


def _case_a_ok(rep):
    c = rep["components"]
    return (rep["composite"] == "supported-negative" and rep["causes"] == ["quality vs A0"]
            and c["savings vs A0"] == ("supported-positive", None)
            and c["savings vs B1"] == ("supported-positive", None)
            and c["quality vs A0"][0] == "inferior"
            and all("does not" not in p and "costs more" not in p for p in rep["phrases"].values()))


def _case_b_ok(rep):
    c = rep["components"]
    return (rep["composite"] == "supported-negative" and rep["causes"] == ["savings vs B1"]
            and c["savings vs A0"] == ("supported-positive", None)
            and c["savings vs B1"] == ("supported-negative", SUB_POS)
            and c["quality vs A0"][0] == "non-inferior"
            and rep["phrases"]["savings vs B1"].startswith("does not meet the declared practical")
            and "does not save cost" not in " ".join(rep["phrases"].values()))


def check_outcome_case_a():
    rep = report_n1(*CASE_A, M_S, DQ)
    return _case_a_ok(rep), "composite %s; causes %s" % (rep["composite"], rep["causes"])


def check_outcome_case_b():
    rep = report_n1(*CASE_B, M_S, DQ)
    return _case_b_ok(rep), "composite %s; causes %s; B1 sub-class '%s'" % (
        rep["composite"], rep["causes"], rep["components"]["savings vs B1"][1])


def check_outcome_case_b_variant():
    rep = report_n1(*CASE_BV, M_S, DQ)
    ok = (rep["composite"] == "inconclusive" and rep["causes"] == []
          and rep["components"]["savings vs B1"] == ("inconclusive", None))
    return ok, "B1 inconclusive -> composite %s" % rep["composite"]


def control_propagating_reporter():
    rep = report_n1(*CASE_A, M_S, DQ, variant="propagate")
    return not _case_a_ok(rep), "composite class copied onto components fails worked case (a)"


def control_blanket_wording():
    rep = report_n1(*CASE_B, M_S, DQ, variant="blanket")
    return not _case_b_ok(rep), "'does not save cost' on a non-harm sub-class fails case (b)"


def check_c4a_shared():
    served = serve_copies(n_copies=4, tries_each=5, a_max=3, shared=True)
    return served == 3, "4 copies, 5 tries each, a_max=3: served %d" % served


def control_per_entry_counter():
    served = serve_copies(n_copies=4, tries_each=5, a_max=3, shared=False)
    return served > 3, "per-entry counters: served %d > a_max=3" % served


def check_c4a_atomic():
    worst, n = worst_interleaving(n_threads=4, a_max=3, start=2, atomic=True)
    return worst <= 3, ("atomic reservation at a(u)=a_max-1, 4 concurrent serves (one aborts), "
                        "all %d interleavings: largest number of uses %d <= 3" % (n, worst))


def control_non_atomic():
    worst, n = worst_interleaving(n_threads=4, a_max=3, start=2, atomic=False)
    return worst > 3, ("non-atomic check-then-write, all %d interleavings: largest number of "
                       "uses %d > a_max=3" % (n, worst))


def check_c4a_reset_carries_reservation():
    worst, n = worst_reset_interleaving(n_pending=1, n_new=2, a_max=2)
    return worst <= 2, (
        "a clean check resets a(u) to the reservation outstanding at the check, not to zero: "
        "1 carried-over reservation and 2 new reservations, all %d interleavings: largest "
        "serves in the interval %d <= a_max=2" % (n, worst))


def control_c4a_reset_to_zero():
    worst, n = worst_reset_interleaving(n_pending=1, n_new=2, a_max=2, reset_to_zero=True)
    return worst > 2, (
        "reviewer's counterexample: the old rule resets a(u) to zero at the check; 1 "
        "carried-over reservation and 2 new reservations, all %d interleavings: largest "
        "serves in the interval %d > a_max=2" % (n, worst))


def check_c4a_reset_refund():
    worst, n = worst_reset_interleaving(n_pending=2, n_new=2, a_max=2, aborts=(0,))
    return worst <= 2, (
        "one of 2 carried-over reservations is refunded after the check, freeing a(u) for a "
        "new reservation; 2 carried-over reservations (one refunded) and 2 new reservations, "
        "all %d interleavings: largest serves in the interval %d <= a_max=2" % (n, worst))


def control_c4a_refund_resets_to_zero():
    worst, n = worst_reset_interleaving(n_pending=2, n_new=2, a_max=2, aborts=(0,),
                                        refund_resets_to_zero=True)
    return worst > 2, (
        "a refund that wrongly resets a(u) to zero instead of decrementing it by one; 2 "
        "carried-over reservations (one refunded) and 2 new reservations, all %d "
        "interleavings: largest serves in the interval %d > a_max=2" % (n, worst))


def check_c5_stationary_null():
    share = null_share(NULL_STAT, ub_grid(GRID), SEED)
    return share <= MC_BOUND, "stationary null at the margin: error share %.4f <= %.4f" % (share, MC_BOUND)


def check_c5_drifting_null():
    share = null_share(NULL_DRIFT, ub_grid(GRID), SEED + 1)
    return share <= MC_BOUND, "drifting null: error share %.4f <= %.4f" % (share, MC_BOUND)


def check_c5_anticorrelated_null():
    share = null_share(NULL_ANTI, ub_grid(GRID), SEED + 2)
    return share <= MC_BOUND, "anti-correlated null at the margin: error share %.4f <= %.4f" % (
        share, MC_BOUND)


def check_c5_anticorrelated_drifting_null():
    share = null_share(NULL_ANTI_DRIFT, ub_grid(GRID), SEED + 10)
    return share <= MC_BOUND, (
        "anti-correlated drifting null (running estimand at least the margin): error share "
        "%.4f <= %.4f" % (share, MC_BOUND))


def control_no_union_bound_drifting():
    share = null_share(NULL_ANTI_DRIFT, ub_grid(GRID_NO_UNION), SEED + 11)
    return share > MC_BOUND, (
        "union bound over K_max dropped, anti-correlated drifting null: error share %.4f > %.4f"
        % (share, MC_BOUND))


def check_c5_shift_running_estimand():
    share = null_share(SHIFT, ub_grid(GRID), SEED + 12)
    return share <= MC_BOUND, (
        "rule better early, worse late: error share %.4f <= %.4f against the running estimand"
        % (share, MC_BOUND))


def control_drift_naive_estimand():
    share = null_share(SHIFT, ub_grid(GRID), SEED + 12, estimand="horizon",
                       horizon_mu=SHIFT_HORIZON_MU)
    return share > MC_BOUND, (
        "same campaigns, drift-naive estimand (mean over the horizon %.4f): error share %.4f > "
        "%.4f; the guarantee holds for the running estimand only" % (SHIFT_HORIZON_MU, share,
                                                                     MC_BOUND))


def check_c5_power_at_target():
    pw = power_at(ub_grid(GRID), 0.10 + MU_TARGET, 0.10, SEED + 3)
    return pw >= POWER_REQ, "rule at parity promoted in %.3f of runs (required %.2f)" % (pw, POWER_REQ)


def control_no_union_bound():
    share = null_share(NULL_ANTI, ub_grid(GRID_NO_UNION), SEED + 4)
    return share > MC_BOUND, "union bound over K_max dropped: error share %.4f > %.4f" % (share, MC_BOUND)


def control_uncorrected_looks():
    share = null_share(NULL_ANTI, ub_repeated_z, SEED + 5)
    return share > MC_BOUND, "fixed-sample test at alpha/K_max at every look: error share %.4f > %.4f" % (
        share, MC_BOUND)


def control_mis_sized_lambda():
    ok, detail = s4_verdict(ub_grid(GRID_MIS_SIZED), SEED + 6)
    return not ok, "one lambda not sized for the target fails S4: " + detail


def control_never_promote():
    ok, detail = s4_verdict(ub_never, SEED + 7)
    return not ok, "a test that never promotes fails S4 on power: " + detail


def illustration_post_encounter_estimand():
    """Not an able-to-fail control: at promotion the bound is at most DELTA and exceeds the
    realized mean, so the realized-mean error share is zero by construction."""
    pre = null_share(NULL_ANTI, ub_repeated_z, SEED + 8, estimand="pre")
    post = null_share(NULL_ANTI, ub_repeated_z, SEED + 8, estimand="post")
    return post == 0 and pre > MC_BOUND, (
        "uncorrected test: error share %.4f with the post-encounter estimand (zero by "
        "construction), %.4f with the pre-encounter one" % (post, pre))


ITEMS = [
    ("missing-input-miss", "check", check_missing_input_miss),
    ("missing-executor-miss", "check", check_missing_executor_miss),
    ("complete-entry-hit", "check", check_complete_entry_hit),
    ("v6-full-currency", "check", check_v6_full_currency),
    ("v6-subject-binding", "check", check_v6_subject_binding),
    ("v6-answer-only-subject", "control", control_v6_answer_only_subject),
    ("redacted-version-miss", "check", check_redacted_version_miss),
    ("scope-subtree", "check", check_scope_subtree),
    ("v2-effective-read-grant", "check", check_v2_effective_grant),
    ("v2-raw-ceiling", "control", control_raw_ceiling),
    ("hit-joins-lineage", "check", check_hit_joins_lineage),
    ("hit-without-lineage-join", "control", control_hit_without_join),
    ("v2-after-lineage-join", "check", check_post_join_v2),
    ("v2-before-lineage-join", "control", control_pre_join_v2),
    ("observation-in-check-set", "check", check_observation_in_check_set),
    ("observation-outside-v2", "control", control_observation_outside_v2),
    ("c3b-outcomes-fixed", "check", check_c3b_outcomes_fixed),
    ("c3b-producer-grant", "control", control_c3b_producer_grant),
    ("c3b-returned-version", "control", control_c3b_returned_version),
    ("denied-vs-not-found", "control", control_denied_vs_not_found),
    ("permissive-missing", "control", control_permissive_missing),
    ("t2a-placeholder-discharge", "check", check_t2a_discharge),
    ("kept-identity-dependency", "check", check_kept_identity),
    ("t2b-substitution-discharge", "check", check_t2b_discharge),
    ("t2b-refused-program", "check", check_t2b_refused_program),
    ("t2b-not-for-semantic", "check", check_t2b_not_for_semantic),
    ("declared-program-mismatch", "control", control_declared_program),
    ("no-content-dependency-without-read", "check", check_no_content_dependency_without_read),
    ("projection-read-checked", "check", check_projection_read_checked),
    ("projection-read-unchecked", "control", control_projection_read_unchecked),
    ("leak-a-free-text", "check", check_leak_a),
    ("leak-b-projection-mismatch", "check", check_leak_b),
    ("leak-c-direct-read", "check", check_leak_c),
    ("rebind-read-set", "control", control_rebind_read_set),
    ("leak-d-constant-by-id", "check", check_leak_d),
    ("identity-discharge-no-placeholder", "control", control_identity_discharge_without_placeholder),
    ("leak-e-placeholder-by-id", "check", check_leak_e),
    ("leak-f-constant-by-content", "check", check_leak_f),
    ("leak-g-input-builder-audit", "check", check_leak_g),
    ("leaky-input-builder", "control", control_leaky_builder),
    ("leak-h-substitution-checker", "check", check_leak_h),
    ("lax-checker", "control", control_lax_checker),
    ("template-v6-currency", "check", check_template_v6),
    ("template-v3-freshness", "check", check_template_v3),
    ("template-v1-v2-only", "control", control_template_v1v2_only),
    ("template-ttl-miss", "check", check_template_ttl_miss),
    ("template-executor-miss", "check", check_template_executor_miss),
    ("template-standing-miss", "check", check_template_standing_miss),
    ("template-scope-miss", "check", check_template_scope_miss),
    ("template-self-shed-miss", "check", check_template_self_shed_miss),
    ("template-no-lineage-join", "control", control_template_no_lineage_join),
    ("template-discharged-lineage-miss", "check", check_template_discharged_lineage_miss),
    ("template-discharged-lineage-lost", "control", control_template_discharged_lineage_lost),
    ("template-v6-subject-binding", "check", check_template_v6_subject_binding),
    ("template-v6-answer-only-subject", "control", control_template_v6_answer_only_subject),
    ("placeholder-with-handle-refused", "check", check_placeholder_with_handle_refused),
    ("outcome-case-a", "check", check_outcome_case_a),
    ("outcome-case-b", "check", check_outcome_case_b),
    ("outcome-case-b-variant", "check", check_outcome_case_b_variant),
    ("propagating-reporter", "control", control_propagating_reporter),
    ("blanket-harm-wording", "control", control_blanket_wording),
    ("arm-symmetric-success", "check", check_symmetric_success),
    ("arm-specific-success", "control", control_arm_specific_success),
    ("c4a-shared-accumulator", "check", check_c4a_shared),
    ("per-entry-counter", "control", control_per_entry_counter),
    ("c4a-atomic-reservation", "check", check_c4a_atomic),
    ("non-atomic-reservation", "control", control_non_atomic),
    ("c4a-reset-carries-reservation", "check", check_c4a_reset_carries_reservation),
    ("c4a-reset-to-zero", "control", control_c4a_reset_to_zero),
    ("c4a-reset-refund", "check", check_c4a_reset_refund),
    ("c4a-refund-resets-to-zero", "control", control_c4a_refund_resets_to_zero),
    ("c5-stationary-null", "check", check_c5_stationary_null),
    ("c5-drifting-null", "check", check_c5_drifting_null),
    ("c5-anticorrelated-null", "check", check_c5_anticorrelated_null),
    ("c5-power-at-target", "check", check_c5_power_at_target),
    ("no-union-bound", "control", control_no_union_bound),
    ("uncorrected-repeated-looks", "control", control_uncorrected_looks),
    ("mis-sized-lambda", "control", control_mis_sized_lambda),
    ("never-promote", "control", control_never_promote),
    ("c5-anticorrelated-drifting-null", "check", check_c5_anticorrelated_drifting_null),
    ("no-union-bound-drifting", "control", control_no_union_bound_drifting),
    ("c5-shift-running-estimand", "check", check_c5_shift_running_estimand),
    ("drift-naive-estimand", "control", control_drift_naive_estimand),
    ("post-encounter-estimand", "illustration", illustration_post_encounter_estimand),
]


def main(argv):
    if "--help" in argv or "-h" in argv:
        print(__doc__)
        print("Items (kind name):")
        for name, kind, _ in ITEMS:
            print("  %-12s %s" % (kind, name))
        return 0
    items = ITEMS
    if "--only" in argv:
        i = argv.index("--only")
        if i + 1 >= len(argv):
            print("--only needs a name")
            return 2
        items = [it for it in ITEMS if it[0] == argv[i + 1]]
        if not items:
            print("unknown item %s; use --help" % argv[i + 1])
            return 2
    passed = 0
    for name, kind, fn in items:
        try:
            ok, detail = fn()
        except Exception as exc:          # an exception is a failure, never a pass
            ok, detail = False, "exception: %r" % (exc,)
        print("%s %s %s: %s" % ("PASS" if ok else "FAIL", kind, name, detail))
        passed += bool(ok)
    n_checks = sum(1 for it in items if it[1] == "check")
    n_controls = sum(1 for it in items if it[1] == "control")
    print("%d/%d PASS (%d checks, %d controls, %d illustrations)" % (
        passed, len(items), n_checks, n_controls, len(items) - n_checks - n_controls))
    return 0 if passed == len(items) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
