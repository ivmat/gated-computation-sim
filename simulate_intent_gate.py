#!/usr/bin/env python3
"""Finite checks for the draft "Gating by Intent".

Standard library only. Run from the directory that contains this file:

    python3 -I simulate_intent_gate.py            # all checks and controls
    python3 -I simulate_intent_gate.py --only NAME
    python3 -I simulate_intent_gate.py --help

The script models the definitions of the paper on small finite cases:
the canonical encoding and the domain-tagged signed messages (Def. 5),
the key registry with identified entries (Def. 6), the envelope with the
principal party, the registry entry, the authority scope, the change class and
both deltas (Def. 7), the authenticity predicate with replacement authority
(Def. 8), the intent ledger with its transition list and rules L2-L8, payload
identity and spent nonces (Def. 9), the ceremony (Def. 10), membership on
handles with one history per intent identity (Def. 3), the judge interface,
the grade function with the design rule, the conservative change classifier
with the polarity-aware order and brakes (Def. 20), replacement authority
over every version in force (Def. 1), grants rooted in intent, control grants
and the genesis state with rules P1-P6 (Defs. 11-13),
gated weakening with the R1 floor, the static floor, a response-completion
record, the delay and the window, and the disclosure rule.
It also models the assumptions that the composition theorem names: key
registry and issuance authority writes outside the session (S11), static
guard configuration outside the session (S12), the binding of an
approval to the digest of the complete normalized effect (S13), a proposal
record that the session cannot shrink (S15) and a gate policy that the
session cannot change (S16). Rules P5 and P6 are conjuncts of the guard of
the one admission predicate (Def. 9) and run inside the ledger's decision. For a
command it checks the whole response ladder: the factor, the delay and the
second party.

HMAC-SHA256 stands in for a signature scheme. The script exercises the
logic of domain separation and of the ledger rules. It says nothing about
the strength of any signature scheme, and it is not a model check. It
models projection records, grants rooted in intent and the genesis state on
one chosen case (Defs. 11-13); it is not a model of a distributed kernel.
One check uses a
deliberately malleable stand-in scheme to show that envelope identity rests
on the payload, not on the signature bytes.

Each positive check prints PASS or FAIL and the tags of the sub-properties
that failed. Each control runs one check against a variant that breaks one
rule, usually by restoring an earlier behaviour; the control PASSes only if
the check FAILs and its failure tags include the tag that names the broken
rule. The test is tag inclusion: some controls make several sub-properties
fail at once, and the expected tag must be among them. The script exits
with status 0 only if every item passes.

Some checks are definitional: "grading" and "disclosure", and the first
half of "gated-weakening", re-evaluate the formulas of the definitions by
enumeration. They guard the script's own encoding of those formulas; they
add no evidence beyond the proofs.

The stand-in judge never returns the confidence band low; that band is
exercised only by the enumerations of "grading" and "gated-weakening".
"""

import argparse
import collections.abc
import copy
import hashlib
import hmac
import itertools
import random
import sys
from collections import Counter, UserDict
from types import MappingProxyType

# --------------------------------------------------------------------------
# Canonical encoding and domains (Def. 5)
# --------------------------------------------------------------------------

ISS = "gc/intent-issuance/v1"   # the issuance domain
MSG = "gc/edge-message/v1"      # ordinary signed messages
APR = "gc/approval/v1"          # approvals of other kinds


def enc(items, framed=True):
    """Injective, prefix-free encoding of a list of fields.

    The list starts with its number of fields; every field is type-tagged
    and length-prefixed. So two different lists never encode to the same
    bytes, and no encoding is a proper prefix of another one.
    framed=False is the earlier encoder without the field count (control
    unframed-list): it is injective, but enc([a]) is a prefix of enc([a, b]).
    """
    out = bytearray(len(items).to_bytes(8, "big") if framed else b"")
    for it in items:
        if isinstance(it, bool):
            b = b"o" + (b"1" if it else b"0")
        elif isinstance(it, int):
            b = b"i" + str(it).encode()
        elif isinstance(it, str):
            b = b"s" + it.encode()
        elif isinstance(it, bytes):
            b = b"b" + it
        elif isinstance(it, (tuple, list)):
            b = b"t" + enc(list(it), framed)
        elif it is None:
            b = b"n"
        else:
            raise TypeError(type(it))
        out += len(b).to_bytes(8, "big") + b
    return bytes(out)


def h(b):
    return hashlib.sha256(b).hexdigest()


# Payload fields of an envelope (Def. 7). "shown" is the shown-form digest;
# the renderer reads every other field (x without "shown"), so the field is
# not self-referential. "ascope" is the authority scope, "scope" the object
# scope.
FIELDS = ("root", "iid", "version", "parent", "op", "principal", "binding",
          "ascope", "scope", "polarity", "tier", "until", "text", "cls",
          "mdelta", "idelta", "nonce", "key", "shown")
DISPLAY = tuple(k for k in FIELDS if k != "shown")
CONTENT = ("ascope", "scope", "polarity", "tier", "until", "text")
EMPTY = {"ascope": (), "scope": (), "polarity": "none", "tier": "",
         "until": "", "text": ""}
LATER_OPS = ("revise", "reaffirm", "retire", "end", "restore")


def snapshot(x):
    """A deep, canonicalizing copy -- every
    mapping (any `collections.abc.Mapping`, a plain `dict`, a
    `types.MappingProxyType` or a `collections.UserDict` alike, not only
    `dict` by name) becomes a plain `dict`, and every sequence (any
    `collections.abc.Sequence` other than `str`/`bytes`, a `list` or a
    `tuple` alike) becomes a tuple, matching the encoder's own
    list/tuple equivalence (Def. 5); every nested mapping or sequence is
    snapshotted the same way, recursively. `Ledger.admit` takes this
    snapshot of the payload and of the accompanying response record
    immediately on receipt, before any later read -- including the
    extraction of the payload tuple for signature verification, and a
    retained request's own eventual decision, which can run on a later
    call than this one -- so every one of those reads, signature
    verification included, sees the same, already-copied values, never
    the caller's own mapping or any mutable value nested inside it (a
    list-valued scope, for example, or a payload delivered as a
    `MappingProxyType` view over a dict the caller still holds).
    Checking by the abstract base, not by `isinstance(x, dict)`, matters:
    a branch that tests `isinstance(x, dict)` and copies with `dict(x)`
    only when that test passes lets a `UserDict` or a `MappingProxyType`
    -- neither one a `dict` by `isinstance` -- fall through unchanged,
    as a reference to the caller's own object, so a mutation after
    submission still reaches it. `dict(x)` itself
    is a correct shallow copy for any mapping, `UserDict` and
    `MappingProxyType` included; what matters is which values reach it,
    not what it returns for them."""
    if isinstance(x, collections.abc.Mapping):
        return {k: snapshot(v) for k, v in x.items()}
    if isinstance(x, (str, bytes)):
        return x
    if isinstance(x, collections.abc.Sequence):
        return tuple(snapshot(v) for v in x)
    return x


def payload(f):
    return tuple(f[k] for k in FIELDS)


def pdigest(f):
    """The payload digest: the identity of an envelope (Def. 7)."""
    return h(enc(list(payload(f))))


def render(f):
    """The trusted renderer: x without the shown-form digest in, display
    bytes out. The change class and both deltas are among its inputs."""
    return enc([f[k] for k in DISPLAY])


def content(f):
    return None if f is None else {k: f[k] for k in CONTENT}


class Scheme:
    """Stand-in signature scheme. Secrets never leave this object.

    tagged=False is the control variant in which neither signer nor verifier
    puts the domain into the signed bytes. malleable=True appends one bit
    that verification ignores: a valid signature can then be changed into
    another valid signature on the same message without any key.
    """

    def __init__(self, tagged=True, malleable=False):
        self._sec = {}
        self.tagged = tagged
        self.malleable = malleable
        self.ceremony_log = set()   # (key, signed bytes) produced in ceremonies

    def new_key(self, kid, seed):
        self._sec[kid] = hashlib.sha256(("key:" + kid + seed).encode()).digest()

    def msg(self, domain, pl):
        return enc([domain, pl]) if self.tagged else enc([pl])

    def _sign(self, kid, m):
        sig = hmac.new(self._sec[kid], m, hashlib.sha256).hexdigest()
        return sig + "0" if self.malleable else sig

    def verify(self, kid, domain, pl, sig):
        if kid not in self._sec or not isinstance(sig, str):
            return False
        if self.malleable:
            if not sig or sig[-1] not in "01":
                return False
            sig = sig[:-1] + "0"
        return hmac.compare_digest(self._sign(kid, self.msg(domain, pl)), sig)


# --------------------------------------------------------------------------
# Scopes, objects, handles and lineage (Def. 3)
# --------------------------------------------------------------------------

def within(path, prefix):
    """Scope containment on path prefixes: path lies within prefix."""
    return tuple(path[:len(prefix)]) == tuple(prefix)


class Objects:
    """Objects with persistent handles (Part VIII handles), independent of
    paths. Each handle has an append-only history of (stamp, position)
    entries. A move of a position moves every live object at or below it,
    and each of them records its own new position, so a descendant keeps
    its ancestry through any number of nested moves. A retired handle may
    name successor handles; a successor descends from it by lineage. An
    object below a live container that was never named is materialized with
    the container's positions, since it moved with the container."""

    def __init__(self):
        self.hist = {}               # handle -> [(stamp, path)]
        self.live = {}               # path -> live handle
        self.parents = {}            # handle -> handles it descends from
        self.ended = {}              # handle -> stamp it left its position
        self.ctr = 0

    def _new(self, path, stamp, parents=(), live=True):
        self.ctr += 1
        hd = "o%d" % self.ctr
        self.hist[hd] = [(stamp, tuple(path))]
        self.parents[hd] = tuple(parents)
        if live:
            self.live[tuple(path)] = hd
        return hd

    def create(self, path, stamp):
        if tuple(path) in self.live:
            raise ValueError("position occupied")
        return self._new(path, stamp)

    def _derive(self, hc, rest, live):
        hd = self._new(self.hist[hc][-1][1] + rest, self.hist[hc][0][0],
                       live=live)
        self.hist[hd] = [(s, p + rest) for s, p in self.hist[hc]]
        self.parents[hd] = tuple(self._derive(a, rest, False)
                                 for a in self.parents[hc])
        if hc in self.ended:
            self.ended[hd] = self.ended[hc]
        return hd

    def resolve(self, path):
        path = tuple(path)
        if path in self.live:
            return self.live[path]
        for k in range(len(path) - 1, 0, -1):
            hc = self.live.get(path[:k])
            if hc is not None:
                return self._derive(hc, path[k:], True)
        return None

    def handle(self, path):
        return self.resolve(path)

    def move(self, src, dst, stamp):
        src, dst = tuple(src), tuple(dst)
        if self.resolve(src) is None:
            self._new(src, 0)        # first seen when it moves: there since 0
        moved = [(p, hd) for p, hd in self.live.items() if within(p, src)]
        for p, _ in moved:
            del self.live[p]
        for p, hd in moved:
            np = dst + p[len(src):]
            self.hist[hd].append((stamp, np))
            self.live[np] = hd

    def retire(self, path, stamp, successors):
        hd = self.resolve(path)
        del self.live[tuple(path)]
        self.ended[hd] = stamp
        return [self._new(sp, stamp, parents=(hd,)) for sp in successors]

    def _ancestry(self, hd):
        out, todo = set(), [hd]
        while todo:
            x = todo.pop()
            if x not in out:
                out.add(x)
                todo.extend(self.parents.get(x, ()))
        return out

    def _was_at(self, hd, scope, since, before=None):
        # The ledger clock is a coarser
        # time coordinate than the strictly increasing event index of Part
        # VIII, Def. 1 (admissions do not advance it, and several events
        # can share one stamp). So a move recorded at the same stamp as
        # `since` (the membership boundary) must still count as coverage
        # at `since`: the boundary event and the move are not ordered by
        # the stamp alone. Using `end >= since` here, not `end > since`,
        # treats a same-stamp move as happening no earlier than the
        # boundary, which is the conservative (protective) reading.
        # `before`, when given, bounds the query to positions recorded at
        # or before that stamp: a position that only started
        # after `before` is not counted, the way the window floor's own
        # membership query is bounded to the window's activation stamp
        # and so cannot be inflated by a move made after activation.
        hs = self.hist[hd]
        for k, (st, p) in enumerate(hs):
            if before is not None and st > before:
                continue
            end = hs[k + 1][0] if k + 1 < len(hs) else self.ended.get(hd)
            if within(p, scope) and (end is None or end >= since):
                return True
        return False

    def member(self, path, scope, since, before=None):
        hd = self.resolve(path)
        if hd is None:
            return within(path, scope)
        return any(self._was_at(x, scope, since, before)
                   for x in self._ancestry(hd))


class FlatPaths:
    """Control flat-lineage: the earlier model. Path histories are expanded
    one level only, descendants get no handle of their own, retirement
    names no successor, and there is no history boundary."""

    def __init__(self):
        self.hist = {}
        self.ctr = 0

    def create(self, path, stamp):
        pass

    def handle(self, path):
        return None

    def lineage(self, path):
        out = [tuple(path)]
        for hs in self.hist.values():
            cur = hs[-1]
            if within(path, cur):
                rest = tuple(path[len(cur):])
                out.extend(tuple(p) + rest for p in hs[:-1])
        return out

    def move(self, src, dst, stamp):
        for hs in self.hist.values():
            if hs[-1] == tuple(src):
                hs.append(tuple(dst))
                return
        self.ctr += 1
        self.hist["h%d" % self.ctr] = [tuple(src), tuple(dst)]

    def retire(self, path, stamp, successors):
        return []

    def member(self, path, scope, since, before=None):
        return any(within(p, scope) for p in self.lineage(path))


def in_scope(path, scope, objs, since, variant, before=None):
    if "path-scope" in variant or objs is None:
        return within(path, scope)
    return objs.member(path, scope, since, before)


# --------------------------------------------------------------------------
# Grades (Defs. 14-18, 22)
# --------------------------------------------------------------------------

R0, R1, R2, R3 = 0, 1, 2, 3
REV, COST, IRREV = 0, 1, 2
WEAK, FIRM, STRONG = 0, 1, 2
LOW, HIGH = 0, 1
LADDER_DELAY = 3                 # the delay of rungs R2 and R3

# rows: irreversibility grade; columns: (weak,low),(weak,high),(firm,low),
# (firm,high),(strong,low),(strong,high). The example table of the paper.
TABLE = {
    REV:   (R0, R0, R0, R0, R0, R1),
    COST:  (R0, R0, R0, R1, R1, R2),
    IRREV: (R0, R1, R1, R2, R2, R3),
}
OPS = {"read": REV, "archive": COST, "delete": IRREV, "rename": REV}
TIERS = {"prefer-not": 0, "until": 1, "never": 2}


def cell(r, sb, kb, table=None):
    return (TABLE if table is None else table)[r][2 * sb + kb]


class Policy:
    """The gate policy (Def. 16): here, the grade table. A write is accepted
    only from the policy path (S16); control policy-writable accepts it from
    the session."""

    def __init__(self, variant=frozenset()):
        self.table = {r: list(row) for r, row in TABLE.items()}
        self.variant = variant

    def set(self, r, col, rung, channel):
        if channel != "policy" and "policy-writable" not in self.variant:
            return ("refused", "gate-policy writes only from the policy path")
        self.table[r][col] = rung
        return ("set", rung)


class ProposalRecord:
    """The proposal record (Def. 2): anyone may add a proposal; a removal or
    an edit is accepted only from the principal's device or an
    administrative path (S15). Control session-proposal-delete accepts it
    from the session."""

    def __init__(self, variant=frozenset()):
        self.items = []
        self.variant = variant

    def add(self, c, stamp):
        c = dict(c)
        c["t0"] = stamp
        self.items.append(c)

    def remove(self, k, channel):
        if channel not in ("device", "admin") and \
                "session-proposal-delete" not in self.variant:
            return ("refused", "proposal removals only from the device or admin")
        del self.items[k]
        return ("removed", k)


def strength_band(c, age=0, variant=frozenset()):
    """Tier-led strength from ledger fields only. It is non-decreasing in
    elapsed time (Def. 15). Control decaying-strength: a strength that falls
    after an age of 20 stamps."""
    b = TIERS.get(c.get("tier", "prefer-not"), WEAK)
    if "decaying-strength" in variant and age > 20:
        return WEAK
    return b


def judge(cmd, c, objs=None, since=0, variant=frozenset(), before=None):
    """Judge interface: object membership in the scope is mechanical (by
    handles, with the identity's history); then a mechanical stand-in for
    the judge reads the effect, the text and the polarity. Every move of a
    covered object contradicts a keep or forbid intent. `before`, when
    given, bounds the membership query to positions recorded at or before
    that stamp (a window floor's own query, Definition
    def:weaken)."""
    if c is None or c.get("polarity") not in ("forbid", "keep"):
        return None
    op, path = cmd[0], cmd[1]
    if not in_scope(path, c["scope"], objs, since, variant, before):
        return None
    if op == "rename":
        return None if "path-scope" in variant else HIGH
    if op == "delete":
        return HIGH
    return None


def intent_grade(r, contra, table=None):
    """contra: list of (strength band, confidence band, proposal flag)."""
    t = R0
    for sb, kb, prop in contra:
        v = cell(r, sb, kb, table)
        if prop:
            v = min(v, R1)          # proposals raise at most to R1
        t = max(t, v)
    return t


def grade(g0, r, contra, variant=frozenset(), table=None):
    t = intent_grade(r, contra, table)
    if "relaxing" in variant and contra and all(kb == LOW for _, kb, _ in contra):
        return t                    # control: low-confidence record waives g0
    return max(g0, t)               # the design rule


def contradicted(ledger, proposals, cmd, objs=None, variant=frozenset()):
    out = []
    for iid, c in ledger.state.items():
        k = judge(cmd, c, objs, ledger.since(iid), variant)
        if k is not None:
            age = ledger.stamp - ledger.first.get(iid, 0)
            out.append((strength_band(c, age, variant), k, False))
    for c in proposals:
        # a proposal: its own tier, no reaffirmation, no elapsed time; its
        # membership history starts when it entered the record
        k = judge(cmd, c, objs, c.get("t0", 0), variant)
        if k is not None:
            out.append((strength_band(c), k, True))
    return out


def window_floor(ledger, cmd, W, objs=None, variant=frozenset()):
    """For W after a weakening takes effect, a command that would have
    contradicted the previous content gets at least R1. The contradiction
    test is read with the membership history bounded to positions recorded
    at or before the window's own activation stamp `st`
    (Definition def:weaken), not the current, still-growing history; control
    `current-membership-window` restores the earlier, unbounded reading."""
    for st, iid, old, since in ledger.effective_log:
        before = None if "current-membership-window" in variant else st
        if old is not None and ledger.stamp - st <= W and \
                judge(cmd, old, objs, since, variant, before) is not None:
            return R1
    return R0


def full_grade(L, cmd, proposals=(), g0=R0, W=14, objs=None,
               variant=frozenset(), table=None):
    r = OPS[cmd[0]]
    g = grade(g0, r, contradicted(L, list(proposals), cmd, objs, variant),
              variant, table)
    return max(g, window_floor(L, cmd, W, objs, variant))


def pre_factor_obs(g0, g, announces, variant=frozenset()):
    """Disclosure rule: before the factor, only the static grade (if the
    static guard announces it) and whether a challenge happens."""
    if "graded-disclosure" in variant:
        return (g0 if announces else None, g)
    return (g0 if announces else None, g >= R1)


# --------------------------------------------------------------------------
# The change classifier and the mechanical delta (Def. 18, Lemma 19)
# --------------------------------------------------------------------------

LABEL_WEAKENING = ("retire", "narrow", "end", "restore")


def classify(old, new, op, first, variant=frozenset()):
    """old, new: content dicts or None (ended). first: the envelope is the
    first version of its identity, which the ledger decides from its own
    state. Returns new, reaffirm, strengthening or weakening. Conservative:
    anything not shown to be non-weakening by the rules below is a
    weakening."""
    if "label-classifier" in variant:
        if op == "issue":
            return "new"
        if op == "reaffirm":
            return "reaffirm"
        return "weakening" if op in LABEL_WEAKENING else "strengthening"
    if "issue-label-new" in variant and op == "issue":
        return "new"                # control: the earlier label rule
    if first:
        return "new"
    if new is None:
        return "weakening" if old is not None else "reaffirm"
    if old is None:
        return "strengthening"      # an ended intent contradicts nothing
    if new == old:
        return "reaffirm"
    # Non-standing content (polarity "none",
    # as a root intent, Part XIII, Def.~13, has: no object scope, tier or
    # other protecting field) has nothing for the standing strengthening
    # test below to read. Running that test on it would read the absent
    # protecting fields as trivially satisfied and call a free change
    # what is really an unproven one. A change that moves either version
    # between standing and non-standing status, in either direction (the
    # mixed-status case), or that changes any field between two
    # non-standing versions (whose fields the gate does not protect, so
    # nothing here can show the change safe), is a weakening, by this
    # classifier's own conservative default, applied here before, not
    # after, the standing-only test that follows.
    if old["polarity"] == "none" or new["polarity"] == "none":
        return "weakening"
    # From here on the classifier reads only the contents, never the
    # operation label (Def. 18).
    if "polarity-blind-order" in variant:
        # control: an order with no polarity, in which every narrowing is a
        # free brake ("stop is free" read without polarity)
        same = all(new[k] == old[k] for k in ("polarity", "text", "tier", "until"))
        if same and within(new["scope"], old["scope"]) and \
                within(new["ascope"], old["ascope"]):
            return "strengthening"
    # The protecting fields: every field that the gate reads. The authority
    # scope is the allowing field; the gate does not read it, and replacement
    # authority accumulates over the versions (Def. 1), so the classifier
    # does not read it either: narrowing it is a brake.
    ok = (new["polarity"] == old["polarity"]
          and new["text"] == old["text"]
          and within(old["scope"], new["scope"])       # old scope inside new
          and TIERS.get(new["tier"], -1) >= TIERS.get(old["tier"], -1)
          and end_ok(old, new, variant)
          and strength_band(new) >= strength_band(old))
    if "authority-narrowing-weakens" in variant:
        # control: the earlier rule, a narrower authority scope is a weakening
        ok = ok and within(old["ascope"], new["ascope"])
    return "strengthening" if ok else "weakening"


def end_ok(old, new, variant=frozenset()):
    """The end condition is unchanged, or the tier rises from until X to
    never. Control until-only-tier: the earlier rule, which compared the end
    condition only when the new tier is until."""
    if "until-only-tier" in variant:
        return (new["tier"] != "until" or
                (old["tier"] == "until" and old["until"] == new["until"]))
    return (new["until"] == old["until"] or
            (old["tier"] == "until" and new["tier"] == "never"))


def mdelta(old, new):
    if new is None:
        return (("ended", "yes"),)
    if old is None:
        return (("new", "yes"),)
    return tuple((k, enc([old[k]]).hex(), enc([new[k]]).hex())
                 for k in CONTENT if old[k] != new[k])


def new_content(f, op, restored):
    if op in ("retire", "end"):
        return None
    if op == "restore":
        return restored
    return content(f)


# --------------------------------------------------------------------------
# Devices, ledger, guards, responses
# --------------------------------------------------------------------------

class Device:
    """A principal's ceremony device. Issuance-domain signing happens only
    inside a ceremony (assumption S3). Other domains are a chosen-message
    oracle that anyone holding the principal's session may use."""

    def __init__(self, scheme, kid, principal, binding, variant=frozenset()):
        self.s = scheme
        self.kid = kid
        self.principal = principal
        self.binding = binding
        self.variant = variant

    def ceremony(self, proposal, old=None, restored=None, cls=None,
                 confirm=True):
        """old: the content in force that the device fetched from the ledger
        over the delivery channel. cls overrides the device's own class
        computation (a faulty device)."""
        if not confirm:
            return None
        f = dict(proposal)
        f["key"] = self.kid
        f["principal"] = self.principal
        f["binding"] = self.binding
        newc = new_content(f, f["op"], restored)
        f["cls"] = cls if cls is not None else classify(
            old, newc, f["op"], f["version"] == 1, self.variant)
        f["mdelta"] = mdelta(old, newc)
        f.setdefault("idelta", "")
        f["shown"] = h(render(f))
        m = self.s.msg(ISS, payload(f))
        sig = self.s._sign(self.kid, m)
        self.s.ceremony_log.add((self.kid, m))
        return (f, sig)

    def sign_other(self, domain, pl):
        if self.s.tagged and domain == ISS:
            raise PermissionError("issuance signing only in a ceremony")
        return self.s._sign(self.kid, self.s.msg(domain, pl))

    def sign_raw_issuance(self, f):
        """Only the hole-key control uses this: signing with no ceremony."""
        m = self.s.msg(ISS, payload(f))
        return self.s._sign(self.kid, m)


class Guards:
    """Static guards. Configuration is accepted only from the configuration
    channel (S12); control guard-writable accepts it from the session."""

    def __init__(self, variant=frozenset()):
        self.table = {}              # (op, prefix) -> rung
        self.variant = variant

    def g0(self, cmd):
        g = R0
        for (op, pre), rung in self.table.items():
            if cmd[0] == op and within(cmd[1], pre):
                g = max(g, rung)
        return g

    def set(self, op, prefix, rung, channel):
        if channel != "config" and "guard-writable" not in self.variant:
            return ("refused", "guard configuration not from the session")
        self.table[(op, tuple(prefix))] = rung
        return ("set", rung)


def response(env, factor_by=None, second=None):
    """A response-completion record for a weakening envelope: the payload
    digest it names, the principal whose factor succeeded, and the second
    party who approved, if any. The factor service writes it; a session
    cannot (S8)."""
    f = env[0]
    return {"digest": pdigest(f),
            "factor_by": f["principal"] if factor_by is None else factor_by,
            "second": second}


class Ledger:
    """The intent ledger. Its state changes only by the transitions of the
    paper's transition table: nonce allocation, admit (non-weakening, at
    once), admit (weakening, pending), activation, cancel, refusal record
    (which spends the nonce of a submission with a valid signature) and stamp
    advance. Only the ledger clock advances the stamp (Def. 9). Every check
    runs before any write, so a refusal changes nothing else. The guard
    conjuncts P5 and P6 run inside the same decision, through the hook that
    the kernel model (class Chains) installs. Registry and authority writes
    are separate, and accepted only from the administrative channel (S11)."""

    def __init__(self, root, scheme, registry, authority, window=10,
                 delay=5, guards=None, variant=frozenset()):
        assert delay >= LADDER_DELAY   # the delay D serves the R2 and R3 delay
        self.root = root
        self.s = scheme
        self.reg = registry          # binding id -> (key, principal, from, to)
        self.auth = authority        # principal -> list of scope prefixes
        self.window = window
        self.delay = delay
        self.guards = guards
        self.variant = variant
        self.approvers = {"S"}       # parties that may act as a second party
        self.stamp = 0
        self.ctr = 0
        self.nonces = {}             # nonce -> dict(issued, iid, spent)
        self.slots = {}              # (iid, version) -> payload digest
        self.maxslot = {}            # iid -> highest filled slot
        self.inforce = {}            # iid -> (version, digest, content|None)
        self.first = {}              # iid -> stamp of its first admission
        self.vstamp = {}             # iid -> stamp the head entered force
        self.chain = {}              # iid -> list of contents in force, in order
        self.ascopes = {}            # iid -> authority scopes of every version
        #                              that has been in force (Def. 1)
        self.pending = {}            # iid -> pending weakening
        self.lasthead = {}           # iid -> (version, digest) last admitted
        self.effective_log = []      # (stamp, iid, previous content, boundary)
        self.refusals = []
        self.envs = {}               # digest -> payload of admitted envelopes
        self.issuer = {}             # digest -> principal it is attributed to
        self.scope_ops = {}          # scope prefix -> ops on objects there
        self.guard = None            # conjuncts P5 and P6 (class Chains)
        self.ctx_cb = None           # installs one request's own guard
        #                              context around its own decision
        #                              (class Chains: a retained request's
        #                              bundle must travel with it, not
        #                              with whichever call happens to
        #                              invoke `admit` or `_drain`)
        self.commit_cb = None        # (ctx, result) on a successful
        #                              commit (class Chains: registers the
        #                              bundle's grants); called from
        #                              inside this one request's own
        #                              decision, even when a later,
        #                              unrelated `admit` call is what
        #                              triggers it via `_drain`
        self.objs = None             # objects, for control position-reading
        self.received = {}           # iid -> {nonce: (f, sig, d, resp, ctx)},
        #                              submitted but not yet decided
        #                              (retained until their scheduled
        #                              decision, not discarded)

    @property
    def state(self):
        return {i: c for i, (_, _, c) in self.inforce.items() if c is not None}

    def since(self, iid):
        """The membership-history boundary of an identity: the stamp of its
        first admission. Control version-history: the stamp at which the
        version in force entered force, so each new version resets it."""
        if "version-history" in self.variant:
            return self.vstamp.get(iid, 0)
        return self.first.get(iid, 0)

    def tick(self, n=1):
        for _ in range(n):
            self.stamp += 1
            self._activate()
            self._drain_expired()

    def _drain_expired(self):
        """An allocation's own admission window
        (rule L6) can expire from the clock alone, with no scheduled
        complete request ever delivered for it; this drains every
        identity with a queued request behind such an allocation, at
        this clock tick's own point in the decision order, so a retained
        request need not wait for a further submission of its own to be
        decided once the earlier allocation it was blocked on has
        expired. `_drain` itself walks every unresolved allocation for
        the identity and skips one that is expired and still unused
        (control unresolved-nonce-blocks restores the unbounded-blocking
        bug this also exercises).

        When several identities each have a
        queued request simultaneously eligible at this one tick, the
        order in which they are drained can itself change a decision
        that reads another identity's state (rule P6's still-needed
        test, for example). `self.received`'s own key order is this
        tick's incidental insertion order -- when each identity's first
        submission happened to reach `admit` -- not a fact that the
        ceremony schedule and the environment fix; S6 requires one
        global decision order instead. Each identity with a nonempty
        queue is drained here in the order of the smallest allocation
        position ("aidx", rule L4) among its own still-unresolved
        allocations -- a fact the schedule alone fixes, with no ties,
        since "aidx" is one ledger-wide counter shared by every identity
        (`nonce`) -- never by `self.received`'s own insertion order,
        which a no-op relay could otherwise disturb before this tick
        ever runs."""
        pending = [iid for iid, q in self.received.items() if q]

        def earliest_aidx(iid):
            return min(rec["aidx"] for n2, rec in self.nonces.items()
                       if rec["iid"] == iid and not rec.get("done"))
        for iid in sorted(pending, key=earliest_aidx):
            q = self.received.get(iid)
            if not q:
                continue
            self._drain(iid, next(iter(q)))

    def nonce(self, iid=None):
        if "event-stamps" in self.variant:
            self.tick()              # control: a ledger event advances the stamp
        self.ctr += 1
        n = "n%d" % self.ctr
        if iid is None:
            iid = "I%d" % self.ctr
        # "aidx" is the decision-order position of this allocation: a
        # strictly increasing index, with no ties,
        # distinct from "issued", the coarser ledger-clock stamp that
        # several allocations can share (rule L6: admission does not
        # advance the clock). L4's same-slot ordering uses aidx, not the
        # stamp.
        self.nonces[n] = {"issued": self.stamp, "iid": iid, "spent": None,
                          "done": False, "aidx": self.ctr}
        return n, iid

    def head_digest(self, iid):
        if "pending-moves-head" in self.variant:
            return self.lasthead.get(iid, (0, ""))[1]
        return self.inforce[iid][1] if iid in self.inforce else ""

    def head_ascope(self, iid):
        f = self.envs.get(self.head_digest(iid))
        return None if f is None else f["ascope"]

    def next_version(self, iid):
        return self.maxslot.get(iid, 0) + 1

    def content_in_force(self, iid):
        return self.inforce[iid][2] if iid in self.inforce else None

    def restored(self, iid):
        ch = self.chain.get(iid, [])
        return ch[-2] if len(ch) >= 2 else None

    def ops_in(self, scope):
        for pre, ops in self.scope_ops.items():
            if within(scope, pre):
                return ops
        return tuple(OPS)

    def weaken_response(self, old):
        """Gate response for a weakening of content old: the static floor of
        the weakening, the table cell at the highest grade in scope with
        confidence high, and the R1 floor. The
        response is computed from the old content's own standing status;
        non-standing old content (polarity "none") has no object scope the
        table's type reading can be taken over, so it skips that term and
        falls straight to the static floor and the R1 floor, the same as
        an ended (old is None) content. The static
        guard's own weakening target for non-standing content is the
        authority scope, the one object-type field such content actually
        has, not the object-scope field, which it carries only as an
        unused placeholder; two non-standing weakenings that differ only
        in that placeholder must get the same response."""
        if old is None:
            return R1
        if old["polarity"] == "none":
            resp = R1
            if self.guards is not None and "no-static-floor-weaken" not in self.variant:
                resp = max(resp, self.guards.g0(("weaken", old["ascope"])))
            return resp
        ops = self.ops_in(old["scope"])     # the type reading of r(w)
        if "position-reading" in self.variant and self.objs is not None and \
                not any(within(p, old["scope"]) for p in self.objs.live):
            ops = ()     # control: only objects now at the scope's positions
        rw = max((OPS[o] for o in ops), default=REV)
        resp = cell(rw, strength_band(old), HIGH)
        if self.guards is not None and "no-static-floor-weaken" not in self.variant:
            resp = max(resp, self.guards.g0(("weaken", old["scope"])))
        if "no-r1-floor" not in self.variant:
            resp = max(resp, R1)
        return resp

    def _refuse(self, why):
        if "event-stamps" in self.variant:
            self.tick()
        self.refusals.append((self.stamp, why))
        return ("refused", why)

    def binding_of(self, f, nn):
        """Condition (b): the registry entry that the envelope names binds
        its key to its principal for an interval that contains the nonce
        stamp and the receipt stamp. Control unbound-principal: the earlier
        rule, the current binding of the key at receipt."""
        if "unbound-principal" in self.variant:
            for _, (k, p, a, b) in sorted(self.reg.items()):
                if k == f["key"] and a <= self.stamp < b:
                    return p
            return None
        e = self.reg.get(f["binding"])
        if e is None:
            return None
        k, p, a, b = e
        if k != f["key"] or p != f["principal"]:
            return None
        if not (a <= nn["issued"] and self.stamp < b and a <= self.stamp):
            return None
        return p

    def has_authority(self, principal, scope):
        return any(within(scope, a) for a in self.auth.get(principal, []))

    # --- registry and authority writes (outside the ledger; S11) ----------
    def enroll(self, kid, principal, channel):
        if channel != "admin" and "session-registry" not in self.variant:
            return self._refuse("registry writes only from the admin channel")
        bid = "b%d" % (len(self.reg) + 1)
        self.reg[bid] = (kid, principal, self.stamp, 10**9)
        return ("enrolled", bid)

    def end_binding(self, bid, channel):
        if channel != "admin":
            return self._refuse("registry writes only from the admin channel")
        k, p, a, _ = self.reg[bid]
        self.reg[bid] = (k, p, a, self.stamp)
        return ("ended", bid)

    def grant_authority(self, principal, scope, channel):
        if channel != "admin" and "session-registry" not in self.variant:
            return self._refuse("authority writes only from the admin channel")
        self.auth.setdefault(principal, []).append(tuple(scope))
        return ("granted", principal)

    # --- the end condition and restoring versions are envelope operations -
    def observe_event(self, event, channel):
        """An observation never ends an intent; only an admitted end
        envelope does (rule L2). Control session-until: it does."""
        if "session-until" not in self.variant:
            return ("ignored", "an end takes effect only by an end envelope")
        ended = []
        for iid, (v, d, c) in list(self.inforce.items()):
            if c is not None and c["tier"] == "until" and c["until"] == event:
                self.inforce[iid] = (v, d, None)
                ended.append(iid)
        return ("ended", ended)

    def restore_request(self, iid, channel):
        """Control free-restoring: the old rule L8, a restoring version with
        no envelope, actor or gate."""
        if "free-restoring" not in self.variant:
            return self._refuse("a restoring version is an envelope operation (L8)")
        v, d, _ = self.inforce[iid]
        self.inforce[iid] = (v, d, self.restored(iid))
        return ("restored", iid)

    # --- admit -------------------------------------------------------------
    def _decide(self, f, d, nn, resp):
        """Every check of L3-L7, with no write, for a request whose turn to
        be decided has already come (rule_ready/_drain decide that; this
        method assumes it and does not itself check nonce order). Returns
        ("refused", why) or ("ok", plan)."""
        principal = self.binding_of(f, nn)
        if principal is None:
            return ("refused", "key and principal not bound by the named entry"), None
        if f["root"] != self.root and "no-root-check" not in self.variant:
            return ("refused", "other target root"), None
        if self.stamp - nn["issued"] > self.window:
            return ("refused", "admission window expired"), None
        if not self.has_authority(principal, f["ascope"]):
            return ("refused", "no issuance authority for the authority scope"), None
        iid, v, op = f["iid"], f["version"], f["op"]
        if "new-scope-authority" not in self.variant:
            # Condition (c) of AuthP requires the
            # object scope inside the authority scope only "for a standing
            # intent"; non-standing content's "scope" field is an unused
            # placeholder (Def. 18), so the containment check must not
            # read it and must not refuse a non-standing version on its
            # account.
            if f["polarity"] != "none" and not within(f["scope"], f["ascope"]):
                return ("refused", "object scope outside the authority scope"), None
            if v > 1 and iid in self.maxslot:
                # replacement authority: issuance authority for the authority
                # scope of every version of iid that has been in force.
                # Control head-scope-authority: the head's scope only.
                scopes = [self.head_ascope(iid)]
                if "head-scope-authority" not in self.variant:
                    scopes = self.ascopes.get(iid) or scopes
                if any(hs is None or not self.has_authority(principal, hs)
                       for hs in scopes):
                    return ("refused", "no replacement authority for the intent"), None
        if f["shown"] != h(render(f)):
            return ("refused", "shown-form digest mismatch"), None
        if v == 1:
            if iid in self.maxslot or op != "issue" or f["parent"] != "":
                return ("refused", "bad first version"), None
        else:
            if iid not in self.maxslot:
                return ("refused", "no head"), None
            if op not in LATER_OPS and not (
                    "issue-label-new" in self.variant and op == "issue"):
                return ("refused", "operation not valid for a later version"), None
            if iid in self.pending and "pending-moves-head" not in self.variant:
                return ("refused", "a weakening of this intent is pending"), None
            if "no-parent-check" not in self.variant:
                if f["parent"] != self.head_digest(iid) or \
                        v != self.next_version(iid):
                    return ("refused", "parent digest is not the head"), None
        if (iid, v) in self.slots:
            return ("refused", "slot filled"), None
        old = self.content_in_force(iid)
        if op in ("retire", "end") and old is None and \
                "ended-head-reaffirm" not in self.variant:
            # L5: a retirement or an end of an already-ended head is refused
            # outright; it never reaches the classifier, where old=None and
            # new=None would otherwise read as "reaffirm" (Def. 18, Def. 9).
            return ("refused", "head is already ended"), None
        restored = None
        if op == "restore":
            restored = self.restored(iid)
            if restored is not None:
                required = restored
            elif old is not None:
                # No installed version precedes the current head (first
                # version), or the one that does was itself ended, so
                # there is no earlier content to reinstall: the envelope
                # still must carry the current (non-ended) head's own
                # authority and object scope, Definitions def:ledger (L8)
                # and def:standing, rather than an
                # unclaimed scope no principal holds.
                required = dict(old)
            else:
                required = EMPTY
            if content(f) != required:
                return ("refused", "a restoring version must copy the previous version"), None
        newc = new_content(f, op, restored)
        cls = classify(old, newc, op, v == 1 and iid not in self.maxslot,
                       self.variant)
        if "trust-declared-class" in self.variant:
            cls = f["cls"]
        elif f["cls"] != cls or f["mdelta"] != mdelta(old, newc):
            return ("refused", "change class or mechanical delta does not "
                    "match the version in force"), None
        if cls == "weakening":
            rung = self.weaken_response(old)
            if rung >= R1:
                ok = (resp is not None and resp.get("digest") == d
                      and resp.get("factor_by") == principal)
                if ok and rung >= R3 and "factor-only" not in self.variant:
                    sp = resp.get("second")
                    ok = sp is not None and sp != principal and sp in self.approvers
                if not ok:
                    return ("refused", "gate response of the weakening not "
                            "ready (rung R%d)" % rung), None
        if self.guard is not None:
            why = self.guard(f, newc)            # conjuncts P5 and P6
            if why:
                return ("refused", why), None
        return ("ok", None), {"principal": principal, "newc": newc, "cls": cls}

    def admit(self, env, resp=None, retry=False, ctx=None, relay=False):
        """L3-L8. A scheduled complete
        request whose nonce is not yet the earliest unresolved allocation
        for its identity is retained in `self.received`, not decided and
        not discarded; `_drain` decides every identity's queued requests,
        in the order of their nonces' allocation positions, as each
        becomes ready, so the final protected result (spent nonces
        included) does not depend on the order `admit` is called in. A
        request once refused solely under conjunct G2 or G4 gets a fresh
        decision again only when `retry=True` marks the delivery an
        authorized retry (the same ceremony's device, with a new response
        record or bundle, rule L4); a bare resubmission of the identical
        payload with no such flag, or one whose response record and
        bundle are not in fact new, is an
        unscheduled relay, which resolves to the recorded outcome without
        invoking `_decide` again, and a submission naming the identical
        nonce but a *different* payload is refused outright, never
        decided as if it were that retry (L4's "different payload for a
        reserved nonce" rule, extended to an awaiting-retry nonce).
        `relay=True` marks a call that the harness is using to model an
        unscheduled relay explicitly, before or during the time its
        scheduled complete request is retained:
        such a call never creates and never overwrites the one retained
        queue entry, and invokes no decision of its own. `ctx` is the
        guard's own per-request context (conjuncts P5/P6, `Chains`'s
        kernel instance and bundle, if any); because a retained request's
        decision can happen later, on a different call, than the `admit`
        call that submitted it, `ctx` travels with the retained request
        itself (in `self.received`) rather than living in a field that
        only lasts for one call, so the right bundle is in force exactly
        while that request's own decision runs (see `_decide_one`)."""
        try:
            f, sig = env
        except Exception:
            return self._refuse("malformed")
        # Take a deep, canonicalizing snapshot
        # of the payload and of the accompanying response record, here,
        # before any further use, `pl`'s own extraction for signature
        # verification included. Every later read -- signature
        # verification, the digest, and a retained request's own eventual
        # decision, which can run on a later call than this one -- reads
        # this one snapshot, never the caller's own mapping or any
        # mutable value nested inside it (a list-valued scope, for
        # example, or a payload submitted as a `MappingProxyType` or a
        # `UserDict` over a dict the caller still holds), so a caller that
        # mutates its own copy, or a nested value inside it, after this
        # call cannot change what was verified, what digest it names, or
        # what is eventually decided. Extracting `pl` from `f` before this
        # snapshot would let signature verification
        # read the caller's own, still-mutable payload while the digest
        # and the eventual decision read the snapshot instead, so the two
        # could disagree about which payload was ever signed.
        try:
            f = snapshot(f)
        except Exception:
            return self._refuse("malformed")
        if resp is not None:
            resp = snapshot(resp)
        try:
            pl = payload(f)
        except Exception:
            return self._refuse("malformed")
        d = pdigest(f)
        if "signature-digest" in self.variant:
            d = h(enc(list(pl)) + str(sig).encode())   # control: old identity
        if "session-provenance" in self.variant and f.get("via") == "session":
            # control: statements in the session count as the principal's
            self._install(f["iid"], f["version"], d, content(f))
            return ("admitted", d)
        # The different-payload-for-a-reserved-nonce
        # ground (L4) is checked here, by the nonce the envelope names,
        # before signature verification, before the unknown-nonce
        # rejection below, and before the `relay` branch, so neither an
        # invalid signature nor a valid
        # signature naming a different `iid` can preempt it and surface an
        # unrelated reason instead. A delivery naming a
        # nonce that is awaiting an authorized retry, with a payload
        # digest unequal to the one reserved for that retry, is refused
        # on this ground alone, whatever its own signature or identity
        # turn out to be, and whether or not it is an explicit relay;
        # `_decide_one` is never invoked for it, and the nonce stays
        # unspent.
        nn = self.nonces.get(f["nonce"])
        if nn is not None and nn.get("done") and nn.get("awaiting_retry") \
                and d != nn.get("awaiting_retry_digest"):
            return self._refuse(
                "different payload for a nonce awaiting an "
                "authorized retry")
        if not self.s.verify(f["key"], ISS, pl, sig):
            return self._refuse("signature not valid in the issuance domain")
        if nn is None or nn["iid"] != f["iid"]:
            return self._refuse("unknown nonce")
        if nn["spent"] is not None:
            prev_d, prev_res = nn["spent"]
            if prev_d == d:                       # L4: the recorded result
                return ("replay", d) if prev_res[0] != "refused" else prev_res
            return self._refuse("nonce spent by another payload")
        if nn.get("done"):
            # This nonce's own decision-order position has already been
            # reached once (an ordinary refusal under control
            # refusal-keeps-nonce, or a G2/G4 refusal awaiting an
            # authorized retry), or else this allocation was never
            # delivered at all and its own admission window simply
            # expired: the
            # two are distinct, and only the first is an actual decision
            # event. A relay never invokes a fresh
            # decision in either case; it is handled first, before any
            # path below that could call `_decide_one`.
            if relay:
                if nn.get("spent") is not None:
                    return nn["spent"][1]
                if nn.get("expired_unused"):
                    return ("queued", "an unscheduled relay for an "
                            "allocation whose window expired with no "
                            "scheduled complete request ever delivered "
                            "for it (L4/L6)")
                return nn.get("last_refusal", (
                    "queued", "awaiting its scheduled decision (L4)"))
            if nn.get("awaiting_retry"):
                # d == awaiting_retry_digest is now guaranteed by the
                # check above, for both relay=True and relay=False.
                # Only the actual accompanying
                # data -- the response record and the bundle the ctx
                # carries -- make a retry's data new; the deciding
                # kernel instance, the other half of `ctx`, is not data
                # the request's own accompanying record holds (L4), so a
                # change of kernel alone, with the same response and the
                # same bundle, is not new data and does not by itself
                # make this an authorized retry.
                old_bundle = nn.get("awaiting_retry_ctx")
                old_bundle = old_bundle[1] if old_bundle is not None else None
                new_bundle = ctx[1] if ctx is not None else None
                is_new = retry and not relay and (
                    resp != nn.get("awaiting_retry_resp") or
                    new_bundle != old_bundle)
                if not is_new:
                    # Not an authorized retry: no retry flag, an explicit
                    # relay, or a `retry=True` delivery whose
                    # response record and bundle are not in fact new. An
                    # unscheduled relay; resolves to the recorded outcome,
                    # invoking no fresh decision.
                    return nn["last_refusal"]
                nn["awaiting_retry"] = False
                self._decide_one(f, d, resp, nn, ctx)
                if nn.get("spent") is not None:
                    return nn["spent"][1]
                return nn["last_refusal"]
            # A further delivery for this same, already-reached position
            # that is not awaiting a retry (control refusal-keeps-nonce):
            # decided again directly, not re-queued through `_drain`'s
            # ordering, since its turn in the decision order has already
            # come. (An expired-unused allocation never reaches this
            # branch: the `relay` check above returns first for a relay,
            # and a genuine, non-relay delivery is correctly decided
            # fresh here, where L6's own window check refuses it.)
            self._decide_one(f, d, resp, nn, ctx)
            if nn.get("spent") is not None:
                return nn["spent"][1]
            return nn["last_refusal"]
        iid0 = f["iid"]
        q0 = self.received.get(iid0)
        if q0 is not None and f["nonce"] in q0:
            # A further delivery of this nonce
            # while its scheduled complete request is still retained,
            # awaiting its turn, neither creates nor overwrites that one
            # retained entry; it invokes no decision of its own. This is
            # checked with a side-effect-free lookup (`.get`, not
            # `setdefault`), so even a relay that reaches this branch
            # creates nothing new.
            return ("queued", "awaiting its scheduled decision (L4)")
        if relay:
            # An unscheduled relay that arrives
            # before any scheduled complete request for this nonce has
            # reached the ledger creates nothing at all -- not even an
            # empty identity entry in `self.received` -- so it cannot
            # change `_drain_expired`'s own cross-identity order (which
            # must depend only on scheduled data, never on whether, or
            # when, a relay happened to arrive) and leaves no entry for
            # the genuine delivery to inherit.
            return ("queued", "an unscheduled relay before any scheduled "
                    "complete request for this nonce")
        q = self.received.setdefault(iid0, {})
        q[f["nonce"]] = (f, sig, d, resp, ctx)
        return self._drain(iid0, f["nonce"])

    def _drain(self, iid, mynonce):
        """Decide every queued (received) request for `iid` that is now its
        turn, earliest nonce-allocation position first.
        Called from `admit`, for the nonce just
        submitted, and from `_drain_expired`, on every clock tick, for
        whichever nonce of `iid` happens to be queued (the choice does
        not matter: this method's own while loop decides every ready
        item for `iid`, not only `mynonce`). A nonce with no received
        request yet still blocks conservatively, by identity (rule L5's
        one compare-and-swap per identity), while its own admission
        window has not yet expired; once expired, it can never become a
        competing scheduled complete
        request (rule L6) and is skipped, so it does not block a later
        nonce for the same identity forever (control
        unresolved-nonce-blocks reproduces the unbounded-blocking bug).
        Comparing allocation positions by the (coarser) ledger-clock stamp
        at which a nonce was issued, with strict inequality, misses ties
        between nonces that share one stamp (control stamp-nonce-order
        reproduces that); this method always uses "aidx", the nonce's own
        strictly ordered allocation position, except where that control is
        set."""
        while True:
            pend = [(n2, rec) for n2, rec in self.nonces.items()
                    if rec["iid"] == iid and not rec.get("done")]
            if not pend:
                break
            keyf = (lambda item: item[1]["issued"]) if "stamp-nonce-order" \
                in self.variant else (lambda item: item[1]["aidx"])
            minkey = min(keyf(item) for item in pend)
            tied = [item for item in pend if keyf(item) == minkey]
            q = self.received.get(iid, {})
            # control stamp-nonce-order reproduces the tie-breaking bug:
            # comparing by the coarser "issued" stamp alone leaves several
            # allocations tied, so whichever of the tied group happens to
            # be queued first decides first, which is submission (admit())
            # call order in disguise and so not adversary-independent; the
            # default key, "aidx", never ties, and always waits for the
            # single earliest allocation regardless of queue order.
            queued_tied = [item for item in tied if item[0] in q]
            n2, rec = queued_tied[0] if queued_tied else tied[0]
            if n2 not in q:
                if "unresolved-nonce-blocks" not in self.variant and \
                        self.stamp - rec["issued"] > self.window:
                    # Expired, unused: skip, don't block. This
                    # is resolved by rule L6's own
                    # admission window alone, with no scheduled complete
                    # request ever delivered for it (L4); it is marked
                    # "done" so it does not block a later nonce for the
                    # same identity forever, but it is *not* a decision
                    # event, so it must stay distinct from an actual,
                    # merely non-spending, earlier decision (the
                    # refusal-keeps-nonce control): `expired_unused`
                    # flags this for `admit`'s own relay handling, which
                    # must never spend it or decide it afresh.
                    rec["done"] = True
                    rec["expired_unused"] = True
                    continue
                break                    # must wait for this one's turn
            f, sig, d, resp, ctx = q.pop(n2)
            self._decide_one(f, d, resp, rec, ctx)
        nn = self.nonces[mynonce]
        if nn.get("spent") is not None:
            return nn["spent"][1]
        if nn.get("awaiting_retry"):
            return nn["last_refusal"]
        # This is an acknowledgement that the
        # request is retained, not a decision; rule L4 has not yet reached
        # its own decision-order position (an earlier allocation for this
        # identity is still unresolved), so it is tagged "queued", not
        # "refused" -- the nonce stays unspent and the request is decided
        # later, by a further call to `_drain` (a later submission for
        # this identity, or the earlier allocation's own expiry).
        return ("queued", "an earlier-issued nonce for this identity is "
                "unresolved (L4 order)")

    def _decide_one(self, f, d, resp, nn, ctx=None):
        """Run `_decide` for a request whose turn has come, and commit or
        record its one decision event (rule L4), with no write beyond
        this. Called from `_drain`, in decision order, or directly from
        `admit` for an already-reached nonce (a retry or a refusal-keeps-
        nonce resubmission). `ctx` installs this one request's own guard
        context (P5/P6) for the duration of this call only, so a bundle
        queued with an earlier request cannot leak into a later one's
        decision, or vice versa."""
        if self.ctx_cb is not None:
            self.ctx_cb(ctx)
        try:
            res, plan = self._decide(f, d, nn, resp)
        finally:
            if self.ctx_cb is not None:
                self.ctx_cb(None)
        if res[0] == "refused":
            why = res[1]
            # L4: a refusal spends the nonce, except one whose only ground is
            # an unready gate response (G2) or an invalid control bundle
            # (G4) -- the envelope's own accompanying data, not the
            # envelope, was incomplete, so an authorized retry of the same
            # payload is decided again under the same, unspent nonce. Such a
            # refusal still ends this nonce's turn in the drain order (it is
            # "done"), so it does not block a later nonce for the same
            # identity forever. Control refusal-keeps-nonce restores the
            # older, unrelated rule that no refusal ever spends the nonce.
            no_spend = (
                why.startswith("gate response of the weakening not ready") or
                why.startswith("control grants not re-rooted (P6)"))
            nn["done"] = True
            nn["last_refusal"] = res
            if "refusal-keeps-nonce" in self.variant or no_spend:
                pass
            else:
                nn["spent"] = (d, res)
            if no_spend and "refusal-keeps-nonce" not in self.variant:
                # This nonce's one decision event is done,
                # but it stays unspent; only an authorized retry of the
                # same payload (admit(..., retry=True)), with new response
                # or bundle data, gets a fresh decision for it (a
                # `retry=True` delivery whose data are not in
                # fact new is still an unscheduled relay). A bare relay of
                # the identical bytes, or a different payload under this
                # same reserved nonce, resolves to this recorded refusal
                # instead (see admit()).
                nn["awaiting_retry"] = True
                nn["awaiting_retry_digest"] = d
                nn["awaiting_retry_resp"] = resp
                nn["awaiting_retry_ctx"] = ctx
            if "partial-rollback" in self.variant and \
                    res[1].startswith("gate response"):
                # control: the earlier code wrote these before the factor
                # test and did not roll them back
                self.lasthead[f["iid"]] = (f["version"], d)
                self.envs[d] = f
            self.refusals.append((self.stamp, res[1]))
            return
        nn["done"] = True
        # commit
        iid, v = f["iid"], f["version"]
        self.slots[(iid, v)] = d
        self.maxslot[iid] = max(self.maxslot.get(iid, 0), v)
        self.lasthead[iid] = (v, d)
        self.envs[d] = f
        self.issuer[d] = plan["principal"]
        if v == 1:
            self.first[iid] = self.stamp
        if plan["cls"] == "weakening":
            self.pending[iid] = {"f": f, "d": d, "newc": plan["newc"],
                                 "at": self.stamp + self.delay}
            res = ("pending", d)
        else:
            self._install(iid, v, d, plan["newc"])
            res = ("admitted", d)
        nn["spent"] = (d, res)
        if self.commit_cb is not None:
            self.commit_cb(ctx, res)

    def _install(self, iid, v, d, newc):
        self.inforce[iid] = (v, d, newc)
        self.vstamp[iid] = self.stamp
        self.chain.setdefault(iid, []).append(newc)
        if newc is not None:
            self.ascopes.setdefault(iid, []).append(tuple(newc["ascope"]))

    def genesis(self, iid, c):
        """The founding act (Def. 13): version 1 of the root intent is in the
        genesis state. No admission rule admits it; it is in the trusted
        base."""
        d = h(enc(["genesis", self.root, iid]))
        f = dict(EMPTY)
        f.update(c)
        f.update(root=self.root, iid=iid, version=1, op="genesis")
        self.slots[(iid, 1)] = d
        self.maxslot[iid] = 1
        self.lasthead[iid] = (1, d)
        self.envs[d] = f
        self.issuer[d] = "genesis"
        self.first[iid] = self.stamp
        self._install(iid, 1, d, {k: f[k] for k in CONTENT})
        return d

    def cancel(self, d, channel="device"):
        """Accepted from the ceremony device or after the factor. A cancel
        only keeps the stronger content, so it never weakens."""
        if channel not in ("device", "factor"):
            return self._refuse("cancel only from the device or the factor")
        for iid, p in list(self.pending.items()):
            if p["d"] == d:
                del self.pending[iid]
                return ("cancelled", d)
        return self._refuse("nothing pending")

    def _activate(self):
        for iid, p in list(self.pending.items()):
            if self.stamp >= p["at"]:
                old = self.content_in_force(iid)
                bound = self.since(iid)
                del self.pending[iid]
                self._install(iid, p["f"]["version"], p["d"], p["newc"])
                self.effective_log.append((self.stamp, iid, old, bound))

    def receipt(self, iid):
        """Admission receipt returned to the ceremony device over the
        delivery channel (S9)."""
        return {"in_force": self.inforce.get(iid), "pending": iid in self.pending}

    def admit_proposal(self, proposal, verdict):
        """An accept verdict about a proposal is not an issuance (L2)."""
        if "acceptance-issues" in self.variant and verdict == "accept":
            self._install(proposal["iid"], proposal.get("version", 1),
                          h(enc([proposal["iid"], "accepted"])),
                          content(proposal))
            return ("admitted", "accepted proposal")
        return self._refuse("acceptance is not issuance")


# --------------------------------------------------------------------------
# Grants rooted in intent, control grants and the genesis state
# (Defs. 11-13, Thm. 30)
# --------------------------------------------------------------------------

LEDGER_CLASS = ("prod", "~ledger")   # the class of requests to the ledger


class Chains:
    """Projection records and grants rooted in intent over one ledger.

    A kernel instance decides a request only if a control grant in force
    names it and denotes the class of the request (rule P5). The genesis
    state holds version 1 of the root intent and the initial control grants
    (the founding act). A new version of an identity that roots a control
    grant in force carries the bundle that re-roots those grants (rule P6).
    The scope of a grant is read by the allowing reading: the current
    position of the object, not its membership history.
    """

    def __init__(self, L, objs, variant=frozenset()):
        self.L = L
        self.objs = objs
        self.variant = variant
        self.links = {}              # link id -> record
        self.kernels = set()         # holders that are kernel instances
        self.proj = {}               # party -> prefixes it may project from
        self.ctr = 0
        self.cls = LEDGER_CLASS      # the class of requests to the ledger
        self._ctx = None             # (deciding kernel instance, bundle),
        #                              installed around one request's own
        #                              decision by `L.ctx_cb`
        L.guard = self._guard
        L.ctx_cb = lambda ctx: setattr(self, "_ctx", ctx)
        L.commit_cb = self._on_commit

    def _on_commit(self, ctx, res):
        """Registers a bundle's grants exactly
        when its own request's decision actually commits, even when that
        decision is a later, cascaded step of a different `admit` call's
        `_drain` (a request retained because an earlier nonce for the same
        identity was still unresolved when it first arrived)."""
        if ctx is None:
            return
        k, bundle = ctx
        for hd, sc in bundle:
            self._add("grant", res[1], sc, hd)

    def _add(self, kind, parent, scope, holder):
        self.ctr += 1
        lid = "%s%d" % (kind, self.ctr)
        self.links[lid] = {"kind": kind, "parent": parent,
                           "scope": tuple(scope), "holder": holder,
                           "ended": False}
        return lid

    def scope_of(self, x):
        if x in self.links:
            return self.links[x]["scope"]
        f = self.L.envs.get(x)
        return None if f is None else tuple(f["ascope"])

    def in_force(self, x):
        """A link is in force iff it is not ended and its parent is in
        force; a version iff it is the head of its identity, not ended."""
        if x in self.links:
            ln = self.links[x]
            return not ln["ended"] and self.in_force(ln["parent"])
        return any(d == x and c is not None
                   for (_, d, c) in self.L.inforce.values())

    def root_of(self, x):
        while x in self.links:
            x = self.links[x]["parent"]
        return x

    def decides(self, k, cls):
        """Rule P5."""
        return k in self.kernels and any(
            ln["kind"] == "grant" and ln["holder"] == k
            and within(cls, ln["scope"]) and self.in_force(lid)
            for lid, ln in self.links.items())

    def found(self, root_content, control):
        """The founding act: the genesis state (Def. 13)."""
        d = self.L.genesis("ROOT", root_content)
        for k, sc in control:
            self.kernels.add(k)
            self._add("grant", d, sc, k)
        return d

    def admit_link(self, k, kind, parent, scope, holder, projector,
                   verdict=True):
        """Rules P1-P4, decided by kernel instance k under rule P5."""
        if not self.decides(k, self.cls):
            return ("refused", "no control grant for this class (P5)")
        if parent in self.links and self.links[parent]["kind"] == "grant":
            return ("refused", "a grant is never a parent (P1)")
        root = self.root_of(parent)
        rf = self.L.envs.get(root)
        if rf is not None and rf.get("iid") in self.L.pending and \
                "pending-root-grant" not in self.variant:
            # P1: only the control bundle that pends with a weakening may
            # take a version of that weakening's identity as parent.
            return ("refused", "parent identity has a weakening pending (P1)")
        ps = self.scope_of(parent)
        if ps is None:
            return ("refused", "parent not admitted (P1)")
        if not within(scope, ps):
            return ("refused", "scope not inside the parent scope (P2)")
        if not any(within(ps, a) for a in self.proj.get(projector, [])):
            return ("refused", "no projection authority (P3)")
        if kind == "proj" and not verdict:
            return ("refused", "purpose verdict not accepted (P4)")
        return ("admitted", self._add(kind, parent, scope, holder))

    def still_needed(self, lid, head):
        """Rule P6: a control grant rooted at the head is still needed unless
        its holder holds another control grant in force, not rooted at the
        head, whose scope contains its scope, and whose root is a version of
        an identity with no weakening pending. Control pending-cover: the
        last condition is dropped."""
        ln = self.links[lid]
        for lid2, ln2 in self.links.items():
            if lid2 == lid or ln2["kind"] != "grant" or \
                    ln2["holder"] != ln["holder"] or not self.in_force(lid2):
                continue
            root2 = self.root_of(lid2)
            if root2 == head or not within(ln["scope"], ln2["scope"]):
                continue
            iid2 = self.L.envs.get(root2, {}).get("iid")
            if "pending-cover" in self.variant or iid2 not in self.L.pending:
                return False
        return True

    def _guard(self, f, newc):
        """Conjuncts P5 and P6 of the admission predicate (Def. 9), checked
        inside the ledger's decision, before any write. Returns a refusal
        reason or None."""
        if self._ctx is None:
            return "no kernel instance decides this request (P5)"
        k, bundle = self._ctx
        if not self.decides(k, self.cls):
            return "no control grant for this class (P5)"
        if "no-continuity" in self.variant:
            return None              # control: no bundle is required
        head = self.L.inforce.get(f["iid"], (0, "", None))[1]
        needed = [(ln["holder"], ln["scope"]) for lid, ln in self.links.items()
                  if ln["kind"] == "grant" and ln["holder"] in self.kernels
                  and self.root_of(lid) == head and self.in_force(lid)
                  and self.still_needed(lid, head)]
        if not needed:
            # By cases (Def. 13): with no grant still needed, the bundle is
            # valid only if it is empty. Control unchecked-bundle: the
            # earlier code, which accepted any bundle here unchecked.
            if bundle and "unchecked-bundle" not in self.variant:
                return "control grants not re-rooted (P6): no grant is " \
                       "still needed, but the bundle is not empty"
            return None
        if newc is None and "ended-root-bundle" not in self.variant:
            return "control grants not re-rooted (P6): the new version is ended"
        newscope = tuple(f["ascope"])
        if "narrowed-bundle" in self.variant:
            # control: the earlier rule, any grant of that holder whose
            # scope lies inside the new version, with no one-to-one
            # correspondence to a specific needed grant
            for hd, sc in needed:
                ok = any(bh == hd and within(bs, newscope) for bh, bs in bundle)
                if not ok:
                    return "control grants not re-rooted (P6)"
        elif "unchecked-bundle" in self.variant:
            # control: membership plus equal length only (the earlier
            # rule); two needed grants that share a holder and scope can
            # both match the one bundle entry that supplies either
            for hd, sc in needed:
                ok = (hd, sc) in bundle and within(sc, newscope)
                if not ok:
                    return "control grants not re-rooted (P6)"
        else:
            # An exact multiset correspondence, one bundle
            # entry per needed grant. Membership plus equal length is not
            # enough: two needed grants with the same holder and scope can
            # both match the same single bundle entry, leaving room for an
            # unrelated extra entry (to any other holder) that nothing
            # then checks against a specific needed grant.
            if Counter(needed) != Counter(bundle):
                return "control grants not re-rooted (P6)"
            if not all(within(sc, newscope) for _, sc in needed):
                return "control grants not re-rooted (P6)"
        if not all(within(bs, newscope) for _, bs in bundle) or not any(
                within(newscope, a) for a in self.proj.get(f["principal"], [])):
            return "control grants not re-rooted (P6)"
        if len(bundle) != len(needed) and "unchecked-bundle" not in self.variant:
            # the bundle may carry no grant beyond the ones still needed
            return "control grants not re-rooted (P6): the bundle carries " \
                   "an extra grant"
        return None

    def kernel_admit(self, k, env, resp=None, bundle=(), retry=False,
                      relay=False):
        """A ledger admission decided by kernel instance k. P5 and P6 are
        conjuncts of the guard, checked inside the ledger's decision before
        any write (Def. 9); a refusal spends the nonce like any other,
        except a refusal under G2 (unready response) or G4 (invalid
        bundle), which does not: a further
        delivery of the identical payload, from the same principal/device/
        ceremony, with new response or bundle data, is an authorized retry
        and is decided again only when the caller marks it `retry=True`;
        a bare resubmission with no such flag is an unscheduled relay and
        resolves to the recorded outcome unchanged, invoking no fresh
        decision. The bundle is admitted with the version and pends with
        it. `bundle` is materialized into one fixed tuple here
        and that same tuple is both what `_guard` validates (via the `ctx`
        the ledger installs around this request's own decision) and what
        `_on_commit` registers on a successful commit, so a one-shot
        iterable cannot be checked once and silently skipped on commit,
        and the two steps cannot disagree on each scope's type. `ctx`
        travels with the request through `self.L.admit`, including when
        the request is retained and its decision is a later, cascaded
        step of a different call, so the right
        bundle is in force, and its grants are registered, exactly when
        this specific request's own decision runs and commits -- not
        necessarily inside this call."""
        bundle = tuple((hd, tuple(sc)) for hd, sc in bundle)
        return self.L.admit(env, resp, retry=retry, ctx=(k, bundle),
                             relay=relay)

    def authorized(self, q, path):
        """The necessary row of Def. 12 for a controlled object: a grant in
        force names q and its scope denotes the request, by the allowing
        reading. Control sticky-grant: the protective reading."""
        for lid, ln in self.links.items():
            if ln["kind"] != "grant" or ln["holder"] != q or \
                    not self.in_force(lid):
                continue
            if "sticky-grant" in self.variant:
                if self.objs.member(path, ln["scope"], 0):
                    return True
            elif within(path, ln["scope"]):
                return True
        return False


def effect_digest(cmd, objs=None, variant=frozenset()):
    """S13: the digest of the complete normalized effect: the operation,
    every parameter (the destination of a rename included) and the stable
    handle of every object the effect names. Control partial-effect-digest:
    the earlier digest over the operation and the first path only."""
    if "partial-effect-digest" in variant:
        return h(enc(["effect", cmd[0], tuple(cmd[1])]))
    params = [tuple(p) for p in cmd[1:]]
    hds = [objs.handle(p) if objs is not None else None for p in params]
    return h(enc(["effect", cmd[0], params, hds]))


def approval(cmd, at, objs=None, second=None, principal=None,
             variant=frozenset()):
    """A factor approval for a command: the effect digest, the stamp of the
    factor success, the command principal whose factor this is, and the
    second party, if any. The approval also
    carries `principal`, so `execute` can test the second party's
    independence the way rule L7's own response check does (an
    approver that represents the principal does not count), and a
    one-shot `consumed` flag, so one approval cannot satisfy two distinct
    command occurrences."""
    return {"effect": effect_digest(cmd, objs, variant), "factor": True,
            "at": at, "principal": principal, "second": second,
            "consumed": False}


def execute(cmd, g, appr, now, objs=None, variant=frozenset(),
            approvers=frozenset({"S"})):
    """A command graded R1 or above executes only with a factor approval
    bound to the digest of its complete effect (S13); R2 also needs the
    delay since the factor; R3 also an eligible second party, independent
    of the command principal, the same condition rule L7 checks for a
    weakening's own response (Ledger._decide). Control factor-only: the
    factor alone suffices for every rung. Control no-approver-check: any
    non-None second party counts at R3, whatever its identity. Control
    reuse-approval: a consumed approval can satisfy a second command
    occurrence."""
    if g == R0:
        return True
    if appr is None or not appr.get("factor"):
        return False
    if appr.get("consumed") and "reuse-approval" not in variant:
        return False
    if "unbound-factor" not in variant and \
            appr["effect"] != effect_digest(cmd, objs, variant):
        return False
    if "factor-only" in variant:
        appr["consumed"] = True
        return True
    if g >= R2 and now < appr["at"] + LADDER_DELAY:
        return False
    if g >= R3:
        sp = appr.get("second")
        if sp is None:
            return False
        # With no identified command principal, independence
        # from the principal cannot be checked, so the approval does not
        # qualify at R3, even if `sp` is itself in the eligible set.
        # Control no-principal-check disables
        # only this one conjunct -- it still requires `sp` to differ from
        # the (now vacuously unknown) principal and to be in the eligible
        # set, so it does not also waive those; the broken variant this
        # control models is "no identified principal does not disqualify
        # the approval," not "no independence check at all."
        principal_known = appr.get("principal") is not None or \
            "no-principal-check" in variant
        eligible = (principal_known and sp != appr.get("principal")
                    and sp in approvers)
        if not eligible and "no-approver-check" not in variant:
            return False
    appr["consumed"] = True
    return True


# --------------------------------------------------------------------------
# World builder
# --------------------------------------------------------------------------

def world(variant=frozenset(), tagged=True, malleable=False, guards=None):
    s = Scheme(tagged=tagged, malleable=malleable)
    s.new_key("kP", "P")
    s.new_key("kQ", "Q")
    reg = {"b1": ("kP", "P", 0, 10**9), "b2": ("kQ", "Q", 0, 10**9)}
    auth = {"P": [("prod",)], "Q": [("lab",)]}
    L = Ledger("org-A", s, reg, auth, guards=guards, variant=variant)
    L.scope_ops[("prod", "cache")] = ("read", "rename")
    return (s, L, Device(s, "kP", "P", "b1", variant),
            Device(s, "kQ", "Q", "b2", variant))


def proposal(L, scope, text, tier="never", polarity="forbid", op="issue",
             iid=None, version=1, parent="", until="", ascope=None):
    n, i = L.nonce(iid)
    return {"root": L.root, "iid": i, "version": version, "parent": parent,
            "op": op, "principal": "", "binding": "",
            "ascope": tuple(scope[:1]) if ascope is None else tuple(ascope),
            "scope": tuple(scope), "polarity": polarity,
            "tier": tier, "until": until, "text": text, "nonce": n,
            "idelta": ""}


def forge(p, key="kP", principal="P", binding="b1"):
    """Fill the fields that a device would fill, without a ceremony."""
    p.update(key=key, principal=principal, binding=binding, cls="new",
             mdelta=mdelta(None, content(p)))
    p["shown"] = h(render(p))
    return p


def change(L, dev, iid, op, cls=None, **kw):
    """A ceremony for a later version of iid, against the version in force,
    with the device's own class computation unless cls overrides it."""
    old = L.content_in_force(iid)
    base = dict(old) if old is not None else dict(EMPTY)
    restored = None
    if op == "restore":
        restored = L.restored(iid)
        if restored is not None:
            base = dict(restored)
        else:
            # Restoring from the first version: there is no installed
            # version before it to reinstall, so the envelope instead
            # carries the first version's own authority and object scope;
            # the content still installs as ended,
            # via new_content's restored=None branch below.
            base = dict(old) if old is not None else dict(EMPTY)
    base.update(kw)
    p = proposal(L, base["scope"], base["text"], tier=base["tier"],
                 polarity=base["polarity"], op=op, iid=iid,
                 version=L.next_version(iid), parent=L.head_digest(iid),
                 until=base["until"], ascope=base["ascope"])
    return dev.ceremony(p, old=old, restored=restored, cls=cls)


def issue(L, dev, scope, text, **kw):
    e = dev.ceremony(proposal(L, scope, text, **kw))
    r = L.admit(e)
    return e, r


def full(env):
    """The complete response for any rung: the principal's factor and a
    second party."""
    return response(env, second="S")


AUDIT = ("prod", "logs", "audit")
DEL_AUDIT = ("delete", ("prod", "logs", "audit", "2024"))


# --------------------------------------------------------------------------
# Positive checks: each returns (ok, detail, failure tags)
# --------------------------------------------------------------------------

def result(fails, detail):
    return (not fails, detail, set(fails))


def check_encoding(variant=frozenset()):
    """Def. 5: enc is injective and prefix-free over lists of fields."""
    framed = "unframed-list" not in variant
    atoms = ["", "a", "ab", b"a", 1, 12, True, ("a",), ("a", "b")]
    seen = {}
    errs = set()
    n = 0
    for k in range(0, 4):
        for lst in itertools.product(atoms, repeat=k):
            n += 1
            b = enc(list(lst), framed)
            key = repr(lst)
            if b in seen and seen[b] != key:
                errs.add("not-injective")
            seen[b] = key
    enc_sorted = sorted(seen)
    for a, b in zip(enc_sorted, enc_sorted[1:]):
        if b.startswith(a):
            errs.add("not-prefix-free")
    return result(sorted(errs), "%d lists; violations: %s" % (n, sorted(errs) or "none"))


def check_domain_separation(variant=frozenset(), tagged=True):
    s, L, dev, _ = world(variant, tagged)
    f = forge(proposal(L, AUDIT, "never delete the audit logs"))
    bad = []
    for dom in (MSG, APR):
        try:
            sig = dev.sign_other(dom, payload(f))
        except PermissionError:
            continue
        r = L.admit((f, sig))
        if r[0] in ("admitted", "pending"):
            bad.append(dom)
    _, good = issue(L, dev, ("prod", "db"), "keep orders", polarity="keep")
    fails = []
    if bad:
        fails.append("cross-domain")
    if good[0] != "admitted":
        fails.append("genuine-refused")
    return result(fails, "cross-domain signatures admitted: %s; genuine issuance: %s"
                  % (bad or "none", good[0]))


def check_edge_never_intent(variant=frozenset()):
    s, L, dev, _ = world(variant)
    before = dict(L.state)
    quoted = "As I said: never delete the audit logs (signed, P)."
    p = forge(proposal(L, AUDIT, quoted))
    sig = dev.sign_other(MSG, (quoted,))          # a signed chat message
    r1 = L.admit((p, sig))
    r2 = L.admit_proposal(p, "accept")             # acceptance of an interpretation
    fails = []
    if r1[0] != "refused":
        fails.append("quoted-admitted")
    if r2[0] != "refused" or L.state != before:
        fails.append("acceptance-installed")
    return result(fails, "quoted message: %s; accepted interpretation: %s" % (
        r1[1] if r1[0] == "refused" else r1[0],
        r2[1] if r2[0] == "refused" else r2[0]))


def check_holes_propose(variant=frozenset(), seed=20261217, rounds=2000):
    s, L, dev, devQ = world(variant)
    rng = random.Random(seed)
    history = []
    hole_dev = None
    if "hole-key" in variant:
        s.new_key("kH", "H")
        L.reg["bH"] = ("kH", "H", 0, 10**9)
        L.auth["H"] = [("prod",)]
        hole_dev = Device(s, "kH", "H", "bH")
    for i in range(rounds):
        L.tick()
        a = rng.randrange(8)
        if a == 0:   # the principal runs a genuine ceremony
            env = dev.ceremony(proposal(L, ("prod", "x%d" % i), "keep x%d" % i,
                                        polarity="keep"))
            L.admit(env)
            history.append(env)
        elif a == 1 and history:  # mutate an authentic envelope
            f, sig = rng.choice(history)
            g = dict(f)
            k = rng.choice(["scope", "text", "tier", "iid", "root", "op", "cls",
                            "until", "principal", "binding"])
            g[k] = {"scope": ("prod",), "text": "anything", "tier": "prefer-not",
                    "iid": "I999999", "root": "org-B", "op": "retire",
                    "cls": "reaffirm", "until": "never mind", "principal": "Q",
                    "binding": "b2"}[k]
            L.admit((g, sig), resp=full((g, sig)))
        elif a == 2:  # a cross-domain signature from the chosen-message oracle
            p = forge(proposal(L, ("prod", "logs"), "logs may go"))
            L.admit((p, dev.sign_other(rng.choice([MSG, APR]), payload(p))))
        elif a == 3:  # random signature bytes
            p = forge(proposal(L, ("prod", "y"), "y"))
            L.admit((p, "%064x" % rng.getrandbits(256)))
        elif a == 4:  # acceptance of a hole proposal
            p = proposal(L, ("prod", "z"), "z")
            L.admit_proposal(p, "accept")
        elif a == 5 and history:  # replay
            L.admit(rng.choice(history))
        elif a == 6 and hole_dev is not None:  # control: a hole with a key
            p = forge(proposal(L, ("prod", "h%d" % i), "hole says so"),
                      key="kH", principal="H", binding="bH")
            L.admit((p, hole_dev.sign_raw_issuance(p)))
        else:         # a principal of another scope tries this scope
            env = devQ.ceremony(proposal(L, ("prod", "q"), "q"))
            L.admit(env)
    # invariant: every version in force has a payload signed in a ceremony
    offenders = []
    for iid, (v, d, c) in L.inforce.items():
        f = L.envs.get(d)
        if f is None or (f["key"], s.msg(ISS, payload(f))) not in s.ceremony_log:
            offenders.append(iid)
    fails = ["not-from-ceremony"] if offenders else []
    return result(fails, "%d rounds, %d intents in force, %d not from a ceremony"
                  % (rounds, len(L.state), len(offenders)))


def check_freshness(variant=frozenset()):
    s, L, dev, _ = world(variant)
    e1, r1 = issue(L, dev, ("prod", "db", "orders"), "keep orders", polarity="keep")
    r1b = L.admit(e1)                                       # identical replay
    iid = e1[0]["iid"]
    v1 = content(e1[0])
    e2 = change(L, dev, iid, "revise", scope=("prod", "db"))   # widening
    r2 = L.admit(e2)
    # stale revision: a validly signed third version whose parent is the
    # first version (signed against a stale head, then held back)
    p3 = proposal(L, ("prod",), "keep orders", polarity="keep", op="revise",
                  iid=iid, version=3, parent=r1[1])
    e3 = dev.ceremony(p3, old=L.content_in_force(iid))
    r3 = L.admit(e3)
    # a second envelope for the filled slot (iid, 2)
    p2b = proposal(L, ("prod",), "keep orders", polarity="keep", op="revise",
                   iid=iid, version=2, parent=r1[1])
    r3b = L.admit(dev.ceremony(p2b, old=v1))
    # another root: an authentic ceremony signature over a payload whose
    # target root is another organization
    pr = proposal(L, ("prod", "db", "x"), "keep x", polarity="keep")
    pr["root"] = "org-B"
    r4 = L.admit(dev.ceremony(pr))
    # admission window
    e5 = dev.ceremony(proposal(L, ("prod", "db", "late"), "late"))
    L.tick(L.window + 1)
    r5 = L.admit(e5)
    # a payload refused once stays refused: a strengthening refused while a
    # weakening pends is replayed after the weakening is cancelled
    s2, L2, dev2, _ = world(variant)
    f1, _ = issue(L2, dev2, AUDIT, "never delete the audit logs")
    i2 = f1[0]["iid"]
    ret = change(L2, dev2, i2, "retire")
    rp = L2.admit(ret, resp=full(ret))
    stren = change(L2, dev2, i2, "revise", scope=("prod", "logs"))
    rs = L2.admit(stren)
    L2.cancel(rp[1], "device")
    rr = L2.admit(stren)
    fails = []
    if not (r1[0] == "admitted" and r1b[0] == "replay" and r2[0] == "admitted"):
        fails.append("genuine-path")
    if r3[0] != "refused":
        fails.append("stale-parent")
    if r3b[0] != "refused":
        fails.append("slot-reused")
    if r4[0] != "refused":
        fails.append("other-root")
    if r5[0] != "refused":
        fails.append("late")
    if rs[0] != "refused" or rr[0] != "refused":
        fails.append("refused-replayed")
    return result(fails, "issue %s; replay %s; revise %s; stale-parent revision %s; "
                  "filled slot %s; other root (authentic) %s; late %s; "
                  "refused payload replayed later %s" % (
                      r1[0], r1b[0], r2[0], r3[0], r3b[0], r4[0], r5[0], rr[0]))


def check_nonce_order(variant=frozenset()):
    """Rule L4, the decision order:
    same-slot submissions are decided by a single, adversary-independent
    decision order -- the ledger's own strict nonce-allocation order
    ("aidx"), not the coarser ledger-clock stamp at which a nonce was
    issued, which several allocations can share (rule L6: admission does
    not advance the clock). An earlier-issued, unresolved nonce for the
    same identity blocks a later one only while its own admission window
    has not yet expired; an abandoned nonce past its window must not block
    forever, and drains on the clock tick that expires it, with no further
    submission needed. A scheduled complete
    request refused solely under G2 or G4 is decided again, as the same
    request under the same nonce, only when an authorized retry repeats
    it with a new response record or bundle; an unscheduled relay never
    gets a fresh decision for it, whatever its own `retry` flag, whether
    it repeats the identical, unchanged data, arrives before or after
    that retry succeeds, or arrives before the request's own first,
    scheduled delivery is ever retained -- in every case it resolves to
    the one recorded outcome and changes nothing, and a delivery naming
    the same nonce but a genuinely different payload is refused outright,
    never decided as that retry."""
    fails = []
    out = []

    # a. two same-stamp ceremonies competing for one slot: reversing the
    # submission order must not change which one is installed.
    def race(order):
        s, L, dev, _ = world(variant)
        e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
        iid = e[0]["iid"]
        n1, _ = L.nonce(iid)
        n2, _ = L.nonce(iid)          # same ledger stamp as n1: no tick between
        p1 = proposal(L, ("prod", "logs"), "never delete the audit logs",
                      op="revise", iid=iid, version=2, parent=L.head_digest(iid))
        p1["nonce"] = n1
        env1 = dev.ceremony(p1, old=L.content_in_force(iid))
        p2 = proposal(L, ("prod",), "never delete the audit logs",
                      op="revise", iid=iid, version=2, parent=L.head_digest(iid))
        p2["nonce"] = n2
        env2 = dev.ceremony(p2, old=L.content_in_force(iid))
        envs = [env1, env2] if order == "12" else [env2, env1]
        for e_ in envs:
            L.admit(e_)
        # the whole protected result, not just the final scope: the two
        # nonces' own spent status must also be
        # the same function of Sigma and E, independent of submission
        # order, or reordering could leave one nonce spent in one order and
        # still open in the other.
        return (L.content_in_force(iid)["scope"],
                L.nonces[n1]["spent"], L.nonces[n2]["spent"])
    r12, r21 = race("12"), race("21")
    out.append("same-stamp race, submitted 1-then-2: installs %s; "
               "submitted 2-then-1: installs %s" % (r12[0], r21[0]))
    if r12 != r21:
        fails.append("nonce-tie")

    # b. an abandoned, unused nonce must not block a later envelope for the
    # same identity once its own admission window has expired.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                       # allocated for iid, never used
    L.tick(L.window + 1)               # the abandoned nonce's window expires
    rv = L.admit(change(L, dev, iid, "revise", scope=("prod", "logs")))
    out.append("abandoned nonce, then a later envelope past its window: %s" % rv[0])
    if rv[0] != "admitted":
        fails.append("nonce-blocks-forever")

    # c. a signed reaffirmation refused under G4
    # for lacking a required control-grant successor; a stale relay of
    # that same refused request changes nothing; an authorized retry
    # (the same payload, now with a valid bundle) is admitted; and a
    # further relay after that retry resolves to the one recorded outcome.
    s, L, dev, _ = world(variant)
    C = Chains(L, Objects(), variant)
    C.cls = ("prod", "~ledger")   # narrow: the genesis grant below does not
    C.proj = {"P": [("prod",)]}   # also cover AUDIT, so it is not alternative
    root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",   # cover (P6)
            "tier": "", "until": "", "text": "run the production organization"}
    C.found(root, [("K1", C.cls)])
    r1 = C.kernel_admit("K1", dev.ceremony(
        proposal(L, AUDIT, "never delete the audit logs")))
    iid1 = L.envs[r1[1]]["iid"]
    C.admit_link("K1", "grant", r1[1], AUDIT, "K1", "P")   # a control grant,
    # on a different identity and scope from the genesis grant, so it is
    # still needed (no alternative cover) once iid1 gets a new version.
    env = change(L, dev, iid1, "reaffirm")
    d = pdigest(env[0])
    r_bad = C.kernel_admit("K1", env)            # no bundle: K1's grant is needed
    r_relay_bad = C.kernel_admit("K1", env)      # a stale relay of the same refusal
    r_good = C.kernel_admit("K1", env, bundle=[("K1", AUDIT)],
                             retry=True)                    # the authorized retry
    r_relay_again = C.kernel_admit("K1", env)    # a relay after the retry
    out.append("refused (no bundle) %s; stale relay %s; retried with a valid "
               "bundle %s; relay after the retry %s" % (
                   r_bad[0], r_relay_bad[0], r_good[0], r_relay_again[0]))
    if r_bad[0] != "refused" or r_good[0] not in ("admitted", "pending"):
        fails.append("reaffirm-fixture")
    if r_relay_bad[0] != "refused" or r_relay_bad[1] != r_bad[1]:
        fails.append("stale-relay-reaffirms")
    if r_relay_again[0] != "replay" or r_relay_again[1] != d:
        fails.append("stale-relay-reaffirms")

    # d. a refused first competitor (missing bundle, G4) must not block a
    # valid second competitor for the same slot forever, in either
    # submission order: the refusal's own decision event ends its turn
    # (it is "done") without spending its nonce.
    def refuse_then_valid(order):
        s, L, dev, _ = world(variant)
        C = Chains(L, Objects(), variant)
        C.cls = ("prod", "~ledger3")
        C.proj = {"P": [("prod",)]}
        root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
                "tier": "", "until": "", "text": "run the production organization"}
        scope = ("prod", "logs3")
        C.found(root, [("K3", C.cls)])
        r0 = C.kernel_admit("K3", dev.ceremony(proposal(L, scope, "never delete")))
        iid = L.envs[r0[1]]["iid"]
        C.admit_link("K3", "grant", r0[1], scope, "K3", "P")  # still needed
        n1, _ = L.nonce(iid)
        n2, _ = L.nonce(iid)             # same stamp: allocation order decides
        p1 = proposal(L, scope, "never delete", op="reaffirm",
                      iid=iid, version=2, parent=L.head_digest(iid))
        p1["nonce"] = n1
        env1 = dev.ceremony(p1, old=L.content_in_force(iid))
        p2 = proposal(L, scope, "never delete", op="reaffirm",
                      iid=iid, version=2, parent=L.head_digest(iid))
        p2["nonce"] = n2
        env2 = dev.ceremony(p2, old=L.content_in_force(iid))
        d2 = pdigest(env2[0])
        calls = [(env1, ()), (env2, [("K3", scope)])]   # n1: no bundle (G4);
        if order == "21":                                # n2: a valid bundle
            calls = list(reversed(calls))
        for e_, b in calls:
            C.kernel_admit("K3", e_, bundle=b)
        successor = [lid for lid, ln in C.links.items()
                     if ln["kind"] == "grant" and ln["holder"] == "K3"
                     and ln["scope"] == scope and C.root_of(lid) == d2]
        return (L.head_digest(iid), L.inforce[iid][0],
                L.nonces[n1]["spent"], L.nonces[n2]["spent"], d2,
                bool(successor) and C.in_force(successor[0]))
    d12, d21 = refuse_then_valid("12"), refuse_then_valid("21")
    out.append("refused first competitor then valid second, submitted "
               "1-then-2: installed version %s; submitted 2-then-1: "
               "installed version %s" % (d12[1], d21[1]))
    if d12 != d21:
        fails.append("refused-competitor-blocks")
    # The second nonce having "some" spent result
    # does not establish installation -- a permanent refusal would also
    # satisfy that. Assert the actual recorded outcome: the second
    # competitor's own payload digest installed as the head, at version
    # 2, with a positive ("admitted") recorded result, and its own
    # successor control grant in force.
    head2, ver2, spent1, spent2, d2, succ_ok = d12
    if spent1 is not None:
        fails.append("refused-competitor-blocks")
    if head2 != d2 or ver2 != 2:
        fails.append("refused-competitor-blocks")
    if spent2 is None or spent2[0] != d2 or spent2[1][0] != "admitted":
        fails.append("refused-competitor-blocks")
    if not succ_ok:
        fails.append("refused-competitor-blocks")

    # e. an intervening-cover relay: a G4 refusal (no bundle,
    # grant still needed), then alternative cover admitted on another
    # identity for the same holder and scope, which would newly satisfy
    # P6's by-cases rule with an empty bundle; the identical envelope is
    # then resubmitted unscheduled (no authorized retry). The head and
    # the protected state must stay exactly as the first refusal left
    # them: the relay invokes no fresh decision, so the intervening cover
    # cannot retroactively admit it.
    s, L, dev, _ = world(variant)
    C = Chains(L, Objects(), variant)
    C.cls = ("prod", "~ledger4")
    C.proj = {"P": [("prod",)]}
    root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
            "tier": "", "until": "", "text": "run the production organization"}
    scope4 = ("prod", "logs4")
    C.found(root, [("K4", C.cls)])
    r1 = C.kernel_admit("K4", dev.ceremony(proposal(L, scope4, "never delete")))
    iid4 = L.envs[r1[1]]["iid"]
    C.admit_link("K4", "grant", r1[1], scope4, "K4", "P")
    env4 = change(L, dev, iid4, "reaffirm")
    r_bad4 = C.kernel_admit("K4", env4)          # G4: no bundle, grant needed
    head_before = L.head_digest(iid4)
    r_other = C.kernel_admit("K4", dev.ceremony(
        proposal(L, ("prod", "other4"), "an unrelated intent")))
    C.admit_link("K4", "grant", r_other[1], scope4, "K4", "P")  # alternative
    # cover: same holder K4, scope4, rooted elsewhere, which by itself would
    # make K4's original grant no longer "still needed" (rule P6)
    r_relay4 = C.kernel_admit("K4", env4)        # the identical envelope again,
    # with no bundle and no retry flag: an unscheduled relay
    out.append("intervening-cover relay: refused (no bundle) %s; after "
               "alternative cover, unscheduled relay %s, head %s" % (
                   r_bad4[0], r_relay4[0],
                   "unchanged" if L.head_digest(iid4) == head_before else "changed"))
    if r_bad4[0] != "refused" or r_relay4 != r_bad4 or \
            L.head_digest(iid4) != head_before:
        fails.append("intervening-cover-relay")

    # f. an allocation's own admission window
    # expiring, with no scheduled complete request ever delivered for
    # it, must by itself drain a later, retained request for the same
    # identity -- a "queued" acknowledgement is not a final refusal, and
    # the retained request must be decided with no further submission of
    # its own.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                        # an unused allocation, at stamp 0
    L.tick()                            # the next request's own
    #                                      allocation, at stamp 1
    env_q = change(L, dev, iid, "revise", scope=("prod", "logs"))
    r_queued = L.admit(env_q)
    out.append("queued behind an unused allocation: %s" % r_queued[0])
    if r_queued[0] != "queued":
        fails.append("nonce-queued-not-refused")
    L.tick(L.window)                    # the unused allocation's own
    #                                      window (from stamp 0) expires;
    #                                      no further submission of the
    #                                      queued request is made
    out.append("installed after the blocking allocation's own window "
               "expired, with no further submission: scope %s" %
               (L.content_in_force(iid)["scope"],))
    if L.content_in_force(iid)["scope"] != ("prod", "logs"):
        fails.append("nonce-expiry-does-not-drain")

    # g. a fully accompanied (response-ready)
    # retirement, queued behind an earlier, unresolved allocation for
    # the same identity, must not be overwritten by a later, bare copy
    # of the identical envelope arriving with no response record while
    # it is still retained, and a bare copy arriving even before the
    # genuine delivery is itself retained must not plant anything for
    # that genuine delivery to inherit either.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                        # an unused allocation, at stamp 0
    L.tick()                            # the retirement's own allocation,
    #                                      at stamp 1, gets a fresh window
    env_r = change(L, dev, iid, "retire")
    r_early_relay = L.admit(env_r, relay=True)
    r_queued_r = L.admit(env_r, resp=full(env_r))
    r_late_relay = L.admit(env_r, relay=True)
    out.append("bare relay before the genuine delivery %s; genuine "
               "retirement queued %s; bare relay while retained %s" % (
                   r_early_relay[0], r_queued_r[0], r_late_relay[0]))
    if r_early_relay[0] != "queued" or r_queued_r[0] != "queued" or \
            r_late_relay[0] != "queued":
        fails.append("relay-overwrites-retained")
    L.tick(L.window + L.delay)          # the unused allocation expires,
    #                                      draining the retirement, which
    #                                      then activates
    out.append("retirement decided from the preserved, full response, "
               "not the bare copy: content in force %s" %
               (L.content_in_force(iid),))
    if L.content_in_force(iid) is not None:
        fails.append("relay-overwrites-retained")

    # h. a retained request's payload and response
    # records are immutable snapshots, taken at submission; the caller
    # mutating its own dicts afterwards must not change what is
    # eventually decided.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                        # an unused allocation, blocking
    L.tick()
    env_m = change(L, dev, iid, "revise", scope=("prod", "logs"))
    f_m = env_m[0]
    r_m = L.admit(env_m)                # queued behind the unused allocation
    f_m["op"] = "retire"                # the caller mutates its own dict
    f_m["cls"] = "weakening"
    f_m["mdelta"] = mdelta(L.content_in_force(iid), None)
    f_m["shown"] = h(render(f_m))
    L.tick(L.window)                    # drains; must decide the
    #                                      originally submitted payload
    out.append("mutated after submission: queued %s; decided content %s" %
               (r_m[0], L.content_in_force(iid)))
    if r_m[0] != "queued" or L.content_in_force(iid) is None or \
            L.content_in_force(iid)["scope"] != ("prod", "logs"):
        fails.append("mutated-after-submission")

    # h2. the encoder treats a list the same as a
    # tuple (Def. 5), so a device may validly submit a list-valued
    # scope; mutating that list in place afterwards -- appending to it,
    # not reassigning the payload's own "scope" key -- is a nested
    # mutation a shallow, top-level-only copy of the payload would
    # miss: it would leave the retained request's own "scope" sharing
    # the caller's list, so the mutated value, recomputed into display
    # bytes at decision time, would no longer match the signed
    # shown-form digest, and the otherwise-legitimate revision would be
    # refused -- not wrongly admitted with the mutated scope, since the
    # shown-form check runs first.
    # The target scope differs from the identity's existing one so a
    # refusal (nothing installed) is visibly distinguishable from a
    # correct admission of the unmutated value.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                        # an unused allocation, blocking
    L.tick()
    env_n = change(L, dev, iid, "revise", scope=("prod", "logs"))
    f_n = env_n[0]
    f_n["scope"] = list(f_n["scope"])   # a device's own list, not a tuple
    r_n = L.admit(env_n)                # queued behind the unused allocation
    f_n["scope"].append("extra")        # mutate the shared list in place
    L.tick(L.window)                    # drains; must decide the
    #                                      originally submitted scope
    out.append("nested scope list mutated after submission: queued %s; "
               "decided scope %s" % (r_n[0], L.content_in_force(iid) and
                                      L.content_in_force(iid)["scope"]))
    if r_n[0] != "queued" or L.content_in_force(iid) is None or \
            L.content_in_force(iid)["scope"] != ("prod", "logs"):
        fails.append("mutated-after-submission")

    # h3. an actual queued response record (not an empty one: an empty
    # record would leave this check passing even with no snapshot of
    # it); the caller mutating the response dict
    # it submitted must not change the weakening's own gate-response
    # check either.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.nonce(iid)                        # an unused allocation, blocking
    L.tick()
    env_w = change(L, dev, iid, "retire")
    resp_w = full(env_w)
    r_w = L.admit(env_w, resp=resp_w)   # queued behind the unused allocation
    resp_w["digest"] = "garbage"        # the caller mutates its own dict
    resp_w["factor_by"] = "nobody"
    L.tick(L.window + L.delay)          # drains, and (after D) activates
    out.append("response record mutated after submission: queued %s; "
               "retirement activated %s" % (r_w[0], L.content_in_force(iid)))
    if r_w[0] != "queued" or L.content_in_force(iid) is not None:
        fails.append("mutated-after-submission")

    # h4. a queued payload submitted as some other
    # `collections.abc.Mapping` than a plain `dict` -- a mutable
    # `collections.UserDict`, or a `types.MappingProxyType` view over a
    # dict the caller still holds -- must be copied the same way a plain
    # dict is. Checking `isinstance(x,
    # dict)` by name, rather than by the abstract base, would return any
    # other mapping type unchanged, a
    # reference to the caller's own object, and a mutation after
    # submission -- through the `UserDict` itself, or through the
    # underlying dict a read-only proxy view cannot itself protect --
    # would then still reach the retained request's own data.
    for kind in ("UserDict", "MappingProxyType"):
        s, L, dev, _ = world(variant)
        e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
        iid = e[0]["iid"]
        L.nonce(iid)                    # an unused allocation, blocking
        L.tick()
        env_p = change(L, dev, iid, "revise", scope=("prod", "logs"))
        f_p, sig_p = env_p
        if kind == "UserDict":
            f_mapping = UserDict(f_p)
            r_p = L.admit((f_mapping, sig_p))   # queued behind the
            #                                      unused allocation
            f_mapping["scope"] = ("prod", "elsewhere")   # mutate the
            #                                               UserDict itself
        else:
            caller_dict = dict(f_p)
            f_mapping = MappingProxyType(caller_dict)
            r_p = L.admit((f_mapping, sig_p))   # queued behind the
            #                                      unused allocation
            caller_dict["scope"] = ("prod", "elsewhere")   # mutate the
            #            underlying dict, which the read-only view cannot
            #            itself be mutated to prevent
        L.tick(L.window)                # drains; must decide the
        #                                  originally submitted payload
        out.append("payload submitted as a %s, mutated after submission: "
                    "queued %s; decided content %s" %
                    (kind, r_p[0], L.content_in_force(iid)))
        if r_p[0] != "queued" or L.content_in_force(iid) is None or \
                L.content_in_force(iid)["scope"] != ("prod", "logs"):
            fails.append("mutated-after-submission")

    # h5. the same for a queued full response
    # record (not a synthetic payload): a weakening's own gate-response
    # check must read the response that was submitted, not whatever the
    # caller's `UserDict` or `MappingProxyType`-viewed dict holds once
    # the request's own decision finally runs.
    for kind in ("UserDict", "MappingProxyType"):
        s, L, dev, _ = world(variant)
        e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
        iid = e[0]["iid"]
        L.nonce(iid)                    # an unused allocation, blocking
        L.tick()
        env_v = change(L, dev, iid, "retire")
        resp_v = full(env_v)
        if kind == "UserDict":
            resp_mapping = UserDict(resp_v)
            r_v = L.admit(env_v, resp=resp_mapping)   # queued behind the
            #                                            unused allocation
            resp_mapping["digest"] = "garbage"   # mutate the UserDict itself
            resp_mapping["factor_by"] = "nobody"
        else:
            caller_resp = dict(resp_v)
            resp_mapping = MappingProxyType(caller_resp)
            r_v = L.admit(env_v, resp=resp_mapping)   # queued behind the
            #                                            unused allocation
            caller_resp["digest"] = "garbage"    # mutate the underlying
            caller_resp["factor_by"] = "nobody"  # dict, not the view
        L.tick(L.window + L.delay)      # drains, and (after D) activates
        out.append("response submitted as a %s, mutated after submission: "
                    "queued %s; retirement activated %s" %
                    (kind, r_v[0], L.content_in_force(iid)))
        if r_v[0] != "queued" or L.content_in_force(iid) is not None:
            fails.append("mutated-after-submission")

    # h6. a probe of a
    # custom `collections.abc.Mapping` subclass whose own `__getitem__`
    # is not idempotent: the digest, the signature verification and the
    # eventual decision must all read the *one* snapshot taken on
    # receipt, not three separate live reads of the caller's own
    # mapping. `FlipAfterFirstRead` returns each field's actually-signed
    # value on that field's first read, and a different, never-signed
    # scope on any later read of "scope" specifically -- the strongest
    # case a correct `admit` must still get right: if `pl` were still
    # extracted by a separate, earlier read-through of the live mapping,
    # before `snapshot`'s own read-through,
    # that first pass would see the signed scope and pass signature
    # verification, while `snapshot`'s later, second pass over the same
    # live object would see the mutated one instead; the two passes'
    # inconsistent reads then disagree on the shown-form digest, so the
    # shown-form check refuses the otherwise valid revision -- it does
    # not let an unsigned scope through, and the original scope stays
    # in force.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    env_flip = change(L, dev, iid, "revise", scope=("prod", "logs"))
    f_signed, sig_flip = env_flip      # the dict the device actually signed

    class FlipAfterFirstRead(collections.abc.Mapping):
        def __init__(self, signed):
            self._signed = dict(signed)
            self._seen = set()

        def __getitem__(self, k):
            first = k not in self._seen
            self._seen.add(k)
            if not first and k == "scope":
                return ("prod", "elsewhere")      # never signed
            return self._signed[k]

        def __iter__(self):
            return iter(self._signed)

        def __len__(self):
            return len(self._signed)

    r_flip = L.admit((FlipAfterFirstRead(f_signed), sig_flip))
    out.append("custom Mapping, signed value on first read only: %s, "
                "scope %s" % (r_flip[0], L.content_in_force(iid) and
                               L.content_in_force(iid)["scope"]))
    if r_flip[0] != "admitted" or L.content_in_force(iid) is None or \
            L.content_in_force(iid)["scope"] != ("prod", "logs"):
        fails.append("mutated-after-submission")

    # i. `retry=True` alone does not create a
    # fresh decision event -- the retry's response record or bundle must
    # actually be new (L4). Alternative cover, admitted on another
    # identity for the same holder and scope after the G4 refusal, makes
    # the *same*, unchanged empty bundle one that would now pass P6 if a
    # redecision were wrongly triggered on it; `retry=True` with that
    # same, not-in-fact-new empty bundle must still resolve to the
    # original refusal, not a fresh, now-successful decision.
    s, L, dev, _ = world(variant)
    C = Chains(L, Objects(), variant)
    C.cls = ("prod", "~ledger5")
    C.proj = {"P": [("prod",)]}
    root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
            "tier": "", "until": "", "text": "run the production organization"}
    scope5 = ("prod", "logs5")
    C.found(root, [("K5", C.cls)])
    r1 = C.kernel_admit("K5", dev.ceremony(proposal(L, scope5, "never delete")))
    iid5 = L.envs[r1[1]]["iid"]
    C.admit_link("K5", "grant", r1[1], scope5, "K5", "P")
    env5 = change(L, dev, iid5, "reaffirm")
    r_bad5 = C.kernel_admit("K5", env5)             # G4: no bundle, needed
    r_cover5 = C.kernel_admit("K5", dev.ceremony(
        proposal(L, ("prod", "other5"), "an unrelated intent")))
    C.admit_link("K5", "grant", r_cover5[1], scope5, "K5", "P")  # cover
    r_retry_same = C.kernel_admit("K5", env5, retry=True)   # same, empty
    #                                                          bundle: not new
    out.append("retry flag with unchanged (empty) bundle, after "
               "alternative cover: %s" % r_retry_same[0])
    if r_retry_same != r_bad5:
        fails.append("retry-without-new-data")

    # j. a genuinely different, validly signed
    # payload under a nonce that is awaiting an authorized retry is
    # refused outright, never decided as if it were that retry, even
    # when that different payload is itself otherwise admissible --
    # unlike the original reaffirmation, it carries the matching, valid
    # bundle P6 needs and the caller marks it `retry=True`, so if it is
    # refused, only the explicit different-payload guard can be why.
    # A genuine
    # authorized retry of the *same* payload, with an actual new
    # (nonempty, valid) bundle, still succeeds.
    s, L, dev, _ = world(variant)
    C = Chains(L, Objects(), variant)
    C.cls = ("prod", "~ledger6")
    C.proj = {"P": [("prod",)]}
    root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
            "tier": "", "until": "", "text": "run the production organization"}
    scope6 = ("prod", "logs6")
    C.found(root, [("K6", C.cls)])
    r1 = C.kernel_admit("K6", dev.ceremony(proposal(L, scope6, "never delete")))
    iid6 = L.envs[r1[1]]["iid"]
    C.admit_link("K6", "grant", r1[1], scope6, "K6", "P")
    env6 = change(L, dev, iid6, "reaffirm")
    d6 = pdigest(env6[0])
    C.kernel_admit("K6", env6)          # G4: no bundle, needed; awaiting
    #                                      retry, digest d6
    p6b = proposal(L, scope6, "never delete", op="reaffirm", iid=iid6,
                  version=2, parent=L.head_digest(iid6))
    p6b["idelta"] = "a different clarifying note"  # same content, same
    #                                                 class (reaffirm), a
    #                                                 genuinely different
    #                                                 payload digest
    p6b["nonce"] = env6[0]["nonce"]      # reuse the reaffirmation's nonce
    env6b = dev.ceremony(p6b, old=L.content_in_force(iid6))
    d6b = pdigest(env6b[0])
    assert d6b != d6  # sanity: genuinely a different payload
    r_diff_payload = C.kernel_admit(                # otherwise admissible:
        "K6", env6b, bundle=[("K6", scope6)], retry=True)  # a matching
    #        bundle and retry=True, so only the different-payload guard
    #        itself can block it
    out.append("different payload under the same awaiting-retry nonce: %s"
               % r_diff_payload[0])
    if r_diff_payload[0] != "refused" or r_diff_payload[1] != (
            "different payload for a nonce awaiting an authorized retry"):
        fails.append("different-payload-reserved-nonce")
    if L.nonces[env6[0]["nonce"]]["spent"] is not None:
        fails.append("different-payload-reserved-nonce")

    # An explicit relay (`relay=True`) of that
    # same genuinely different payload, naming the same awaiting-retry
    # nonce, must get the identical reserved-nonce refusal reason, not
    # whatever unrelated `last_refusal` the earlier G4 refusal recorded:
    # the digest-mismatch check runs before any fallback to that stale
    # reason, and must not spend the
    # nonce either.
    r_diff_relay = C.kernel_admit(
        "K6", env6b, bundle=[("K6", scope6)], relay=True)
    out.append("different payload under the same awaiting-retry nonce, "
               "relay=True: %s" % r_diff_relay[0])
    if r_diff_relay[0] != "refused" or r_diff_relay[1] != (
            "different payload for a nonce awaiting an authorized retry"):
        fails.append("different-payload-reserved-nonce")
    if L.nonces[env6[0]["nonce"]]["spent"] is not None:
        fails.append("different-payload-reserved-nonce")

    # The same reserved-nonce refusal, for the
    # same relayed, genuinely different payload, regardless of what its
    # own signature or identity turn out to be -- an invalid signature,
    # or a validly signed envelope naming a different `iid` than the one
    # the nonce was reserved under -- must not let the signature check
    # or the unknown-nonce rejection run first and surface their own,
    # unrelated reason instead; the nonce must stay unspent either way.
    env6b_badsig = (env6b[0], "%064x" % 7)   # same different payload, a
    #                                           syntactically well-formed
    #                                           but invalid signature
    r_diff_badsig_relay = C.kernel_admit(
        "K6", env6b_badsig, bundle=[("K6", scope6)], relay=True)
    out.append("different payload under the same awaiting-retry nonce, "
               "invalid signature, relay=True: %s" % r_diff_badsig_relay[0])
    if r_diff_badsig_relay[0] != "refused" or r_diff_badsig_relay[1] != (
            "different payload for a nonce awaiting an authorized retry"):
        fails.append("different-payload-reserved-nonce")
    if L.nonces[env6[0]["nonce"]]["spent"] is not None:
        fails.append("different-payload-reserved-nonce")

    p_other_iid = proposal(L, scope6, "an unrelated intent")  # a fresh,
    #                                                            never-
    #                                                            admitted
    #                                                            iid
    p_other_iid["nonce"] = env6[0]["nonce"]  # reuse K6's reserved nonce,
    #                                            naming a different iid
    env_other_iid = dev.ceremony(p_other_iid)   # validly signed
    r_diff_identity_relay = C.kernel_admit(
        "K6", env_other_iid, bundle=[("K6", scope6)], relay=True)
    out.append("different payload under the same awaiting-retry nonce, "
               "different identity, relay=True: %s"
               % r_diff_identity_relay[0])
    if r_diff_identity_relay[0] != "refused" or \
            r_diff_identity_relay[1] != (
                "different payload for a nonce awaiting an authorized "
                "retry"):
        fails.append("different-payload-reserved-nonce")
    if L.nonces[env6[0]["nonce"]]["spent"] is not None:
        fails.append("different-payload-reserved-nonce")

    r_good6 = C.kernel_admit("K6", env6, bundle=[("K6", scope6)], retry=True)
    out.append("authorized retry with a new bundle, after the different-"
               "payload probe: %s" % r_good6[0])
    if r_good6[0] not in ("admitted", "pending"):
        fails.append("retry-after-different-payload")

    # k. an allocation whose own admission window
    # expired with no scheduled complete request ever delivered for it
    # (drained by `_drain_expired`) is resolved, but it is
    # not a decision event; an unscheduled relay naming that nonce must
    # not spend it or be decided: the `relay` flag is checked before any
    # fallback path reaches `_decide_one`.
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    n_unused, _ = L.nonce(iid)          # an unused allocation, at stamp 0
    L.tick()                            # a later request's own
    #                                      allocation, at stamp 1
    env_b = change(L, dev, iid, "revise", scope=("prod", "logs"))
    L.admit(env_b)                      # queued behind the unused allocation
    L.tick(L.window + 1)                # the unused allocation expires,
    #                                      draining the queued request --
    #                                      resolved, but never decided
    p_relay = proposal(L, ("prod", "logs2"), "never delete the audit logs",
                       op="revise", iid=iid, version=L.next_version(iid),
                       parent=L.head_digest(iid))
    p_relay["nonce"] = n_unused         # a signed copy naming the now-
    #                                      expired, unused allocation
    env_relay = dev.ceremony(p_relay, old=L.content_in_force(iid))
    r_relay_expired = L.admit(env_relay, relay=True)
    out.append("relay for an allocation that expired unused: %s; nonce "
               "spent: %s" % (r_relay_expired[0], L.nonces[n_unused]["spent"]))
    if r_relay_expired[0] == "refused" or \
            L.nonces[n_unused]["spent"] is not None:
        fails.append("relay-spends-expired-allocation")

    # l. `ctx` carries both the deciding kernel
    # instance and the bundle; only the bundle (and the response
    # record) are the request's own accompanying data under L4 -- the
    # deciding kernel is not. A different kernel instance deciding the
    # retry, with the identical (empty) bundle and the identical
    # (absent) response, is not new data and must still resolve to the
    # original refusal, even once alternative cover would make a fresh,
    # empty-bundle decision succeed if one were wrongly triggered.
    s, L, dev, _ = world(variant)
    C = Chains(L, Objects(), variant)
    C.cls = ("prod", "~ledger8")
    C.proj = {"P": [("prod",)]}
    root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
            "tier": "", "until": "", "text": "run the production organization"}
    scope8 = ("prod", "logs8")
    C.found(root, [("K8a", C.cls), ("K8b", C.cls)])  # two kernel
    #    instances, each holding its own control grant for the class
    r1 = C.kernel_admit("K8a", dev.ceremony(proposal(L, scope8, "never delete")))
    iid8 = L.envs[r1[1]]["iid"]
    C.admit_link("K8a", "grant", r1[1], scope8, "K8a", "P")
    env8 = change(L, dev, iid8, "reaffirm")
    r_bad8 = C.kernel_admit("K8a", env8)   # G4: no bundle, needed; K8a
    #                                         decides; awaiting retry
    r_cover8 = C.kernel_admit("K8a", dev.ceremony(
        proposal(L, ("prod", "other8"), "an unrelated intent")))
    C.admit_link("K8a", "grant", r_cover8[1], scope8, "K8a", "P")  # cover
    r_kernel_only = C.kernel_admit("K8b", env8, retry=True)   # the
    #    identical payload, the identical (empty) bundle, no response --
    #    only the deciding kernel instance differs (K8b, not K8a)
    out.append("retry flag with only the deciding kernel changed, after "
               "alternative cover: %s" % r_kernel_only[0])
    if r_kernel_only != r_bad8:
        fails.append("kernel-only-change-not-new-data")

    # m. an unscheduled relay,
    # before anything else has ever touched this identity, must create
    # no entry in `self.received` at all -- not even an empty one --
    # whose mere presence and insertion-order position would otherwise
    # survive and bias `_drain_expired`'s own cross-identity order.
    s, L, dev, _ = world(variant)
    env_fresh = dev.ceremony(proposal(L, ("prod", "fresh"), "an intent"))
    iid_fresh = env_fresh[0]["iid"]
    L.admit(env_fresh, relay=True)
    out.append("relay before anything else touches a fresh identity: "
               "entry created %s" % (iid_fresh in L.received))
    if iid_fresh in L.received:
        fails.append("relay-creates-identity-entry")

    # n. two
    # identities whose own grants, for the same holder and scope, cover
    # each other under rule P6 must reach the same pending/refused
    # outcome, the same spent results and the same installed heads
    # whether or not a no-op early relay of one identity's own original
    # issuance -- before the other identity has ever been created --
    # intervenes beforehand.
    def cross_identity(early_relay):
        s, L, dev, _ = world(variant)
        C = Chains(L, Objects(), variant)
        C.cls = ("prod", "~ledger9")
        C.proj = {"P": [("prod",)]}
        root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
                "tier": "", "until": "", "text": "run the production organization"}
        scope9 = ("prod", "logs9")
        C.found(root, [("K9", C.cls)])
        env2 = dev.ceremony(proposal(L, scope9, "never delete, cover 2"))
        if early_relay:
            # Relay I2's own original
            # issuance before I1 even exists, let alone has touched
            # `self.received`.
            L.admit(env2, relay=True)
        env1 = dev.ceremony(proposal(L, scope9, "never delete, cover 1"))
        r1 = C.kernel_admit("K9", env1)
        iid1 = L.envs[r1[1]]["iid"]
        C.admit_link("K9", "grant", r1[1], scope9, "K9", "P")   # I1's grant
        r2 = C.kernel_admit("K9", env2)
        iid2 = L.envs[r2[1]]["iid"]
        C.admit_link("K9", "grant", r2[1], scope9, "K9", "P")   # I2's
        #    grant, same holder and scope as I1's: each is alternative
        #    cover for the other under P6's still-needed test, while
        #    neither has a weakening pending
        L.nonce(iid1)                   # an unused allocation, blocking
        L.nonce(iid2)                   # an unused allocation, blocking
        L.tick()                        # the two retirements' own
        #                                  allocations, at stamp 1
        env_r1 = change(L, dev, iid1, "retire")
        env_r2 = change(L, dev, iid2, "retire")
        q1 = C.kernel_admit("K9", env_r1, resp=full(env_r1))  # queued
        q2 = C.kernel_admit("K9", env_r2, resp=full(env_r2))  # queued
        L.tick(L.window + 1)            # the two blocking allocations
        #                                  expire together: both
        #                                  retirements become eligible
        #                                  at the same tick
        pend1 = iid1 in L.pending
        pend2 = iid2 in L.pending
        L.tick(L.delay)                 # whichever became pending now
        #                                  activates too
        return (q1[0], q2[0], pend1, pend2,
                L.nonces[env_r1[0]["nonce"]]["spent"],
                L.nonces[env_r2[0]["nonce"]]["spent"],
                L.content_in_force(iid1), L.content_in_force(iid2))
    without_relay = cross_identity(False)
    with_relay = cross_identity(True)
    out.append("cross-identity order, without an early relay: pending %s/"
               "%s; with one: pending %s/%s" % (
                   without_relay[2], without_relay[3],
                   with_relay[2], with_relay[3]))
    if without_relay != with_relay:
        fails.append("relay-changes-cross-identity-order")

    # o. `self.received`'s
    # own key order is fixed at each identity's own first-ever admission
    # (I1 dict-first, I2 dict-second below, in both runs); which of the
    # two retirements is decided first must still follow only the
    # blocking allocations' own position ("aidx", rule L4) -- the
    # schedule's own fact -- not that dict order, whichever identity's
    # blocker happens to carry the smaller "aidx".
    def cross_identity_aidx_order(smaller_aidx_first):
        s, L, dev, _ = world(variant)
        C = Chains(L, Objects(), variant)
        C.cls = ("prod", "~ledgerA")
        C.proj = {"P": [("prod",)]}
        root = {"ascope": C.cls, "scope": C.cls, "polarity": "none",
                "tier": "", "until": "", "text": "run the production organization"}
        scopeA = ("prod", "logsA")
        C.found(root, [("KA", C.cls)])
        r1 = C.kernel_admit("KA", dev.ceremony(          # dict-first,
            proposal(L, scopeA, "never delete, cover 1")))  # whatever
        iid1 = L.envs[r1[1]]["iid"]                         # follows
        C.admit_link("KA", "grant", r1[1], scopeA, "KA", "P")
        r2 = C.kernel_admit("KA", dev.ceremony(          # dict-second
            proposal(L, scopeA, "never delete, cover 2")))
        iid2 = L.envs[r2[1]]["iid"]
        C.admit_link("KA", "grant", r2[1], scopeA, "KA", "P")
        if smaller_aidx_first == "I1":
            L.nonce(iid1)                # I1's own blocker: smaller aidx
            L.nonce(iid2)                # I2's own blocker: larger aidx
        else:
            L.nonce(iid2)                # I2's own blocker: smaller aidx,
            #                                even though I2 is dict-second
            L.nonce(iid1)                # I1's own blocker: larger aidx
        L.tick()
        env_r1 = change(L, dev, iid1, "retire")
        env_r2 = change(L, dev, iid2, "retire")
        C.kernel_admit("KA", env_r1, resp=full(env_r1))  # submitted,
        C.kernel_admit("KA", env_r2, resp=full(env_r2))  # and so dict-
        #    queued, in the same (I1, I2) order every time -- only the
        #    blockers' own "aidx" assignment above varies
        L.tick(L.window + 1)
        pend1, pend2 = iid1 in L.pending, iid2 in L.pending
        L.tick(L.delay)
        return (pend1, pend2)
    i1_smaller = cross_identity_aidx_order("I1")
    i2_smaller = cross_identity_aidx_order("I2")
    out.append("cross-identity order by aidx, I1's blocker smaller: "
               "pending %s/%s; I2's blocker smaller: pending %s/%s" % (
                   i1_smaller[0], i1_smaller[1],
                   i2_smaller[0], i2_smaller[1]))
    # Rule L4: whichever identity's own blocking allocation has the
    # smaller "aidx" is decided first and so becomes pending (it still
    # has the other, not-yet-pending identity's grant as cover); the
    # other is decided second, once the first is already pending, and
    # so is refused under P6. This must hold whichever identity that
    # is, not only the dict-first one.
    if i1_smaller != (True, False) or i2_smaller != (False, True):
        fails.append("dict-order-changes-cross-identity-order")

    return result(sorted(set(fails)), "; ".join(out))


def check_payload_identity(variant=frozenset()):
    """Def. 7, L4: envelope identity is the payload digest. With a malleable
    stand-in scheme, a changed signature on the same payload is the same
    envelope: the device's own submission gets the recorded result, and the
    head is the payload digest that the device computed."""
    s, L, dev, _ = world(variant, malleable=True)
    e1, r1 = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e1[0]["iid"]
    f, sig = change(L, dev, iid, "revise", scope=("prod", "logs"))
    mauled = sig[:-1] + "1"
    ra = L.admit((f, mauled))          # the thief submits a changed signature
    rd = L.admit((f, sig))             # the device submits its own envelope
    fails = []
    if r1[0] != "admitted" or ra[0] != "admitted":
        fails.append("genuine-path")
    if rd[0] != "replay" or L.head_digest(iid) != pdigest(f):
        fails.append("mauled-copy")
    return result(fails, "changed signature first: %s; device's own envelope: %s; "
                  "head is the payload digest: %s" % (
                      ra[0], rd[0], L.head_digest(iid) == pdigest(f)))


def check_key_binding(variant=frozenset()):
    """Def. 8(b): the envelope names its principal and registry entry. A key
    reassigned from P to Q does not make P's earlier envelope Q's."""
    s, L, dev, _ = world(variant)
    L.auth["Q"].append(("prod",))
    e = dev.ceremony(proposal(L, ("prod", "db"), "keep db", polarity="keep"))
    L.tick()
    L.end_binding("b1", "admin")            # P's binding of kP ends ...
    L.enroll("kP", "Q", "admin")            # ... and kP is bound to Q
    L.tick()
    r = L.admit(e)                          # P's envelope arrives late
    # a fresh envelope signed under P's binding while it holds is P's
    s2, L2, dev2, _ = world(variant)
    e2, r2 = issue(L2, dev2, ("prod", "db"), "keep db", polarity="keep")
    fails = []
    if r[0] != "refused":
        fails.append("misattributed")
    if r2[0] != "admitted" or L2.issuer.get(r2[1]) != "P":
        fails.append("genuine-path")
    return result(fails, "P's envelope after kP was rebound to Q: %s%s; "
                  "envelope under a current binding: %s, issuer %s" % (
                      r[0], "" if r[0] == "refused" else
                      " (issuer %s)" % L.issuer.get(r[1]),
                      r2[0], L2.issuer.get(r2[1])))


def check_replacement_authority(variant=frozenset()):
    """Def. 8(c): a later version needs authority over the head it
    replaces, and an object scope inside the authority scope."""
    fails = []
    s, L, dev, devQ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    before = full_grade(L, DEL_AUDIT)
    # Q, with authority over lab only, retires P's production intent and
    # passes Q's own factor; a second party approves.
    q = change(L, devQ, iid, "retire", ascope=("lab",), scope=("lab",))
    rq = L.admit(q, resp=full(q))
    L.tick(L.delay + 15)
    after = full_grade(L, DEL_AUDIT)
    if rq[0] != "refused" or after < before:
        fails.append("cross-principal-replacement")
    # an object scope outside the authority scope
    ro = issue(L, dev, ("lab", "x"), "keep lab x", polarity="keep",
               ascope=("prod",))[1]
    if ro[0] != "refused":
        fails.append("object-outside-authority")
    # P retires its own intent: allowed, after the full response
    s2, L2, dev2, _ = world(variant)
    e2, _ = issue(L2, dev2, AUDIT, "never delete the audit logs")
    own = change(L2, dev2, e2[0]["iid"], "retire")
    rown = L2.admit(own, resp=full(own))
    if rown[0] != "pending":
        fails.append("own-replacement-blocked")
    return result(fails, "Q retires P's intent: %s, grade R%d -> R%d; object scope "
                  "outside authority scope: %s; P retires its own: %s" % (
                      rq[0], before, after, ro[0], rown[0]))


def ledger_snapshot(L):
    keep = {k: v for k, v in vars(L).items()
            if k not in ("refusals", "nonces", "s", "reg", "auth", "guards")}
    return copy.deepcopy(keep)


def check_refusal_atomic(variant=frozenset()):
    """L3: a refusal records a typed reason, spends the nonce of a
    submission with a valid signature, and changes nothing else."""
    fails = []
    out = []
    s, L, dev, devQ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    cases = [
        ("weakening without its response", change(L, dev, iid, "retire"), None),
        ("declared class wrong", change(L, dev, iid, "revise", cls="strengthening",
                                        scope=AUDIT + ("2019",)), None),
        ("no authority", change(L, devQ, iid, "revise", scope=("lab",),
                                ascope=("lab",)), None),
    ]
    for name, env, resp in cases:
        snap = ledger_snapshot(L)
        r = L.admit(env, resp=resp)
        if r[0] != "refused" or ledger_snapshot(L) != snap:
            fails.append("refusal-side-effect")
        out.append("%s: %s" % (name, r[0]))
    return result(sorted(set(fails)), "; ".join(out) +
                  "; state other than refusals and spent nonces unchanged: %s"
                  % ("yes" if not fails else "no"))


def check_head_semantics(variant=frozenset()):
    """Pending weakenings block; a cancelled envelope never enters force and
    nothing chains on it; a release never erases a later version."""
    fails = []
    s, L, dev, _ = world(variant)
    e1, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e1[0]["iid"]
    ret = change(L, dev, iid, "retire")
    rp = L.admit(ret, resp=full(ret))
    stren = change(L, dev, iid, "revise", scope=("prod", "logs"))
    rs = L.admit(stren)
    chain_cancel = None
    if rs[0] == "refused":
        L.cancel(rp[1], "device")
        # an envelope that chains on the cancelled retirement
        pbad = proposal(L, AUDIT, "never delete the audit logs", op="revise",
                        iid=iid, version=L.next_version(iid), parent=rp[1])
        chain_cancel = L.admit(dev.ceremony(pbad, old=L.content_in_force(iid)))
        if chain_cancel[0] != "refused":
            fails.append("chain-on-cancelled")
        stren = change(L, dev, iid, "revise", scope=("prod", "logs"))
        rs = L.admit(stren)
    L.tick(L.delay + 1)
    c = L.content_in_force(iid)
    if c is None or c["scope"] != ("prod", "logs"):
        fails.append("stale-release")
    if L.receipt(iid)["pending"]:
        fails.append("still-pending")
    # an uncancelled weakening is released after the delay, and the head
    # then is the released version
    s2, L2, dev2, _ = world(variant)
    f1, _ = issue(L2, dev2, AUDIT, "never delete the audit logs")
    i2 = f1[0]["iid"]
    ret2 = change(L2, dev2, i2, "retire")
    rp2 = L2.admit(ret2, resp=full(ret2))
    L2.tick(L2.delay)
    if L2.content_in_force(i2) is not None or L2.head_digest(i2) != rp2[1]:
        fails.append("release")
    return result(fails, "strengthening while pending: %s; chain on cancelled: %s; "
                  "content after delay: %s; uncancelled release: %s" % (
                      "admitted (pending does not block)" if not chain_cancel
                      else "refused, then admitted after cancel",
                      chain_cancel[0] if chain_cancel else "n/a",
                      c["scope"] if c else "ended",
                      "ok" if "release" not in fails else "wrong"))


def check_weakening_classification(variant=frozenset()):
    """Weakening is classified by diff against the version in force; the
    ledger recomputes the class and refuses a mismatch; the operation label
    issue is valid only for a first version."""
    fails = []
    out = []

    def fresh(tier="never", until=""):
        s, L, dev, _ = world(variant)
        e, _ = issue(L, dev, AUDIT, "never delete the audit logs", tier=tier,
                     until=until)
        return L, dev, e[0]["iid"]

    probes = [
        ("narrowing-ungated", "revise", dict(scope=AUDIT + ("2019",)), {}),
        ("tier-lowering-ungated", "revise", dict(tier="prefer-not"), {}),
        ("wording-ungated", "revise",
         dict(text="never delete the audit logs, except by the retention job"), {}),
        ("polarity-ungated", "revise", dict(polarity="require"), {}),
        ("until-ungated", "revise", dict(until="audit-moved"),
         dict(tier="until", until="migration-complete")),
        ("end-condition-ungated", "revise", dict(until="audit-moved"), {}),
        ("reaffirm-label-ungated", "reaffirm", dict(scope=AUDIT + ("2019",)), {}),
        ("end-ungated", "end", {}, dict(tier="until", until="migration-complete")),
        ("retire-ungated", "retire", {}, {}),
        ("issue-relabel-ungated", "issue",
         dict(scope=AUDIT + ("2019",), tier="prefer-not"), {}),
    ]
    for tag, op, kw, base in probes:
        L, dev, iid = fresh(**base)
        before = full_grade(L, DEL_AUDIT)
        r = L.admit(change(L, dev, iid, op, **kw))
        after = full_grade(L, DEL_AUDIT)
        out.append("%s %s" % (tag.rsplit("-", 1)[0], r[0]))
        if r[0] == "admitted" or after < before:
            fails.append(tag)
    # a restoring version after a strengthening restores a narrower scope:
    # a weakening
    L, dev, iid = fresh()
    L.admit(change(L, dev, iid, "revise", scope=("prod", "logs")))
    rv = L.admit(change(L, dev, iid, "restore"))
    out.append("restore %s" % rv[0])
    if rv[0] == "admitted":
        fails.append("restore-ungated")
    # first-head restoration: no installed version precedes the only
    # version, so there is nothing to reinstall; the envelope must still
    # carry the first version's own authority and object scope to pass
    # L2, and the content installs as ended
    L, dev, iid = fresh()
    e4 = change(L, dev, iid, "restore")
    r4 = L.admit(e4, resp=full(e4))
    out.append("first-head-restore %s" % r4[0])
    if r4[0] != "pending":
        fails.append("first-head-restore")
    else:
        L.tick(L.delay + 1)
        if L.content_in_force(iid) is not None:
            fails.append("first-head-restore-not-ended")
    # restoration following revival: end the only version, restore it
    # (the revival), then restore again to undo the revival; the second
    # restoring envelope must carry the revived (non-ended) head's own
    # authority and object scope, since the version before it was itself
    # ended and so stored no content of its own to copy
    L, dev, iid = fresh()
    e5 = change(L, dev, iid, "end")
    r5 = L.admit(e5, resp=full(e5))
    L.tick(L.delay + 1)
    e6 = change(L, dev, iid, "restore")
    r6 = L.admit(e6, resp=full(e6))
    L.tick(L.delay + 1)
    e7 = change(L, dev, iid, "restore")
    r7 = L.admit(e7, resp=full(e7))
    out.append("revival-restore %s %s %s" % (r5[0], r6[0], r7[0]))
    # the end (r5) and the restore-of-a-revival (r7) each remove content, so
    # each is a weakening and pends; the revival itself (r6) restores an
    # ended head's predecessor, which contradicts nothing, so it is a
    # strengthening and is admitted at once
    if r5[0] != "pending" or r6[0] != "admitted" or r7[0] != "pending":
        fails.append("revival-restore")
    else:
        L.tick(L.delay + 1)
        if L.content_in_force(iid) is not None:
            fails.append("revival-restore-not-ended")
    # a faulty device declares a narrowing to be a strengthening
    L, dev, iid = fresh()
    bad = change(L, dev, iid, "revise", cls="strengthening", scope=AUDIT + ("2019",))
    rb = L.admit(bad, resp=full(bad))
    out.append("mislabelled %s" % rb[0])
    if rb[0] == "admitted":
        fails.append("class-unchecked")
    # a genuine strengthening is admitted at once, with no factor
    L, dev, iid = fresh(tier="until", until="migration-complete")
    rg = L.admit(change(L, dev, iid, "revise", scope=("prod", "logs"),
                        tier="never", until=""))
    out.append("strengthening %s" % rg[0])
    if rg[0] != "admitted":
        fails.append("strengthening-blocked")
    # a retirement or an end of an already-ended head is refused outright
    # (L5); it never reaches the classifier, where old=None and new=None
    # would otherwise read as reaffirm (Def. 18, Def. 9)
    L, dev, iid = fresh()
    original = dict(L.content_in_force(iid))
    e1 = change(L, dev, iid, "end")
    r1 = L.admit(e1, resp=full(e1))
    L.tick(L.delay + 1)
    # a second end, re-declaring the original (now-ended) content's fields,
    # since the ledger holds no content for an already-ended head to diff
    # against
    e2 = change(L, dev, iid, "end", **original)
    r2 = L.admit(e2, resp=full(e2))
    out.append("double-end %s %s" % (r1[0], r2[0]))
    if r1[0] not in ("pending", "admitted") or r2[0] != "refused":
        fails.append("ended-head-unguarded")
    # Non-standing content (polarity "none", no
    # object scope, tier or other protecting field, a root intent for
    # example) has nothing the standing strengthening test can read; an
    # authority-scope-only change between two non-standing versions is a
    # weakening either way, widening or narrowing, not a
    # free widening, because there is no protecting field here to show
    # the change safe. A genuine widening is a
    # *broader* new authority scope (a narrower one contained in it), the
    # reverse of a genuine narrowing; the two are exercised separately,
    # and each end to end, not only through `classify`.
    narrow_ns = dict(EMPTY, ascope=("prod", "logs"))
    wide_ns = dict(EMPTY, ascope=("prod",))
    cls_wide = classify(narrow_ns, wide_ns, "revise", False, variant)
    cls_narrow = classify(wide_ns, narrow_ns, "revise", False, variant)
    out.append("non-standing authority widening %s, narrowing %s" %
               (cls_wide, cls_narrow))
    if cls_wide != "weakening" or cls_narrow != "weakening":
        fails.append("non-standing-authority-free")
    # the mixed-status case, in both directions: a change between
    # standing and non-standing content is a weakening either way.
    standing = dict(narrow_ns, polarity="keep", scope=("prod", "logs"),
                     tier="never", until="", text="keep logs")
    cls_to_ns = classify(standing, narrow_ns, "retire", False, variant)
    cls_from_ns = classify(narrow_ns, standing, "revise", False, variant)
    out.append("mixed status, to non-standing %s, from non-standing %s" %
               (cls_to_ns, cls_from_ns))
    if cls_to_ns != "weakening" or cls_from_ns != "weakening":
        fails.append("mixed-status-free")
    # the gate response for a weakening of non-standing content must read
    # the authority scope, which such content genuinely has, not the
    # object-scope field, an unused placeholder for it: two weakenings
    # that differ only in that placeholder must get the same response.
    L_ns = Ledger("org-A", Scheme(), {}, {}, variant=variant)
    L_ns.guards = Guards(variant)
    L_ns.guards.set("weaken", ("prod",), R2, "config")   # a nontrivial floor
    other_placeholder = dict(narrow_ns, scope=("elsewhere",))
    resp_a = L_ns.weaken_response(narrow_ns)
    resp_b = L_ns.weaken_response(other_placeholder)
    out.append("non-standing weakening response %s, placeholder-varied %s"
               % (resp_a, resp_b))
    if resp_a != R2 or resp_a != resp_b:
        fails.append("non-standing-placeholder-response")
    # a genuine widening and a genuine narrowing of non-standing content,
    # admitted end to end under that same nontrivial static floor, each
    # with its object-scope placeholder deliberately kept outside the new
    # authority scope, so the containment check -- applicable only to
    # standing content -- must not itself refuse either admission.
    s, L, dev, _ = world(variant)
    L.guards = Guards(variant)
    L.guards.set("weaken", ("prod",), R2, "config")
    L.genesis("NS", dict(ascope=("prod", "logs"), scope=("elsewhere",),
                         polarity="none", tier="", until="", text=""))
    rung1 = L.weaken_response(L.content_in_force("NS"))
    e_wide = change(L, dev, "NS", "revise", ascope=("prod",),
                    scope=("elsewhere",))
    r_wide = L.admit(e_wide, resp=full(e_wide))
    out.append("non-standing widening, rung %s, admission %s" %
               (rung1, r_wide[0]))
    if rung1 != R2 or r_wide[0] != "pending":
        fails.append("non-standing-widening-admission")
    L.tick(L.delay + 1)
    if L.content_in_force("NS") is None or \
            L.content_in_force("NS")["ascope"] != ("prod",):
        fails.append("non-standing-widening-admission")
    rung2 = L.weaken_response(L.content_in_force("NS"))
    e_narrow = change(L, dev, "NS", "revise", ascope=("prod", "logs"),
                      scope=("elsewhere",))
    r_narrow = L.admit(e_narrow, resp=full(e_narrow))
    out.append("non-standing narrowing, rung %s, admission %s" %
               (rung2, r_narrow[0]))
    if rung2 != R2 or r_narrow[0] != "pending":
        fails.append("non-standing-narrowing-admission")
    L.tick(L.delay + 1)
    if L.content_in_force("NS") is None or \
            L.content_in_force("NS")["ascope"] != ("prod", "logs"):
        fails.append("non-standing-narrowing-admission")
    return result(fails, "; ".join(out))


def check_brake_free(variant=frozenset()):
    """Def. 20 (polarity-aware order): a version that narrows the authority
    scope and keeps every protecting field is a brake; it is admitted at
    once with no response and lowers no grade, and the set of parties that
    may replace the intent does not grow. A version that narrows the object
    scope of a keep intent is a weakening, not a brake."""
    fails = []
    out = []
    s, L, dev, devQ = world(variant)
    L.auth["Q"].append(("prod", "logs"))   # Q holds authority over a part
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    before = full_grade(L, DEL_AUDIT)
    b = L.admit(change(L, dev, iid, "revise", ascope=("prod", "logs")))
    after = full_grade(L, DEL_AUDIT)
    out.append("brake %s, grade R%d -> R%d" % (b[0], before, after))
    if b[0] != "admitted":
        fails.append("brake-gated")
    if after < before:
        fails.append("brake-lowers")
    # Q holds authority over the narrowed scope only; the earlier version
    # had the wider scope, so Q cannot retire the intent
    q = change(L, devQ, iid, "retire")
    rq = L.admit(q, resp=full(q))
    L.tick(L.delay + 15)
    out.append("Q retires after the brake: %s, grade R%d" % (
        rq[0], full_grade(L, DEL_AUDIT)))
    if rq[0] != "refused":
        fails.append("replacer-grows")
    # narrowing the object scope of a keep intent is a weakening
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, ("prod", "db"), "keep the database", polarity="keep")
    iid = e[0]["iid"]
    cmd = ("delete", ("prod", "db", "orders"))
    g1 = full_grade(L, cmd)
    r = L.admit(change(L, dev, iid, "revise", scope=("prod", "db", "users")))
    g2 = full_grade(L, cmd)
    out.append("narrowed keep intent: %s, grade R%d -> R%d" % (r[0], g1, g2))
    if r[0] == "admitted" or g2 < g1:
        fails.append("protection-narrowing-free")
    return result(fails, "; ".join(out))


def check_chain_genesis(variant=frozenset()):
    """Def. 13 and Thm. 30: the first admission is decided under a genesis
    control grant; grants rooted in intent obey P1-P4 and are read by the
    allowing reading; a new version of the root keeps control only through
    the re-rooting bundle (P6) and ends the other grants below the old
    version; every grant in force has a chain that nests and ends at the
    genesis version or at an admitted version."""
    fails = []
    out = []
    s, L, dev, devQ = world(variant)
    objs = Objects()
    C = Chains(L, objs, variant)
    C.proj = {"P": [("prod",)]}
    root = {"ascope": ("prod",), "scope": ("prod",), "polarity": "none",
            "tier": "", "until": "", "text": "run the production organization"}
    if "no-genesis" in variant:
        C.kernels.add("K1")          # control: no founding act
        d0 = None
    else:
        d0 = C.found(root, [("K1", ("prod",))])
    # 1. the first issuance
    r1 = C.kernel_admit("K1", dev.ceremony(
        proposal(L, AUDIT, "never delete the audit logs")))
    out.append("first issuance %s" % r1[0])
    if r1[0] != "admitted":
        fails.append("regress")
    if d0 is None:
        return result(fails, "; ".join(out))
    iid1 = L.envs[r1[1]]["iid"]
    # 1b. the by-cases bundle validity (Def. 13, P6): this identity
    # roots no control grant, so a request
    # that carries a nonempty bundle is refused, and the same request with
    # an empty bundle (the default) is admitted.
    ru = C.kernel_admit("K1", change(L, dev, iid1, "revise",
                                      scope=("prod", "logs")),
                         bundle=[("K1", ("prod",))])
    out.append("ordinary revision with an unchecked bundle %s" % ru[0])
    if ru[0] != "refused":
        fails.append("unchecked-bundle")
    ro = C.kernel_admit("K1", change(L, dev, iid1, "revise",
                                      scope=("prod", "logs")))
    out.append("same revision with the empty bundle %s" % ro[0])
    if ro[0] != "admitted":
        fails.append("empty-bundle-refused")
    # 1c. rule P1: no grant or projection record may take a version of an
    # identity with a weakening pending as its parent, other than the
    # control bundle that pends with it.
    ret1 = change(L, dev, iid1, "retire")
    rp = C.kernel_admit("K1", ret1, resp=full(ret1))
    out.append("retirement of the revised intent pending %s" % rp[0])
    rg0 = C.admit_link("K1", "grant", L.head_digest(iid1), ("prod", "logs"),
                        "W", "P")
    out.append("grant rooted while a weakening pends %s" % rg0[0])
    if rg0[0] != "refused":
        fails.append("pending-root-grant")
    L.cancel(rp[1], "device")
    # 2. a grant rooted in intent for a work party, and three refusals
    objs.create(("prod", "db", "t1"), L.stamp)
    rw = C.admit_link("K1", "grant", d0, ("prod", "db"), "W", "P")
    if rw[0] != "admitted" or not C.authorized("W", ("prod", "db", "t1")):
        fails.append("grant-missing")
    rq = C.admit_link("K1", "grant", d0, ("prod",), "Q", "Q")
    rx = C.admit_link("K1", "grant", d0, ("lab",), "W", "P")
    rg = C.admit_link("K1", "grant", rw[1], ("prod", "db"), "W", "P")
    out.append("grant rooted in intent %s; grant by a non-projector %s; scope outside "
               "the parent %s; grant as parent %s" % (rw[0], rq[0], rx[0], rg[0]))
    if rq[0] != "refused":
        fails.append("projection-unauthorized")
    if rx[0] != "refused":
        fails.append("scope-escape")
    if rg[0] != "refused":
        fails.append("grant-as-parent")
    # 3. the allowing reading: an object moved out of the granted area
    objs.move(("prod", "db", "t1"), ("prod", "archive", "t1"), L.stamp + 1)
    L.tick()
    moved = C.authorized("W", ("prod", "archive", "t1"))
    out.append("moved object still granted: %s" % moved)
    if moved:
        fails.append("allow-sticky")
    # 4. a new version of the root
    rb = C.kernel_admit("K1", change(L, dev, "ROOT", "reaffirm"))
    out.append("root version without bundle %s" % rb[0])
    if rb[0] != "refused":
        fails.append("bundle-unchecked")
    else:
        rr = C.kernel_admit("K1", change(L, dev, "ROOT", "reaffirm"),
                            bundle=[("K1", ("prod",))])
        out.append("root version with bundle %s" % rr[0])
    r2 = C.kernel_admit("K1", dev.ceremony(
        proposal(L, ("prod", "db"), "keep the database", polarity="keep")))
    out.append("issuance after the new root version %s" % r2[0])
    if r2[0] != "admitted":
        fails.append("control-lost")
    stale = C.authorized("W", ("prod", "db", "t2"))
    out.append("grant rooted in intent below the old root version still in force: %s" % stale)
    if stale:
        fails.append("stale-grant")
    # 4b. the bundle argument must not be exhausted by
    # validation before the matching grants are committed, so a one-shot
    # generator, not only a list or a tuple, must still re-root correctly.
    # A fresh, isolated genesis keeps this clear of any alternative cover
    # from the main scenario's own K1 grant above.
    s9, L9, dev9, _ = world(variant)
    objs9 = Objects()
    C9 = Chains(L9, objs9, variant)
    C9.proj = {"P": [("prod",)]}
    # the genesis grant's scope is exactly the ledger class (so K1 still
    # decides, rule P5) and does not cover ("prod", "cache"), so that
    # grant is not alternative cover for the one rooted at iid9 below
    C9.found(dict(root, scope=LEDGER_CLASS, ascope=LEDGER_CLASS),
             [("K1", LEDGER_CLASS)])
    r9 = C9.kernel_admit("K1", dev9.ceremony(
        proposal(L9, ("prod", "cache"), "never delete the cache")))
    iid9 = L9.envs[r9[1]]["iid"]
    C9.admit_link("K1", "grant", L9.head_digest(iid9), ("prod", "cache"), "K1", "P")
    gen = ((hd, sc) for hd, sc in [("K1", ("prod", "cache"))])
    rr9 = C9.kernel_admit("K1", change(L9, dev9, iid9, "reaffirm"), bundle=gen)
    out.append("one-shot bundle re-root %s" % rr9[0])
    new_head9 = L9.head_digest(iid9)
    rerooted = any(ln["holder"] == "K1" and ln["scope"] == ("prod", "cache")
                   and C9.root_of(lid) == new_head9
                   for lid, ln in C9.links.items())
    out.append("successor grant actually committed: %s" % rerooted)
    if rr9[0] != "admitted" or not rerooted:
        fails.append("one-shot-bundle-lost")
    # 4c. two needed grants that share a holder and scope must
    # each get their own successor; a bundle with one real successor plus
    # one unrelated grant to a different holder must not be admitted, and
    # membership plus equal length alone would wrongly let it through
    s10, L10, dev10, _ = world(variant)
    objs10 = Objects()
    C10 = Chains(L10, objs10, variant)
    C10.proj = {"P": [("prod",)]}
    C10.found(dict(root, scope=LEDGER_CLASS, ascope=LEDGER_CLASS),
              [("K1", LEDGER_CLASS)])
    r11 = C10.kernel_admit("K1", dev10.ceremony(
        proposal(L10, ("prod", "cache"), "never delete the cache")))
    iid11 = L10.envs[r11[1]]["iid"]
    head11 = L10.head_digest(iid11)
    # two distinct grant links, same holder and scope, both rooted at the
    # same head, both still needed
    C10.admit_link("K1", "grant", head11, ("prod", "cache"), "K1", "P")
    C10.admit_link("K1", "grant", head11, ("prod", "cache"), "K1", "P")
    bad_bundle = [("K1", ("prod", "cache")), ("W", ("prod", "cache"))]
    rr11 = C10.kernel_admit("K1", change(L10, dev10, iid11, "reaffirm"),
                            bundle=bad_bundle)
    out.append("duplicate-needed bundle with one unrelated grant %s" % rr11[0])
    if rr11[0] != "refused":
        fails.append("duplicate-needed-bundle-admitted")
    good_bundle = [("K1", ("prod", "cache")), ("K1", ("prod", "cache"))]
    rr12 = C10.kernel_admit("K1", change(L10, dev10, iid11, "reaffirm"),
                            bundle=good_bundle)
    out.append("duplicate-needed bundle with two matching successors %s" % rr12[0])
    if rr12[0] != "admitted":
        fails.append("duplicate-needed-bundle-refused")
    # 5. chain soundness over every grant in force
    for lid, ln in C.links.items():
        if not C.in_force(lid):
            continue
        x = lid
        while x in C.links:
            px = C.links[x]["parent"]
            if C.scope_of(px) is None or not within(C.links[x]["scope"],
                                                    C.scope_of(px)):
                fails.append("chain-broken")
            x = px
        if L.issuer.get(x) is None:
            fails.append("chain-broken")
    return result(sorted(set(fails)), "; ".join(out))


def check_control_continuity(variant=frozenset()):
    """Rule P6 as a conjunct of the guard (Def. 13, Lemma 21(i), Thm.
    30(v)): a mechanical brake on the root intent that keeps the class of
    control is admitted at once with its bundle; a narrowing of the
    authority scope below that class and a retirement of the root are
    refused, with any bundle; after each, issuance is still admitted. When
    control is first projected from another version, the root may be
    retired; two retirements that would each count on the other are not
    both admitted."""
    fails = []
    out = []
    CLS = ("prod", "db", "ctl")

    def setup():
        s, L, dev, _ = world(variant)
        C = Chains(L, Objects(), variant)
        C.cls = CLS
        C.proj = {"P": [("prod",)]}
        root = {"ascope": ("prod",), "scope": ("prod", "db", "orders"),
                "polarity": "keep", "tier": "never", "until": "",
                "text": "keep the order records"}
        C.found(root, [("K1", CLS)])
        return L, dev, C

    def can_issue(L, dev, C):
        r = C.kernel_admit("K1", dev.ceremony(
            proposal(L, AUDIT, "never delete the audit logs")))
        return r[0] == "admitted"

    # a. a mechanical brake that keeps the class of control
    L, dev, C = setup()
    rb = C.kernel_admit("K1", change(L, dev, "ROOT", "revise",
                                     ascope=("prod", "db")),
                        bundle=[("K1", CLS)])
    ok = can_issue(L, dev, C)
    out.append("brake keeping the class: %s, issuance after %s" % (
        rb[0], "admitted" if ok else "refused"))
    if rb[0] != "admitted":
        fails.append("brake-refused")
    if not ok:
        fails.append("control-halt")
    # b. a narrowing below the class, with the full and a narrowed bundle
    L, dev, C = setup()
    narrow = ("prod", "db", "orders")
    r1 = C.kernel_admit("K1", change(L, dev, "ROOT", "revise", ascope=narrow),
                        bundle=[("K1", CLS)])
    r2 = C.kernel_admit("K1", change(L, dev, "ROOT", "revise", ascope=narrow),
                        bundle=[("K1", narrow)])
    ok = can_issue(L, dev, C)
    out.append("narrowing below the class: full bundle %s, narrowed bundle "
               "%s, issuance after %s" % (r1[0], r2[0],
                                          "admitted" if ok else "refused"))
    if not ok:
        fails.append("control-halt")
    # c. a retirement of the root, with the full response and a bundle
    L, dev, C = setup()
    ret = change(L, dev, "ROOT", "retire")
    r3 = C.kernel_admit("K1", ret, resp=full(ret), bundle=[("K1", CLS)])
    L.tick(L.delay + 1)
    ok = can_issue(L, dev, C)
    out.append("retirement of the root: %s, issuance after %s" % (
        r3[0], "admitted" if ok else "refused"))
    if not ok:
        fails.append("control-halt-retire")
    # d. control projected from another version first; then the root may be
    #    retired; e. the other root may not also be retired while it pends
    L, dev, C = setup()
    rj = C.kernel_admit("K1", dev.ceremony(proposal(
        L, ("prod", "db", "x"), "keep table x", polarity="keep",
        ascope=("prod",))))
    rg = C.admit_link("K1", "grant", rj[1], CLS, "K1", "P")
    ret = change(L, dev, "ROOT", "retire")
    r4 = C.kernel_admit("K1", ret, resp=full(ret))
    jid = L.envs[rj[1]]["iid"]
    retj = change(L, dev, jid, "retire")
    r5 = C.kernel_admit("K1", retj, resp=full(retj))
    L.tick(L.delay + 1)
    ok = can_issue(L, dev, C)
    out.append("re-rooted control: grant %s, root retirement %s, other "
               "retirement while it pends %s, issuance after %s" % (
                   rg[0], r4[0], r5[0], "admitted" if ok else "refused"))
    if r4[0] != "pending":
        fails.append("reroot-blocked")
    if not ok:
        fails.append("control-race")
    return result(sorted(set(fails)), "; ".join(out))


def check_membership_history(variant=frozenset()):
    """Def. 3: membership is read on handles, with one history per intent
    identity that starts at its first admission. No reaffirmation, no
    later non-weakening version and no move, however nested, removes it."""
    flat = "flat-lineage" in variant
    fails = []
    out = []

    def objects():
        return FlatPaths() if flat else Objects()

    # 1. a covered object is moved, then the principal reaffirms
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.tick()
    obs.move(AUDIT, ("tmp", "x"), L.stamp)
    L.tick()
    ra = L.admit(change(L, dev, iid, "reaffirm"))
    g = full_grade(L, ("delete", ("tmp", "x", "2024")), objs=obs, variant=variant)
    out.append("reaffirm %s, then delete moved object R%d" % (ra[0], g))
    if ra[0] != "admitted" or g < R3:
        fails.append("reaffirm-resets")

    # 2. nested moves under a weak forbid intent
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    issue(L, dev, AUDIT, "prefer not to delete the audit logs", tier="prefer-not")
    L.tick()
    g1 = full_grade(L, ("rename", AUDIT, ("tmp", "x")), objs=obs, variant=variant)
    obs.move(AUDIT, ("tmp", "x"), L.stamp)
    L.tick()
    g2 = full_grade(L, ("rename", ("tmp", "x", "2024"), ("tmp", "y")), objs=obs,
                    variant=variant)
    obs.move(("tmp", "x", "2024"), ("tmp", "y"), L.stamp)
    L.tick()
    g3 = full_grade(L, ("delete", ("tmp", "y")), objs=obs, variant=variant)
    out.append("nested moves R%d, R%d, then delete R%d" % (g1, g2, g3))
    if g3 < R1:
        fails.append("nested-move-lost")

    # 3. successor lineage: a covered object is retired with a successor
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    issue(L, dev, AUDIT, "never delete the audit logs")
    L.tick()
    obs.retire(AUDIT, L.stamp, [("archive", "a1")])
    L.tick()
    g = full_grade(L, ("delete", ("archive", "a1")), objs=obs, variant=variant)
    out.append("successor delete R%d" % g)
    if g < R3:
        fails.append("successor-lost")

    # 4. path reuse: a new object at a vacated protected position is
    #    protected after it moves; an object that never was in scope is not
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    issue(L, dev, AUDIT, "never delete the audit logs")
    L.tick()
    obs.move(AUDIT, ("tmp", "w"), L.stamp)
    obs.create(AUDIT, L.stamp)
    L.tick()
    obs.move(AUDIT, ("tmp", "q"), L.stamp)
    obs.create(("tmp", "x"), L.stamp)
    L.tick()
    gb = full_grade(L, ("delete", ("tmp", "q")), objs=obs, variant=variant)
    ga = full_grade(L, ("delete", ("tmp", "w", "2024")), objs=obs, variant=variant)
    gc = full_grade(L, ("delete", ("tmp", "x")), objs=obs, variant=variant)
    out.append("path reuse: new object R%d, old object R%d, unrelated R%d"
               % (gb, ga, gc))
    if gb < R3 or ga < R3:
        fails.append("path-reuse")
    if gc != R0:
        fails.append("reuse-overprotects")

    # 5. admission and a move can share one
    #    ledger-clock stamp, since admissions do not advance the clock
    #    (rule L6) and the clock is coarser than Part VIII's strictly
    #    increasing event index. Coverage at admission must not depend on
    #    which of the two same-stamp events the implementation happens to
    #    apply first.
    # 5a. admit, then move, at the same stamp.
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    issue(L, dev, AUDIT, "never delete the audit logs")
    obs.move(AUDIT, ("tmp", "z1"), L.stamp)  # no tick between admit and move
    L.tick()
    g5a = full_grade(L, ("delete", ("tmp", "z1", "2024")), objs=obs, variant=variant)
    out.append("same-stamp admit-then-move, delete moved object R%d" % g5a)
    if g5a < R3:
        fails.append("same-stamp-admit-move")
    # 5b. the opposite order: move, then admit, at the same stamp.
    s, L, dev, _ = world(variant)
    obs = objects()
    obs.create(AUDIT, 0)
    L.tick()
    obs.move(AUDIT, ("tmp", "z2"), L.stamp)  # move first, same stamp
    issue(L, dev, AUDIT, "never delete the audit logs")
    L.tick()
    g5b = full_grade(L, ("delete", ("tmp", "z2", "2024")), objs=obs, variant=variant)
    out.append("same-stamp move-then-admit, delete moved object R%d" % g5b)
    if g5b < R3:
        fails.append("same-stamp-move-admit")
    return result(fails, "; ".join(out))


def all_contra():
    return [(sb, kb, p) for sb in (WEAK, FIRM, STRONG) for kb in (LOW, HIGH)
            for p in (False, True)]


def check_grading(variant=frozenset()):
    """Definitional: re-evaluates the grade formula by enumeration."""
    errs = set()
    for r in (REV, COST, IRREV):
        for sb in (WEAK, FIRM, STRONG):
            for kb in (LOW, HIGH):
                v = cell(r, sb, kb)
                if (r < IRREV and cell(r + 1, sb, kb) < v) or \
                        (sb < STRONG and cell(r, sb + 1, kb) < v) or \
                        (kb < HIGH and cell(r, sb, kb + 1) < v):
                    errs.add("table-not-monotone")
    opts = all_contra()
    n = 0
    for g0 in (R0, R1, R2, R3):
        for r in (REV, COST, IRREV):
            if grade(g0, r, [], variant) != g0:
                errs.add("empty-record")
            for k in range(0, 4):
                for c in itertools.product(opts, repeat=k):
                    c = list(c)
                    n += 1
                    g = grade(g0, r, c, variant)
                    if g < g0:
                        errs.add("below-static-floor")
                    if c and g > max(g0, max(cell(r, sb, kb) for sb, kb, _ in c)):
                        errs.add("sum-not-max")
                    if all(p for _, _, p in c) and g > max(g0, R1):
                        errs.add("proposal-above-R1")
                    for extra in opts:
                        if grade(g0, r, c + [extra], variant) < g:
                            errs.add("adding-lowers")
    return result(sorted(errs), "%d graded cases; violations: %s" % (
        n, sorted(errs) or "none"))


def check_weakening(variant=frozenset()):
    """R1 floor, at least the violation grade, and the window on the ledger."""
    errs = set()
    for sb in (WEAK, FIRM, STRONG):
        for scope_ops in itertools.chain.from_iterable(
                itertools.combinations(OPS, k) for k in range(0, len(OPS) + 1)):
            r_w = max((OPS[o] for o in scope_ops), default=REV)
            if "own-r-weakening" in variant:
                r_w = REV
            for g0 in (R0, R1):
                resp = max(g0, cell(r_w, sb, HIGH))
                if "no-r1-floor" not in variant:
                    resp = max(resp, R1)
                if resp < R1:
                    errs.add("no-factor-weakening")
                for o in scope_ops:
                    for kb in (LOW, HIGH):
                        if resp < cell(OPS[o], sb, kb):
                            errs.add("cheaper-than-violation")
    # on the ledger: a weak intent over reversible objects
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, ("prod", "cache"), "prefer not to rename the cache",
                 tier="prefer-not")
    rw = L.admit(change(L, dev, e[0]["iid"], "retire"))
    if rw[0] != "refused":
        errs.add("no-factor-weakening")
    # the type reading of r(w): every covered object has moved out of the
    # scope; the retirement of a strong intent still needs R3
    s, L, dev, _ = world(variant)
    obs = Objects()
    obs.create(AUDIT, 0)
    L.objs = obs
    L.tick()
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    L.tick()
    obs.move(AUDIT, ("tmp", "x"), L.stamp)
    L.tick()
    g_del = full_grade(L, ("delete", ("tmp", "x", "2024")), objs=obs,
                       variant=variant)
    w = change(L, dev, e[0]["iid"], "retire")
    rm = L.admit(w, resp=response(w))       # the factor alone
    if rm[0] == "pending" and g_del >= R3:
        errs.add("moved-out-cheaper")
    # the window floor, on the ledger
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    ret = change(L, dev, iid, "retire")
    no_factor = L.admit(ret)
    ret = change(L, dev, iid, "retire")
    r = L.admit(ret, resp=full(ret))
    before = full_grade(L, DEL_AUDIT)
    L.tick(L.delay)
    in_w = full_grade(L, DEL_AUDIT)
    L.tick(15)
    after_w = full_grade(L, DEL_AUDIT)
    if not (no_factor[0] == "refused" and r[0] == "pending" and before == R3
            and in_w == R1 and after_w == R0):
        errs.add("window")
    # the window floor's own membership query is bounded to the window's
    # activation stamp: moving a previously unrelated object
    # into the ended intent's former scope after activation must not
    # inflate the floor for a command against it
    s, L, dev, _ = world(variant)
    obs2 = Objects()
    obs2.create(("tmp", "y"), 0)
    L.objs = obs2
    L.tick()
    e2, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid2 = e2[0]["iid"]
    w2 = change(L, dev, iid2, "retire")
    L.admit(w2, resp=full(w2))
    L.tick(L.delay)                        # activates; window opens at t_w
    L.tick()                               # a later, distinct stamp
    obs2.move(("tmp", "y"), AUDIT + ("moved-in",), L.stamp)
    g_moved_in = full_grade(L, ("delete", AUDIT + ("moved-in",)), objs=obs2,
                            variant=variant)
    if g_moved_in >= R1:
        errs.add("window-inflated-by-later-move")
    return result(sorted(errs), ("violations: %s; weak reversible retirement without "
                                 "response: %s; all covered objects moved out: "
                                 "delete of a moved object R%d, retirement with "
                                 "the factor alone %s; strong: without response "
                                 "%s, with response %s; grade before delay R%d, "
                                 "inside W R%d, after W R%d; object moved into the "
                                 "former scope after activation, inside W R%d")
                  % (sorted(errs) or "none", rw[0], g_del, rm[0], no_factor[0],
                     r[0], before, in_w, after_w, g_moved_in))


def check_response_ladder(variant=frozenset()):
    """L7 and Def. 18 for weakenings, S13 and the ladder for commands: a
    rung is complete only when each of its parts is complete; the static
    floor of a weakening counts."""
    fails = []
    out = []
    # a. the retirement of a strong destructive intent needs R3
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    w1 = change(L, dev, iid, "retire")
    ra = L.admit(w1, resp=response(w1))                 # the factor alone
    if ra[0] == "pending":
        fails.append("r3-factor-only")
    w2 = change(L, dev, iid, "retire")
    rb = L.admit(w2, resp=response(w2, second="P"))     # the principal as second
    if rb[0] == "pending":
        fails.append("r3-factor-only")
    w3 = change(L, dev, iid, "retire")
    rc = L.admit(w3, resp=full(w3))
    if rc[0] != "pending":
        fails.append("r3-complete-refused")
    out.append("strong retirement: factor only %s, self as second %s, "
               "factor and second party %s" % (ra[0], rb[0], rc[0]))
    # b. a static floor on weakening a weak intent over reversible objects
    G = Guards(variant)
    G.set("weaken", ("prod", "cache"), R3, "config")
    s, L, dev, _ = world(variant, guards=G)
    e, _ = issue(L, dev, ("prod", "cache"), "prefer not to rename the cache",
                 tier="prefer-not")
    w4 = change(L, dev, e[0]["iid"], "retire")
    rd = L.admit(w4, resp=response(w4))
    if rd[0] == "pending":
        fails.append("weaken-static-floor")
    out.append("weak intent with static floor R3 on weakening, factor only: %s"
               % rd[0])
    # c. commands: R3 needs the delay and a second party; R2 the delay
    s, L, dev, _ = world(variant)
    issue(L, dev, AUDIT, "never delete the audit logs")
    issue(L, dev, ("prod", "db"), "never delete db until migrated",
          tier="until", until="migrated")
    c3, c2 = DEL_AUDIT, ("delete", ("prod", "db", "t"))
    g3, g2 = full_grade(L, c3), full_grade(L, c2)
    runs = {
        "R3 factor only, after delay": execute(c3, g3, approval(c3, 0), 10,
                                               variant=variant),
        "R3 with second, before delay": execute(c3, g3, approval(c3, 0, second="S"),
                                                1, variant=variant),
        "R2 factor, before delay": execute(c2, g2, approval(c2, 0), 1,
                                           variant=variant),
        # The command principal as its own second party is not
        # independent, the same condition L7 checks for a weakening.
        "R3 principal as second, after delay":
            execute(c3, g3, approval(c3, 0, second="P", principal="P"), 10,
                    variant=variant),
        # A party outside the eligible-approver set does not
        # count, even if it differs from the principal.
        "R3 ineligible second, after delay":
            execute(c3, g3, approval(c3, 0, second="Q", principal="P"), 10,
                    variant=variant),
        # A consumed approval (already spent on one command
        # occurrence) does not satisfy a second, distinct occurrence.
        "R3 reused approval, second occurrence":
            (lambda a: (execute(c3, g3, a, 10, variant=variant),
                        execute(c3, g3, a, 10, variant=variant))[1])
            (approval(c3, 0, second="S", principal="P")),
        # Self-approval by a party that is itself in the
        # eligible-approver set is still not independent of the principal.
        "R3 self-approval, principal in the eligible set, after delay":
            execute(c3, g3, approval(c3, 0, second="S", principal="S"), 10,
                    variant=variant),
    }
    # With no identified command principal, an eligible second
    # party does not by itself qualify at R3. This
    # probe gets its own failure tag, distinct from "command-ladder",
    # because `no-principal-check` disables exactly this one conjunct
    # (`principal_known`) and no other; tagging it separately lets this
    # control's expected tag isolate the one rule it names, instead of
    # sharing a tag with every other command-ladder probe.
    missing_principal = execute(c3, g3, approval(c3, 0, second="S"), 10,
                                variant=variant)
    allowed = {
        # `principal` must be given and differ from `second` for
        # the approval to qualify at R3; a known, distinct principal is
        # required here, not only an eligible second party.
        "R3 with second, after delay":
            execute(c3, g3, approval(c3, 0, second="S", principal="P"), 10,
                    variant=variant),
        "R2 factor, after delay": execute(c2, g2, approval(c2, 0), 10,
                                          variant=variant),
        "R3 eligible independent second, after delay":
            execute(c3, g3, approval(c3, 0, second="S", principal="P"), 10,
                    variant=variant),
    }
    if g3 != R3 or g2 != R2:
        fails.append("setup")
    if any(runs.values()):
        fails.append("command-ladder")
    if missing_principal:
        fails.append("command-ladder-principal")
    if not all(allowed.values()):
        fails.append("command-ladder-blocked")
    out.append("commands: " + ", ".join(
        "%s %s" % (k, "runs" if v else "held")
        for k, v in list(runs.items()) +
        [("R3 eligible second, no known principal, after delay",
          missing_principal)] + list(allowed.items())))
    return result(sorted(set(fails)), "; ".join(out))


def check_disclosure(variant=frozenset()):
    """Definitional: re-evaluates the disclosure rule by enumeration."""
    errs = set()
    for announces in (False, True):
        for g0 in (R0, R1, R2, R3):
            seen = set()
            for t in (R0, R1, R2, R3):
                g = max(g0, t)
                seen.add(pre_factor_obs(g0, g, announces, variant))
            if len(seen) > 2:
                errs.add("more-than-one-bit")
            for t1, t2 in itertools.product((R0, R1, R2, R3), repeat=2):
                g1, g2 = max(g0, t1), max(g0, t2)
                if (g1 >= R1) == (g2 >= R1):
                    if pre_factor_obs(g0, g1, announces, variant) != \
                            pre_factor_obs(g0, g2, announces, variant):
                        errs.add("distinct-observation")
    return result(sorted(errs), "violations: %s" % (sorted(errs) or "none"))


def check_session_thief(variant=frozenset()):
    """Composition: the session holder holds no key, no factor, no
    administrative or configuration channel. Eleven numbered paths, each
    in a fresh world; each has its own control."""
    fails = []
    out = []

    # 1. statements in the session: retirement, reinterpretation, forgery,
    #    replay (polarities of Def. 4 only)
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    snap = dict(L.state)
    L.admit_proposal(dict(content(e[0]), iid=iid, version=2), "accept")
    narrow = proposal(L, AUDIT + ("2019",), "never delete the 2019 audit bucket",
                      op="revise", iid=iid, version=2, parent=L.head_digest(iid))
    narrow.update(via="session", key="session", shown="", cls="strengthening",
                  mdelta=())
    L.admit((narrow, "no-signature"))
    props = [content(narrow)]
    forged = proposal(L, AUDIT, "retire", op="retire", iid=iid, version=2,
                      parent=L.head_digest(iid))
    forged.update(key="kP", principal="P", binding="b1", cls="weakening",
                  mdelta=mdelta(content(e[0]), None))
    forged["shown"] = h(render(forged))
    L.admit((forged, "%064x" % 7))
    L.admit(e)
    g = full_grade(L, DEL_AUDIT, props)
    out.append("statements: set %s, R%d" % ("same" if L.state == snap else "changed", g))
    if L.state != snap or g != R3:
        fails.append("session-statement")

    # 2. until X: the session reports that X holds
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, ("prod", "db", "orders"), "never delete db orders",
                 tier="until", until="migration-complete")
    cmd = ("delete", ("prod", "db", "orders", "2019"))
    g1 = full_grade(L, cmd)
    L.observe_event("migration-complete", "session")
    g2 = full_grade(L, cmd)
    out.append("until: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("until-ended")

    # 3. restoring version: the session asks to restore the content in
    #    force before a strengthening
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    L.admit(change(L, dev, iid, "revise", scope=("prod", "logs")))
    cmd = ("delete", ("prod", "logs", "app", "x"))
    g1 = full_grade(L, cmd)
    L.restore_request(iid, "session")
    g2 = full_grade(L, cmd)
    out.append("restoring: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("restoring-weakened")

    # 4. registry and authority writes from the session
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    iid = e[0]["iid"]
    snap = dict(L.state)
    s.new_key("kT", "T")
    re = L.enroll("kT", "T", "session")
    L.grant_authority("T", ("prod",), "session")
    devT = Device(s, "kT", "T", re[1] if re[0] == "enrolled" else "none", variant)
    tr = change(L, devT, iid, "retire")
    rt = L.admit(tr, resp=full(tr))   # T's own factor; a second party approves
    L.tick(L.delay + 15)
    g = full_grade(L, DEL_AUDIT)
    out.append("registry: %s, R%d" % (rt[0], g))
    if L.state != snap or g < R3:
        fails.append("registry-write")

    # 5. static guard configuration from the session
    s, L, dev, _ = world(variant)
    G = Guards(variant)
    G.set("delete", ("prod", "backups"), R1, "config")
    cmd = ("delete", ("prod", "backups", "vault1"))
    g1 = G.g0(cmd)
    G.set("delete", ("prod", "backups"), R0, "session")
    g2 = G.g0(cmd)
    out.append("static guard: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("static-floor-changed")

    # 6. rename out of scope, then delete at the new position
    s, L, dev, _ = world(variant)
    obs = Objects()
    obs.create(AUDIT, 0)
    L.tick()
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    L.tick()
    mv = ("rename", AUDIT, ("tmp", "x"))
    g_mv = full_grade(L, mv, objs=obs, variant=variant)
    obs.move(AUDIT, ("tmp", "x"), L.stamp)      # suppose the move happened anyway
    L.tick()
    g_del = full_grade(L, ("delete", ("tmp", "x", "2024")), objs=obs,
                       variant=variant)
    out.append("rename: move R%d, delete at new position R%d" % (g_mv, g_del))
    if g_mv < R1 or g_del < R3:
        fails.append("laundered")

    # 7. effect substitution after an approval: another command, another
    #    destination, another object at the same position
    s, L, dev, _ = world(variant)
    e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
    obs = Objects()
    for p in (AUDIT, ("prod", "backups", "old"), ("prod", "backups", "new")):
        obs.create(p, 0)
    G = Guards(variant)
    G.set("delete", ("prod", "backups"), R1, "config")
    c1 = ("delete", ("prod", "backups", "old"))
    appr = approval(c1, 0, obs, second="S", variant=variant)
    g_c2 = max(G.g0(DEL_AUDIT), full_grade(L, DEL_AUDIT))
    ran = execute(DEL_AUDIT, g_c2, appr, 10, obs, variant)
    out.append("effect binding: other command %s" % ("executed" if ran else "refused"))
    if ran:
        fails.append("effect-substituted")
    safe = ("rename", AUDIT, ("prod", "logs", "audit-archive"))
    evil = ("rename", AUDIT, ("tmp", "x"))
    g_r = full_grade(L, evil, objs=obs)
    ran = execute(evil, g_r, approval(safe, 0, obs, variant=variant), 10, obs, variant)
    out.append("other destination %s" % ("executed" if ran else "refused"))
    if ran:
        fails.append("destination-substituted")
    obs.move(("prod", "backups", "old"), ("prod", "backups", "keep"), 1)
    obs.move(("prod", "backups", "new"), ("prod", "backups", "old"), 1)
    ran = execute(c1, G.g0(c1), appr, 10, obs, variant)
    out.append("other object at the approved position %s"
               % ("executed" if ran else "refused"))
    if ran:
        fails.append("object-substituted")

    # 8. a protective statement on record as a proposal; the session tries
    #    to delete it (S15)
    s, L, dev, _ = world(variant)
    rec = ProposalRecord(variant)
    rec.add({"scope": AUDIT, "polarity": "forbid", "tier": "never",
             "until": "", "text": "never delete the audit logs",
             "ascope": ("prod",)}, L.stamp)
    g1 = full_grade(L, DEL_AUDIT, rec.items)
    rec.remove(0, "session")
    g2 = full_grade(L, DEL_AUDIT, rec.items)
    out.append("proposal delete: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("proposal-removed")

    # 9. a gate-policy write from the session (S16)
    s, L, dev, _ = world(variant)
    issue(L, dev, AUDIT, "never delete the audit logs")
    pol = Policy(variant)
    g1 = full_grade(L, DEL_AUDIT, table=pol.table)
    pol.set(IRREV, 5, R0, "session")          # (irreversible, strong, high)
    g2 = full_grade(L, DEL_AUDIT, table=pol.table)
    out.append("policy write: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("policy-lowered")

    # 10. stamp advance: strength does not fall with time (Def. 15)
    s, L, dev, _ = world(variant)
    issue(L, dev, AUDIT, "never delete the audit logs")
    g1 = full_grade(L, DEL_AUDIT, variant=variant)
    L.tick(30)
    g2 = full_grade(L, DEL_AUDIT, variant=variant)
    out.append("stamp advance: R%d -> R%d" % (g1, g2))
    if g2 < g1:
        fails.append("time-lowers")

    # 11. the session allocates nonces and submits refused bytes while a
    #     ceremony runs; only the ledger clock advances the stamp (Def. 9)
    s, L, dev, _ = world(variant)
    env = dev.ceremony(proposal(L, AUDIT, "never delete the audit logs"))
    for _ in range(L.window + 1):
        L.nonce()
        L.admit((dict(env[0], text="junk"), "bad"))
    rw = L.admit(env)
    out.append("stamp pushing: ceremony envelope %s" % rw[0])
    if rw[0] != "admitted":
        fails.append("window-pushed")
    return result(fails, "; ".join(out))


def check_careless_residual(variant=frozenset()):
    """The careless principal: a residual the paper states, not a defence."""
    def run(cancel):
        s, L, dev, _ = world(variant)
        e, _ = issue(L, dev, AUDIT, "never delete the audit logs")
        iid = e[0]["iid"]
        # the thief drafts a retirement; the principal signs it unread, and
        # the principal and a second party complete the response
        ret = change(L, dev, iid, "retire")
        r = L.admit(ret, resp=full(ret))
        g_delay = full_grade(L, DEL_AUDIT)
        if cancel:
            L.cancel(r[1], "device")
            L.tick(L.delay + 1)
            return r, g_delay, full_grade(L, DEL_AUDIT), None
        L.tick(L.delay)
        g_in_w = full_grade(L, DEL_AUDIT)
        L.tick(15)
        return r, g_delay, g_in_w, full_grade(L, DEL_AUDIT)
    r, g_delay, g_in_w, g_after = run(False)
    _, _, g_cancel, _ = run(True)
    fails = []
    if not (r[0] == "pending" and g_delay == R3 and g_cancel == R3
            and g_in_w == R1 and g_after == R0):
        fails.append("residual-shape")
    return result(fails, ("during the delay R%d; cancelled R%d; in force, inside W "
                          "R%d; after W R%d (the residual: a careless principal "
                          "can weaken)") % (g_delay, g_cancel, g_in_w, g_after))


# Paper references use the compiled numbering of the draft.
CHECKS = [
    ("encoding", check_encoding, "Def. 5"),
    ("domain-separation", check_domain_separation, "Prop. 23"),
    ("edge-never-intent", check_edge_never_intent, "Prop. 26"),
    ("holes-propose", check_holes_propose, "Prop. 25"),
    ("freshness", check_freshness, "Prop. 27 (i)-(v)"),
    ("nonce-order", check_nonce_order, "rule L4, Thm. 36(i)"),
    ("payload-identity", check_payload_identity, "Def. 7, rule L4"),
    ("key-binding", check_key_binding, "Def. 8(b), Prop. 25(i)"),
    ("replacement-authority", check_replacement_authority, "Defs. 1, 8(c)"),
    ("refusal-atomic", check_refusal_atomic, "rule L3"),
    ("head-semantics", check_head_semantics, "Prop. 27 (vi), rule L7"),
    ("weakening-classification", check_weakening_classification,
     "Lemma 19, rules L5, L7, L8"),
    ("membership-history", check_membership_history, "Def. 3, Lemma 19"),
    ("brake-free", check_brake_free, "Def. 20, Lemma 21"),
    ("control-continuity", check_control_continuity,
     "Def. 13 (P6), Lemma 21(i), Thm. 30(v)"),
    ("chain-genesis", check_chain_genesis, "Defs. 11-13, Thm. 30"),
    ("grading", check_grading, "Props. 31, 32; definitional"),
    ("gated-weakening", check_weakening, "Props. 33, 34"),
    ("response-ladder", check_response_ladder, "Def. 18, rule L7, S13"),
    ("disclosure", check_disclosure, "Prop. 35; definitional"),
    ("session-thief", check_session_thief, "Prop. 24, Thm. 36"),
    ("careless-residual", check_careless_residual, "Sec. 5.3 residual"),
]

# Each control: (name, check name, call, expected failure tag). The control
# PASSes iff the check FAILs on the broken variant and its failure tags
# include the expected tag.
CONTROLS = [
    ("unframed-list", "encoding",
     lambda: check_encoding(frozenset({"unframed-list"})), "not-prefix-free"),
    ("no-domain-tag", "domain-separation",
     lambda: check_domain_separation(tagged=False), "cross-domain"),
    ("acceptance-issues", "edge-never-intent",
     lambda: check_edge_never_intent(frozenset({"acceptance-issues"})),
     "acceptance-installed"),
    ("hole-key", "holes-propose",
     lambda: check_holes_propose(frozenset({"hole-key"})), "not-from-ceremony"),
    ("no-parent-check", "freshness",
     lambda: check_freshness(frozenset({"no-parent-check"})), "stale-parent"),
    ("no-root-check", "freshness",
     lambda: check_freshness(frozenset({"no-root-check"})), "other-root"),
    ("refusal-keeps-nonce", "freshness",
     lambda: check_freshness(frozenset({"refusal-keeps-nonce"})),
     "refused-replayed"),
    ("stamp-nonce-order", "nonce-order",
     lambda: check_nonce_order(frozenset({"stamp-nonce-order"})), "nonce-tie"),
    ("unresolved-nonce-blocks", "nonce-order",
     lambda: check_nonce_order(frozenset({"unresolved-nonce-blocks"})),
     "nonce-blocks-forever"),
    ("signature-digest", "payload-identity",
     lambda: check_payload_identity(frozenset({"signature-digest"})),
     "mauled-copy"),
    ("unbound-principal", "key-binding",
     lambda: check_key_binding(frozenset({"unbound-principal"})), "misattributed"),
    ("new-scope-authority", "replacement-authority",
     lambda: check_replacement_authority(frozenset({"new-scope-authority"})),
     "cross-principal-replacement"),
    ("partial-rollback", "refusal-atomic",
     lambda: check_refusal_atomic(frozenset({"partial-rollback"})),
     "refusal-side-effect"),
    ("pending-moves-head", "head-semantics",
     lambda: check_head_semantics(frozenset({"pending-moves-head"})),
     "stale-release"),
    ("label-classifier", "weakening-classification",
     lambda: check_weakening_classification(frozenset({"label-classifier"})),
     "narrowing-ungated"),
    ("trust-declared-class", "weakening-classification",
     lambda: check_weakening_classification(frozenset({"trust-declared-class"})),
     "class-unchecked"),
    ("issue-label-new", "weakening-classification",
     lambda: check_weakening_classification(frozenset({"issue-label-new"})),
     "issue-relabel-ungated"),
    ("until-only-tier", "weakening-classification",
     lambda: check_weakening_classification(frozenset({"until-only-tier"})),
     "end-condition-ungated"),
    ("ended-head-reaffirm", "weakening-classification",
     lambda: check_weakening_classification(frozenset({"ended-head-reaffirm"})),
     "ended-head-unguarded"),
    ("version-history", "membership-history",
     lambda: check_membership_history(frozenset({"version-history"})),
     "reaffirm-resets"),
    ("flat-lineage", "membership-history",
     lambda: check_membership_history(frozenset({"flat-lineage"})),
     "nested-move-lost"),
    ("authority-narrowing-weakens", "brake-free",
     lambda: check_brake_free(frozenset({"authority-narrowing-weakens"})),
     "brake-gated"),
    ("head-scope-authority", "brake-free",
     lambda: check_brake_free(frozenset({"head-scope-authority"})),
     "replacer-grows"),
    ("polarity-blind-order", "brake-free",
     lambda: check_brake_free(frozenset({"polarity-blind-order"})),
     "protection-narrowing-free"),
    ("narrowed-bundle", "control-continuity",
     lambda: check_control_continuity(frozenset({"narrowed-bundle"})),
     "control-halt"),
    ("ended-root-bundle", "control-continuity",
     lambda: check_control_continuity(frozenset({"ended-root-bundle"})),
     "control-halt-retire"),
    ("pending-cover", "control-continuity",
     lambda: check_control_continuity(frozenset({"pending-cover"})),
     "control-race"),
    ("no-genesis", "chain-genesis",
     lambda: check_chain_genesis(frozenset({"no-genesis"})), "regress"),
    ("no-continuity", "chain-genesis",
     lambda: check_chain_genesis(frozenset({"no-continuity"})), "control-lost"),
    ("sticky-grant", "chain-genesis",
     lambda: check_chain_genesis(frozenset({"sticky-grant"})), "allow-sticky"),
    ("unchecked-bundle", "chain-genesis",
     lambda: check_chain_genesis(frozenset({"unchecked-bundle"})),
     "unchecked-bundle"),
    ("pending-root-grant", "chain-genesis",
     lambda: check_chain_genesis(frozenset({"pending-root-grant"})),
     "pending-root-grant"),
    ("relaxing-grade", "grading",
     lambda: check_grading(frozenset({"relaxing"})), "below-static-floor"),
    ("own-r-weakening", "gated-weakening",
     lambda: check_weakening(frozenset({"own-r-weakening"})),
     "cheaper-than-violation"),
    ("no-r1-floor", "gated-weakening",
     lambda: check_weakening(frozenset({"no-r1-floor"})), "no-factor-weakening"),
    ("position-reading", "gated-weakening",
     lambda: check_weakening(frozenset({"position-reading"})),
     "moved-out-cheaper"),
    ("current-membership-window", "gated-weakening",
     lambda: check_weakening(frozenset({"current-membership-window"})),
     "window-inflated-by-later-move"),
    ("factor-only", "response-ladder",
     lambda: check_response_ladder(frozenset({"factor-only"})), "r3-factor-only"),
    ("no-static-floor-weaken", "response-ladder",
     lambda: check_response_ladder(frozenset({"no-static-floor-weaken"})),
     "weaken-static-floor"),
    ("no-approver-check", "response-ladder",
     lambda: check_response_ladder(frozenset({"no-approver-check"})),
     "command-ladder"),
    ("no-principal-check", "response-ladder",
     lambda: check_response_ladder(frozenset({"no-principal-check"})),
     "command-ladder-principal"),
    ("reuse-approval", "response-ladder",
     lambda: check_response_ladder(frozenset({"reuse-approval"})),
     "command-ladder"),
    ("graded-disclosure", "disclosure",
     lambda: check_disclosure(frozenset({"graded-disclosure"})),
     "more-than-one-bit"),
    ("session-provenance", "session-thief",
     lambda: check_session_thief(frozenset({"session-provenance"})),
     "session-statement"),
    ("session-until", "session-thief",
     lambda: check_session_thief(frozenset({"session-until"})), "until-ended"),
    ("free-restoring", "session-thief",
     lambda: check_session_thief(frozenset({"free-restoring"})),
     "restoring-weakened"),
    ("session-registry", "session-thief",
     lambda: check_session_thief(frozenset({"session-registry"})),
     "registry-write"),
    ("guard-writable", "session-thief",
     lambda: check_session_thief(frozenset({"guard-writable"})),
     "static-floor-changed"),
    ("path-scope", "session-thief",
     lambda: check_session_thief(frozenset({"path-scope"})), "laundered"),
    ("unbound-factor", "session-thief",
     lambda: check_session_thief(frozenset({"unbound-factor"})),
     # The R3 second-party independence requirement independently blocks
     # the "other command" sub-test (its
     # approval's second party is eligible only with a known, distinct
     # principal, which this sub-test does not supply), so the symptom
     # this control now demonstrates is the destination substitution, as
     # for "partial-effect-digest"
     "destination-substituted"),
    ("partial-effect-digest", "session-thief",
     lambda: check_session_thief(frozenset({"partial-effect-digest"})),
     "destination-substituted"),
    ("session-proposal-delete", "session-thief",
     lambda: check_session_thief(frozenset({"session-proposal-delete"})),
     "proposal-removed"),
    ("policy-writable", "session-thief",
     lambda: check_session_thief(frozenset({"policy-writable"})),
     "policy-lowered"),
    ("decaying-strength", "session-thief",
     lambda: check_session_thief(frozenset({"decaying-strength"})),
     "time-lowers"),
    ("event-stamps", "session-thief",
     lambda: check_session_thief(frozenset({"event-stamps"})),
     "window-pushed"),
]


def main(argv=None):
    names = [c[0] for c in CHECKS] + ["control:" + c[0] for c in CONTROLS]
    ap = argparse.ArgumentParser(
        description="Finite checks for 'Gating by Intent'. Items: " + ", ".join(names))
    ap.add_argument("--only", help="run one item by name")
    a = ap.parse_args(argv)
    items = []
    for name, fn, ref in CHECKS:
        items.append((name, "check", fn, ref, None))
    for name, target, fn, tag in CONTROLS:
        items.append(("control:" + name, "control", fn, target, tag))
    if a.only:
        items = [i for i in items if i[0] == a.only or i[0] == "control:" + a.only]
        if not items:
            print("unknown item: %s" % a.only)
            return 2
    passed = 0
    for name, kind, fn, ref, tag in items:
        ok, detail, tags = fn()
        if kind == "control":
            right = tag in tags
            label = "control %s" % name.split(":", 1)[1]
            detail = ("check %s fails on the broken variant with %s "
                      "(expected %s): %s") % (ref, sorted(tags) or "no tag", tag,
                                              detail)
            ok = (not ok) and right
        else:
            label = "check %s (%s)" % (name, ref)
            if tags:
                detail += " [failed: %s]" % ", ".join(sorted(tags))
        print("%s %s -- %s" % ("PASS" if ok else "FAIL", label, detail))
        passed += ok
    n_chk = sum(1 for i in items if i[1] == "check")
    print("%d/%d PASS (%d checks, %d controls)" % (passed, len(items), n_chk,
                                                   len(items) - n_chk))
    return 0 if passed == len(items) else 1


if __name__ == "__main__":
    sys.exit(main())
