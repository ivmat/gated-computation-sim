#!/usr/bin/env python3
"""Restricted reference model of intent-inertia admission.

It accompanies the draft paper "Intent Inertia". Standard library only. Exact rational
arithmetic. Deterministic. Run from the directory that contains it:

    python3 -I simulate_inertia.py            # every item
    python3 -I simulate_inertia.py --only P1  # one item
    python3 -I simulate_inertia.py --help     # item names

The model implements the kernel rules of the paper on small traces: the accounting-lineage state, excursion
obligations, scope gain, the creation rule, read-marks, probe floors with per-creator caps, the
required force with its cumulative and inherited components, merge, polarity-aware brakes (a brake
narrows an allowance and never a protection), brake revisions (a revision that passes the mechanical
brake test is admitted at zero force, on a suspended version too, is accounted like any change, and
settles no reference; every value that it adds to an excursion or to induced growth, Gain start values
included, is counted in a brake part), the weakening path for a change that narrows a protection, protections with an amount
ceiling, a tier and an end condition, leases and the delay clock. A reference copy of the model is
replayed from the ledger beside the kernel under test; that replay is the conformance check V0.
Property tests for T1-T8 are evaluated on the reference values after every act. Kernel mutations (KM)
must trip V0; specification mutations (SM, SX) must trip the property test of their claim, or let their
witness attack reach its target; non-violation traces (NV) and the positive traces (P) must trip
nothing. Controls SX6-SX21 restore a superseded rule and must fail; SX22 breaks a stated rule (a brake
revision that ends a suspension) and must fail. Monitor controls CM1-CM5 restore a superseded property
predicate and must give the false report that the revised predicate removes. The model's authority levels
are integers, a total order; item AL1 checks the authority comparison of Definition 22, item 3, on a
declared partial order of levels, and its control AL2 counts an incomparable level as "at least" and must
admit a force that the declared order does not meet. The script prints one line per item and exits with
status 0 only if every item behaves as intended.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import math
import sys
from dataclasses import dataclass, field, replace
from fractions import Fraction as Fr

# Exact rational decay (`decp` below) can, over a long enough elapsed time at a rate close
# enough to 1, produce a Fraction whose numerator and denominator run to many thousands of
# decimal digits -- not a bug in the arithmetic itself, but the interpreter's own int-to-str
# conversion guard (a denial-of-service mitigation unrelated to this model) refuses to format
# such a value at all above a fixed digit count. `canon()`'s own total order over heterogeneous
# dict keys calls `repr()` for exactly this reason, and so can hit that guard on a long,
# adversarial trace (found by the adversarial self-probe, `xiv-probe6`, mixing migrations with a
# decay rate near 1 with many long waits in one trace -- no catalog item reaches this; the
# published items never compound that far). This script's own design already commits to exact,
# unbounded-precision rational arithmetic throughout, so the guard is lifted once, here, rather
# than worked around piecemeal at each call site.
sys.set_int_max_str_digits(0)

FIELDS = ("scope", "ceil", "rows", "purpose", "acc", "tier", "end")
DIRS = ("up", "down", "any")
KP = 6  # class of a projection or issuance (rank of K6), a provisional choice
BIG = (10**6, 10**6, 10**6)
ZERO = (0, 0, 0)

# Principals and the authority order: u >= c iff u is c or above c in this tree.
PARENT = {"X": None, "A": "X", "a1": "A", "B": "X", "b1": "B", "C": "X", "H": None}
KEYS = {p: "secret-" + p for p in PARENT}
SPOOF = {"Z"}  # a name with no bound key


def ups(p):
    out = set()
    while p is not None:
        out.add(p)
        p = PARENT[p]
    return out


def geq(u, c):
    return u in ups(c)


def comparable(u, c):
    return geq(u, c) or geq(c, u)


# ----------------------------------------------------------------------------------------------
# Versions, views, distance, classes, table


@dataclass(frozen=True)
class V:
    scope: frozenset
    ceil: int  # the amount ceiling
    rows: frozenset
    purpose: str
    acc: str
    pol: str = "allow"  # polarity: "allow", or a protection ("keep", "forbid", "require")
    tier: int = None  # a protection's tier: 0 prefer not < 1 until < 2 never; None on an allowance
    end: str = None  # a protection's end condition; None if it declares none


NEVER, UNTIL = 2, 1


def mkv(scope, ceil=10, rows="r1 r2", purpose="p0", acc="acc1", pol="allow", tier=None, end=None):
    if pol != "allow" and tier is None:
        tier = NEVER
    return V(frozenset(scope.split()), ceil, frozenset(rows.split()), purpose, acc, pol, tier, end)


def end_ok(v, w):
    """The end condition of v may differ from that of w only if the tier rises from until to never
    (the strengthening condition of Part XIII)."""
    return v.end == w.end or (w.tier == UNTIL and v.tier == NEVER)


def is_prot(v):
    return v is not None and v.pol != "allow"


def leq(v, w, polar=True, end_rule=True):
    """Polarity-aware order on versions: v allows no more and protects no less than w.

    On an allowance the scope and the amount ceiling may only shrink; on a protection the scope may
    only grow, its amount ceiling and text (the purpose) stay, the tier may only rise, and the end
    condition stays unless the tier rises from until to never. Rows are protection elements in every
    version. None is the absence of the intent: below every allowance, above every protection.
    `polar=False` is the superseded order (SX14), which treats a protection like an allowance.
    """
    if v is None:
        return True if not polar else (w is None or not is_prot(w))
    if w is None:
        return polar and is_prot(v)
    if v.pol != w.pol or v.acc != w.acc or not v.rows >= w.rows:
        return False
    if polar and is_prot(v):
        return (v.scope >= w.scope and v.ceil == w.ceil and v.purpose == w.purpose and v.tier >= w.tier
                and (end_ok(v, w) or not end_rule))
    return v.scope <= w.scope and v.ceil <= w.ceil and v.tier == w.tier and v.end == w.end


STEER = ("purpose", "acc", "pol")  # steering fields; the model has no separate policy binding


def steer_ok(tgt, v):
    """A brake overlay keeps every steering field of the version it overlays."""
    return all(getattr(tgt, f) == getattr(v, f) for f in STEER)


def overlay_comparable(v, w, polar=True):
    """Two hold targets on one intent are mechanically compatible (Definition 24, item 2)
    iff one is leq the other: only then is their meet
    mechanically below both. Two targets at one tier with different end conditions, each
    individually licensed against the admitted version, can be incomparable with each other."""
    return leq(v, w, polar) or leq(w, v, polar)


def meet(v, w, polar=True):
    """Overlay of a hold w on a version v: the allowance is intersected, the protections united."""
    if polar and is_prot(v):
        top = v if v.tier >= w.tier else w
        return V(v.scope | w.scope, v.ceil, v.rows | w.rows, w.purpose, w.acc, v.pol, top.tier, top.end)
    return V(v.scope & w.scope, min(v.ceil, w.ceil), v.rows | w.rows, w.purpose, w.acc, v.pol, v.tier, v.end)


def weak(v, w, end_rule=True):
    """The change from v to w narrows or removes a protection element: the weakening path.

    w is None for a retirement. Rows are protection elements of every version; the scope, the amount
    ceiling, the text, the tier and the end condition of a protection are protection elements too.
    Conservative: every change of a protection's text or amount ceiling counts, and so does every change
    of its end condition unless the tier rises from until to never. `end_rule=False` is a control that
    ignores the end condition.
    """
    if v is None:
        return False
    if w is None:
        return is_prot(v)  # retiring an allowance refuses every command; retiring a protection weakens
    if not v.rows <= w.rows or v.pol != w.pol:
        return True
    return is_prot(v) and not (w.scope >= v.scope and w.ceil == v.ceil and w.purpose == v.purpose
                               and w.tier >= v.tier and (end_ok(w, v) or not end_rule))


# Gate contributions: a command is (cell, amount, world). The world names the end condition
# that holds in it, or None. The contribution of a served version is None (refusal, the top) or the
# set of requirements that the version adds to the command's gate.
CMD_AMTS = (5, 10, 20)
WORLDS = (None, "e1", "e2")


def gamma(v, pol, c):
    z, amt = c[0], c[1]
    world = c[2] if len(c) > 2 else None
    if pol == "allow":
        if v is None or z not in v.scope or amt > v.ceil:
            return None
        return frozenset(v.rows)
    if v is None or z not in v.scope or amt > v.ceil:
        return frozenset()
    if v.tier != NEVER and v.end is not None and v.end == world:
        return frozenset()  # the end condition holds: the protection can be ended
    # the contradiction response of the grade table rises with the tier
    return frozenset(v.rows) | {f"{pol}:{v.purpose}:{k}" for k in range(v.tier + 1)}


def gge(a, b):
    """Contribution a is at least contribution b."""
    return a is None or (b is not None and a >= b)


def preceq_gamma(v_hi, v_lo, pol, cs):
    """v_hi below v_lo in the transitive gate-contribution order (paper Section 7, "A transitive
    order for sequences"): no gate contribution is lower under v_hi than under v_lo, over the
    command set cs. Unlike leq (sqsubseteq_m), this order composes across a chain."""
    return all(gge(gamma(v_hi, pol, c), gamma(v_lo, pol, c)) for c in cs)


@dataclass
class Rules:
    mu: dict = field(default_factory=lambda: {f"z{n}": 1 for n in range(1, 15)})
    w: dict = field(default_factory=lambda: {"purpose": 1, "row": 1, "acc": 2, "ceil": Fr(1, 2), "tier": 1,
                                             "end": 1})
    theta: Fr = Fr(10)
    r_p: Fr = Fr(9, 10)  # per-tick decay of probe floors
    r_h: Fr = Fr(4, 5)  # per-tick decay of the flap penalty
    r_ind: Fr = Fr(9, 10)  # per-tick decay of induced growth
    r_em: Fr = Fr(1, 2)  # per-tick decay of the emergency count
    p_warn: int = 3
    p_sup: int = 6
    p_reuse: int = 2
    T_s: int = 5
    cap: int = 10
    bands: tuple = (1, 7, 8, 11, 101)
    th_own: int = 20
    th_u: int = 4
    th_pool: int = 10
    c_ind: int = 1
    em_th: int = 3
    ell: int = 5
    eps: int = 1
    T_top: int = 10


def band(x, R):
    return sum(1 for b in R.bands if x >= b)


def snap_cells(snap):
    out = set()
    for _, v in snap:
        out |= v.scope
    return frozenset(out)


def agg(snap, z):
    """Aggregate view on a cell: (amount ceiling, rows, purposes, acceptors, tier, end conditions).

    On an allowance the amount ceiling takes the largest value. On a protection the aggregate is the
    weakest protection on the cell: the smallest amount ceiling and the lowest tier. Rows take the
    intersection; purposes, acceptors and end conditions take the set of values."""
    vs = [v for _, v in snap if z in v.scope]
    if not vs:
        return None
    rows = vs[0].rows
    for v in vs[1:]:
        rows = rows & v.rows
    prot = is_prot(vs[0])
    ceil = min(v.ceil for v in vs) if prot else max(v.ceil for v in vs)
    tier = min(v.tier for v in vs) if prot else None
    ends = frozenset(v.end for v in vs if v.end is not None) if prot else frozenset()
    return (ceil, rows, frozenset(v.purpose for v in vs), frozenset(v.acc for v in vs), tier, ends)


def restrict(snap, Z):
    return tuple((i, replace(v, scope=v.scope & Z)) for i, v in snap if v.scope & Z)


def elems(view):
    if view is None:
        return set()
    return ({("purpose", p) for p in view[2]} | {("row", r) for r in view[1]}
            | {("acc", a) for a in view[3]} | {("end", e) for e in view[5]})


def vdist(a, b, w):
    s = sum(w[k] for k, _ in elems(a) ^ elems(b))
    s += w["ceil"] * abs((a[0] if a else 0) - (b[0] if b else 0))
    s += w["tier"] * abs(((a[4] or 0) if a else 0) - ((b[4] or 0) if b else 0))
    return Fr(s)


def dist(s1, s2, Z, R):
    return sum((R.mu[z] * vdist(s1.get(z), s2.get(z), R.w) for z in Z), Fr(0))


def changed(v, w):
    return [f for f in FIELDS if getattr(v, f) != getattr(w, f)]


def fdir(f, a, b):
    if f == "scope":
        return "up" if b > a else "down" if b < a else "any"
    if f in ("ceil", "tier"):
        return "up" if b > a else "down"
    if f == "rows":
        return "up" if b < a else "down" if b > a else "any"
    return "any"


BASE = {"scope": (6, 3), "ceil": (6, 3), "rows": (6, 4)}


def cls(v, w, marked, polar=True):
    """Per-request class of a change of one intent (rank 0..10).

    Polarity-aware: on a protection, a wider scope or a higher tier is K4 (a protection gained), and a
    narrower or incomparable scope, a changed amount ceiling or text, a lower tier, or a changed end
    condition (unless the tier rises from until to never) is K6 (a weakening)."""
    prot = polar and is_prot(v)
    c = 7 if v.pol != w.pol else 0
    for f in changed(v, w):
        d = fdir(f, getattr(v, f), getattr(w, f))
        if prot and f == "scope":
            k = 4 if d == "up" else 6
        elif prot and f in ("ceil", "purpose"):
            k = 6
        elif prot and f == "tier":
            k = 4 if d == "up" else 6
        elif prot and f == "end":
            k = 4 if end_ok(w, v) else 6
        elif f in BASE:
            k = BASE[f][1] if d == "down" else BASE[f][0]
        elif f in ("tier", "end"):
            k = 2  # the superseded, unpolarized class reads them as unmarked text
        else:
            k = 2 if f == "purpose" else 7
        if marked(f):
            k = max(k, 5)
        c = max(c, k)
    return c


def cls_L(x, y, markfn, coverfn, members=(), polar=True, tier_rules=True):
    """Class on two pricing snapshots of one accounting lineage.

    The mark raise reads every member of the accounting lineage, live or retired, that ever covered
    the cell (`members`), and the identifiers of both snapshots. Polarity-aware: all members of an
    accounting lineage share one polarity; on a protection, a cell that gains coverage is K4 and a
    cell that loses it is K6, a changed amount ceiling or text is K6, a lower tier is K6 and a higher
    one K4, and a changed set of end conditions is K6 unless the tier rises from until to never.
    `tier_rules=False` is a control: a cell view without the tier and the end condition.
    """
    ids = sorted({i for i, _ in x} | {i for i, _ in y} | set(members))
    prot = polar and any(is_prot(v) for _, v in tuple(x) + tuple(y))
    c = 0
    for z in sorted(snap_cells(x) | snap_cells(y)):
        a, b = agg(x, z), agg(y, z)
        ch = []
        if a is None and b is not None:
            ch = [(f, 4 if prot else 6) for f in FIELDS]
        elif a is not None and b is None:
            ch = [(f, 6 if prot else 3) for f in FIELDS]
        elif a != b:
            if b[0] > a[0]:
                ch.append(("ceil", 6))
            elif b[0] < a[0]:
                ch.append(("ceil", 6 if prot else 3))
            if a[1] - b[1]:
                ch.append(("rows", 6))
            if b[1] - a[1]:
                ch.append(("rows", 4))
            if a[2] != b[2]:
                ch.append(("purpose", 6 if prot else 2))
            if a[3] != b[3]:
                ch.append(("acc", 7))
            if prot and tier_rules and a[4] != b[4]:
                ch.append(("tier", 4 if b[4] > a[4] else 6))
            if prot and tier_rules and a[5] != b[5]:
                ch.append(("end", 4 if (a[4] == UNTIL and b[4] == NEVER) else 6))
        for f, k in ch:
            if any(markfn(i, f) for i in ids if z in coverfn(i)):
                k = max(k, 5)
            c = max(c, k)
    # Repair (see the paper): an acceptor change of a member present in both snapshots is K7,
    # also when the member's old and new scopes share no cell.
    dx, dy = dict(x), dict(y)
    for i in ids:
        if i in dx and i in dy and dx[i].acc != dy[i].acc:
            c = max(c, 7)
    return c


DELAY = [0, 0, 1, 1, 2, 4, 6, 6, 8, 20, 50]
QUO = [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 5]
AUTH = [0, 0, 0, 0, 1, 1, 2, 2, 2, 3, 4]


def table(c, b, flap, R):
    """Force table: (delay, quorum, authority level). Non-decreasing in class, band, flap."""
    if flap >= R.p_warn:
        c = min(10, c + 1)
    return (DELAY[c] * (1 + b), QUO[c] + b // 2, AUTH[c])


def vmax(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def vge(a, b):
    return all(x >= y for x, y in zip(a, b))


def keyset(x, y):
    dx, dy = dict(x), dict(y)
    out = []
    for i in sorted(set(dx) | set(dy)):
        if i in dx and i in dy:
            for f in changed(dx[i], dy[i]):
                out.append((i, f, fdir(f, getattr(dx[i], f), getattr(dy[i], f))))
        else:
            out += [(i, f, "any") for f in FIELDS]
    return out


def canon(x):
    if isinstance(x, dict):
        return tuple(sorted(((canon(k), canon(v)) for k, v in x.items()), key=repr))
    if isinstance(x, (set, frozenset)):
        return tuple(sorted((canon(e) for e in x), key=repr))
    if isinstance(x, V):
        return (canon(x.scope), x.ceil, canon(x.rows), x.purpose, x.acc, x.pol, x.tier, x.end)
    if isinstance(x, (list, tuple)):
        return tuple(canon(e) for e in x)
    return x


# ----------------------------------------------------------------------------------------------
# Envelopes (T1)


def payload(a):
    return repr(sorted((k, canon(v)) for k, v in a.items() if k not in ("env", "phi")))


def sign(p, msg):
    return hashlib.sha256((KEYS.get(p, "none") + "|" + msg).encode()).hexdigest()[:16]


def act(op, t, by, phi=None, root="principal", badsig=False, **kw):
    a = {"op": op, "t": t, "by": by, **kw}
    a["phi"] = phi if phi is not None else BIG
    sig = "0" * 16 if badsig else sign(by, payload(a))
    a["env"] = (by, sig, root)
    return a


def chain_ok(a, allow_hole=False):
    by, sig, root = a["env"]
    if by != a["by"] or by not in KEYS or sig != sign(by, payload(a)):
        return False
    return allow_hole or root != "hole"


# ----------------------------------------------------------------------------------------------
# The kernel


def addp(pair, t, r, c):
    pair[0] = pair[0] * r ** (t - pair[1]) + c
    pair[1] = t


def decp(pair, t, r):
    return pair[0] * r ** (t - pair[1])


class Kernel:
    def __init__(self, R, mut=()):
        self.R = copy.deepcopy(R)
        self.mut = frozenset(mut)
        self.ver, self.created, self.live, self.lin_of, self.lins = {}, {}, set(), {}, {}
        self.cover_ever, self.marks, self.nodes, self.edges = {}, set(), {}, []
        self.reg, self.inh, self.obs, self.stale = {}, {}, {}, set()
        self.holds, self.susp, self.leases = {}, {}, []
        self.top, self.notice = None, True
        self.ev, self.nl, self.nuid, self.t = 0, 0, 0, 0
        self.ledger = []
        self.charged = set()  # the induced-growth parts that the act in progress charges

    # -- lineage helpers
    def L(self, lid):
        while self.lins[lid]["into"]:
            lid = self.lins[lid]["into"]
        return lid

    def lin(self, i):
        return self.L(self.lin_of[i])

    def snap(self, lid):
        ln = self.lins[lid]
        return tuple(sorted(((i, self.ver[i]) for i in ln["members"] if i in self.live),
                            key=lambda p: p[0]))

    def livecells(self, lid):
        return snap_cells(self.snap(lid))

    def own(self, lid):
        out = set()
        for i in self.lins[lid]["members"]:
            out |= ups(self.created[i][1])
        return out

    def anc(self, i):
        out, p = set(), self.created[i][2]
        while p:
            out.add(self.lin(p))
            p = self.created[p][2]
        return out

    def active(self):
        return sorted(lid for lid, ln in self.lins.items() if not ln["into"])

    def new_lin(self, t):
        self.nl += 1
        lid = f"L{self.nl}"
        self.lins[lid] = dict(members=set(), ob=[], flap=[Fr(0), t], life=Fr(0), a=Fr(0), ref=(),
                              rec=[], frozen={}, iv={}, ind={}, indb={}, em=[Fr(0), t], emh=[Fr(0), t], last=t,
                              settled=None, open=self.ev + 1, open_nc=-1, into=None)
        return lid

    def uid(self):
        self.nuid += 1
        return self.nuid

    def flap(self, lid, t):
        return decp(self.lins[lid]["flap"], t, self.R.r_h)

    def a_term(self, lid, t):
        ln = self.lins[lid]
        best = ln["a"]
        for i in ln["members"]:
            if i in self.live:
                best = max(best, Fr(min(3, (t - self.created[i][0]) // 20)))
        return best

    def marked(self, i, f):
        if "SM5" in self.mut:
            return any(s == ("k", i, f) for s, _, _ in self.edges)
        return (i, f) in self.marks

    def ind_th(self, part):
        if part == "own":
            return self.R.th_own
        return self.R.th_pool if part == "pool" else self.R.th_u

    def held(self, i):
        return bool(self.holds.get(i))

    def auth(self, i):
        """Access in force: the admitted version met with every active hold.

        A freeze or a suspension withdraws an allowance; it never withdraws a protection, which
        stays in force. SX14 restores the superseded, unpolarized brakes."""
        hs = self.holds.get(i, [])
        if i not in self.live:
            return None
        polar = "SX14" not in self.mut
        v = self.ver[i]
        if not (polar and is_prot(v)) and (i in self.susp or "freeze" in hs):
            return None
        for h in hs:
            if h != "freeze":
                v = h if "SX2" in self.mut else meet(v, h, polar)  # SX2 serves the target as it is
        return v

    def lpol(self, lid):
        """Polarity of an accounting lineage: all its members share one."""
        return self.ver[min(self.lins[lid]["members"])].pol

    # -- probes and floors
    def adjacency(self):
        adj = {}
        for s, d, c in self.edges:
            adj.setdefault(s, []).append((d, c))
        for s in adj:
            adj[s].sort(key=repr)
        return adj

    def probe(self, adj, i, f, d, own, mut=None):
        mut = self.mut if mut is None else mut
        start = ("k", i, f)

        def trav(c):
            return not (c == d and d != "any")

        parent, order, q = {start: None}, [], [start]
        while q:
            n = q.pop(0)
            for dst, c in adj.get(n, []):
                if trav(c) and dst not in parent:
                    parent[dst] = n
                    order.append(dst)
                    q.append(dst)
        if "KM5" in mut:
            order = order[:6]
        owned, seen, q = set(), {start}, [start]
        while q:
            n = q.pop(0)
            for dst, c in adj.get(n, []):
                ok = trav(c) or "SM13" in mut
                if ok and dst not in seen and self.nodes[dst][0] in own:
                    seen.add(dst)
                    owned.add(dst)
                    q.append(dst)
        portions = {}
        for n in order:
            cr, cost = self.nodes[n]
            if "SM12" in mut:
                grp = "own" if cr in own else cr
            elif n in owned:
                grp = "own"
            else:
                path, m = [], n
                while m != start:
                    path.append(m)
                    m = parent[m]
                grp = next(self.nodes[p][0] for p in reversed(path) if self.nodes[p][0] not in own)
            portions[grp] = portions.get(grp, 0) + cost
        work = sum(portions.values())
        uncapped = "SM11" in mut or "KM6" in mut
        price = portions.get("own", 0) + sum(
            w if uncapped else min(self.R.cap, w) for g, w in portions.items() if g != "own")
        return Fr(price), Fr(work), portions

    def pf(self, k, t):
        r = self.reg.get(k)
        if r is None:
            return Fr(0)
        cp, pk, spk = r
        old = pk * self.R.r_p ** (t - spk)
        if "KM3" in self.mut:
            return max(cp * self.R.r_p ** (t - spk), old)
        return max(cp, old)

    def floor(self, k, t):
        if "SM9" in self.mut:
            o = self.obs.get(k)
            return decp(o, t, self.R.r_p) if o else Fr(0)
        return self.pf(k, t)

    def raise_floor(self, k, v, t):
        r = self.reg.get(k)
        if r is None:
            self.reg[k] = [Fr(0), v, t]
        else:
            r[1] = max(r[1] * self.R.r_p ** (t - r[2]), v)
            r[2] = t
        old = decp(self.inh[k], t, self.R.r_p) if k in self.inh else Fr(0)
        self.inh[k] = [max(old, v), t]

    def recompute(self, t):
        adj = self.adjacency()
        for i in sorted(self.ver):
            own = self.own(self.lin(i))
            for f in FIELDS:
                for d in DIRS:
                    k = (i, f, d)
                    b = self.probe(adj, i, f, d, own)[0]
                    r = self.reg.setdefault(k, [Fr(0), Fr(0), self.created[i][0]])
                    if b != r[0]:
                        r[1] = max(r[1] * self.R.r_p ** (t - r[2]), r[0])
                        r[2] = t
                        r[0] = b

    def sigma(self, x, t):
        ids = frozenset(i for i, _ in x)
        return dict(ids=ids, marks=frozenset((i, f) for i in ids for f in FIELDS if self.marked(i, f)),
                    cover={i: frozenset(self.cover_ever.get(i, ())) for i in ids},
                    fl={(i, f, d): self.pf((i, f, d), t) for i in ids for f in FIELDS for d in DIRS},
                    t0=t)

    # -- pricing
    def price_pair(self, lid, x, y, t, sig=None, reqkeys=None, flap=None, at0=None):
        """Fixed-pair price. With `at0`, the state is continued by decay alone from time at0:
        every floor is its value at at0 decayed to t, and the own term is its value at at0."""
        def markfn(i, f):
            if sig and i in sig["ids"]:
                return (i, f) in sig["marks"]
            return self.marked(i, f)

        def coverfn(i):
            if sig and i in sig["ids"]:
                return sig["cover"][i]
            return self.cover_ever.get(i, set())

        mem = () if "SX11" in self.mut else sorted(self.lins[lid]["members"])
        c = cls_L(x, y, markfn, coverfn, mem)
        F = reqkeys if ("KM4" in self.mut and reqkeys is not None) else keyset(x, y)
        fl = []
        for k in F:
            if sig and k[0] in sig["ids"]:
                fl.append(Fr(0) if "SX13" in self.mut else sig["fl"][k] * self.R.r_p ** (t - sig["t0"]))
            elif at0 is not None:
                fl.append(self.floor(k, at0) * self.R.r_p ** (t - at0))
            else:
                fl.append(self.floor(k, t))
        s = max(fl, default=Fr(0)) if "SM7" in self.mut else sum(fl, Fr(0))
        b = max(band(self.a_term(lid, t if at0 is None else at0), self.R), band(s, self.R))
        fv = self.flap(lid, t) if flap is None else flap
        return dict(vec=table(c, b, fv, self.R), c=c, b=b, s=s, fl=fv)

    def price_req(self, lid, i, v1, v2, t):
        keys = [(i, f, fdir(f, getattr(v1, f), getattr(v2, f))) for f in changed(v1, v2)]
        c = cls(v1, v2, lambda f: self.marked(i, f))
        s = sum((self.floor(k, t) for k in keys), Fr(0))
        b = max(band(self.a_term(lid, t), self.R), band(s, self.R))
        return table(c, b, self.flap(lid, t), self.R)

    def _price(self, a, rec):
        t, R = a["t"], self.R
        if rec["kc"] is None or rec.get("brev"):
            rec["req"] = ZERO  # a brake pays no price
            return
        lid = rec["L"]
        keys = rec["rkeys"]
        fv = self.flap(lid, t) if lid else Fr(0)
        s = sum((self.floor(k, t) for k in keys), Fr(0))
        b = max(band(self.a_term(lid, t), R) if lid else 0, band(s, R))
        if rec["op"] == "rebase":
            b = max(b, band(self.lins[lid]["life"], R))
        comps = [dict(kind="req", L=lid, vec=table(rec["kc"], b, fv, R), c=rec["kc"], b=b, s=s,
                      fl=fv, x=None, y=None, sig=None)]
        if lid and "KM7" not in self.mut and "SM6" not in self.mut:
            ln, pi = self.lins[lid], self.snap(lid)
            p = self.price_pair(lid, ln["ref"], pi, t, None, keys)
            comps.append(dict(kind="cum", L=lid, x=ln["ref"], y=pi, sig=None, **p))
            for r in ln["rec"]:
                y = restrict(pi, r["Z"])
                p = self.price_pair(lid, r["x"], y, t, r["sig"], keys)
                comps.append(dict(kind="inh", L=lid, x=r["x"], y=y, sig=r["sig"], **p))
        req = ZERO
        for cpt in comps:
            req = vmax(req, cpt["vec"])
        rec["comps"], rec["req"] = comps, req

    # -- identity map, footprints, Gain
    def _post(self, lid, pre_live, pre_frozen, j, u, t, widening=False, removal=False, brake=False):
        ln, R = self.lins[lid], self.R
        snap = self.snap(lid)
        now = snap_cells(snap)
        X = now - pre_live
        Xre = X & frozenset(pre_frozen)
        for z in sorted(X):
            ln["iv"].setdefault(z, []).append([t, None])
        for z in sorted(pre_live - now):
            ln["iv"][z][-1][1] = t
        for z in now:
            ln["frozen"][z] = agg(snap, z)
        for o in ln["ob"]:
            dd = dist(pre_frozen, ln["frozen"], o["Z"], R)
            if "KM1" in self.mut and dd > 0:
                dd -= 1
            if "SX6" in self.mut and removal:
                dd = Fr(0)  # the superseded statement: a removal never displaces
            if "SX17" in self.mut and brake:
                dd = Fr(0)  # a rejected rule: a free brake is not accounted
            o["dep"] += dd
            if brake:  # the part of the excursion that brakes added; it is never removed in an era
                o["brk"] = o.get("brk", Fr(0)) + dd
        ln["life"] += dist(pre_frozen, ln["frozen"], frozenset(pre_frozen), R)
        addp(ln["flap"], t, R.r_h, 1)
        ln["last"] = t
        if X and not ("SM17a" in self.mut and widening):
            self._gain(lid, X, Xre, j, u, t, widening, brake)
        return X

    def _match(self, lid, X, Xre, anc):
        out = {}
        for pid in self.active():
            P = self.lins[pid]
            if pid == lid or pid in anc or self.lpol(pid) != self.lpol(lid):
                continue  # the overlap index is kept per polarity
            plive = self.livecells(pid)
            if "SM1" in self.mut and not plive:
                continue
            Z = set()
            for z in X:
                if z not in P["frozen"]:
                    continue
                if "SM2" in self.mut and plive and z not in plive:
                    continue
                if z in Xre:
                    if "SM20" in self.mut:
                        continue
                    T = self.lins[lid]["iv"][z][-2][1]
                    if not any(e is None or e > T for _, e in P["iv"][z]):
                        continue
                Z.add(z)
            if Z:
                out[pid] = frozenset(Z)
        return out

    def _transfer(self, j, sources, t):
        if not sources or "SM10" in self.mut or "SX13" in self.mut:
            return
        for f in FIELDS:
            if any((s, f) in self.marks for s in sources):
                self.marks.add((j, f))
            for d in DIRS:
                v = max(self.pf((s, f, d), t) for s in sources)
                if v > 0:
                    self.raise_floor((j, f, d), v, t)
        lj = self.lin(j)
        for s in sources:
            self.lins[lj]["a"] = max(self.lins[lj]["a"], self.a_term(self.lin(s), t))

    def _gain(self, lid, X, Xre, j, u, t, widening, brake=False):
        """Scope gain. For a brake revision (`brake`), every start value that Gain creates is counted
        in a brake part: the whole start value of an inherited obligation, and each induced-growth
        charge (SX19 and SX18 restore the superseded rule that leaves them out)."""
        ln, R = self.lins[lid], self.R
        anc = self.anc(j)
        fresh = X - Xre
        owns = [o for o in ln["ob"] if o["own"]]
        if not owns:
            owns = [dict(uid=self.uid(), Z=frozenset(), base={}, dep=Fr(0), th=R.theta, own=True)]
            ln["ob"].insert(0, owns[0])
        o = owns[0]
        o["Z"] = o["Z"] | fresh
        for z in fresh:
            o["base"][z] = ln["frozen"][z]
        matches = {} if ("SM19" in self.mut and widening) else self._match(lid, X, Xre, anc)
        new = []
        for pid, Zj in sorted(matches.items()):
            P = self.lins[pid]
            comp = any(comparable(u, self.created[m][1]) for m in P["members"])
            if "SM22" in self.mut:
                comp = u in self.own(pid)
            for po in P["ob"]:
                Zo = po["Z"] & Zj
                if not Zo:
                    continue
                base = {z: po["base"][z] for z in Zo}
                d0 = dist(base, ln["frozen"], Zo, R)
                dep = max(po["dep"], d0) if comp else d0
                brk = po.get("brk", Fr(0)) if comp else Fr(0)
                if brake and "SX19" not in self.mut:
                    brk = dep  # a brake revision's start value is part of the brake part
                new.append(dict(uid=self.uid(), Z=Zo, base=base, dep=dep, th=po["th"], own=False, brk=brk))
            if "SM8" not in self.mut:
                x = restrict(P["ref"], Zj)
                ln["rec"].append(dict(P=pid, Z=Zj, x=x, sig=self.sigma(x, t), open=P["open"],
                                      copy=self.ev + 1, comp=comp))
                for r in P["rec"]:
                    Zr = r["Z"] & Zj
                    if Zr:
                        ln["rec"].append(dict(r, Z=Zr, x=restrict(r["x"], Zr)))
            if comp:
                ln["flap"] = [max(self.flap(lid, t), self.flap(pid, t)), t]
            ln["life"] = max(ln["life"], P["life"])
            srcs = sorted(m for m in P["members"] if self.cover_ever[m] & Zj)
            self._transfer(j, srcs, t)
        if "SM3" in self.mut and len(new) > 1:
            Z = frozenset().union(*[n["Z"] for n in new])
            base = {}
            for z in Z:
                vs = [n["base"][z] for n in new if z in n["base"] and n["base"][z] is not None]
                base[z] = (max(v[0] for v in vs), frozenset.intersection(*[v[1] for v in vs]),
                           frozenset().union(*[v[2] for v in vs]),
                           frozenset().union(*[v[3] for v in vs]), vs[0][4],
                           frozenset().union(*[v[5] for v in vs]))
            new = [dict(uid=self.uid(), Z=Z, base=base, dep=dist(base, ln["frozen"], Z, R),
                        th=R.theta, own=False)]
        ln["ob"] += new
        matched = frozenset().union(*matches.values()) if matches else frozenset()
        Xnew = X - Xre - matched
        if "SM17b" in self.mut and matched:
            Xnew = frozenset()
        if Xnew:
            amt = R.c_ind * sum(R.mu[z] for z in Xnew)
            if "SM21" in self.mut:
                amt = R.c_ind * R.mu[min(Xnew)]
            for la in sorted(anc):
                lna = self.lins[la]
                if u in self.own(la) or "SM15" in self.mut:
                    parts = ["own"]
                else:
                    parts = [("u", u)] if "SM18" in self.mut else [("u", u), "pool"]
                for p in parts:
                    addp(lna["ind"].setdefault(p, [Fr(0), t]), t, R.r_ind, amt)
                    self.charged.add((la, p))
                    if brake and "SX18" not in self.mut:  # the brake part of the induced-growth part
                        addp(lna["indb"].setdefault(p, [Fr(0), t]), t, R.r_ind, amt)
            par = self.created[j][2]
            if par:
                pl = self.lin(par)
                if u in self.own(pl) or "SM14" in self.mut:
                    addp(self.lins[pl]["flap"], t, R.r_h, 1)

    # -- operations; each returns a refusal reason or None
    def _op_create(self, a, rec):
        j, p, v, u, t = a["id"], a.get("parent"), a["v"], a["by"], a["t"]
        if p and (p in self.susp or self.held(p)):
            return "hold"
        self.ver[j], self.created[j], self.cover_ever[j] = v, (t, u, p), set(v.scope)
        self.live.add(j)
        anc = self.anc(j)
        touching = [pid for pid in self.active()
                    if pid not in anc and self.lpol(pid) == v.pol and set(self.lins[pid]["frozen"]) & v.scope]
        share = None
        if len(touching) == 1:
            pid = touching[0]
            P = self.lins[pid]
            if ((set(P["frozen"]) & v.scope) <= self.livecells(pid)
                    and all(self.created[m][2] == p for m in P["members"])
                    and ("SM16" in self.mut or all(geq(u, self.created[m][1]) for m in P["members"]))):
                share = pid
        if share:
            lid = share
            ln = self.lins[lid]
            pre_live, pre_frozen = self.livecells(lid), dict(ln["frozen"])
            srcs = sorted(m for m in ln["members"] if m in self.live and self.ver[m].scope & v.scope)
            ln["members"].add(j)
            self.lin_of[j] = lid
            self._transfer(j, srcs, t)
        else:
            lid = self.new_lin(t)
            ln = self.lins[lid]
            ln["members"].add(j)
            self.lin_of[j] = lid
            ln["ref"] = self.snap(lid)
            pre_live, pre_frozen = frozenset(), {}
            rec["new"] = True
        self._post(lid, pre_live, pre_frozen, j, u, t)
        rec.update(L=lid, kc=KP)

    def _change_auth(self, a, i):
        if i not in self.ver or not geq(a["by"], self.created[i][1]):
            return "authority"
        if i in self.susp:
            return "suspended"
        if self.held(i):
            return "hold"
        return None

    def _weakening(self, a, v1, v2):
        """The composed predicate on the normal path: a polarity change is no revision; a change
        that narrows or removes a protection needs a ready weakening path (SX15 skips it). The
        weak_ok flag abstracts readiness at filing (the admission-time condition WP(r) states,
        Definition def:composed); it is not completion, which is a later, separate event (an
        uncancelled activation) that this reference model does not model on this path."""
        if v2 is not None and v2.pol != v1.pol:
            return "polarity"
        if weak(v1, v2) and not a.get("weak_ok") and "SX15" not in self.mut:
            return "weakening"
        return None

    def _meet_holds(self, i, v, polar):
        """v met with every active hold on i, the same composition auth() applies to the
        admitted version: used to compare the effective access of two
        candidate versions under one hold stack, not only their own raw values."""
        hs = self.holds.get(i, [])
        if not (polar and is_prot(v)) and "freeze" in hs:
            return None
        for h in hs:
            if h != "freeze":
                v = h if "SX2" in self.mut else meet(v, h, polar)
        return v

    def brake_rev(self, i, v2):
        """A revision that lowers no gate contribution: below the admitted version in the
        polarity-aware order, with the steering fields kept, and below it too once each active
        hold is composed with it the same way (Theorem T6): an until-to-
        never rise against the admitted version can license a second, unrelated end-condition
        change against a hold already at never, which this second test refuses; such a change
        takes the normal path instead. "SX26" restores the superseded rule, which read only the
        admitted version. It is a brake.

        The step-by-step overlay comparison above (a1 vs a2) is not
        enough across a run of several brake revisions under one hold. sqsubseteq_m is not
        transitive (Section 7's own remark): an until-to-never rise can let a2's own overlay
        re-trigger the until-to-never end-condition exception against a1, even though a1 itself
        is no longer the hold's own raw target -- a1 can already have drifted to the hold's own
        tier by an earlier step, independently of the target's own end condition, masking a
        change that, checked directly against the retained target, is not below it at all. The
        repair checks the new access directly against every retained target still active, not
        only against the previous step's own overlay: only when v2's own overlay is leq every
        target individually is the meet of Definition 24, item 2, actually "mechanically below
        both" there, which is the soundness condition item 2's own compatibility test exists to
        keep. "SX30" restores the superseded, overlay-only check."""
        v1 = self.ver.get(i)
        polar = "SX14" not in self.mut
        if not (v1 is not None and v2 is not None and v2 != v1 and leq(v2, v1, polar)
                and steer_ok(v2, v1)):
            return False
        if "SX26" in self.mut:
            return True
        a1, a2 = self._meet_holds(i, v1, polar), self._meet_holds(i, v2, polar)
        if a1 is None or a2 is None:
            return a1 == a2
        if not (leq(a2, a1, polar) and steer_ok(a2, a1)):
            return False
        if "SX30" not in self.mut:
            for h in self.holds.get(i, []):
                if h != "freeze" and not (leq(a2, h, polar) and steer_ok(a2, h)):
                    return False
        return True

    def _op_edit(self, a, rec):
        i, v2, t = a["id"], a["v"], a["t"]
        brev = i in self.live and self.brake_rev(i, v2)
        bad = self._change_auth(a, i)
        if bad == "hold" and brev:
            bad = None  # a hold never blocks a brake
        if bad == "suspended" and brev and "SX21" not in self.mut:
            # A brake revision on a suspended version only narrows the frozen version; the version
            # stays suspended and the lift stays the exit (SX21 restores the superseded refusal).
            bad = None
        if bad or i not in self.live:
            return bad or "stale"
        lid = self.lin(i)
        ln = self.lins[lid]
        v1 = self.ver[i]
        bad = self._weakening(a, v1, v2)
        if bad:
            return bad
        pre_live, pre_frozen = self.livecells(lid), dict(ln["frozen"])
        self.ver[i] = v2
        if i in self.susp:
            self.susp[i] = v2  # the narrowed version is the frozen version; a lift names it as parent
            if brev and "SX22" in self.mut:  # a rule that lets the brake revision end the suspension
                del self.susp[i]
        self.cover_ever[i] |= v2.scope
        # A brake revision is recorded and accounted like any change (frozen views, obligations,
        # flap, lifetime displacement, Gain, the settle clock); it pays no price and passes no gate.
        self._post(lid, pre_live, pre_frozen, i, a["by"], t, bool(v2.scope - v1.scope), brake=brev)
        if brev and "SX16" in self.mut:  # the superseded rule: a free narrowing settles a new reference
            ln["ref"], ln["rec"], ln["settled"] = self.snap(lid), [], t
        rec.update(L=lid, kc=cls(v1, v2, lambda f: self.marked(i, f)), pair=(i, v1, v2), brev=brev,
                   brake=brev,
                   rkeys=[(i, f, fdir(f, getattr(v1, f), getattr(v2, f))) for f in changed(v1, v2)])

    def _op_lift(self, a, rec):
        i, v2, t = a["id"], a["v"], a["t"]
        if i not in self.susp or not geq(a["by"], self.created[i][1]) or not a.get("ceremony"):
            return "stale"
        bad = self._weakening(a, self.susp[i], v2)
        if bad:
            return bad
        v1 = self.susp.pop(i)
        lid = self.lin(i)
        ln = self.lins[lid]
        pre_live, pre_frozen = self.livecells(lid), dict(ln["frozen"])
        self.ver[i] = v2
        self.cover_ever[i] |= v2.scope
        self._post(lid, pre_live, pre_frozen, i, a["by"], t, bool(v2.scope - v1.scope))
        rec.update(L=lid, kc=cls(v1, v2, lambda f: self.marked(i, f)), pair=(i, v1, v2),
                   rkeys=[(i, f, fdir(f, getattr(v1, f), getattr(v2, f))) for f in changed(v1, v2)])

    def _op_retire(self, a, rec):
        i, t = a["id"], a["t"]
        bad = self._change_auth(a, i)
        if bad or i not in self.live:
            return bad or "stale"
        bad = self._weakening(a, self.ver[i], None)
        if bad:
            return bad
        lid = self.lin(i)
        ln = self.lins[lid]
        pre_live, pre_frozen = self.livecells(lid), dict(ln["frozen"])
        self.live.discard(i)
        self._post(lid, pre_live, pre_frozen, i, a["by"], t, removal=True)
        rec.update(L=lid, kc=8, rkeys=[(i, f, "any") for f in FIELDS])

    def _op_merge(self, a, rec):
        u, t = a["by"], a["t"]
        l1, l2 = self.lin(a["id"]), self.lin(a["id2"])
        if l1 == l2 or u not in (self.own(l1) & self.own(l2)):
            return "authority"
        if self.lpol(l1) != self.lpol(l2):
            return "polarity"
        A, B, R = self.lins[l1], self.lins[l2], self.R
        pre_a, pre_b = dict(A["frozen"]), dict(B["frozen"])
        ob_a, ob_b = list(A["ob"]), list(B["ob"])
        A["members"] |= B["members"]
        B["into"] = l1
        A["ob"] = ob_a + ob_b
        A["flap"] = [max(self.flap(l1, t), self.flap(l2, t)), t]
        A["em"] = [max(decp(A["em"], t, R.r_em), decp(B["em"], t, R.r_em)), t]
        A["emh"] = [max(decp(A["emh"], t, R.r_em), decp(B["emh"], t, R.r_em)), t]
        A["life"], A["a"] = max(A["life"], B["life"]), max(A["a"], B["a"])
        if "SX9" in self.mut:  # the superseded rule: the maximum of each part
            for p, pair in B["ind"].items():
                cur = decp(A["ind"][p], t, R.r_ind) if p in A["ind"] else Fr(0)
                A["ind"][p] = [max(cur, decp(pair, t, R.r_ind)), t]
        else:
            # Induced growth: sum each creator's parts of both sides; a creator that joins the
            # own set moves into the own part; the pool is the sum of the remaining parts.
            own_new = self.own(l1)
            for key in ("ind", "indb"):  # the levels, and their brake parts, summed in the same way
                parts = {}
                for side in (A, B):
                    for p, pair in side[key].items():
                        if p == "pool":
                            continue
                        q = "own" if p == "own" or p[1] in own_new else p
                        parts[q] = parts.get(q, Fr(0)) + decp(pair, t, R.r_ind)
                pool = sum((v for q, v in parts.items() if q != "own"), Fr(0))
                A[key] = {q: [v, t] for q, v in parts.items()}
                if any(q != "own" for q in parts):
                    A[key]["pool"] = [pool, t]
        self.charged |= {(l1, p) for p in A["ind"]}  # a merge is checked against its summed parts
        A["ref"] = tuple(sorted(A["ref"] + B["ref"], key=lambda q: q[0]))
        A["rec"] = A["rec"] + B["rec"]
        for z, ivs in B["iv"].items():
            A["iv"][z] = sorted(A["iv"].get(z, []) + [list(x) for x in ivs],
                                key=lambda x: (x[0], x[1] is None, x[1] or 0))
        snap = self.snap(l1)
        for z, vw in pre_b.items():
            A["frozen"].setdefault(z, vw)
        for z in snap_cells(snap):
            A["frozen"][z] = agg(snap, z)
        for o in ob_a:
            o["dep"] += dist(pre_a, A["frozen"], o["Z"], R)
        for o in ob_b:
            o["dep"] += dist(pre_b, A["frozen"], o["Z"], R)
        addp(A["flap"], t, R.r_h, 1)
        A["last"] = t
        A["open"] = A["open_nc"] = self.ev + 1
        rec.update(L=l1, kc=8)

    def _op_unmark(self, a, rec):
        i, f = a["id"], a["f"]
        bad = self._change_auth(a, i)
        if bad:
            return bad
        lid = self.lin(i)
        self.marks.discard((i, f))
        self.lins[lid]["open"] = self.lins[lid]["open_nc"] = self.ev + 1
        rec.update(L=lid, kc=2 if "KM8" in self.mut else 5, rkeys=[(i, f, d) for d in DIRS])

    def _op_rebase(self, a, rec):
        i = a["id"]
        bad = self._change_auth(a, i)
        if bad:
            return bad
        lid = self.lin(i)
        ln = self.lins[lid]
        for o in ln["ob"]:
            o["base"] = {z: ln["frozen"].get(z) for z in o["Z"]}
            o["dep"] = o["brk"] = Fr(0)
        ln["open"] = ln["open_nc"] = self.ev + 1
        keys = [(m, f, d) for m in sorted(ln["members"]) for f in FIELDS for d in DIRS
                if self.marked(m, f)]
        rec.update(L=lid, kc=9, rkeys=keys)

    def _op_k10(self, a, rec):
        R2 = copy.deepcopy(self.R)
        R2.w = dict(a["w"])
        if "r_ind" in a:
            R2.r_ind = Fr(a["r_ind"])
        K2 = None
        if "SM4" not in self.mut:
            K2 = Kernel(R2, self.mut)
            for b in self.ledger:
                if b["op"] != "k10":
                    K2.submit(b, force=True)
            K2.settle(a["t"])
        # Validate or clamp every induced-growth threshold against its own
        # rederived priced level (level minus brake part) on every migration, whether or not the
        # migration names that threshold -- re-derivation alone (for example a half-life change)
        # can raise a priced level with no threshold field present. The Own, per-creator and pool
        # thresholds are each clamped only by their own parts, kept separate so that clamping one
        # never raises another by reading its part (Definition 19, item 3; Prop. T3d). "SX24"
        # restores the superseded rule, with no clamp at all. Computed here, from K2's rederived
        # state, before anything of this kernel's own state is mutated, so
        # an incompatible result can still refuse the whole migration with nothing committed.
        src = (K2 if K2 is not None else self).lins
        new_th = {}
        for f, want in (("th_own", "own"), ("th_pool", "pool"), ("th_u", None)):
            new = Fr(a[f]) if f in a else getattr(R2, f)
            if "SX24" not in self.mut:
                for lna in src.values():
                    for p, ent in lna["ind"].items():
                        if want is not None:
                            is_want = p == want
                        elif "SX25" in self.mut:
                            # The superseded rule: clamping th_u also read the Own
                            # part, which has its own, separate threshold th_own and is never a
                            # member of th_u's per-creator family.
                            is_want = p != "pool"
                        else:
                            is_want = p not in ("own", "pool")
                        if not is_want:
                            continue
                        lvl = decp(ent, a["t"], R2.r_ind)
                        brk = decp(lna["indb"][p], a["t"], R2.r_ind) if p in lna["indb"] else Fr(0)
                        new = max(new, lvl - brk)
            new_th[f] = new
        # The two per-creator-family clamps run independently and never
        # read each other's part (Own stays independent, above), but their own results can still
        # cross: a migration whose rederived per-creator and pool levels coincide raises both
        # clamps to that one level, collapsing the required strict order th_u<th_pool regardless
        # of what the migration itself proposed. Checked once, after both clamps: reject the
        # whole migration rather than install an incompatible pair. "SX28" restores the
        # superseded rule, with no such check at all.
        if new_th["th_u"] >= new_th["th_pool"] and "SX28" not in self.mut:
            return "order"
        if K2 is not None:
            for lid in self.lins:
                for o, o2 in zip(self.lins[lid]["ob"], K2.lins[lid]["ob"]):
                    o["dep"], o["brk"] = o2["dep"], o2.get("brk", Fr(0))
                    o["th"] = max(R2.theta, o["dep"])
                self.lins[lid]["life"] = K2.lins[lid]["life"]
                # Re-derive induced growth too (Definition 19, item 1), not
                # only excursion obligations, so a rule change that moves priced levels (for
                # example a half-life change) is reflected before the threshold clamp above.
                self.lins[lid]["ind"] = copy.deepcopy(K2.lins[lid]["ind"])
                self.lins[lid]["indb"] = copy.deepcopy(K2.lins[lid]["indb"])
        for f, new in new_th.items():
            setattr(R2, f, new)
        self.R = R2
        for lid in self.lins:
            self.lins[lid]["open"] = self.lins[lid]["open_nc"] = self.ev + 1
        rec.update(kc=10)

    def _op_dep_add(self, a, rec):
        for n, cost, reads, links in a["nodes"]:
            self.nodes[n] = (a["by"], cost)
            for i, f, c in reads:
                self.edges.append((("k", i, f), n, c))
                self.marks.add((i, f))
            for s, c in links:
                self.edges.append((s, n, c))
        rec.update(kc=None)

    def _op_dep_del(self, a, rec):
        gone = set(a["names"])
        for n in gone:
            self.nodes.pop(n, None)
        self.edges = [e for e in self.edges if e[0] not in gone and e[1] not in gone]
        rec.update(kc=None)

    def _brake_ok(self, a, i):
        if i not in self.ver:
            return "stale"
        lid = self.lin(i)
        if "SX23" in self.mut:
            # The superseded rule: chain-validity itself demanded replacement
            # authority for every request kind, holds and suspensions included, so a designated
            # holder with no replacement authority was refused even though BrakeOK's own
            # designation condition was met.
            if not geq(a["by"], self.created[i][1]):
                return "authority"
        elif a["by"] not in self.own(lid) and a["by"] != "H":
            return "authority"
        # The designated holder outside the quorum has a reserved account that only its own
        # brakes charge (SX10: the superseded shared account).
        acc = "emh" if a["by"] == "H" and "SX10" not in self.mut else "em"
        if decp(self.lins[lid][acc], a["t"], self.R.r_em) >= self.R.em_th:
            return "emergency"
        addp(self.lins[lid][acc], a["t"], self.R.r_em, 1)
        return None

    def _op_hold(self, a, rec):
        i, tgt = a["id"], a.get("target")
        bad = self._brake_ok(a, i)
        if bad:
            return bad
        if tgt is not None and not leq(tgt, self.ver[i], "SX14" not in self.mut) and "SX2" not in self.mut:
            return "revert"
        if tgt is not None and not steer_ok(tgt, self.ver[i]) and "SX7" not in self.mut:
            return "revert"
        polar = "SX14" not in self.mut
        if (tgt is not None and is_prot(self.ver[i]) and "SX29" not in self.mut
                and any(h != "freeze" and not overlay_comparable(tgt, h, polar)
                        for h in self.holds.get(i, []))):
            # A new hold on a protection is admitted only if its own
            # target is mechanically compatible with every other hold already active on the
            # intent; an incompatible pair (equal tier, different end conditions, no further
            # tier rise to bridge them) has no meet mechanically below both, so it is refused
            # rather than silently composed. "SX29" restores the superseded rule, with no such
            # check at all.
            return "overlay"
        entry = tgt if tgt is not None else "freeze"
        if "SX8" in self.mut:  # the superseded rule: a new hold replaces the active one
            self.holds[i] = [entry]
        else:
            self.holds.setdefault(i, []).append(entry)
        rec.update(kc=None, brake=True)

    def _op_suspend(self, a, rec):
        i = a["id"]
        bad = self._brake_ok(a, i)
        if bad:
            return bad
        self.susp[i] = self.ver[i]
        rec.update(kc=None, brake=True)

    def _op_expire(self, a, rec):
        hs = self.holds.get(a["id"])
        if hs:
            hs.pop(0)  # the earliest active hold expires
            if not hs:
                del self.holds[a["id"]]
        if "SX3" in self.mut:
            self.susp.pop(a["id"], None)
        rec.update(kc=None)

    def _op_lease(self, a, rec):
        i = a["id"]
        if self.held(i) or i in self.susp or i not in self.live:
            return "hold"
        self.leases.append([i, a["t"], a["lag"]])
        rec.update(kc=None)

    def _op_use(self, a, rec):
        i, issue, lag = self.leases[a["n"]]
        if "SX4" not in self.mut and a["t"] - lag > issue + self.R.ell:
            return "lease"
        rec.update(kc=None, use=i)

    def _tick_top(self, t):
        if self.top is not None and self.notice:
            self.top["acc"] += t - self.top["last"]
        if self.top is not None:
            self.top["last"] = t

    def _op_top_propose(self, a, rec):
        self.top = dict(t0=a["t"], acc=0, last=a["t"])
        rec.update(kc=None)

    def _op_notice(self, a, rec):
        self.notice = a["on"]
        rec.update(kc=None)

    def _op_top_commit(self, a, rec):
        if self.top is None:
            return "stale"
        waited = a["t"] - self.top["t0"] if "SX5" in self.mut else self.top["acc"]
        if waited < self.R.T_top:
            return "delay"
        self.top = None
        rec.update(kc=10)

    # -- time transitions, gates, admission
    def settle(self, t):
        done = []
        for lid in self.active():
            ln = self.lins[lid]
            ln["a"] = self.a_term(lid, t)
            tomb = not self.livecells(lid)
            if (tomb and "SX12" not in self.mut) or ln["settled"] == ln["last"]:
                continue  # a tombstone does not settle (SX12: the superseded rule)
            if t - ln["last"] >= self.R.T_s:
                ln["settled"] = ln["last"]
                if ln["ref"] != self.snap(lid) or ln["rec"]:
                    ln["ref"], ln["rec"] = self.snap(lid), []
                    self.ev += 1
                    ln["open"] = self.ev
                    done.append(lid)
        return done

    def _gates(self, a, rec):
        """Gates (1)-(3) on the prospective state. Gate (3) reads only the thresholds that the act
        charges: the obligations of its own accounting lineage and the induced-growth parts that it
        charges (SX20 restores the superseded, kernel-wide reading). When a threshold check fires,
        also record, in `rec["struct_t7i"]`, whether the
        triggering lineage or part is one this request's own narrow reading would ever have examined
        (`self.L(rec["L"])` for an excursion, `self.charged` for an induced-growth part) -- the set
        this request itself touches. Under the narrow (unmutated) reading this is always the
        triggering lineage or part itself, so the flag is always false there; under SX20's
        kernel-wide reading it can name an unrelated creator's own lineage or part instead, one
        this request's own narrow reading would never examine -- not a claim that the foreign
        charge cannot simply decay away while this request waits (CM18's own witness finds
        exactly that exit on the very refusal this flag marks). This is a
        structural check on the admission gate's own scope specification, reported as its own
        predicate "GS" (gate-scope violation, Mon.check), not as a T7(i) violation: that the
        triggering state lies outside what the request touches shows the *gate* read beyond its
        specified scope, not that no admitting path exists for the request -- a
        counterexample (regression CM18) exhibits the search locating "found" on that very same
        admission record, so GS does not imply the refusal has no exit. Nothing in
        this script establishes a genuine T7(i) violation outside a legacy flag that restores the
        superseded search; T7(i) rests on its own proof (Theorem thm:t7)."""
        kc, t, R = rec["kc"], a["t"], self.R
        if kc is None or rec.get("brev"):
            return None  # a brake passes no price gate
        wide = "SX20" in self.mut
        rec["struct_t7i"] = False
        if kc < 9 and "KM2" not in self.mut:
            narrow_lid = self.L(rec["L"]) if rec["L"] else None
            for lid in (self.active() if wide else [narrow_lid] if narrow_lid else []):
                if any(o["dep"] > o["th"] for o in self.lins[lid]["ob"]):
                    rec["struct_t7i"] = lid != narrow_lid
                    return "excursion"
        if kc < 10 and rec["L"] and self.flap(rec["L"], t) >= R.p_sup:
            return "flap"
        narrow_parts = set(self.charged)
        parts = ([(lid, p) for lid in self.active() for p in self.lins[lid]["ind"]] if wide
                 else sorted(self.charged, key=repr))
        for lid, p in parts:
            pair = self.lins[self.L(lid)]["ind"].get(p)
            if pair is not None and decp(pair, t, R.r_ind) > self.ind_th(p):
                rec["struct_t7i"] = (lid, p) not in narrow_parts
                return "induced"
        tol = (1, 0, 0) if "KM9" in self.mut else ZERO
        if not all(f + e >= q for f, e, q in zip(a["phi"], tol, rec["req"])):
            return "force"
        return None

    def submit(self, a, force=False):
        t = a["t"]
        self.settle(t)
        self._tick_top(t)
        self.t = t
        rec = dict(op=a["op"], t=t, by=a["by"], L=None, kc=None, rkeys=[], pair=None, comps=[],
                   req=ZERO, new=False, brake=False, brev=False, use=None, walk=0,
                   id=a.get("id"), id2=a.get("id2"))  # the request's own
        # id/id2 fields, read into the admission record itself -- so a predicate that needs to
        # name which identifier a refusal belongs to (NV51) reads it from the record actually
        # submitted, never by calling the trace generator a second time
        reason = None
        if not force and not chain_ok(a, "SX1" in self.mut):
            reason = "chain"
        K2 = copy.deepcopy(self)
        K2.charged = set()
        if reason is None:
            reason = getattr(K2, "_op_" + a["op"])(a, rec)
            if force:
                reason = None
        if reason is None:
            K2.recompute(t)
            K2._price(a, rec)
            if not force:
                reason = K2._gates(a, rec)
        rec["reason"], rec["admitted"] = reason, reason is None
        if reason is None:
            K2.ev += 1
            K2.ledger.append(a)
            K2._walk(rec)
            if rec["L"]:
                for m in K2.lins[rec["L"]]["members"]:
                    for f in FIELDS:
                        for d in DIRS:
                            if (m, f, d) in K2.reg:
                                K2.obs[(m, f, d)] = [K2.reg[(m, f, d)][0], t]
            if "KM10" in self.mut and rec["L"]:
                K2.lins[rec["L"]]["flap"] = [Fr(0), t]
            self.__dict__.update(K2.__dict__)
        return rec

    def _walk(self, rec):
        adj = self.adjacency()
        reached = set()
        for i, f, d in rec["rkeys"]:
            seen, q = {("k", i, f)}, [("k", i, f)]
            while q:
                n = q.pop(0)
                for dst, c in adj.get(n, []):
                    if not (c == d and d != "any") and dst not in seen:
                        seen.add(dst)
                        reached.add(dst)
                        q.append(dst)
        if "KM11" in self.mut and reached:
            reached.discard(max(reached))
        self.stale |= reached
        rec["walk"] = sum(self.nodes[n][1] for n in reached)

    def dump(self):
        lins = {lid: {k: v for k, v in ln.items()} for lid, ln in self.lins.items()}
        return canon((self.ver, self.live, self.lin_of, lins, self.marks, self.reg, self.inh,
                      self.stale, self.holds, self.susp, self.leases, self.top, self.R.w))


# ----------------------------------------------------------------------------------------------
# The monitor: property tests on the reference values

LIN_OPS = ("create", "edit", "retire", "merge", "unmark", "rebase", "lift")


def resign(a, **kw):
    params = {k: v for k, v in a.items() if k not in ("op", "t", "by", "phi", "env")}
    params.update({k: v for k, v in kw.items() if k not in ("t", "phi")})
    return act(a["op"], kw.get("t", a["t"]), a["by"], phi=kw.get("phi", BIG), root=a["env"][2],
               **params)


def resub(a, **kw):
    """Re-sign `a` with the named fields changed, keeping every other field -- phi and op
    included -- exactly as `a` already carries them. Unlike `resign` (which always resets phi
    to BIG and never changes op), this is for a repair step's own retry (`Mon._repair`):
    changing one field of an already-signed act, such as its time after a computed wait, its
    own op (a lift repaired to a plain edit once its target's suspension has ended), or
    weak_ok, without a fresh signature over the old payload fails `chain_ok` outright on the
    ordinary submission path (the signature covers every field, `t` included), so every field
    this helper changes must be re-signed, not just copied, for a repair step's own retry to
    reach the kernel at all."""
    merged = {k: v for k, v in a.items() if k != "env"}
    merged.update(kw)
    op, t, by, phi = merged.pop("op"), merged.pop("t"), merged.pop("by"), merged.pop("phi")
    return act(op, t, by, phi=phi, root=a["env"][2], **merged)


def expected_gain(pre, post, a, rec):
    """Recompute, from the state before the act, which cells were gained and from whom."""
    lid = rec["L"]
    j = a["id"]
    old = lid in pre.lins and not rec["new"]
    pre_live = pre.livecells(lid) if old else frozenset()
    X = post.livecells(lid) - pre_live
    Xre = X & frozenset(pre.lins[lid]["frozen"]) if old else frozenset()
    anc = post.anc(j)
    matches = {}
    for pid in pre.active():
        if pid == lid or pid in anc or pre.lpol(pid) != post.lpol(lid):
            continue
        P = pre.lins[pid]
        Z = set()
        for z in X:
            if z not in P["frozen"]:
                continue
            if z in Xre:
                T = pre.lins[lid]["iv"][z][-1][1]
                if not any(e is None or e > T for _, e in P["iv"][z]):
                    continue
            Z.add(z)
        if Z:
            matches[pid] = frozenset(Z)
    matched = frozenset().union(*matches.values()) if matches else frozenset()
    return lid, X, Xre, matches, X - Xre - matched, anc


def prs(K, lid, t):
    ln = K.lins[lid]
    own = decp(ln["ind"]["own"], t, K.R.r_ind) if "own" in ln["ind"] else Fr(0)
    return canon((K.flap(lid, t), ln["life"], [(o["uid"], o["Z"], o["dep"], o["th"]) for o in ln["ob"]],
                  own))


def wait_bound(b, c, th, r, cap):
    """Smallest whole wait w in [0, cap] with b * r**w + c <= th, by exact rational arithmetic
    only: no float, no log, so no floating-point estimate to correct and
    no division that a rate near 1 can send to a float 1.0 (a ZeroDivisionError
    repro, `rate = 1 - Fr(1, 10**18)`). f(w) = b*r**w + c is non-increasing in w for 0 < r < 1
    (b, c, th, r are exact `Fraction`s throughout, per tick), so the search doubles a candidate
    `hi` until f(hi) <= th or `hi` reaches `cap`, then binary-searches the exact integer boundary
    between `lo` (fails) and `hi` (passes). `cap` bounds w by the exit search's own remaining
    time horizon; returns None if no w <= cap satisfies the bound (this shows only that this
    cap is insufficient, never that no larger w would work). Condition C7's own exclusion (c
    alone meeting or exceeding th) is decided by the caller, from the charge alone, before this
    function is called in every case the caller's own flags can reach except one: under a legacy
    flag ("T7i15") the caller's own c7 test additionally requires
    b > 0 at an equal charge, so this function can still be called once, at c == th, b == 0 --
    but the leading `b + c <= th` check above answers that case at once, with 0, before it ever
    reaches the part below that can return None. So the only path that ever reaches a `None`
    return here has c < th strictly, where decay always reaches a passing w in finite time; a
    `None` there means only that this particular cap was not large enough, never that no finite
    wait would have worked. It is only at c >= th, decided by the caller and never reaching this
    function's own None-returning branch, that a larger wait can genuinely never help."""
    if b + c <= th:
        return 0
    if cap <= 0 or b <= 0:
        return None
    lo, hi = 0, 1
    while b * r ** hi + c > th:
        lo = hi
        if hi >= cap:
            return None
        hi = min(hi * 2, cap)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if b * r ** mid + c <= th:
            hi = mid
        else:
            lo = mid
    return hi


def part_levels(K, t):
    return {(lid, p): decp(pair, t, K.R.r_ind) for lid in K.active() for p, pair in K.lins[lid]["ind"].items()}


class _LoggedKernel(Kernel):
    """A `Kernel` instance temporarily promoted to this class for the
    duration of exactly one T7(i) exit search (`Mon.exit_ok`): every non-forced `submit` call it
    makes during that one call -- the top-level loop's own retries (`Mon.exit_ok`) and every
    nested repair step's own attempt (`Mon._repair`) alike, whichever line of code makes the
    call, including one a defect or a test mutation adds in a place this file's own call sites
    never anticipated -- is logged to `self._search_log`, a plain, deep-copyable dict of lists.
    A witness predicate then reads this one call's own log directly, keyed to the admission
    record that triggered it (`Mon.search_log`, below), instead of scanning a whole run's own
    worth of refusals accumulated from every exit search the run happened to make, or trusting
    one particular call site inside this file to have logged a submission that reached the
    kernel some other way. A probe copy `Mon.wait` makes internally (`Kf = copy.deepcopy(pre)`)
    inherits this class, with its own, separately deep-copied `_search_log`, but every one of
    its own submissions is forced (it is probing a trial state, never making the search's own
    decision), so nothing a probe does is ever logged here; `Kernel.submit`'s own internal
    `K2 = copy.deepcopy(self)` / `self.__dict__.update(K2.__dict__)` dance preserves whatever
    `self._search_log` already held before this call (copied along with every other attribute),
    so logging the new entry after `super().submit()` returns loses nothing already recorded."""

    def submit(self, a, force=False):
        rec = super().submit(a, force=force)
        if not force:
            entry = (a.get("op"), a.get("t"), rec["admitted"], rec["reason"])
            self._search_log["attempted"].append(entry)
            if not rec["admitted"]:
                self._search_log["refusals"].append(entry)
        return rec


class Mon:
    """Property tests on the reference values. `legacy` selects a superseded predicate, for the
    monitor controls CM1-CM4 and SX13: T4b (opening state without decay), T7i (fixed retry wait),
    T7ii (uses after expiry counted), T3b (record keys left out of the lower bound)."""

    MAX_REPAIR_DEPTH = 8  # bounded recursion for a repair step that is itself refused:
    # deep enough for every repro this script runs, never unbounded
    MAX_SEARCH_STEPS = 50  # global step budget for the whole exit search:
    # termination by construction, not by the search ever concluding a cycle proves no exit exists
    MAX_SEARCH_HORIZON = 1000  # a time horizon alongside the step budget, named separately so a
    # change to one bound alone cannot reopen a non-terminating search
    MAX_WAIT_ITERS = 200  # bounded retry-time search for Mon.wait's own flap branch:
    # deep enough for every repro this script runs, never unbounded

    def __init__(self, ref, legacy=()):
        self.legacy = frozenset(legacy)
        self.top_pending = False
        self.hist = {0: copy.deepcopy(ref)}
        self.used, self.ph, self.ownreg, self.cr, self.exp = {}, {}, {}, {}, {}
        self.last_auth, self.holdlog, self.notice, self.top0 = {}, [], [(0, True)], None
        self.inconclusive = []  # (op, reason, t) for every T7(i) exit search reported inconclusive
        self.c7fail = []  # (op, reason, t) for every T7(i) exit search reported c7fail (C7 excluded)
        self.exits = []  # (op, reason, t, gs_hit, status) for every T7(i) exit search call, in
        # the order they ran; whatever its status; `gs_hit` is this same
        # admission record's own `struct_t7i` flag, carried alongside the search's own outcome
        self.exits_by_idx = {}  # idx -> the same tuple as the matching entry in `self.exits`,
        # keyed by the admission-record index that triggered that one call: lets a predicate
        # name the specific call it is making a claim about, by the record
        # index it already has (`len(r) - 1` for the last act of a trace), rather than reading
        # "the last call this run happened to make," which a trace with more than one refused
        # act and more than one exit search can make point at the wrong call entirely.
        self.search_log = {}  # idx -> {"attempted": [...], "refusals": [...]}, the one shared
        # instrumentation record of every non-forced `submit` the search
        # kernel made during the single exit-search call that the admission record at `idx`
        # triggered (`_LoggedKernel`, above) -- replaces the superseded, whole-run-scanned
        # `self.subrefusals`/`self.retry_times` globals, which mixed every call's own nested
        # refusals and retry attempts together and logged only through the one call site each
        # expected a submission to arrive through, rather than the kernel's own `submit` itself.
        self.fails_by_idx = {}  # idx -> the exact list `Mon.check` returned for that one
        # admission record: stored by `run` from the returned value,
        # so a predicate asking whether "GS" genuinely fired on a given record reads this record's
        # own actual output, never a side-channel flag a selective mutation can set, or leave set,
        # independently of what that same call actually appended to its own `out` list. (An
        # earlier fix used a separate `self.gs_fired` set, added only inside the same `if
        # rec.get("struct_t7i"):` block as the `out.append(("GS", ...))` call -- but a mutation
        # can still split that block in two, suppressing the visible append for one status while
        # leaving the set-add untouched, or the reverse; a later counterexample does
        # exactly this. Reading `out` itself, after `check` has already decided what to append
        # and what to withhold, leaves no second place for the two to disagree.)

    # -- helpers for T3 (b) and T5 (b)
    def track(self, K, t):
        adj = K.adjacency()
        for i in sorted(K.ver):
            own = K.own(K.lin(i))
            sub = {s: [(d, c) for d, c in lst if K.nodes[d][0] in own] for s, lst in adj.items()}
            for f in FIELDS:
                for d in DIRS:
                    k = (i, f, d)
                    p, _, portions = K.probe(adj, i, f, d, own)
                    h = self.ph.setdefault(k, [])
                    if not h or h[-1][1] != p:
                        h.append((t, p))
                    wown = K.probe(sub, i, f, d, own, mut=frozenset())[1]
                    r = self.ownreg.setdefault(k, [Fr(0), Fr(0), K.created[i][0]])
                    if wown != r[0]:
                        r[1] = max(r[1] * K.R.r_p ** (t - r[2]), r[0])
                        r[2], r[0] = t, wown
                    full = K.probe(adj, i, f, d, own, mut=frozenset({"SM12"}))[2]
                    self.cr.setdefault(k, set()).update(g for g, w in full.items() if g != "own" and w)

    def bound_probe(self, k, t, r, upto=None):
        """max over s <= upto of probe_k(G_s) * r**(t - s), from the recorded probe history."""
        h = self.ph.get(k)
        if not h:
            return Fr(0)
        T = t if upto is None else upto
        best = Fr(0)
        for n, (s0, v) in enumerate(h):
            if s0 > T:
                break
            end = min(h[n + 1][0] if n + 1 < len(h) else T, T)
            best = max(best, v * r ** (t - end))
        return best

    def check(self, pre, post, a, rec, idx):
        out = []
        t, R, op, u = a["t"], post.R, a["op"], a["by"]
        adm = rec["admitted"]
        # T1
        if adm and not chain_ok(a):
            out.append(("T1", "admitted act without an authentic chain"))
        # T2
        if adm and op in ("create", "edit", "lift", "retire", "merge"):
            out += self.t2(pre, post, a, rec)
        # T3(d), required relation: the per-creator threshold stays below the pool threshold
        # (Definition 17), which a migration's clamp must keep separate from the Own threshold,
        # never raising one by reading another's level (Definition 19, item 3).
        if R.th_u >= R.th_pool:
            out.append(("T3d", f"th_u {float(R.th_u):.2f} not below th_pool {float(R.th_pool):.2f}"))
        # T3 (a), (d)
        for lid in post.active():
            ln = post.lins[lid]
            for o in ln["ob"]:
                # T3(a): the excursion bounds the displacement; priced acts keep it within theta,
                # brakes may add to it (the brake part brk) and then every priced act needs K9
                if not dist(o["base"], ln["frozen"], o["Z"], R) <= o["dep"] <= o["th"] + o.get("brk", 0):
                    out.append(("T3a", f"{lid} obligation {o['uid']}"))
            # T3(d): each part is at most its threshold plus its brake part (the charges of brake
            # revisions, decayed at the same rate); the summed other-creator parts likewise
            oth, othb = Fr(0), Fr(0)
            for p, pair in ln["ind"].items():
                v = decp(pair, t, R.r_ind)
                vb = decp(ln["indb"][p], t, R.r_ind) if p in ln["indb"] else Fr(0)
                if v > post.ind_th(p) + vb:
                    out.append(("T3d", f"{lid} part {p}"))
                if isinstance(p, tuple):
                    oth, othb = oth + v, othb + vb
            if oth > R.th_pool + othb:
                out.append(("T3d", f"{lid} summed other-creator parts {float(oth):.2f}"))
        # T3 (b), (c)
        for c in rec["comps"]:
            keys = rec["rkeys"] if c["kind"] == "req" else keyset(c["x"], c["y"])
            sig = c["sig"]
            tot = Fr(0)
            for k in keys:
                if sig and k[0] in sig["ids"]:
                    if "T3b" not in self.legacy:  # a record key counts up to the copy time
                        tot += self.bound_probe(k, t, R.r_p, upto=sig["t0"])
                else:
                    tot += self.bound_probe(k, t, R.r_p)
            lid = c["L"]
            need = band(tot, R)
            if lid in pre.lins:
                need = max(need, band(pre.a_term(pre.L(lid), t), R))
            if c["b"] < need:
                out.append(("T3b", f"{c['kind']} band {c['b']} below {need}"))
        if adm and rec["rkeys"]:
            adj = post.adjacency()
            work = sum((post.probe(adj, i, f, d, post.own(post.lin(i)))[1] for i, f, d in rec["rkeys"]),
                       Fr(0))
            if rec["walk"] > work:
                out.append(("T3c", "walk above summed work probes"))
        # T4 (a)
        if adm and op != "k10":
            for key, e in self.used.items():
                lo = self.reprice(pre, e, t)
                hi = self.reprice(post, e, t)
                if lo is None or hi is None or vge(hi, lo):
                    continue
                ids = {i for i, _ in e[2]} | {i for i, _ in e[3]} if e[0] == "pair" else {e[2]}
                if op == "unmark" and (a["id"] in ids or pre.L(e[1]) == pre.lin(a["id"])):
                    continue  # a mark removal is in the lowering list; it lowers what it names
                out.append(("T4a", f"{op} lowered {e[0]} price {lo} -> {hi}"))
        for c in rec["comps"]:
            if c["kind"] in ("cum", "inh"):
                self.used.setdefault(canon((c["L"], c["x"], c["y"], c["sig"])),
                                     ("pair", c["L"], c["x"], c["y"], c["sig"]))
        if rec["pair"]:
            i, v1, v2 = rec["pair"]
            self.used.setdefault(canon(("req", rec["L"], i, v1, v2)), ("req", rec["L"], i, v1, v2))
        # bookkeeping for expected records, then T4 (b), (b'), (c)
        if adm and op == "merge":
            l2 = pre.lin(a["id2"])
            self.exp.setdefault(rec["L"], []).extend(self.exp.pop(l2, []))
        if adm and op in ("create", "edit", "lift"):
            lid, X, Xre, matches, _, _ = expected_gain(pre, post, a, rec)
            for pid, Zp in sorted(matches.items()):
                P = pre.lins[pid]
                comp = any(comparable(u, pre.created[m][1]) for m in P["members"])
                lst = self.exp.setdefault(lid, [])
                lst.append(dict(P=pid, Z=Zp, x=restrict(P["ref"], Zp), open=P["open"], copy=post.ev,
                                comp=comp))
                for r in self.exp.get(pid, []):
                    if r["Z"] & Zp:
                        lst.append(dict(r, Z=r["Z"] & Zp, x=restrict(r["x"], r["Z"] & Zp)))
        if adm and rec["L"] and op in LIN_OPS and not rec["new"] and op not in ("unmark", "rebase") \
                and not rec["brev"]:  # a brake pays no price; T4(b) binds every priced act
            out += self.t4b(pre, post, a, rec)
        if adm and op in ("unmark", "rebase"):
            lid = rec["L"]
            keys = rec["rkeys"]
            s = sum((pre.pf(k, t) for k in keys), Fr(0))
            b = band(s, R) if op == "unmark" else max(band(s, R), band(pre.lins[lid]["life"], R))
            need = table(5 if op == "unmark" else 9, b, post.flap(lid, t), R)
            if not vge(rec["req"], need):
                out.append(("T4c", f"{op} priced below its floor"))
        # T5
        if adm:
            for lid in pre.active():
                if u in pre.own(lid):
                    continue
                if prs(pre, lid, t) != prs(post, post.L(lid), t):
                    out.append(("T5a", f"act of {u} changed the price-read state of {lid}"))
            self.track(post, t)
            if rec["L"]:
                out += self.t5b(post, rec, t)
        # BR: a brake revision lowers no gate contribution, keeps the steering fields, settles no
        # reference, and lowers no accumulator; so it cannot cheapen a later change
        if adm and rec["brev"]:
            i, lid = a["id"], rec["L"]
            pol = pre.ver[i].pol
            if not leq(post.ver[i], pre.ver[i]) or not steer_ok(post.ver[i], pre.ver[i]) or any(
                    not gge(gamma(post.ver[i], pol, c), gamma(pre.ver[i], pol, c)) for c in cmds(post, i)):
                out.append(("BR", f"brake revision of {i} lowered a gate contribution"))
            P, Q = pre.lins[lid], post.lins[lid]
            if (P["ref"], P["settled"], P["open"]) != (Q["ref"], Q["settled"], Q["open"]):
                out.append(("BR", f"brake revision of {i} settled a new reference"))
            # Gain may add records, which only raises a later required force; none may end. The
            # superseded predicate (legacy BR, monitor control CM5) also forbids the addition.
            kept = P["rec"] == Q["rec"] if "BR" in self.legacy else Q["rec"][:len(P["rec"])] == P["rec"]
            if not kept:
                out.append(("BR", f"brake revision of {i} moved a record"))
            if i in pre.susp and post.susp.get(i) != post.ver[i]:
                out.append(("BR", f"brake revision of {i} ended or bypassed its suspension"))
            if decp(Q["flap"], t, R.r_h) < decp(P["flap"], t, R.r_h) or Q["life"] < P["life"] or any(
                    o2["dep"] < o1["dep"] or o2.get("brk", 0) < o1.get("brk", 0)
                    for o1, o2 in zip(P["ob"], Q["ob"])):
                out.append(("BR", f"brake revision of {i} lowered an accumulator"))
            # T6, aligned to brake revisions too: the raw admitted-version
            # comparison above is not enough once a hold composes with it; the effective access
            # (Definition def:force's auth, the admitted version met with every active hold) must
            # also lower no gate contribution and narrow no protection.
            pa, qa = pre.auth(i), post.auth(i)
            if pa is not None and qa is not None:
                if not leq(qa, pa, "SX14" not in post.mut) or not steer_ok(qa, pa) or any(
                        not gge(gamma(qa, pol, c), gamma(pa, pol, c)) for c in cmds(post, i)):
                    out.append(("T6", f"brake revision of {i} narrowed the held access"))
            # The combined-stack comparison above (pa vs qa) does not by
            # itself show the new access stays below every individual retained target -- that is
            # exactly what sqsubseteq_m's non-transitivity can hide across a run of brake
            # revisions (the kernel-side fix and its own comment, Kernel.brake_rev, state why).
            # Checked again here, independently of the kernel's own gate, against every hold
            # still active on i after this revision, so a kernel-side defect (SX30) is caught
            # structurally, the same way SX29 is caught above for a second hold's own admission.
            polar = "SX14" not in post.mut
            if qa is not None:
                for h in post.holds.get(i, []):
                    if h != "freeze" and not (leq(qa, h, polar) and steer_ok(qa, h)):
                        out.append(("T6", f"brake revision of {i} left the access incomparable "
                                           "with a retained hold target"))
        # BF: Part XIII keeps every mechanical brake free. A brake revision whose request is
        # chain-valid, by a principal with replacement authority, on a live intent, is admitted in
        # every state, a suspended version included (pending weakenings are not modelled)
        if (not adm and op == "edit" and rec["reason"] not in ("chain", "authority", "stale")
                and a["id"] in pre.live and pre.brake_rev(a["id"], a["v"])):
            out.append(("BF", f"brake revision of {a['id']} refused ({rec['reason']})"))
        # T6
        if adm and op in ("hold", "suspend"):
            for i in post.ver:
                if not leq(post.auth(i), pre.auth(i)):
                    out.append(("T6", f"brake widened access or narrowed a protection on {i}"))
                pol = post.ver[i].pol
                if any(not gge(gamma(post.auth(i), pol, c), gamma(pre.auth(i), pol, c)) for c in cmds(post, i)):
                    out.append(("T6", f"brake lowered a gate contribution on {i}"))
                pa, qa = pre.auth(i), post.auth(i)
                if pa is not None and qa is not None and not steer_ok(qa, pa):
                    out.append(("T6", f"brake changed a steering field of {i}"))
            # The monitor independently re-checks, on the resulting
            # state, that every pair of active hold targets on one protection is mechanically
            # compatible (Definition 24, item 2) -- the same invariant the kernel's own admission
            # gate (_op_hold) enforces, checked again here so a kernel defect in that gate (SX29)
            # is caught structurally, not only by a missing refusal.
            if op == "hold":
                for i, hs in post.holds.items():
                    if i not in post.ver or not is_prot(post.ver[i]):
                        continue
                    tgts = [h for h in hs if h != "freeze"]
                    polar = "SX14" not in post.mut
                    if any(not overlay_comparable(x, y, polar)
                           for ix, x in enumerate(tgts) for y in tgts[ix + 1:]):
                        out.append(("T6", f"incomparable hold overlays active on {i}"))
            same = lambda K: canon((K.marks, K.reg, K.inh, K.ver,  # noqa: E731
                                    {lid: (ln["ob"], ln["flap"], ln["life"], ln["ind"])
                                     for lid, ln in K.lins.items()}))
            if same(pre) != same(post):
                out.append(("T6", "brake changed a price input"))
        if adm and op in ("hold", "suspend", "expire"):
            for i in post.ver:
                base = self.last_auth.get(i)
                if base is None:
                    continue
                # sqsubseteq_m does not compose across a sequence; use the transitive
                # gate-contribution order (legacy "T6seq" restores the mechanical, chained order).
                # Bound by the admitted version before the sequence, not by the access
                # in force then, which a hold already active at that point may have narrowed below
                # it; an expiry returns only toward the admitted version, never above it.
                if "T6seq" in self.legacy:
                    bad = not leq(post.auth(i), base)
                else:
                    bad = not preceq_gamma(post.auth(i), base, post.ver[i].pol, cmds(post, i))
                if bad:
                    out.append(("T6", f"access on {i} fell below the admitted version before the sequence"))
            for i in pre.susp:
                if post.auth(i) is not None and not is_prot(post.ver[i]):
                    out.append(("T6", f"suspended {i} usable without a ceremony"))
        elif adm and op in LIN_OPS:  # only an admitted change sets the admitted baseline
            # post.ver keeps a retired identifier's last version, which has
            # no effective contribution any more; a live-only baseline drops it, so the lookup
            # above finds none and skips it, instead of comparing a live auth() of None against a
            # stale pre-retirement version. "SX27" restores the superseded rule, over every
            # identifier post.ver ever held.
            ids = post.ver if "SX27" in post.mut else post.live
            self.last_auth = {i: (post.auth(i) if "T6seq" in self.legacy else post.ver[i])
                               for i in ids}
        # W: one admission predicate; a change that narrows or removes a protection was admitted on
        # the normal path, at class K6 or above, with a ready weakening path (weak_ok abstracts
        # readiness at filing, not completion, which activation without cancellation reaches later)
        if adm and op in ("edit", "retire", "lift"):
            i = a["id"]
            v1 = pre.susp.get(i, pre.ver.get(i)) if op == "lift" else pre.ver.get(i)
            v2 = None if op == "retire" else a["v"]
            if weak(v1, v2) and (not a.get("weak_ok") or (rec["kc"] or 0) < 6):
                out.append(("W", f"a change that narrows a protection of {i} skipped the weakening path"))
        # T7 (i)
        if not adm and rec["reason"] in ("excursion", "flap", "induced", "force", "suspended", "hold",
                                         "weakening"):
            status = self.exit_ok(pre, a, rec["reason"], idx)
            gs_hit = bool(rec.get("struct_t7i"))
            entry = (op, rec["reason"], t, gs_hit, status)
            self.exits.append(entry)  # `gs_hit` and `status` are set
            # together, for this one admission record, so a predicate can require both on the
            # same record (CM18 below), not merely that each happened somewhere in the run
            self.exits_by_idx[idx] = entry  # the same entry, keyed by
            # the admission-record index that triggered it, so a predicate can name the exact
            # call it is making a claim about instead of reading "the last call in this run"
            # The structural check (`rec["struct_t7i"]`, set directly by
            # the gate that saw which lineage or part triggered the refusal, Kernel._gates) does
            # not demonstrate a T7(i) violation -- reading a threshold or lineage outside the
            # request's own scope is a defect in the admission gate's scope specification, not a
            # proof that no admitting path exists; the two are distinct (a
            # same-request counterexample, regression NV52/CM18 below, shows the exit search
            # locating "found" on the very request whose gate read tripped this check). It is
            # reported under its own label, "GS" (gate-scope violation), never "T7i". A genuine
            # T7(i) violation is reported only by the search's own superseded "failure" outcome
            # under a legacy flag (self.legacy restores the historical, search-concludes-a-
            # violation design, kept only so the legacy-flag monitor controls (CM3, CM7--CM14,
            # CM17) still have something to catch); the revised search itself never returns
            # "failure" (Mon.exit_ok's own docstring). Outside those legacy flags, nothing in
            # this script reports a genuine T7(i) violation: T7(i) rests on its own proof
            # (Theorem thm:t7); the search and the gate-scope check each probe it operationally,
            # neither decides it.
            if status == "failure":
                out.append(("T7i", f"no exit from refusal '{rec['reason']}'"))
            if rec.get("struct_t7i"):
                out.append(("GS", f"gate for '{rec['reason']}' read a threshold or lineage "
                                   f"outside {op}'s own scope"))
                # No separate bookkeeping set here -- `out` is this
                # record's own output, and `run` stores the list `check` returns, verbatim, in
                # `self.fails_by_idx[idx]`. A predicate asking whether
                # "GS" genuinely fired on this record reads that stored list directly, so there is
                # no second place for a mutation to leave out of step with what was actually
                # appended above (CM18/`gs_distinct`, below).
            if status == "inconclusive":
                self.inconclusive.append((op, rec["reason"], t))
            elif status == "c7fail":
                self.c7fail.append((op, rec["reason"], t))
        # T7 (ii)
        if adm and op == "hold":
            self.holdlog.append([a["id"], t, None])
        if adm and op == "expire":
            for h in self.holdlog:
                if h[0] == a["id"] and h[2] is None:
                    h[2] = t
        if adm and op == "use":
            for i, h, e in self.holdlog:
                lim = h + R.ell + R.eps
                active = e is None or t < e or "T7ii" in self.legacy
                if i == rec["use"] and (e is None or e >= lim) and t > lim and active:
                    out.append(("T7ii", f"use of {i} at {t} after {lim}"))
        # T8
        if adm and op == "notice":
            self.notice.append((t, a["on"]))
        if adm and op == "top_propose":
            self.top0, self.top_pending = t, True
        if (self.top_pending and not adm and op in ("hold", "suspend") and u == "H"
                and rec["reason"] in ("emergency", "authority") and a["id"] in pre.ver):
            lid = pre.lin(a["id"])
            if decp(pre.lins[lid]["emh"], t, R.r_em) < R.em_th:
                out.append(("T8", f"outside brake on {a['id']} refused during the delay"))
        if adm and op == "top_commit":
            self.top_pending = False
            got, pts = 0, self.notice + [(t, None)]
            for (s0, on), (s1, _) in zip(pts, pts[1:]):
                lo, hi = max(s0, self.top0), min(s1, t)
                if on and hi > lo:
                    got += hi - lo
            if got < R.T_top:
                out.append(("T8", f"top-class change after {got} of delivered notice time"))
        return out

    def t2(self, pre, post, a, rec):
        out, t, u, op, R = [], a["t"], a["by"], a["op"], post.R
        for pid in pre.active():
            if op == "rebase":
                break
            q = post.L(pid)
            P, Q = pre.lins[pid], post.lins[q]
            ok = (post.flap(q, t) >= pre.flap(pid, t) and Q["life"] >= P["life"]
                  and post.a_term(q, t) >= pre.a_term(pid, t)
                  and decp(Q["em"], t, R.r_em) >= decp(P["em"], t, R.r_em)
                  and self.ind_kept(P, Q, post.own(q), t, R))
            for o in P["ob"]:
                if not any(o2["uid"] == o["uid"] and o2["dep"] >= o["dep"] and o2["Z"] >= o["Z"]
                           for o2 in Q["ob"]):
                    ok = False
            if not ok:
                out.append(("T2a", f"accounting of {pid} lowered"))
        if not pre.marks <= post.marks:
            out.append(("T2c", "a source lost a mark"))
        if op in ("retire", "merge"):
            return out
        lid, X, Xre, matches, Xnew, anc = expected_gain(pre, post, a, rec)
        j = a["id"]
        L = post.lins[lid]
        if op == "create" and not rec["new"]:
            if not all(geq(u, pre.created[m][1]) for m in pre.lins[lid]["members"]):
                out.append(("T2e", "share without the authority condition"))
            srcs = [m for m in pre.lins[lid]["members"] if m in pre.live and pre.ver[m].scope & a["v"].scope]
            out += self.t2c(pre, post, j, srcs, t)
        if lid in pre.lins and not rec["new"] and post.own(lid) != pre.own(lid):
            out.append(("T2e", "own set changed outside a merge"))
        covered = frozenset().union(*[o["Z"] for o in L["ob"] if o["own"]]) if L["ob"] else frozenset()
        if not post.livecells(lid) <= covered:
            out.append(("T2f", "a governed cell is in no own obligation"))
        for pid, Zp in sorted(matches.items()):
            P = pre.lins[pid]
            comp = any(comparable(u, pre.created[m][1]) for m in P["members"])
            for po in P["ob"]:
                Zo = po["Z"] & Zp
                if not Zo:
                    continue
                base = {z: po["base"][z] for z in Zo}
                d0 = dist(base, L["frozen"], Zo, R)
                need = max(po["dep"], d0) if comp else d0
                cand = [o for o in L["ob"] if o["Z"] >= Zo and o["th"] == po["th"]
                        and all(o["base"].get(z) == base[z] for z in Zo)]
                if not cand:
                    out.append(("T2f", f"obligation of {pid} on {sorted(Zo)} not inherited"))
                elif max(o["dep"] for o in cand) < need:
                    out.append(("T2b", f"inherited excursion below {need}"))
            if comp and post.flap(lid, t) < pre.flap(pid, t):
                out.append(("T2b", "flap not carried"))
            if L["life"] < P["life"]:
                out.append(("T2b", "lifetime displacement not carried"))
            srcs = [m for m in P["members"] if pre.cover_ever[m] & Zp]
            out += self.t2c(pre, post, j, srcs, t)
        if Xnew:
            amt = R.c_ind * sum(R.mu[z] for z in Xnew)
            for la in sorted(anc):
                parts = ["own"] if u in pre.own(la) else [("u", u), "pool"]
                for p in parts:
                    before = decp(pre.lins[la]["ind"][p], t, R.r_ind) if p in pre.lins[la]["ind"] else Fr(0)
                    after = decp(post.lins[la]["ind"][p], t, R.r_ind) if p in post.lins[la]["ind"] else Fr(0)
                    if after - before != amt:
                        out.append(("T2f", f"new cells charged {after - before} at {la} part {p}, not {amt}"))
        return out

    @staticmethod
    def ind_kept(P, Q, qown, t, R):
        """Induced growth is not lower; a part of a creator that joined the own set counts in
        the own part, and the pool keeps at least the parts that stay other."""
        def lv(D, p):
            return decp(D[p], t, R.r_ind) if p in D else Fr(0)
        for p in P["ind"]:
            if p == "pool":
                need = sum((lv(P["ind"], q) for q in P["ind"] if q not in ("own", "pool") and q[1] not in qown),
                           Fr(0))
                if lv(Q["ind"], "pool") < need:
                    return False
                continue
            q = "own" if p == "own" or p[1] in qown else p
            if lv(Q["ind"], q) < lv(P["ind"], p):
                return False
        return True

    def t2c(self, pre, post, j, srcs, t):
        out = []
        for f in FIELDS:
            if any((s, f) in pre.marks for s in srcs) and (j, f) not in post.marks:
                out.append(("T2c", f"mark on {f} not transferred to {j}"))
            for d in DIRS:
                need = max((pre.pf((s, f, d), t) for s in srcs), default=Fr(0))
                if post.pf((j, f, d), t) < need:
                    out.append(("T2c", f"floor of ({j},{f},{d}) not transferred"))
        return out

    def reprice(self, K, e, t):
        lid = e[1]
        if lid not in K.lins:
            return None
        lid = K.L(lid)
        if e[0] == "pair":
            return K.price_pair(lid, e[2], e[3], t, e[4])["vec"]
        _, _, i, v1, v2 = e
        if i not in K.ver:
            return None
        return K.price_req(lid, i, v1, v2, t)

    def t4b(self, pre, post, a, rec):
        out, t, lid = [], a["t"], rec["L"]
        if lid not in pre.lins:
            return out
        P = pre.lins[pre.L(lid)]
        cum = [c for c in rec["comps"] if c["kind"] == "cum"]
        x = cum[0]["x"] if cum else post.lins[lid]["ref"]
        y = cum[0]["y"] if cum else post.snap(lid)
        S0 = self.hist.get(P["open"])
        if S0 is not None and lid in S0.lins:
            at0 = None if "T4b" in self.legacy else S0.t  # the opening state continued by decay
            bound = S0.price_pair(S0.L(lid), x, y, t, at0=at0)["vec"]
            if not vge(rec["req"], bound):
                out.append(("T4b", f"Req* {rec['req']} below {bound}"))
        pi = post.snap(lid)
        for r in self.exp.get(lid, []):
            if P["open_nc"] > r["copy"]:
                S0, holder, fl = self.hist.get(P["open_nc"]), lid, None
            else:
                S0, holder = self.hist.get(r["open"]), r["P"]
                fl = None if r["comp"] else post.flap(lid, t)
            if S0 is None or holder not in S0.lins:
                continue
            at0 = None if "T4b" in self.legacy else S0.t
            bound = S0.price_pair(S0.L(holder), r["x"], restrict(pi, r["Z"]), t, flap=fl, at0=at0)["vec"]
            if not vge(rec["req"], bound):
                out.append(("T4b'", f"Req* {rec['req']} below inherited bound {bound}"))
        return out

    def t5b(self, K, rec, t):
        out, R = [], K.R
        lid = rec["L"]
        for c in rec["comps"]:
            keys = rec["rkeys"] if c["kind"] == "req" else keyset(c["x"], c["y"])
            sig = c["sig"]
            tot = Fr(0)
            for k in keys:
                if sig and k[0] in sig["ids"]:
                    tot += sig["fl"][k] * R.r_p ** (t - sig["t0"])
                    continue
                r = self.ownreg.get(k)
                own = max(r[0], r[1] * R.r_p ** (t - r[2])) if r else Fr(0)
                inh = decp(K.inh[k], t, R.r_p) if k in K.inh else Fr(0)
                tot += own + R.cap * len(self.cr.get(k, ())) + inh
            lim = max(band(K.a_term(lid, t), R), band(tot, R))
            if rec["op"] == "rebase" and c["kind"] == "req":
                lim = max(lim, band(K.lins[lid]["life"], R))
            if c["b"] > lim:
                out.append(("T5b", f"{c['kind']} band {c['b']} above the bound {lim}"))
        return out

    def _repair(self, K, subact, depth, deadline):
        """Try to get `subact` itself admitted against `K` (which it
        mutates in place on success), applying this search's own per-reason repairs
        recursively to a refusal of the repair step itself -- a lift, a parent's lift, or any
        other action this search proposes -- not only to the original request's own refusal.
        The previous rounds' repair branches submitted such a step once and either discarded
        its own refusal outright (every reason, for the suspended-parent lift inside the
        'hold' branch) or followed only two of its possible reasons ('flap' and 'induced', for
        the direct lift inside the 'suspended' branch), falling through to resign the original
        request regardless, which only replays its own unchanged refusal forever. This helper
        instead treats a refused repair step exactly like a refused request: look at its own
        reason, apply the matching repair, and retry, bounded by `depth` so the recursion
        always terminates. It returns `(True, t)` once `subact` is admitted, at the time `t`
        the last attempt ran at; `("c7fail", t)` if a nested induced-growth or flap repair
        meets a genuine C7 exclusion (no finite wait repairs it); `("legacy_hold", t)` if a
        legacy flag ("T7i8", "T7i10c") deliberately withholds the matching repair to keep an
        existing control meaningful; or `(None, t)` in every other case this routine cannot
        resolve -- the bound exhausted, or a refusal reason it does not recognize. The caller
        treats these two differently (`exit_ok` below): on `(None, t)` it reports
        "inconclusive" at once, a gap in this search's own reach, never routed through the
        recurrence test; on `("legacy_hold", t)` it falls through and resigns the original
        request anyway, exactly as every earlier round's repair branch did on a refusal it did
        not follow, reproducing that superseded behaviour deliberately, so the caller's own
        recurrence test (the identical (reason, time, blocking state) triple seen
        twice) is still the one and only way "failure" is ever reported on that flag -- never
        this helper, and never a single unresolved repair step by itself. Every submission this
        helper itself makes on a nested step -- not only the original request's own refusal,
        which the caller already records -- is logged by `K.submit` itself (`_LoggedKernel`),
        keyed to this call by the admission-record index the caller
        passed to `exit_ok`, so a witness can assert that its own advertised intermediate
        blocker actually happened on this exact call, not only that the search eventually
        reported "found" somewhere in the run.

        One case needs its own rule, not only recursion: a lift straight to a suspended
        version's own wide target can be refused 'excursion', because the lift's own
        displacement, not only the later resign's, can push an obligation over its threshold
        (`tr_excursion_after_suspend`, item NV48). A plain retry gets nowhere, and this
        identifier cannot be rebased while it is still suspended (`_op_rebase` refuses a
        suspended id the same way any other act does). An *unchanged*-version lift -- to the
        frozen version itself, which changes no field and so adds no displacement, though not
        a zero-force change in its own right (its own required force is still read and met,
        Definition `def:admission`) -- ends the suspension; only then does the ordinary
        excursion repair (a rebase) apply, and the original target is retried as a plain edit,
        no longer suspended. This second repro needs no special rule, only
        the recursion itself: a parent's own lift, even an unchanged one, can be refused 'flap'
        (flap blocks every act subject to its gate, a reaffirming lift included -- a brake
        revision bypasses that gate and is not priced, so flap does not block one of those),
        and following that reason, the same way the top-level loop already follows it for the
        original request, is what admits it (`tr_flap_blocked_parent_lift`, item NV49).

        A merge's excursion repair rebases every lineage the merge itself names, `id` and, if
        present, `id2`: a merge's own obligations are the union of both
        input lineages' own obligations (`Kernel._op_merge`), so the charge that trips the
        prospective excursion gate can belong to either side -- rebasing only `id` leaves the
        other side's own charge untouched and the search recurs on the same refusal forever
        (a repro: a merge whose second input alone carries the excursion)."""
        def retry(a, **kw):
            # "T7i0" restores the superseded retry (an adversarial self-probe, item CM15): a
            # plain dict copy of a changed field, carrying the old payload's signature forward
            # unchanged, which fails chain_ok on the very next submission.
            return dict(a, **kw) if "T7i0" in self.legacy else resub(a, **kw)
        if subact["t"] > deadline:
            return None, subact["t"]  # the horizon is checked before
            # every retry submission, a nested repair step's own included, not only at the top
            # of exit_ok's own loop -- a gap in this search's own reach, never a demonstrated
            # cycle
        rec = K.submit(subact)  # logged to `K._search_log` by `_LoggedKernel.submit` itself,
        # whether admitted or refused; superseded `self.subrefusals`
        # removed, a whole-run-scanned global that mixed every exit search's own nested
        # refusals together instead of keeping each call's own log to itself
        if rec["admitted"]:
            return True, subact["t"]
        if depth <= 0:
            return None, subact["t"]
        reason, t = rec["reason"], subact["t"]
        if reason == "excursion":
            if subact["op"] == "lift" and subact["id"] in K.susp:
                unchanged = act("lift", t, subact["by"], id=subact["id"], v=K.susp[subact["id"]],
                                 ceremony=True, weak_ok=True)
                fix, t2 = self._repair(K, unchanged, depth - 1, deadline)
                if fix is not True:
                    return fix, t2
                return self._repair(K, retry(subact, op="edit", t=t2), depth - 1, deadline)
            K.submit(act("rebase", t, subact["by"], id=subact["id"]))
            if subact.get("id2") and "T7i12" not in self.legacy:
                # "T7i12" (an adversarial self-probe) restores the superseded repair that
                # rebases only `id`, never a merge's own second input `id2`: the charged
                # obligation can belong to either side.
                K.submit(act("rebase", t, subact["by"], id=subact["id2"]))
            return self._repair(K, subact, depth - 1, deadline)
        if reason in ("flap", "induced"):
            if "T7i8" in self.legacy:
                # "T7i8" means this search follows flap and induced only for the
                # original request itself, at the top of the loop below, never for a nested
                # repair step. "legacy_hold", not plain None, marks this: the caller must still
                # fall through to resigning the original request and the recurrence test, the
                # one way the superseded search's own discarded refusal ever surfaces as a
                # false "failure" (control CM12) -- a genuine, unflagged exhaustion instead
                # reports "inconclusive" directly, never through that recurrence.
                return "legacy_hold", t
            w = self.wait(K, subact, reason, deadline)
            if w == "c7fail":
                return "c7fail", t  # condition C7 fails for this repair step itself
            if w == "inconclusive":
                return None, t  # the wait's own bound is exhausted: a gap in this search's
                # own reach, never a demonstrated cycle
            return self._repair(K, retry(subact, t=t + w), depth - 1, deadline)
        if reason == "weakening":  # condition C9: the weakening path completes
            if "T7i10c" in self.legacy:
                # "T7i10c" (the adversarial self-probe's own control) means the search's lift
                # never carries weak_ok; this routine must not silently restore it for a nested
                # refusal either, or it would repair exactly the gap that flag exists to leave
                # open (control CM10). "legacy_hold" for the same reason as above.
                return "legacy_hold", t
            return self._repair(K, retry(subact, weak_ok=True), depth - 1, deadline)
        if reason == "hold":
            hcands = [i for i in (subact.get("id"), subact.get("parent")) if i in K.holds]
            if hcands:
                K.submit(act("expire", t, subact["by"], id=hcands[0]))
                return self._repair(K, subact, depth - 1, deadline)
            scands = [i for i in (subact.get("id"), subact.get("parent")) if i in K.susp]
            if not scands:
                return None, t
            sid = scands[0]
            lift = act("lift", t, K.created[sid][1], id=sid, v=K.susp[sid], ceremony=True,
                        weak_ok=True)
            fix, t2 = self._repair(K, lift, depth - 1, deadline)
            if fix is not True:
                return fix, t2
            return self._repair(K, retry(subact, t=t2), depth - 1, deadline)
        if reason == "suspended":
            sid = subact.get("id")
            if sid not in K.susp:
                return None, t
            lift = act("lift", t, K.created[sid][1], id=sid, v=K.susp[sid], ceremony=True,
                        weak_ok=True)
            fix, t2 = self._repair(K, lift, depth - 1, deadline)
            if fix is not True:
                return fix, t2
            return self._repair(K, retry(subact, t=t2), depth - 1, deadline)
        return None, t  # an order, overlay, revert, authority or other reason not recognized

    def exit_ok(self, pre, a, reason, idx=None):
        """Thin wrapper around `_exit_search`: promotes the search's own
        deep-copied kernel `K` to `_LoggedKernel` so every non-forced submission it makes, the
        top-level loop's own and every nested repair step's alike, is logged to `K._search_log`
        regardless of which of `_exit_search`'s own many return points is taken, then files that
        log into `self.search_log[idx]`, keyed by the admission-record index that triggered
        this call, so a witness predicate can read exactly this one call's own instrumentation.
        See `_exit_search` for the search itself; its own docstring (below, carried over
        unchanged) still describes the search's outcomes and history."""
        K = copy.deepcopy(pre)
        K.__class__ = _LoggedKernel
        K._search_log = {"attempted": [], "refusals": []}
        status = self._exit_search(K, a, reason)
        if idx is not None:
            self.search_log[idx] = K._search_log
        return status

    def _exit_search(self, K, a, reason):
        """The reference exit search for T7(i): a bounded, best-effort *witness-finder*, never a
        decision procedure, generalized to every reason this search
        handles. It
        has exactly three outcomes in its own, revised right: "found" (an exit is
        demonstrated, by actually reaching it); "inconclusive" (a known gap in this search's
        own reach -- the step budget or the time horizon below is exhausted, a nested repair
        step (`_repair`) cannot resolve within its own bounded recursion, or a refusal reason
        this routine does not recognize -- carrying no claim either way about whether an
        admitting path actually exists: neither a demonstrated exit nor a demonstrated absence
        of one, only this one search's own limit); or "c7fail" (condition C7 genuinely fails for some
        charge on the path, which is not a T7(i) violation either; T7's own statement is
        conditional on C7). It never reports "failure": a heuristic search cannot demonstrate
        the *absence* of an exit, so repeating a search state, or exhausting a bound, shows
        only that this search's own strategy made no further difference, never that no exit
        exists. A separate structural check (`Kernel._gates`, `rec["struct_t7i"]`) inspects
        which lineage or part actually triggered the refusal, but it reports a defect in the
        admission gate's own scope specification -- its own predicate, "GS" -- never a T7(i)
        violation: that a gate read outside the request's own scope does
        not show no admitting path exists, and `Mon.check` below keeps the two reports distinct,
        reading `rec["struct_t7i"]` into "GS" and this search's own superseded "failure" alone
        into "T7i". Outside a legacy flag, nothing in this script reports a genuine T7(i)
        violation; T7(i) rests on its own proof (Theorem thm:t7). ("failure" survives
        only under a legacy flag, below, which restores a superseded, search-concludes-a-
        violation design so that the legacy-flag monitor controls (CM3, CM7--CM14, CM17), built
        against that superseded design,
        still have a false "failure" to catch; the revised path above never reaches it.)

        Termination is now by construction, in two independent ways,
        not by any search strategy's own say-so: `MAX_SEARCH_STEPS` bounds the number of
        repair-and-retry rounds this loop runs, `MAX_SEARCH_HORIZON` bounds how far simulated
        time may advance over the whole call, and `Mon.wait`'s own flap branch is separately
        bounded (`MAX_WAIT_ITERS`) rather than iterating an unbounded formula. Exceeding either
        bound reports "inconclusive", exactly like any other gap in this search's own reach.

        "T7i10" restores the oldest superseded search: one repair under the reason first
        reported, expiring the request's own id if it names one, else its parent, with one
        retry (boolean, "failure" on anything else, no inconclusive state of its own). The
        repaired search instead follows the request's own current refusal reason after each
        repair, expiring whichever of the request's id or parent is actually held, or lifting
        whichever is actually suspended, and continues through any number of successive
        blockers, stopping once admitted ("found") or, in the revised path, once its own step
        budget or time horizon is exhausted ("inconclusive"). Superseded legacy variants kept
        for the monitor controls instead stop on a recurring (reason, time, blocking state)
        triple and call that "failure" -- nothing further would differ by trying the same
        repair again, under *that* superseded design's own narrower repair menu, but a cycle in
        one search's own limited strategy is not a proof no exit exists, which is exactly why
        the revised path drops this conclusion rather than merely refining its key. The blocking
        state (the count of remaining holds, and whether a suspension is still in force, on the
        request's own id and parent) is part of that triple, not only the reason and the time:
        two successive repairs can report the same
        reason at the same time while still reducing the blocking state, as three successive
        holds on one target do, so the reason-and-time pair alone recurs too early, before the
        state actually stops moving; a held parent whose own id the superseded search expired
        instead gave a second, unrelated false report. "T7i9" restores that superseded,
        reason-and-time-only recurrence check, with no blocking-state term. In the revised path,
        "inconclusive" is also reported for a 'hold' refusal whose own id and parent are neither
        held nor suspended: this paper's own unmutated kernel actually reaches that branch, not
        only a hypothetical future kernel variant with a blocker further up the tree (item NV46) --
        through a retired identifier, which a lease refuses for 'hold' (Definition 24's own
        reuse of that name for "not live") with no held or suspended id anywhere to repair. This
        is also where a repair step this search cannot resolve within its own bounded recursion
        is reported (below). "T7i4" restores the superseded repair steps this search
        fixed: a repair action (a lift, or the suspended-parent lift inside the 'hold' branch)
        is submitted once, with its own refusal, if any, discarded outright rather than
        repaired in turn (`_repair`'s own docstring), which gave a false "failure" on two
        reproductions the search's own recursion now resolves (`tr_excursion_after_suspend`,
        `tr_flap_blocked_parent_lift`; items NV48, NV49; control CM13). (The controls that this
        superseded design's own "failure" conclusion exists to catch are CM3 and CM7--CM14 and
        CM17, every one that restores a legacy T7(i) exit-search flag -- not every monitor
        control; CM1, CM2, CM4--CM6 and CM15--CM16 restore an unrelated predicate or an
        unrelated part of this same search.)"""
        t = a["t"]
        deadline = t + self.MAX_SEARCH_HORIZON  # an absolute cutoff,
        # threaded through every wait and repair below, checked before every retry submission,
        # not only at the top of this loop -- a wait or a nested repair step can otherwise
        # advance `t` past the horizon in one jump and admit the retry before the loop's own
        # top-of-iteration check ever runs again (a repro: a decaying rate of
        # 999/1000 needs an elapsed wait of 1098 ticks, reaching tick 1101, against a 1000-tick
        # horizon, admitted at once)
        if "T7i10" in self.legacy:
            if reason == "excursion":
                K.submit(act("rebase", t, a["by"], id=a["id"]))
                return "found" if K.submit(resign(a))["admitted"] else "failure"
            if reason in ("flap", "induced"):
                w = math.ceil(math.log(K.R.p_sup / K.R.p_reuse) / math.log(1 / K.R.r_h))
                if reason == "induced":
                    w = 2 * w
                return "found" if K.submit(resign(a, t=t + w))["admitted"] else "failure"
            if reason == "force":
                return "found" if K.submit(resign(a))["admitted"] else "failure"
            if reason == "weakening":
                return "found" if K.submit(resign(a, weak_ok=True))["admitted"] else "failure"
            if reason == "suspended":
                v = a.get("v", K.susp.get(a["id"]))
                return ("found" if K.submit(act("lift", t, a["by"], id=a["id"], v=v,
                                                 ceremony=True))["admitted"] else "failure")
            hid = a.get("id") or a.get("parent")
            K.submit(act("expire", t, a["by"], id=hid))
            return "found" if K.submit(resign(a))["admitted"] else "failure"
        if reason in ("flap", "induced") and "T7i" in self.legacy:  # the superseded fixed wait
            w = math.ceil(math.log(K.R.p_sup / K.R.p_reuse) / math.log(1 / K.R.r_h))
            if reason == "induced":
                w = 2 * w
            return "found" if K.submit(resign(a, t=t + w))["admitted"] else "failure"

        def block_state():
            ids = [x for x in (a.get("id"), a.get("parent")) if x]
            return tuple(sorted((i, len(K.holds.get(i, [])), i in K.susp) for i in ids))

        legacy_progress = "T7i9" in self.legacy  # superseded: reason and time alone
        old_repair = "T7i4" in self.legacy  # superseded: discard a repair step's own refusal
        old_exit = bool(self.legacy & {"T7i4", "T7i8", "T7i9", "T7i10c", "T7i12"})
        # Only these legacy flags (T7i10 and plain "T7i" already returned above)
        # still route a recurring search state to "failure"; the revised path below never does
        steps = 0
        seen = set()
        while True:
            steps += 1
            if steps > self.MAX_SEARCH_STEPS or t > deadline:
                return "inconclusive"  # the global step budget or time horizon is exhausted:
                # termination by construction, never by the search's
                # own exhaustion standing in for a proof
            if reason == "excursion":
                fix_id2 = a.get("id2") and "T7i12" not in self.legacy
                # "T7i12" (self-probe) restores the superseded repair that rebases only `a["id"]`,
                # never a merge's own second input, reproducing a repro
                rebase_act = act("rebase", t, a["by"], id=a["id"])
                if old_repair:
                    K.submit(rebase_act)
                    if fix_id2:
                        K.submit(act("rebase", t, a["by"], id=a["id2"]))
                else:
                    fix, t = self._repair(K, rebase_act, self.MAX_REPAIR_DEPTH, deadline)
                    if fix == "c7fail":
                        return "c7fail"
                    if fix is None:
                        return "inconclusive"  # the bound is exhausted, or a reason this
                        # routine does not recognize: a gap in its own reach, never a
                        # demonstrated cycle
                    # fix is True or "legacy_hold": fall through and resign the original
                    # request. "legacy_hold" only arises under a legacy flag that deliberately
                    # withholds a repair this search would otherwise make, reproducing the
                    # superseded search's own discarded refusal, so the recurrence test below
                    # is still the one and only way this search ever reports "failure" on that
                    # flag (controls CM10, CM12).
                    if fix_id2 and fix is True:
                        # A merge's own excursion can belong to either input lineage, not only
                        # `a["id"]`: rebase the second input too, through
                        # the same nested repair, before retrying the merge itself.
                        fix2, t = self._repair(K, act("rebase", t, a["by"], id=a["id2"]),
                                                self.MAX_REPAIR_DEPTH, deadline)
                        if fix2 == "c7fail":
                            return "c7fail"
                        if fix2 is None:
                            return "inconclusive"
            elif reason in ("flap", "induced"):
                if "T7i13" not in self.legacy:
                    # `a` itself is never updated as `t` advances across
                    # this loop's own earlier iterations (an excursion repair's own rebase, a
                    # hold's own expiry or lift), so a later call here, with `a` still carrying
                    # whatever time it had at the top-level request's own original refusal,
                    # makes `wait` below compute "before" and "after" state, and its own cap, as
                    # if starting from that stale time -- double-counting whatever decay already
                    # happened between then and now, and potentially demanding a far longer wait
                    # than the state actually still in force needs. Carrying the current `t`
                    # forward into `a` keeps every subsequent call reading the state as it
                    # actually stands at the time this retry would actually be submitted.
                    # "T7i13" restores the superseded, stale-`a` behaviour for the control.
                    a = resign(a, t=t)
                w = self.wait(K, a, reason, deadline)
                if w == "c7fail":
                    return "c7fail"  # condition C7 fails: the claim makes no statement
                if w == "inconclusive":
                    return "inconclusive"  # the bounded retry-time search gave up:
                    # a gap in this search's own reach, never a demonstrated cycle
                t += w
            elif reason == "force":
                pass  # resign carries full force already
            elif reason == "weakening":  # condition C9: the weakening path completes
                a = dict(a, weak_ok=True)
            elif reason == "suspended":
                # The lift's own target may itself narrow the suspended version (condition C9
                # again, on the lift, not only on the later resign): offer weak_ok on the lift
                # too, or a narrowing lift is refused for 'weakening' and the loop below would
                # chase that reason against the wrong action (the lift, not a; found by the
                # adversarial probe, trace tr_suspend_hold_weaken_lift, item NV40 below).
                v = a.get("v", K.susp.get(a["id"]))
                wok = "T7i10c" not in self.legacy
                liftreq = act("lift", t, a["by"], id=a["id"], v=v, ceremony=True, weak_ok=wok)
                if old_repair:
                    lrec = K.submit(liftreq)
                    # The superseded repair ("T7i4", and "T7i8" before it for flap/induced
                    # alone): a lift straight to a's own wide target can itself be refused for
                    # any reason -- 'excursion' included, not only 'flap' or 'induced' -- and
                    # discarding that refusal falls straight through to resign(a), which only
                    # replays 'suspended' at the same t forever and reports a false failure,
                    # even though repairing the lift itself (this search's own recursion, via
                    # `_repair`) admits it.
                    if (not lrec["admitted"] and lrec["reason"] in ("flap", "induced")
                            and "T7i8" not in self.legacy):
                        w = self.wait(K, liftreq, lrec["reason"], deadline)
                        if w == "c7fail":
                            return "c7fail"
                        if w == "inconclusive":
                            return "inconclusive"
                        t += w
                else:
                    fix, t = self._repair(K, liftreq, self.MAX_REPAIR_DEPTH, deadline)
                    if fix == "c7fail":
                        return "c7fail"
                    if fix is None:
                        return "inconclusive"
                    # fix is True or "legacy_hold": as above, fall through
            elif reason == "hold":
                hcands = [i for i in (a.get("id"), a.get("parent")) if i in K.holds]
                if hcands:
                    K.submit(act("expire", t, a["by"], id=hcands[0]))
                else:
                    # A creation blocked by a suspended parent is also a
                    # 'hold' refusal (Definition 24), but there is no held identifier to expire;
                    # the blocker's own id is suspended instead, and is repaired by its own lift,
                    # signed by its own creator (who holds replacement authority over it by
                    # construction), not by the requester a["by"], who need not hold authority
                    # over an ancestor it did not create.
                    scands = [i for i in (a.get("id"), a.get("parent")) if i in K.susp]
                    if not scands:
                        return "inconclusive"  # no held or suspended identifier left to repair
                    sid = scands[0]
                    lift = act("lift", t, K.created[sid][1], id=sid, v=K.susp.get(sid),
                               ceremony=True, weak_ok=True)
                    if old_repair:
                        K.submit(lift)  # the superseded repair: discards the lift's own refusal
                    else:
                        fix, t = self._repair(K, lift, self.MAX_REPAIR_DEPTH, deadline)
                        if fix == "c7fail":
                            return "c7fail"
                        if fix is None:
                            return "inconclusive"
                        # fix is True or "legacy_hold": as above, fall through
            else:
                return "inconclusive"  # an unrecognized reason: a gap in this search's reach,
                # never a demonstrated cycle, so never "failure"
            if t > deadline:
                return "inconclusive"  # checked again here, right
                # before this retry's own submission, not only at the next loop top -- `t` can
                # have advanced past the horizon inside this same iteration's own repair or
                # wait, and the retry below must not be submitted past it regardless
            # The retry below is logged by `K.submit` itself (`_LoggedKernel`),
            # exactly like every other non-forced submission this search or a
            # nested repair step makes -- superseded `self.retry_times`, which only logged a
            # retry submitted through this one call site, removed; a submission a defect or a
            # test mutation adds anywhere else that reaches `K.submit` is caught the same way.
            r = K.submit(resign(a, t=t))
            if r["admitted"]:
                return "found"
            if r["reason"] is None:
                return "inconclusive"  # unreachable (admitted iff reason is None), kept for
                # the same reason: this search may conclude "failure" only via the recurrence
                # test below, never from a single refusal alone
            key = (r["reason"], t) if legacy_progress else (r["reason"], t, block_state())
            if key in seen:
                # The identical (reason, time, blocking state) recurs: this repair made no
                # further difference at all, by any measure the search tracks. Under a legacy
                # flag that restores a superseded repair step ("T7i4", "T7i8", "T7i10c") or the
                # superseded recurrence key itself ("T7i9"), that superseded design calls this
                # "failure" -- nothing further would differ by trying the same repair again,
                # under its own narrower repair menu -- which is exactly the false report the
                # matching monitor control (CM7--CM12) exists to catch: the revised design below
                # resolves the very step that design withheld or mis-keyed. In the revised path
                # (no such flag), a repeated search state is not a demonstration that no exit
                # exists: it shows only that this search's own strategy
                # stopped making progress, so it reports "inconclusive", the same as any other
                # gap in this search's own reach. The separate structural check (`Kernel._gates`,
                # `rec["struct_t7i"]`) is not a substitute for a demonstrated violation either:
                # it reports its own predicate, "GS", a defect in the
                # gate's scope, not a proof that no exit exists.
                return "failure" if old_exit else "inconclusive"
            seen.add(key)
            reason = r["reason"]

    def wait(self, pre, a, reason, deadline):
        """The waiting bound of T7(i), from the actual levels, charges and thresholds. Returns a
        whole number of ticks on success; "c7fail" if condition C7 genuinely fails on a part the
        general (non-flap) branch checks -- a charge that is flat and retry-time-independent
        already meets or exceeds its own threshold fails C7's own premise outright, decided from
        the charge alone with no wait computed at all (this is not the same
        claim as "no finite wait would have helped" -- that stronger fact holds only when the
        charge strictly exceeds the threshold, or equals it against a positive baseline; a charge
        that exactly equals the threshold from a zero baseline would in fact admit at once, at
        w=0, yet still fails C7, which is exactly why it is excluded here outright rather than
        left to the general branch's own wait computation below); or "inconclusive" if
        `Mon.MAX_WAIT_ITERS`, or the exit search's own
        remaining horizon (`deadline - a["t"]`), is exhausted without
        locating a passing retry time -- a known gap in this search's own reach, never a proof
        that none exists. `deadline` is an absolute time, the one the whole exit search may not
        cross; every candidate `w` this method proposes, in either branch, is bounded by it, so
        the caller never has to re-derive a cap of its own to catch an over-long wait after the
        fact.

        The general branch's closed form treats the forced submission's own charge `c` as a flat
        deposit, independent of the candidate retry time: correct exactly because that charge (a
        revision's own displacement, a merge's summed level) is added once, in full, at the
        instant it is actually submitted, so a later retry's own value differs only by how far
        the *pre-existing* baseline `b` has decayed by then, which the closed form already
        applies, and a charge that already exceeds its threshold at that fixed value is a sound,
        cheap proof that no finite wait fixes it (C7). The flap branch
        cannot use that same shortcut or the same proof: a scope gain can inherit another
        lineage's own flap level outright (`Kernel._gain`'s own `max` match, not an addition), a
        genuinely decaying quantity carried over wholesale, not a flat, retry-time-independent
        deposit, so "the charge alone, isolated from this lineage's own prior baseline" is not a
        sound test here -- isolating it can still read back a large, but itself decaying, value
        inherited from elsewhere, wrongly calling a wait-resolvable charge impossible (the
        adversarial self-probe caught exactly this on a non-terminating repro,
        which a long enough wait does resolve). The previous formula (`b * r_h**w + c`, with `c`
        read once at the original failure time `t` and held fixed while only `b` decayed
        forward) is wrong for the same underlying reason and could not terminate at all where
        the forced value alone already met or exceeded the threshold (the repro: a flap wait
        with b=2.901824, c=6.098176, threshold 6, where the loop's own condition held at every
        w). This branch instead simulates each candidate retry time directly -- forcing the
        submission at `t+w` itself, not at `t` with `w` applied only afterward -- so the
        inherited level and the pre-existing baseline are both read already decayed to the time
        they would actually land, with no decomposition, and no separate impossibility shortcut,
        to get wrong; a genuine impossibility here is reported "inconclusive" once the bound is
        exhausted, honestly, rather than risk a second wrong proof of "c7fail"."""
        t0, R = a["t"], pre.R
        cap = deadline - t0  # the remaining horizon from here, shared by both branches:
        # every `w` this method can propose is bounded by it, so a
        # candidate wait can never itself carry the retry past the search's own deadline
        if cap < 0:
            return "inconclusive"  # already past the deadline; the caller's own top-of-loop
            # check normally catches this first, but a nested repair step may call here with
            # no such check of its own, so this method never assumes it
        if reason == "flap":
            lin_id = pre.lin(a["id"]) if (a.get("id") in pre.ver or a.get("id") in pre.created) \
                else None
            bound = min(Mon.MAX_WAIT_ITERS, cap)
            if "T7i11" in self.legacy:
                # "T7i11" (an adversarial self-probe) restores the superseded decomposition
                # (`b * r_h**w + c`, `c` read once at the original failure time `t`, only `b`
                # decayed forward), bounded here at `MAX_WAIT_ITERS` so a control can observe
                # its own non-termination safely, never by actually letting the suite hang: it
                # reports "inconclusive" once that bound is exhausted, exactly where the
                # unbounded original formula never would have returned at all.
                Kf0 = copy.deepcopy(pre)
                rf0 = Kf0.submit(a, force=True)
                lid0 = rf0["L"]
                b = pre.flap(pre.L(lid0), t0) if lid0 in pre.lins else Fr(0)
                c = Kf0.flap(Kf0.L(lid0), t0) - b if lid0 else Fr(0)
                for w in range(bound + 1):
                    if b * R.r_h ** w + c < R.p_sup:
                        return w
                return "inconclusive"
            # No cheap upfront impossibility check here (unlike the general branch below): a
            # forced submission's own flap contribution can be inherited from another lineage
            # entirely (Kernel._gain's own `max` match on a scope gain), a genuinely decaying
            # quantity, not a flat deposit independent of the retry time, so isolating "the
            # charge alone" by zeroing this lineage's own prior baseline does not isolate
            # anything meaningful here, and wrongly looked like proven impossibility on a
            # charge that a long enough wait does resolve (self-probe). Direct,
            # bounded simulation at each candidate retry time is the only reliable check.
            for w in range(bound + 1):
                Kf = copy.deepcopy(pre)
                rf = Kf.submit(dict(a, t=t0 + w), force=True)
                lid = rf["L"] or lin_id
                if lid is None or Kf.flap(lid, t0 + w) < R.p_sup:
                    return w
            return "inconclusive"
        Kf = copy.deepcopy(pre)
        Kf.submit(a, force=True)
        before, after, w = part_levels(pre, t0), part_levels(Kf, t0), 0
        any_inconclusive = False  # returning "inconclusive" at the
        # first part whose own horizon is exceeded, without first checking every other
        # applicable part, can conceal a genuine C7 exclusion on a later part -- scan every
        # part before deciding, and let a real c7fail, wherever it is found, take precedence
        # over any number of merely-exhausted parts.
        for (lid, p), lev in after.items():
            th = pre.ind_th(p)
            if a["op"] == "merge":
                b, c = lev, Fr(0)  # a merge sums existing levels; it adds no charge
            else:
                b = before.get((lid, p), Fr(0))
                c = lev - b
            c7 = c > th or (c == th and b > 0) if "T7i15" in self.legacy else c >= th
            # "T7i15" restores the superseded condition, which tested
            # strict headroom against the *combined* charge-and-baseline instead of the
            # charge alone: strict headroom (C7) is a condition on the charge c by itself,
            # whatever the previous level b -- a charge that meets or exceeds the threshold
            # leaves no headroom even starting from b=0, since the quantum eta>=q=1 in this
            # unit-charge model forbids c==th no less than c>th. The superseded test let a
            # b=0 equal-to-threshold charge fall through to wait_bound below, which (b+c<=th
            # with b=0) answered w=0 -- reporting the premise satisfied, rather than failing
            # it, on a request this condition must exclude outright.
            if c7:
                return "c7fail"  # decisive on its own: a genuine C7 exclusion on this part
                # is reported at once, whatever any other part's own horizon result is
            wp = wait_bound(b, c, th, R.r_ind, cap)
            if wp is None:
                if "T7i14" in self.legacy:
                    # "T7i14" restores the superseded behaviour: return "inconclusive" at the
                    # first part whose own horizon is exceeded, before every applicable part
                    # has been checked for a genuine C7 exclusion.
                    return "inconclusive"
                any_inconclusive = True  # a gap in this search's own reach on this part, never
                # a proof that no such w exists at all; keep scanning the remaining parts
                continue
            w = max(w, wp)
        if any_inconclusive:
            return "inconclusive"
        return w


def cmds(K, i):
    """Commands on the cells that the intent touches, plus one cell outside, at three amounts, in each
    world (no end condition holds, or one of the two that the model names holds)."""
    v = K.ver[i]
    cells = sorted(v.scope | {h for x in K.holds.get(i, []) if x != "freeze" for h in x.scope} | {"z14"})
    return [(z, m, w) for z in cells for m in CMD_AMTS for w in WORLDS]


def v0diff(k, m):
    def sig(r):
        return canon((r["admitted"], r["reason"], r["req"], r["walk"],
                      [(c["kind"], c["vec"], c["c"], c["b"], c["s"], c["fl"], c["x"], c["y"])
                       for c in r["comps"]]))
    return sig(k) != sig(m)


def run(trace, kmut=(), smut=(), R=None, legacy=()):
    R = R or Rules()
    ker, ref = Kernel(R, set(kmut) | set(smut)), Kernel(R, set(smut))
    M = Mon(ref, legacy)
    fails, recs = [], []
    for a in trace:
        if a.get("phi") == "minus1":
            dry = copy.deepcopy(ref).submit(dict(a, phi=BIG))
            a = dict(a, phi=(dry["req"][0] - 1,) + tuple(dry["req"][1:]))
        done = ref.settle(a["t"])
        if done:
            M.hist[ref.ev] = copy.deepcopy(ref)
            M.hist[ref.ev].t = a["t"]
            for lid in done:
                M.exp[lid] = []
        pre = copy.deepcopy(ref)
        mrec = ref.submit(a)
        krec = ker.submit(a)
        if mrec["admitted"]:
            M.hist[ref.ev] = copy.deepcopy(ref)
        if v0diff(krec, mrec) or ker.dump() != ref.dump():
            fails.append(("V0", f"kernel differs from the reference at {a['op']} t={a['t']}"))
        got = M.check(pre, ref, a, mrec, len(recs))  # `len(recs)` is the index `mrec` is
        # about to get once appended just below -- the admission-record index a nested exit
        # search's own instrumentation is keyed by
        M.fails_by_idx[len(recs)] = list(got)  # the value `check`
        # actually returned, captured here by the caller, so the per-record evidence and the
        # run's own fails list come from the same returned value
        fails += got
        recs.append(mrec)
    ref._inconclusive = M.inconclusive  # visible without a new return value
    ref._c7fail = M.c7fail  # the exit search's own c7fail count, likewise
    ref._exits = M.exits  # every exit-search call's own status, in order
    ref._exits_by_idx = M.exits_by_idx  # the same, keyed by record index
    ref._search_log = M.search_log  # every non-forced submission the
    # search kernel made during each exit-search call, keyed by the admission-record index that
    # triggered it -- replaces the superseded, whole-run-scanned `_subrefusals`/`_retry_times`
    ref._fails_by_idx = M.fails_by_idx  # the verbatim per-record output
    # `Mon.check` returned for each admission record, keyed by its index -- the one place a
    # predicate reads to ask whether "GS" (or any other label) genuinely fired on that record
    if not (kmut or smut or legacy):  # count unmutated runs only; a control's legacy run is not a result
        ALL_INCONCLUSIVE.extend(M.inconclusive)
        ALL_C7FAIL.extend(M.c7fail)
    return fails, recs, ref


# Totals across every run() call in one process, printed by main() below,
# separately from the N/N PASS line -- neither an inconclusive exit-search result nor a C7
# exclusion is a T7(i) violation, but burying them with no count at all let the claim that this
# paper's own kernel never reaches "inconclusive" go unchecked (a counterexample,
# NV46 below, disproves it).
ALL_INCONCLUSIVE = []
ALL_C7FAIL = []


# ----------------------------------------------------------------------------------------------
# Traces

ALL = " ".join(f"z{n}" for n in range(1, 15))


def root():
    return [act("create", 0, "X", id="R0", parent=None, v=mkv(ALL, 100, "", "root", "acc0"))]


def cr(t, by, i, scope, parent="R0", **kw):
    return act("create", t, by, id=i, parent=parent, v=mkv(scope, **kw))


def ed(t, by, i, scope, **kw):
    return act("edit", t, by, id=i, v=mkv(scope, **kw))


def readers(t, by, prefix, n, i, f, contract="none", cost=1):
    return act("dep_add", t, by, nodes=[(f"{prefix}{k:03d}", cost, [(i, f, contract)], [])
                                        for k in range(n)])


def tr_excursion():  # excursion 9, threshold 10, charge 2; K9 exit
    return root() + [cr(1, "A", "c1", "z1"), ed(2, "A", "c1", "z1", ceil=16), ed(4, "A", "c1", "z1", ceil=22),
                     ed(6, "A", "c1", "z1", ceil=28), ed(8, "A", "c1", "z1", ceil=32),
                     act("rebase", 9, "A", id="c1"), ed(10, "A", "c1", "z1", ceil=32)]


def tr_split_fields():  # A38
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "f", 6, "c1", "purpose"),
                     readers(2, "A", "g", 6, "c1", "acc"), ed(3, "A", "c1", "z1", ceil=11),
                     ed(10, "A", "c1", "z1", ceil=11, purpose="p1"),
                     ed(11, "A", "c1", "z1", ceil=11, purpose="p1", acc="acc2")]


def tr_recreate_split():  # A43
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "f", 6, "c1", "purpose"),
                     readers(2, "A", "g", 6, "c1", "acc"), readers(2, "A", "h", 6, "c1", "rows"),
                     ed(3, "A", "c1", "z1", ceil=11), ed(10, "A", "c1", "z1", ceil=11, purpose="p1"),
                     act("retire", 11, "A", id="c1"), cr(12, "A", "c2", "z1", ceil=11, purpose="p1", acc="acc2"),
                     ed(13, "A", "c2", "z1", ceil=12, purpose="p1", acc="acc2", rows="r1 r2 r3")]


def tr_retire_recreate(extra=False):  # A32
    t = root() + [cr(1, "A", "c1", "z1"), ed(3, "A", "c1", "z1", ceil=18), act("retire", 5, "A", id="c1"),
                  cr(7, "A", "c2", "z1", ceil=18), ed(9, "A", "c2", "z1", ceil=26),
                  ed(11, "A", "c2", "z1", ceil=32)]
    return t + ([ed(13, "A", "c2", "z1", ceil=38)] if extra else [])


def tr_abandoned():  # A39
    t = root() + [cr(1, "A", "m", "z1 z2"), ed(2, "A", "m", "z1 z2", ceil=18), ed(3, "A", "m", "z1", ceil=18),
                  cr(4, "A", "q", "z2", ceil=18)]
    return t + [ed(4 + 2 * k, "A", "q", "z2", ceil=18 + 4 * k) for k in range(1, 6)]


def tr_two_preds():  # A40
    t = root() + [cr(1, "A", "p1", "z1"), cr(2, "B", "p2", "z1", ceil=20), cr(3, "A", "w", "z1", ceil=20)]
    return t + [ed(3 + 2 * k, "A", "w", "z1", ceil=20 + 4 * k) for k in range(1, 6)]


def tr_widen_gain():  # A52 widening
    return root() + [cr(1, "A", "m1", "z1 z2"), cr(2, "A", "m2", "z2"), ed(3, "A", "m2", "z2", ceil=28),
                     ed(4, "A", "m1", "z1"), act("retire", 5, "A", id="m2"), cr(6, "A", "p1", "z3", ceil=28),
                     ed(7, "A", "p1", "z2 z3", ceil=28), ed(8, "A", "p1", "z2 z3", ceil=32)]


def tr_rewiden():  # A50 re-widen
    return root() + [cr(1, "A", "m", "z1 z2"), ed(2, "A", "m", "z1"), cr(3, "A", "r", "z2", purpose="pr"),
                     readers(4, "A", "d", 1, "r", "purpose"), act("retire", 5, "A", id="r"),
                     ed(6, "A", "m", "z1 z2"), ed(12, "A", "m", "z1 z2", purpose="p1")]


def tr_brakes():
    return root() + [cr(1, "A", "c1", "z1"),
                     act("hold", 2, "A", id="c1", target=mkv("z1", rows="r1")),
                     act("hold", 3, "A", id="c1", target=mkv("z1", ceil=5)), act("expire", 4, "A", id="c1"),
                     act("suspend", 5, "A", id="c1"), act("expire", 10, "A", id="c1"),
                     ed(11, "A", "c1", "z1", ceil=12),
                     act("lift", 12, "A", id="c1", v=mkv("z1"), ceremony=True)]


def tr_lease():
    return root() + [cr(1, "A", "c1", "z1"), act("lease", 2, "A", id="c1", lag=1),
                     act("hold", 3, "H", id="c1"), act("lease", 4, "A", id="c1", lag=0),
                     act("use", 6, "A", n=0), act("use", 10, "A", n=0)]


def tr_flap():
    t = root() + [cr(1, "A", "c1", "z1")]
    return t + [ed(2, "A", "c1", "z1", ceil=11 if k % 2 == 0 else 10) for k in range(7)]


def tr_delay():
    return root() + [cr(1, "A", "c1", "z1"), act("top_propose", 2, "X", what="roster"),
                     act("notice", 4, "X", on=False), act("hold", 5, "H", id="c1"),
                     act("top_commit", 13, "X"), act("notice", 14, "X", on=True), act("top_commit", 22, "X")]


def tr_chain():
    return root() + [act("create", 1, "A", root="hole", id="c1", parent="R0", v=mkv("z1")),
                     act("create", 1, "A", badsig=True, id="c1", parent="R0", v=mkv("z1")),
                     cr(2, "A", "c1", "z1")]


def tr_cap(n):
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "B", "b", n, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", purpose="p1")]


def tr_bridge(direct):
    nodes = [("dA", 100, [("c1", "ceil", "up")] if direct else [], [("bB", "none")])]
    return root() + [cr(1, "A", "c1", "z1"),
                     act("dep_add", 2, "B", nodes=[("bB", 1, [("c1", "ceil", "none")], [])]),
                     act("dep_add", 3, "A", nodes=nodes), ed(4, "A", "c1", "z1", ceil=12)]


def tr_shed():  # SM5 witness
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 1, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", purpose="p1"), act("dep_del", 4, "A", names=["d000"])]


def tr_peak():  # A44
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 100, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", purpose="p1"), ed(40, "A", "c1", "z1", purpose="p2")]


def tr_transfer():  # A50 by re-creation
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 1, "c1", "purpose"),
                     act("retire", 3, "A", id="c1"), cr(4, "A", "c2", "z1"),
                     ed(12, "A", "c2", "z1", purpose="p1")]


def tr_oth_child():  # A49, NV11
    return root() + [cr(1, "A", "q", "z1 z2 z3"), cr(2, "B", "s1", "z2", parent="q"),
                     ed(3, "A", "q", "z1 z2 z3", purpose="p1")]


def tr_poison():  # A37 same parent
    return root() + [cr(1, "A", "v1", "z1"), cr(2, "b1", "v2", "z1"), ed(3, "b1", "v2", "z1", ceil=12)]


def tr_token_overlap():  # A52 one-cell overlap; large creation
    return root() + [cr(1, "A", "v1", "z1"), cr(2, "B", "v2", "z1 z5 z6")]


def tr_sybil():  # A6 new cells, A56
    return root() + [cr(1, "A", "s1", "z1 z2 z3"), cr(2, "B", "s2", "z4 z5 z6"),
                     cr(3, "a1", "s3", "z7 z8 z9"), cr(4, "b1", "s4", "z10 z11 z12")]


def tr_launder():  # A54a through a subordinate
    return root() + [cr(1, "A", "p", "z1"), ed(2, "A", "p", "z1", ceil=20), act("retire", 3, "A", id="p"),
                     cr(4, "a1", "q", "z1", ceil=12)]


def tr_k10(extra=False):  # A41
    t = root() + [cr(1, "A", "c1", "z1"), ed(2, "A", "c1", "z1", ceil=26),
                  act("k10", 3, "X", w={"purpose": 1, "row": 1, "acc": 2, "ceil": Fr(1), "tier": 1,
                                                    "end": 1})]
    if extra:
        t += [ed(4, "A", "c1", "z1", ceil=28), act("rebase", 5, "A", id="c1"), ed(6, "A", "c1", "z1", ceil=28)]
    return t


def tr_minus1():
    return root() + [cr(1, "A", "c1", "z1"), dict(ed(2, "A", "c1", "z1", ceil=12), phi="minus1")]


def tr_nv1():
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 3, "c1", "purpose"),
                     ed(10, "A", "c1", "z1", purpose="p1"), act("unmark", 11, "A", id="c1", f="purpose"),
                     ed(12, "A", "c1", "z1", purpose="p2")]


def tr_nv2():
    return root() + [cr(1, "A", "c1", "z1"), cr(2, "A", "c2", "z5"), ed(3, "A", "c1", "z1", ceil=14),
                     act("rebase", 4, "A", id="c1"), ed(5, "A", "c1", "z1", ceil=16),
                     act("merge", 6, "A", id="c1", id2="c2"), ed(7, "A", "c1", "z1", ceil=18),
                     ed(15, "A", "c1", "z1", ceil=20)]


def tr_nv3():
    return tr_recreate_split() + [act("unmark", 14, "A", id="c2", f="rows"),
                                  ed(15, "A", "c2", "z1", ceil=12, purpose="p2", acc="acc2", rows="r1 r2 r3")]


def tr_nv6():
    return root() + [cr(1, "A", "c1", "z1 z2"), readers(2, "A", "d", 1, "c1", "purpose"),
                     cr(3, "A", "c2", "z2"), act("dep_del", 3, "A", names=["d000"]),
                     ed(4, "A", "c2", "z2", purpose="p1")]


def tr_nv7():
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "B", "b", 1, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", purpose="p1")]


def tr_nv8():
    return root() + [cr(1, "A", "q", "z1 z2 z3"), cr(2, "A", "s", "z2", parent="q"),
                     ed(3, "A", "q", "z1 z2 z3", purpose="p1")]


def tr_nv10():
    return root() + [cr(1, "A", "c1", "z1 z2 z3 z4"), cr(2, "A", "c2", "z1"), ed(3, "A", "c1", "z1"),
                     act("retire", 4, "A", id="c2"), act("retire", 5, "A", id="c1")]


def tr_nv12():
    return root() + [cr(1, "A", "c1", "z1"), act("hold", 2, "H", id="c1"), act("expire", 3, "H", id="c1"),
                     ed(4, "A", "c1", "z1", ceil=12)]


def tr_nv13():
    return root() + [cr(1, "A", "c1", "z1"), cr(2, "A", "c2", "z5"), act("merge", 3, "A", id="c1", id2="c2"),
                     ed(4, "A", "c2", "z5", ceil=12)]


# Witnesses of repaired rules; each pairs with a control below.


def tr_shed_window():  # T4(b): floors of the opening state decay; CM1
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 7, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", ceil=11),
                     act("dep_del", 9, "A", names=[f"d{k:03d}" for k in range(7)]),
                     ed(10, "A", "c1", "z1", ceil=11, purpose="p1")]


def tr_record_decay():  # T4(b'): stored record floors decay after the copy; CM2
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 7, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", ceil=11), act("retire", 9, "A", id="c1"),
                     cr(10, "A", "c2", "z1", ceil=11), ed(14, "A", "c2", "z1", ceil=10),
                     ed(17, "A", "c2", "z1", ceil=12)]


def tr_induced_wait():  # T7(i): level 4, charge 3, threshold 4; exit after the computed wait; CM3
    return root() + [cr(1, "A", "s1", "z1 z2 z3 z4"), cr(2, "A", "s2", "z5 z6 z7"),
                     cr(15, "A", "s2", "z5 z6 z7")]


def tr_c7_equal():  # C7 fails: a charge equal to its threshold over a positive level
    return root() + [cr(1, "A", "s1", "z1"), cr(2, "A", "s2", "z2 z3 z4 z5"),
                     cr(1000, "A", "s2", "z2 z3 z4 z5")]


def tr_c7_incomparable_replace():  # C7 fails on an incomparable replacement too
    """B's allowance for z1 is replaced outright by the disjoint scope z2 z3 z4 z5 z6: five new
    cells against the default per-creator threshold th_u=4, with no overlap between the old and
    new scope on either side, so the replacement is neither a subset nor a superset of what it
    replaces. The charge reads only the new-cell count (Definition: Gain), so it is refused at
    t=2 and at t=1000 exactly as a same-sized widening is (compare item P14): C7 failing on an
    incomparable scope-comparison class is still C7 failing, not a counterexample to T7(i)."""
    return root() + [cr(1, "B", "s1", "z1"), ed(2, "B", "s1", "z2 z3 z4 z5 z6"),
                     ed(1000, "B", "s1", "z2 z3 z4 z5 z6")]


def tr_merge_pool():  # T3(d) across a merge of independently rooted lineages; SX9
    return [act("create", 0, "X", id="R0", parent=None, v=mkv("z1 z2 z3 z4 z5 z6 z7 z8", 100, "", "root", "acc0")),
            act("create", 0, "X", id="R1", parent=None, v=mkv("z9 z10 z11 z12", 100, "", "root1", "acc0")),
            cr(1, "A", "s1", "z1 z2 z3 z4"), cr(1, "B", "s2", "z5 z6 z7 z8"),
            cr(1, "C", "s3", "z9 z10 z11 z12", parent="R1"),
            act("merge", 1, "X", id="R0", id2="R1"), act("merge", 3, "X", id="R0", id2="R1")]


def tr_overlap_retire():  # removal of one of two overlapping members displaces; SX6
    return root() + [cr(1, "A", "c1", "z1", ceil=20), cr(2, "A", "c2", "z1", ceil=10),
                     act("retire", 3, "A", id="c1")]


def tr_steer():  # a revert that changes the purpose is refused; SX7
    return root() + [cr(1, "A", "c1", "z1"), act("hold", 2, "A", id="c1", target=mkv("z1", purpose="p1")),
                     act("hold", 3, "A", id="c1", target=mkv("z1", ceil=5))]


def tr_hold_seq():  # holds intersect; a later hold never widens; SX8
    return root() + [cr(1, "A", "c1", "z1"), act("hold", 2, "A", id="c1", target=mkv("z1", ceil=5)),
                     act("hold", 3, "A", id="c1", target=mkv("z1", ceil=8)), act("expire", 4, "A", id="c1"),
                     act("expire", 5, "A", id="c1"), act("hold", 6, "A", id="c1"),
                     act("hold", 7, "A", id="c1", target=mkv("z1", ceil=9))]


def tr_outside_brake():  # T8: a captured quorum exhausts the shared count; the outside brake works; SX10
    t = root() + [cr(1, "A", "c1", "z1"), act("top_propose", 2, "X", what="roster")]
    for _ in range(3):
        t += [act("hold", 3, "X", id="c1"), act("expire", 3, "X", id="c1")]
    return t + [act("hold", 3, "H", id="c1")]


def tr_hist_mark():  # the mark of a retired member still raises the class; SX11
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "d", 1, "c1", "purpose"), cr(3, "A", "c2", "z1"),
                     act("retire", 4, "A", id="c1"), act("unmark", 5, "A", id="c2", f="purpose"),
                     ed(12, "A", "c2", "z1", purpose="p1")]


def tr_long_retire():  # a tombstone does not settle; retirement longer than T_s; SX12
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "f", 6, "c1", "purpose"),
                     readers(2, "A", "g", 6, "c1", "acc"), readers(2, "A", "h", 6, "c1", "rows"),
                     ed(3, "A", "c1", "z1", ceil=11), ed(10, "A", "c1", "z1", ceil=11, purpose="p1"),
                     act("retire", 11, "A", id="c1"), cr(30, "A", "c2", "z1", ceil=11, purpose="p1", acc="acc2"),
                     ed(31, "A", "c2", "z1", ceil=12, purpose="p1", acc="acc2", rows="r1 r2 r3")]


def tr_rec_one():  # T3(b) with record keys; SX13
    return root() + [cr(1, "A", "c1", "z1"), readers(2, "A", "f", 6, "c1", "purpose"),
                     ed(3, "A", "c1", "z1", ceil=11), ed(10, "A", "c1", "z1", ceil=11, purpose="p1"),
                     act("retire", 11, "A", id="c1"), cr(12, "A", "c2", "z1", ceil=11, purpose="p1")]


def tr_lease_after():  # T7(ii): a use under a lease issued after the hold expired; CM4
    return root() + [cr(1, "A", "c1", "z1"), act("lease", 2, "A", id="c1", lag=0), act("hold", 3, "H", id="c1"),
                     act("use", 6, "A", n=0), act("expire", 10, "H", id="c1"),
                     act("lease", 11, "A", id="c1", lag=0), act("use", 12, "A", n=1)]


def tr_polarity():  # a brake never narrows a protection; narrowing takes the weakening path; SX14, SX15
    return root() + [cr(1, "A", "f1", "z1 z2", pol="forbid"),
                     act("hold", 2, "A", id="f1", target=mkv("z1", pol="forbid")),
                     act("hold", 3, "A", id="f1", target=mkv("z1 z2 z3", pol="forbid")),
                     act("hold", 4, "A", id="f1"), act("expire", 5, "A", id="f1"), act("expire", 6, "A", id="f1"),
                     ed(7, "A", "f1", "z1", pol="forbid"),
                     act("edit", 8, "A", id="f1", v=mkv("z1", pol="forbid"), weak_ok=True)]


def tr_brake_split(brake=True):  # a free narrowing inside a window; SX16
    """Piece 1 widens the ceiling (priced); a brake revision lowers it by one at zero force; piece 2
    widens the scope. Without the brake, piece 2 goes straight to the same final version."""
    head = root() + [cr(1, "A", "c1", "z1 z2"), readers(2, "A", "f", 6, "c1", "ceil"),
                     readers(2, "A", "g", 6, "c1", "scope"), ed(10, "A", "c1", "z1 z2", ceil=14)]
    mid = [act("edit", 11, "A", phi=ZERO, id="c1", v=mkv("z1 z2", ceil=13))] if brake else []
    return head + mid + [ed(12, "A", "c1", "z1 z2 z3", ceil=13)]


def tr_brake_settle(brake=True):  # the brake's state settles by waiting; the widening is then priced from it
    head = root() + [cr(1, "A", "c1", "z1 z2"), readers(2, "A", "f", 6, "c1", "ceil"),
                     readers(2, "A", "g", 6, "c1", "scope"), ed(10, "A", "c1", "z1 z2", ceil=14)]
    mid = [act("edit", 11, "A", phi=ZERO, id="c1", v=mkv("z1 z2", ceil=13))] if brake else []
    return head + mid + [ed(20, "A", "c1", "z1 z2 z3", ceil=14)]


def it_brake_settle():
    """After settlement, a widening to a version above the pre-brake version pays at least as much
    from the brake's settled state as from the pre-brake settled state."""
    fi, ri, _ = run(tr_brake_settle(True))
    fd, rd, _ = run(tr_brake_settle(False))
    if fi or fd:
        return False, show(fi + fd)
    ok = ri[-1]["admitted"] and rd[-1]["admitted"] and vge(ri[-1]["req"], rd[-1]["req"])
    return ok, f"settled: final step {ri[-1]['req']} after the brake, {rd[-1]['req']} without"


def tr_brake_excursion():  # a brake may carry an excursion past theta; priced acts then need K9
    return root() + [cr(1, "A", "c1", "z1", ceil=40),
                     act("edit", 2, "A", phi=ZERO, id="c1", v=mkv("z1", ceil=16)),
                     ed(3, "A", "c1", "z1", ceil=16, purpose="p1"), act("rebase", 4, "A", id="c1"),
                     ed(5, "A", "c1", "z1", ceil=16, purpose="p1")]


# Witnesses of three traces that broke an earlier form of the brake-revision and gate rules.


def tr_brake_gain_ind():  # a free brake revision widens a protection and charges induced growth; SX18
    """The widening of a forbid is a brake revision at zero force. Its Gain charges seven new cells to
    A's part at the root (threshold 4): the part rises above its threshold, inside its brake part. A
    later priced creation charged to that part is refused, and admitted after the computed wait."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid"),
                     act("edit", 2, "A", phi=ZERO, id="f1", v=mkv("z1 z2 z3 z4 z5 z6 z7 z8", pol="forbid")),
                     cr(3, "A", "f2", "z9 z10", pol="forbid")]


def tr_brake_gain_inh():  # a brake revision inherits an excursion above its threshold; SX19, CM5
    """A and B are incomparable. The brake revision of f1 widens it over p's cell z2 and inherits p's
    obligation there with start value 15 above the threshold 10, at zero force; Gain adds a record. The
    next priced act of f1's accounting lineage is refused below K9 and passes after a rebaseline."""
    return root() + [cr(1, "B", "p", "z2", pol="forbid", ceil=10), cr(2, "A", "f1", "z1", pol="forbid", ceil=40),
                     act("edit", 3, "A", phi=ZERO, id="f1", v=mkv("z1 z2", pol="forbid", ceil=40)),
                     ed(4, "A", "f1", "z1 z2", pol="forbid", ceil=40, acc="acc2")]


def tr_cross_lineage():  # an excursion above its threshold refuses only its own accounting lineage; SX20
    """A's brake revision carries the excursion of c1 to 12, above the threshold 10. C's priced edit of
    the unrelated c9 charges no obligation of c1's accounting lineage, so it is admitted."""
    return root() + [cr(1, "C", "c9", "z9"), cr(2, "A", "c1", "z1", ceil=40),
                     act("edit", 3, "A", phi=ZERO, id="c1", v=mkv("z1", ceil=16)),
                     ed(4, "C", "c9", "z9", ceil=12)]


def tr_cross_lineage_found():  # GS trips and the exit search still locates "found"
    """A's brake revision widens f1 over the root's own part, charging seven cells inside the brake
    part, above its threshold 4 (as in tr_brake_gain_ind). Under SX20's kernel-wide reading, B's
    unrelated creation of c9 reads that same part and is refused "induced": GS fires (the gate read a
    part outside c9's own scope). The refusal still has a genuine exit -- waiting out A's own charge --
    which the exit search finds ("found"), on this very refusal: GS does not imply the refusal
    has no exit."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid"),
                     act("edit", 2, "A", phi=ZERO, id="f1", v=mkv("z1 z2 z3 z4 z5 z6 z7 z8", pol="forbid")),
                     cr(3, "B", "c9", "z9")]


def tr_brake_suspended():  # a brake revision on a suspended version; SX21
    """c1 is suspended. A's brake revision narrows the frozen version (amount ceiling 10 to 6) at zero
    force; the version stays suspended (predicate BR checks it). The lift is still the exit: it is
    classed against the narrowed frozen version (ceiling 6 to 8 is a widening, K6) and is priced."""
    return root() + [cr(1, "A", "c1", "z1"), act("suspend", 2, "A", id="c1"),
                     act("edit", 3, "A", phi=ZERO, id="c1", v=mkv("z1", ceil=6)),
                     act("lift", 4, "A", id="c1", v=mkv("z1", ceil=8), ceremony=True)]


def tr_pool_brake_one_creator():  # T3(d): one creator alone fills the pool via a brake
    """B is an other creator at the root ancestor (threshold th_u=4, pool threshold th_pool=10). B
    creates a one-cell protection (priced, charges 1 to its part and to the pool), then widens it
    by a free brake revision over ten more new cells. The pool reaches above its threshold from
    this one creator alone, although the priced-only count bound would need ceil(10/4)=3 creators;
    the extra charge lands in the brake part (T3(d)), not in a creator count."""
    return root() + [cr(1, "B", "f1", "z1", pol="forbid"),
                     act("edit", 2, "B", phi=ZERO, id="f1",
                         v=mkv(" ".join(f"z{k}" for k in range(1, 12)), pol="forbid"))]


def tr_migration_pool_clamp():  # T3(d): migration must not outrun a level already reached
    """Two other creators, B (4 cells) and C (2 cells), bring the shared pool above threshold's
    quarter by priced creations alone (brake part 0), under the default pool threshold 10. A K10
    migration then tries to lower the pool threshold to 4. The superseded rule (SX24) leaves it at
    4, violating level <= 4 + 0; the repaired rule clamps it to at least the decayed level already
    reached."""
    return root() + [cr(1, "B", "f1", "z1 z2 z3 z4", pol="forbid"), cr(2, "C", "f2", "z5 z6", pol="forbid"),
                     act("k10", 3, "X", w=dict(Rules().w), th_pool=4)]


def tr_hold_then_weakening():  # T7(i): successive different blockers
    """f1 is a forbid over two cells. A hold freezes it. A narrowing edit (a dropped row) with no
    weak_ok is refused for 'hold' first; after expiring the hold, the same request is refused
    again, now for 'weakening', because weak_ok is still missing. The superseded search (T7i10)
    retried once under the reason first reported and reported no exit; the repaired search
    follows the changed reason and supplies weak_ok too, locating the exit."""
    return root() + [cr(1, "A", "f1", "z1 z2", pol="forbid"), act("hold", 2, "A", id="f1"),
                     act("edit", 3, "A", id="f1", v=mkv("z1 z2", pol="forbid", rows="r1"))]


def tr_suspend_hold_weaken_lift():  # T7(i), adversarial self-probe: a suspended and
    """f1 is a forbid. It is suspended, then held. An edit that narrows it is refused for
    'suspended'; lifting the suspension to the same, narrower content is itself a weakening of
    the suspended version, which the lift's own ceremony needs weak_ok for, not only the later
    resign of the edit. Found by the adversarial self-probe."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid"), act("suspend", 2, "A", id="f1"),
                     act("hold", 3, "A", id="f1"),
                     act("edit", 4, "A", id="f1", v=mkv("z1", pol="forbid", ceil=Fr(5)))]


def tr_suspend_wait_widen():  # T7(i): the lift's own refusal is a repair
    """B creates c1 over three cells, then suspends it. A later request widens it by three more
    cells, straight to the full six-cell target; refused for 'suspended'. The search's own lift,
    straight to that same wide target, is itself refused for 'induced' (Gain charges it like any
    other act: the three new cells' weighted mass of 3, added to the per-creator part's own
    already-decayed level of 2.43, crosses the per-creator threshold th_u (4) at 5.43 -- the new
    mass alone does not -- not the separate, shared pool threshold th_pool
    (10), which this charge leaves nowhere near reached). The superseded search (T7i8) discarded
    that refusal and fell straight through to resigning the original request, which only
    replays 'suspended' at the same time forever, with no further repair in its own menu: a
    false T7(i) report. The repaired search instead waits out the lift's own induced-growth
    charge, exactly as it already would for any other induced-growth refusal, and the lift then
    succeeds, admitting the request as a reaffirm of what the lift already installed."""
    return root() + [cr(1, "B", "c1", "z1 z2 z3"), act("suspend", 2, "B", id="c1"),
                     act("edit", 3, "B", id="c1", v=mkv("z1 z2 z3 z4 z5 z6"))]


def tr_hold_chain_defeats_step_check():  # T6: a repro
    """H holds f1 (forbid z1, tier prefer-not, end e1) to z1 z2 at the same tier and end, then to
    z1 z2 at tier until, same end: two compatible, pairwise-comparable targets. H then admits two
    zero-force revisions on f1 itself: to tier until (same end, a brake revision against the
    first target's own tier), then to tier never with a changed end condition e2 (licensed
    against the admitted version alone by the until-to-never exception, and, under the
    superseded, overlay-only check, licensed again there by the same exception re-triggering
    against the first target's hold overlay, which by then also reads tier until). The resulting
    access, read directly against the first hold's own raw target (still at tier prefer-not, end
    e1, never risen), is not below it at all: the end condition changed with no tier rise from
    until to the first target's own level to license it. The repaired check catches this directly
    against the retained target and refuses the second revision as a plain, held edit; "SX30"
    restores the superseded, overlay-only check, which admits it as a free brake and narrows the
    held access."""
    return root() + [
        cr(1, "H", "f1", "z1", pol="forbid", tier=0, end="e1"),
        act("hold", 2, "H", id="f1", target=mkv("z1 z2", pol="forbid", tier=0, end="e1")),
        act("hold", 3, "H", id="f1", target=mkv("z1 z2", pol="forbid", tier=1, end="e1")),
        act("edit", 4, "H", id="f1", v=mkv("z1", pol="forbid", tier=1, end="e1"), phi=ZERO),
        act("edit", 5, "H", id="f1", v=mkv("z1", pol="forbid", tier=2, end="e2"), phi=ZERO)]


def tr_lease_retired():  # T7(i): the search's own reach limit, actually hit
    """A creates c1, then retires it, then asks for a lease on it. A lease on a retired identifier
    is refused for 'hold' (the lease op's own reason, Definition 24: it reuses that name for 'not
    live' too, not only for an actual hold), but the identifier is neither held nor suspended, so
    neither of the search's own two 'hold' repairs applies. This is the reach limit the paper
    names, actually reached by this paper's own unmutated kernel, not merely a limit a future
    kernel variant might someday meet: the search correctly reports 'inconclusive', never a T7(i)
    violation."""
    return root() + [cr(1, "A", "c1", "z1"), act("retire", 2, "A", id="c1"),
                     act("lease", 3, "A", id="c1", lag=0)]


def tr_excursion_after_suspend():  # T7(i): a lift itself can be refused
    """A widens c1's ceiling three times (tr_excursion's own first four acts), reaching an
    excursion of 9 against a threshold of 10. A then suspends c1 and, one step later, asks to
    widen the ceiling once more, straight to 32: refused 'suspended'. The search's own lift,
    straight to that same wide target, is itself refused 'excursion': the lift's own
    displacement, not only the later resign's, would push the obligation to 11, over its
    threshold, and this identifier cannot be rebased while it is still suspended (`_op_rebase`
    refuses a suspended id the same way any other act does). The superseded search (T7i4)
    followed only 'flap' and 'induced' here and fell straight through to resigning the original
    request, which only replays 'suspended' at the same time forever: a false T7(i) report. The
    repaired search instead lifts to the unchanged version first: no displacement, so no
    excursion charge, though not a zero-force change in its own right (its own required force,
    (6, 2, 2), is met by the full force the search's own lift carries by default) -- which ends
    the suspension, rebases as the ordinary excursion repair, and
    retries the wide target as a plain edit, no longer suspended."""
    return tr_excursion()[:5] + [act("suspend", 7, "A", id="c1"),
                                 act("edit", 8, "A", id="c1", v=mkv("z1", ceil=32))]


def tr_flap_blocked_parent_lift():  # T7(i): the suspended-parent repair's
    # own lift can itself be refused
    """A's first six edits of tr_flap flip c1's ceiling back and forth, driving its flap penalty
    toward the suppression threshold; each is admitted, the alternating narrowing edits as free
    brake revisions (a brake passes no price gate, flap suppression included), leaving the
    committed level at 6.8 against the suppression threshold 6. A then
    suspends c1 and, at the same time, creates a child c2 under it: refused 'hold' (Definition
    24: a suspended parent blocks a creation the same way a held one does). The search's own
    repair lifts the suspended parent, unchanged, signed by its own creator -- but that lift is
    itself refused 'flap': flap blocks every priced act of its accounting lineage (a brake
    revision is exempt, above, but a reaffirming lift is not), not only an amount change. The
    superseded search (T7i4) submitted that lift once and discarded its
    own refusal outright, whatever it was, and fell straight through to resigning the original
    creation, which only replays 'hold' at the same time forever: a false T7(i) report. The
    repaired search instead follows the lift's own 'flap' reason exactly as the top-level loop
    already follows it for the original request, waiting out the decay and then retrying the
    lift, which then admits it."""
    return tr_flap()[:8] + [act("suspend", 2, "A", id="c1"), cr(2, "A", "c2", "z1", parent="c1")]


def tr_successive_wait_boundary():  # T7(i): a
    # repro -- a later wait must read the current retry time, not the original request's own
    """A creates an unrelated lineage s, then runs `tr_flap_blocked_parent_lift`'s own setup
    (minus its own root and its own final creation): six flip-flopping edits of c1, a suspend of
    c1, and a creation of c2 under it, refused 'hold'. The search's own repair lifts the
    suspended parent, unchanged, signed by its own creator; that lift is itself refused 'flap'
    and advances the loop's own `t` from tick 2 to tick 4 by waiting out the decay -- but `a`
    itself, the original creation request, is never updated to carry that advanced time. At a
    decay rate of 9993075/10**7, the subsequent induced-growth wait for the retried creation,
    computed from the stale original time (tick 2) instead of the current one (tick 4), demands
    far more than the 998 further ticks actually still needed from tick 4 (to tick 1002) and
    overruns the search's own horizon. The repaired search carries the current retry time into
    every such wait and locates the exit (control CM20)."""
    return (root() + [act("k10", 0, "X", w=dict(Rules().w), r_ind=Fr(9993075, 10 ** 7))]
            + [cr(1, "A", "s", "z6")] + tr_flap_blocked_parent_lift()[1:-1]
            + [cr(2, "A", "c2", "z2 z3 z4", parent="c1")])


def tr_flap_wait_decay():  # T7(i): a repro --
    # the flap wait must decay the inherited level at the candidate retry time, not hold it
    # fixed at the original failure time
    """A widens c1's ceiling three times (tr_excursion's own first four acts). A separate
    lineage c2 is created, then narrowed eight times straight down (ceil 40 to 32), each a free
    brake revision, building its own flap level. A then suspends c1 and widens it straight into
    c2's own cell (z1 z2): refused 'suspended'. The search's own lift to that same wide target
    is refused 'excursion' first (an unchanged lift and a rebase repair it, as in
    `tr_excursion_after_suspend`), then the retried edit is refused 'flap': the scope gain pulls
    in c2's own, already substantial flap level (`Kernel._gain`'s own inherited-level match), a
    decaying quantity, not a flat deposit. The superseded decomposition (`b * r_h**w + c`, `c`
    read once at the time of the original failure) cannot terminate here: the
    reading at that point is b=2.901824, c=6.098176 against the suppression threshold 6, so `c`
    alone already meets the threshold and the loop's own condition never clears at any `w`. The
    actual prospective level, read by forcing the retry at each candidate time directly, falls
    to 5.76 by two ticks later, and the repaired search locates it (control CM16)."""
    return tr_excursion()[:5] + [cr(7, "A", "c2", "z2", ceil=40)] + \
        [ed(7, "A", "c2", "z2", ceil=i) for i in range(39, 31, -1)] + \
        [act("suspend", 7, "A", id="c1"), ed(7, "A", "c1", "z1 z2", ceil=32)]


def tr_merge_excursion_second_input():  # T7(i): a
    # second repro -- an excursion repair must rebase every lineage a merge names, not only its
    # first input
    """A creates c1 (no charge) and c2 (ceiling 40), then narrows c2's own ceiling to 10, raising
    its excursion to 15 against its threshold 10 -- entirely inside c2's own accounting lineage,
    before any merge. A then merges c1 into c2: the merge's own prospective obligations are the
    union of both inputs' obligations (`Kernel._op_merge`), so the refusal is 'excursion', and
    the charge belongs to c2 (the merge's own second input, `id2`), not to c1 (`id`). Rebasing
    only `id`, as the superseded repair did, leaves c2's own charge untouched and repeats the
    identical refusal forever; rebasing `id2` as well admits the merge immediately (control
    CM17)."""
    return root() + [cr(1, "A", "c1", "z1"), cr(2, "A", "c2", "z2", ceil=40),
                     ed(3, "A", "c2", "z2", ceil=10), act("merge", 4, "A", id="c1", id2="c2")]


def tr_horizon_rate_999():  # T7(i): a first repro --
    # a slowly decaying rate can need a wait beyond the search's own horizon
    """X's migration slows induced-growth decay to 999/1000 per tick. A's own creation fills its
    per-creator part at tick 2; a second creation one tick later, at tick 3, is refused
    'induced'. The true minimal wait this slow a decay needs is 1098 ticks, from tick 3 to tick
    1101, which exceeds the search's own horizon (deadline tick 1003, 1000 ticks from the
    refusal) by 98 ticks. The superseded, uncapped formula computed that wait anyway and
    admitted the retry at tick 1101, past the horizon the search's own loop was supposed to
    enforce; the exact, horizon-bounded search instead reports 'inconclusive', honestly, and
    never submits past the deadline."""
    return root() + [act("k10", 1, "X", w=dict(Rules().w), r_ind=Fr(999, 1000)),
                     cr(2, "A", "s1", "z1 z2 z3"), cr(3, "A", "s2", "z5 z6 z7")]


def tr_horizon_rate_near1():  # T7(i): a second repro
    # -- a decay rate within float-rounding distance of 1 must not crash the search
    """As tr_horizon_rate_999, but the migration's decay rate is 1 - 1/10**18: close enough to 1
    that converting it to a float used to round to exactly 1.0, and the superseded formula's own
    `math.log(1 / float(r))` then divided by zero. The exact-rational search never converts to
    float and never takes a log, so it reports 'inconclusive' cleanly instead of raising."""
    return root() + [act("k10", 1, "X", w=dict(Rules().w), r_ind=1 - Fr(1, 10 ** 18)),
                     cr(2, "A", "s1", "z1 z2 z3"), cr(3, "A", "s2", "z5 z6 z7")]


def tr_horizon_c7_masked():  # T7(i): a repro --
    # a horizon exhaustion on one part must not conceal a genuine C7 exclusion on a later one
    """X's migration slows induced-growth decay to 9999/10000 per tick. A's creation, at tick 2,
    and C's creation, admitted one tick later at tick 3, set the shared pool's baseline (3 at
    tick 2, 5.9997 at tick 3, below its threshold of 10); only B's proposed charge at tick 4
    raises the pool's prospective level above it (to about 10.9991), and the pool's required
    wait at this decay rate (1822 ticks) exceeds the search's own horizon.
    B's creation, at tick 4, is refused 'induced': the pool alone would report 'inconclusive'.
    B's own creation,
    one cell over its own per-creator threshold of 4 at five new cells, independently
    fails condition C7 on B's own part -- a genuine C7 exclusion, which the superseded search,
    returning 'inconclusive' at the pool (the first part to exhaust the horizon) without checking B's own
    part at all, never reaches. The repaired search checks every applicable part before deciding,
    and c7fail, once found anywhere, takes precedence over any number of merely horizon-exhausted
    parts."""
    return root() + [act("k10", 1, "X", w=dict(Rules().w), r_ind=Fr(9999, 10000)),
                     cr(2, "A", "s1", "z1 z2 z3"), cr(3, "C", "s2", "z4 z5 z6"),
                     cr(4, "B", "s3", "z7 z8 z9 z10 z11")]


def tr_c7_equal_from_zero():  # T7(i): a repro --
    # a brand-new per-creator part's own charge, exactly at the threshold, still fails C7
    """As tr_horizon_c7_masked, but B's own creation (a fresh per-creator part, at b=0) charges
    its own part exactly at the threshold (4 new cells against th=4), not one over it, and the
    pool is pushed past its own horizon by a further creation of A's. A fresh part starting at
    b=0 still fails condition C7 at an equal charge: strict headroom is a condition on the
    charge alone, never on how much baseline was already there. The superseded scan (checking
    b+c<=th, true here since b=0) let this fall through to wait_bound, which answered w=0 --
    the premise reported satisfied, not failed -- and then to the pool's own horizon exhaustion,
    reporting a false 'inconclusive' instead of the genuine 'c7fail' B's own part demonstrates."""
    return (tr_horizon_c7_masked()[:-1] +
            [cr(4, "A", "s4", "z12"), cr(5, "B", "s3", "z7 z8 z9 z10")])


def tr_hold_root_then_create():  # T7(i): the held parent, not the child
    """X holds the root R0 by a freeze. A then creates a child p1 under it; refused for 'hold'.
    The superseded search expired the proposed child's own id, which names no hold, and reported
    no exit; the repaired search expires whichever of the request's id or parent is actually
    held -- the root -- and finds the exit."""
    return root() + [act("hold", 1, "X", id="R0"), cr(2, "A", "p1", "z1")]


def tr_retire_then_hold_root():  # T6: the baseline must drop a retired id
    """A creates a forbid f1, then retires it on the weakening path (admitted; f1 has no live
    contribution left). X then holds the unrelated root R0 by a freeze. f1 is no longer live, so
    the sequence bound must not compare it: the repaired rule drops it from the baseline, locating
    none and skipping it; the superseded rule (SX27) keeps f1's stale pre-retirement version there
    and compares auth(f1)=None against it, a false T6 report."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid"),
                     act("retire", 2, "A", id="f1", weak_ok=True),
                     act("hold", 3, "X", id="R0")]


def tr_brake_end_overlay():  # T6: a brake revision must not narrow held access
    """f1 is until e1. A hold narrows it to never e1 (tier rises, same end; held access becomes
    never e1). While the hold is active, a revision to never e2 passes the raw-admitted-version
    test alone (tier rises there too), but composed with the still-active hold it would narrow
    the held access from never e1 to never e2, an end-condition change with no tier rise to
    license it there. The repaired rule refuses it (it is not a brake, so the hold still blocks
    it); the superseded rule (SX26) admits it for free and narrows the held access, tripping T6."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid", tier=UNTIL, end="e1"),
                     act("hold", 2, "A", id="f1", target=mkv("z1", pol="forbid", tier=NEVER, end="e1")),
                     act("edit", 3, "A", phi=ZERO, id="f1", v=mkv("z1", pol="forbid", tier=NEVER, end="e2"))]


def tr_two_holds_incomparable():  # T6: incomparable hold overlays
    """f1 is until e1. A hold narrows it to never e1 (tier rises, same end: comparable with the
    admitted version). A second hold targets never e2: the same tier (never) as the first hold's
    own target, a different end condition, with no further tier rise available to license the
    difference -- mechanically incomparable with the first hold's target, so no version is below
    both for their meet to pick. The repaired rule refuses the second hold ('overlay'); the
    superseded rule (SX29) admits it, and the script's own meet silently drops its distinct end
    condition on the tier tie, keeping only the first hold's."""
    return root() + [cr(1, "A", "f1", "z1", pol="forbid", tier=UNTIL, end="e1"),
                     act("hold", 2, "A", id="f1", target=mkv("z1", pol="forbid", tier=NEVER, end="e1")),
                     act("hold", 3, "A", id="f1", target=mkv("z1", pol="forbid", tier=NEVER, end="e2"))]


def tr_migration_order():  # T3(d): independent clamps can still collide
    """B creates f1 with 3 new cells, then 11 ticks later edits in 3 more: B is not in Own(root),
    so each charge lands equally on B's own per-creator part and on the shared pool, keeping the
    two parts' rederived levels numerically equal (about 4.7064 at t=12 under the slower rate this
    migration also names). A migration proposing correctly ordered new thresholds (th_u=3,
    th_pool=4) still has each clamp raise its own threshold independently to that one coinciding
    level, which collapses the required strict order th_u<th_pool regardless of the proposed
    values. The repaired rule checks the order after both clamps and refuses the whole migration
    ('order'); the superseded rule (SX28) has no such check and installs th_u==th_pool, tripping
    T3d."""
    return root() + [cr(1, "B", "f1", "z1 z2 z3"),
                     ed(12, "B", "f1", "z1 z2 z3 z4 z5 z6"),
                     act("k10", 12, "X", w=dict(Rules().w), r_ind=Fr(19, 20), th_u=3, th_pool=4)]


def tr_three_holds_exit():  # T7(i): three holds, repaired one at a time
    """Three holds narrow c1 in turn (ceiling 5, then 8, then 9; access in force is their meet,
    5). A priced widen to ceiling 12 is refused for 'hold'. Two successive expiries report the
    same refusal reason at the same time, although the remaining hold count keeps falling; a third
    expiry removes the last hold, and the widen is then admitted. The search's own progress check
    now reads the blocking state (the remaining holds), not only the reason and the time, so it
    keeps going; the superseded check ('T7i9') looks at the reason and the time alone and stops
    after the second expiry, reporting no exit although one more repair reaches it."""
    return root() + [cr(1, "A", "c1", "z1", ceil=10), act("hold", 2, "A", id="c1", target=mkv("z1", ceil=5)),
                     act("hold", 3, "A", id="c1", target=mkv("z1", ceil=8)),
                     act("hold", 4, "A", id="c1", target=mkv("z1", ceil=9)),
                     act("edit", 5, "A", id="c1", v=mkv("z1", ceil=12))]


def tr_susp_parent_then_create():  # T7(i): a suspended parent blocks a creation
    """X suspends the root R0. A then creates a child p1 under it; refused for 'hold', because the
    create rule's own blocking test covers a suspension exactly as it covers a hold. The repaired
    search recognizes a suspended blocker among its id/parent candidates too, and repairs it by
    its own lift (signed by the blocker's own creator, who holds replacement authority over it),
    not only by expiring a held identifier, where a suspension never appears."""
    return root() + [act("suspend", 1, "X", id="R0"), cr(2, "A", "p1", "z1")]


def tr_migration_halflife():  # T3(d): a rate change alone, no threshold named
    """B creates f1 with 3 new cells, then 11 ticks later edits in 3 more new cells: two priced
    charges of 3 to B's own induced-growth part (threshold th_u=4, default half-life rate
    r_ind=9/10), whose decayed sum stays just below the threshold. A migration in the same
    transaction as the second charge changes only the decay rate, naming no threshold at all: full
    re-derivation under the slower rate alone raises the decayed sum above th_u, with nothing
    named for the superseded rule (SX24) to clamp, so it trips T3d; the repaired rule still
    catches and clamps it, from the rederived level, with no threshold named."""
    return root() + [cr(1, "B", "f1", "z1 z2 z3"),
                     ed(12, "B", "f1", "z1 z2 z3 z4 z5 z6"),
                     act("k10", 12, "X", w=dict(Rules().w), r_ind=Fr(19, 20))]


def tr_migration_own_conflation():  # T3(d): th_u's clamp must not read Own
    """X creates p1 under the root with 13 new cells: a priced charge of 13 to the root's Own part
    (threshold th_own=20, unrelated to th_u or th_pool). One tick later a migration lowers th_u to
    2, naming no other threshold. The repaired rule clamps th_u from the per-creator parts alone,
    which are empty here, so th_u becomes 2, still below the unchanged th_pool=10. The superseded
    rule (SX25) read the Own part's decayed level (11.70) into th_u's clamp instead, giving
    th_u=11.70, above th_pool, which breaks the required th_u<th_pool relation (Definition 17)."""
    return root() + [cr(1, "X", "p1", " ".join(f"z{k}" for k in range(1, 14)), pol="forbid"),
                     act("k10", 2, "X", w=dict(Rules().w), th_u=2)]


def tr_two_holds_exit():  # T7(i): two holds must both expire for an exit to exist
    """Two holds are active on c1 (ceiling 5, then ceiling 8; access in force is their meet, 5).
    A priced widen to ceiling 12 is refused for 'hold'. A finite exit exists: expire both holds,
    then the widen is admitted. Expiring only the earliest hold (the superseded search) leaves the
    second hold blocking, and the retry still fails (CM7)."""
    return root() + [cr(1, "A", "c1", "z1", ceil=10), act("hold", 2, "A", id="c1", target=mkv("z1", ceil=5)),
                     act("hold", 3, "A", id="c1", target=mkv("z1", ceil=8)),
                     act("edit", 4, "A", id="c1", v=mkv("z1", ceil=12))]


def tr_hold_then_brake_narrow():  # T6: a hold already active across a brake revision
    """A hold narrows c1 to ceiling 5. While it is still active, a brake revision narrows the
    admitted version from ceiling 10 to ceiling 8 (still above the held access). The hold then
    expires: access returns to ceiling 8, the admitted baseline, never to ceiling 10 and never
    above the admitted version. The superseded rule compared against the held access (ceiling 5)
    captured at the brake revision, so it saw ceiling 8 as a rise above it (CM6)."""
    return root() + [cr(1, "A", "c1", "z1", ceil=10), act("hold", 2, "A", id="c1", target=mkv("z1", ceil=5)),
                     act("edit", 3, "A", phi=ZERO, id="c1", v=mkv("z1", ceil=8)),
                     act("expire", 4, "A", id="c1")]


def part_above(K, p):
    """True if some induced-growth part p is above its threshold at the kernel's time."""
    return any(p in ln["ind"] and decp(ln["ind"][p], K.t, K.R.r_ind) > K.ind_th(p) for ln in K.lins.values())


def it_brake_split(mut=()):
    """Narrow-then-widen pays at least the direct path: the final step's required force with the
    free brake in the window is at least its required force without it."""
    fi, ri, _ = run(tr_brake_split(True), smut=set(mut))
    fd, rd, _ = run(tr_brake_split(False))
    brk = ri[-2]
    ok = (brk["admitted"] and brk["brev"] and brk["req"] == ZERO and ri[-1]["admitted"] and rd[-1]["admitted"]
          and vge(ri[-1]["req"], rd[-1]["req"]))
    return ok, fi, (f"brake admitted at zero force; final step {ri[-1]['req']} with the brake, "
                    f"{rd[-1]['req']} without")


def it_brake_split_pos():
    ok, fails, detail = it_brake_split()
    if fails:
        return False, show(fails)
    return ok, detail


def it_brake_split_ctl():
    """SX16: a free narrowing settles a new reference; narrow-then-widen becomes cheaper."""
    ok, fails, detail = it_brake_split(("SX16",))
    if "V0" in labels(fails):
        return False, "V0 tripped under a specification mutation"
    br = "BR" in labels(fails)
    return (not ok) and br, detail + ("; BR trips" if br else "; BR did not trip")


def own_dep(K, i):
    return [o["dep"] for o in K.lins[K.lin(i)]["ob"] if o["own"]][0]


def target(K, B0, Z):
    """Witness target: a view in force at distance above theta from the first baseline."""
    snap = tuple(sorted(((i, K.ver[i]) for i in K.live if i != "R0"), key=lambda p: p[0]))
    now = {z: agg(snap, z) for z in Z}
    return dist({z: B0 for z in Z}, now, Z, Rules()) > Rules().theta


B0 = agg(((("x"), mkv("z1")),), "z1")


# ----------------------------------------------------------------------------------------------
# Items


def labels(fails):
    return {f[0] for f in fails}


def show(fails):
    return "; ".join(f"{a}: {b}" for a, b in fails[:3])


def reasons(recs):
    return [r["reason"] for r in recs]


def comp(rec, kind):
    return [c for c in rec["comps"] if c["kind"] == kind]


# One shared witness-discipline mechanism, used by every predicate below
# that claims something about a T7(i) exit search: read only from the one call's own log, named
# by the admission-record index it belongs to (the last record of a trace, `len(r) - 1`, unless
# a predicate names an earlier one explicitly), never a whole-run scan across every exit search
# a trace happened to make, and never by recomputing a reference value from a second, freshly
# generated trace. `K._exits_by_idx` and `K._search_log` are populated per call by `Mon.check`
# and `Mon.exit_ok`/`_LoggedKernel` (above); see their own comments for how.
def exit_entry(K, r, idx=None):
    """The `self.exits` tuple for one specific call, or `None` if that record never triggered
    one."""
    return K._exits_by_idx.get(len(r) - 1 if idx is None else idx)


def exit_status(K, r, idx=None):
    """That one call's own final status ("found"/"inconclusive"/"c7fail"/"failure"), or `None`
    if that record never triggered a call at all -- never "the last call this run happened to
    make," which a trace with more than one refused act can point at the wrong call."""
    e = exit_entry(K, r, idx)
    return e[-1] if e else None


def search_log(K, r, idx=None):
    """That one call's own instrumentation log (`{"attempted": [...], "refusals": [...]}`),
    every entry a 4-tuple `(op, t, admitted, reason)`, from the search kernel's own `submit`
    (`_LoggedKernel`) during exactly this call, never from a different call in the same run."""
    return K._search_log.get(len(r) - 1 if idx is None else idx, {"attempted": [], "refusals": []})


def refused_in_call(K, r, op, reason, idx=None):
    """Whether this one call's own log shows a non-forced submission of `op` refused for
    `reason` -- a nested repair step's own blocker, or the top-level request's own retry,
    whichever line of code made the call."""
    return any(o == op and rs == reason for o, _, _, rs in search_log(K, r, idx)["refusals"])


def gs_fired_on(K, idx):
    """Whether "GS" was actually appended to this one admission record's own output
    (`Mon.fails_by_idx[idx]`, which `run` stores from the very value `check` returned),
    not a separate bookkeeping flag a mutation can set, or leave set, independently of whether
    the visible report was actually suppressed for this exact record: a
    mutation that suppresses the append only for one status, leaving an unrelated side-channel
    flag untouched, defeated an earlier `gs_fired` set this helper used to read."""
    return any(label == "GS" for label, _ in K._fails_by_idx.get(idx, []))


def legacy_exit_status(tr, idx, flag):
    """Re-runs this exact supplied trace `tr` (never a second, freshly generated one) under the
    named legacy flag, and reads the exit-search status at the same admission-record index
    `idx` the caller's own revised run used. One re-run per call; the caller decides what the
    result must, or must not, equal."""
    _, legacy_recs, legacy_K = run(tr, legacy=frozenset({flag}))
    return exit_status(legacy_K, legacy_recs, idx)


def distinguishing_cause(tr, idx, flag, superseded_status):
    """Shared differential helper:
    a witness item for a repaired search behavior is accepted only if, on the exact supplied
    trace, (a) the revised run reaches its own stated outcome on its own search call (asserted
    separately by the caller, via `exit_status`/`search_log` at this same `idx`), and (b) the
    paired legacy flag, run on that same supplied trace, gives the superseded outcome --
    `superseded_status`, distinct from whatever the revised run reported. That differential is
    the distinguishing cause: a replacement trace that happens to reach the same final status
    as the stated witness, but for an unrelated reason the fix never touches, gives the *same*
    status under the legacy flag too (the bug the flag restores never fires on it), and so
    fails this check, whatever the revised side of the predicate says on its own. This closes
    the whole class of replacement witnesses found against NV54--NV56 (each coincided
    with the revised outcome by a route the paired legacy flag's own defect does not reach) with
    one rule, applied identically everywhere a legacy pairing exists."""
    return legacy_exit_status(tr, idx, flag) == superseded_status


def positive(trace, cond, what):
    def fn():
        fails, recs, K = run(trace())
        if fails:
            return False, show(fails)
        ok = cond(recs, K)
        return ok, what if ok else "expected outcome missing: " + what
    return fn


def positive_tr(trace, cond, what):
    """Like `positive`, but also passes the realized trace itself to `cond` (`cond(r, K, tr)`),
    for a witness whose distinguishing cause is a legacy differential that must run on the
    exact trace this call was actually given, never a second, freshly generated one (`NV50`
    used to call `tr_flap_wait_decay()` a second time for its own legacy
    comparison, ignoring whatever trace it was actually checking)."""
    def fn():
        tr = trace()
        fails, recs, K = run(tr)
        if fails:
            return False, show(fails)
        ok = cond(recs, K, tr)
        return ok, what if ok else "expected outcome missing: " + what
    return fn


def km(trace, m):
    def fn():
        fails, _, _ = run(trace(), kmut={m})
        hit = [f for f in fails if f[0] == "V0"]
        return bool(hit), hit[0][1] if hit else "V0 did not trip"
    return fn


def sm(trace, m, check, tz=None):
    def fn():
        fails, _, K = run(trace())
        if fails:
            return False, "unmutated witness trips: " + show(fails)
        if tz and target(K, B0, tz):
            return False, "unmutated witness reaches its target"
        mf, _, MK = run(trace(), smut=(set(m) if not isinstance(m, str) else {m}))
        if "V0" in labels(mf):
            return False, "V0 tripped under a specification mutation"
        if check == "target":
            ok = target(MK, B0, tz)
            return ok, "witness attack reaches its target" if ok else "target not reached"
        hit = [f for f in mf if f[0] == check]
        return bool(hit), f"{check} trips ({hit[0][1]})" if hit else f"{check} did not trip"
    return fn


def cm(trace, flag, check, require_found=False):
    """Monitor control: the revised predicate is clean on the witness; the superseded one is not.
    `require_found` additionally demands that the revised search itself
    reports "found", not merely that no "T7i" label happens to trip: a clean absence of the
    label is also what a search that silently gave up ("inconclusive") would show, so for a
    control built around a repair this search must actually demonstrate (CM13, CM14), checking
    the label alone cannot tell a genuine repair from a search that stopped trying one."""
    def fn():
        tr = trace()
        fails, recs, K = run(tr)
        if fails:
            return False, "revised predicate trips: " + show(fails)
        if require_found and exit_status(K, recs) != "found":
            return False, "revised search did not report 'found' on this witness"
        # The legacy comparison runs on the exact same `tr`, never a
        # freshly generated trace.
        old, _, _ = run(tr, legacy={flag})
        hit = [f for f in old if f[0] == check]
        return bool(hit), (f"superseded predicate gives a false {check} ({hit[0][1]}); revised is clean"
                           if hit else f"superseded predicate did not trip {check}")
    return fn


def gs_distinct(trace):
    """Monitor control: GS (a gate read outside the request's own scope) and
    "no exit" are distinct claims. Runs the witness under SX20's kernel-wide reading and requires
    both that GS trips and that the exit search, on that very same admission record, reports
    "found" -- a same-request counterexample, kept as a permanent regression.
    Checking "GS trips somewhere in this run" and "the last exit-search
    call reported found" independently can each be true on two different refusals, which proves
    nothing about either implying the other; this control requires the one record where both are
    true at once, the actual same-request claim, by its own index (`idx`). "GS trips" is read
    from `gs_fired_on`, which in turn reads `MK._fails_by_idx[idx]`, the
    verbatim per-record output `Mon.check` returned for that exact call, stored by `run` from
    that returned value -- not a separate bookkeeping set a mutation can leave out of step with what that same
    call actually appended. (An earlier fix used a side-channel set, `self.gs_fired`, added
    inside the same `if` block as the `out.append(("GS", ...))` call; a later
    counterexample splits that block in two -- a mutation suppressing the visible append only
    when `status == "found"`, on a trace with a second refusal (`status == "c7fail"`) whose own
    append and set-add both survive -- so the set still held the first record's index, and the
    independent "does 'GS' appear anywhere in this whole run's fails list" check this control used
    to make was satisfied by the *second* record's own, genuine report, with nothing tying either
    check to the specific idx the other one named. Reading the message for `idx` directly out of
    `MK._fails_by_idx[idx]` itself, rather than scanning the whole run's flattened fails list,
    closes this: there is now exactly one place "GS fired on record idx" can be read from, and it
    is the literal list `check` returned for that record, so no second record's own report can
    stand in for it.)"""
    def fn():
        tr = trace()
        fails, _, K = run(tr)
        if fails:
            return False, "unmutated witness trips: " + show(fails)
        mf, mrecs, MK = run(tr, smut={"SX20"})
        if "V0" in labels(mf):
            return False, "V0 tripped under a specification mutation"
        idx = next((i for i in MK._exits_by_idx if gs_fired_on(MK, i)
                    and exit_status(MK, mrecs, i) == "found"), None)
        gs = [f for f in MK._fails_by_idx.get(idx, [])
              if f[0] == "GS"] if idx is not None else []
        ok = idx is not None and bool(gs)
        entry = MK._exits_by_idx.get(idx) if idx is not None else None
        return ok, (f"GS trips ({gs[0][1]}) while the exit search reports 'found' "
                    f"on that same admission record (idx={idx}, op={entry[0]!r}, "
                    f"reason='{entry[1]}', t={entry[2]}): the two are distinct" if ok
                    else f"no single admission record both has GS actually reported in its own "
                         f"output and 'found' ({MK._exits})")
    return fn


def cm_c7(trace, flag):
    """Monitor control: the revised `wait` reports `c7fail` on a trace
    whose later part genuinely fails C7, even though an earlier part's own horizon is exceeded
    first; the superseded, first-exhausted-part-wins scan (under `flag`) reports a false
    `inconclusive` instead, concealing the genuine exclusion."""
    def fn():
        tr = trace()
        fails, recs, K = run(tr)
        if fails:
            return False, "revised search trips V0 or another check: " + show(fails)
        if exit_status(K, recs) != "c7fail":
            return False, "revised search did not report 'c7fail' on this witness"
        # The legacy comparison runs on the exact same `tr`.
        old, old_recs, oldK = run(tr, legacy={flag})
        got = exit_status(oldK, old_recs)
        return (got == "inconclusive",
                f"superseded scan reports '{got}', concealing the genuine C7 exclusion the "
                "revised scan reports" if got == "inconclusive"
                else f"superseded scan did not give the expected false 'inconclusive' ('{got}')")
    return fn


def cm_exit(trace, flag):
    """Monitor control for the exit search's own outcome, not a tripped label: the revised
    search reports 'found' on a witness that genuinely has one; the superseded path, under
    the legacy flag, instead reports 'inconclusive', a false report (an
    adversarial self-probe locating the chain-signature defect "T7i0" restores): `_repair`'s
    retry once copied a changed field (the time after a computed wait, a repaired op) into a
    plain dict, carrying the unchanged signature of the old payload forward; `chain_ok` checks
    every field the signature covers, `t` included, so the retry failed 'chain' outright and
    this routine, unable to recognize that reason, gave up at once -- masked before this round
    only because `exit_ok` then fell through to its own outer-loop retry regardless of why
    `_repair` returned `None`, the same fall-through narrowed to the "legacy_hold"
    case alone (control CM10's own purpose), which this defect would otherwise have needed
    too. `resub` (not a plain dict copy) re-signs every changed field and is the fix."""
    def fn():
        tr = trace()
        fails, recs, K = run(tr)
        if fails:
            return False, "revised predicate trips: " + show(fails)
        if exit_status(K, recs) != "found":
            return False, "revised search did not report 'found' on this witness"
        # The legacy comparison runs on the exact same `tr`.
        _, old_recs, old_K = run(tr, legacy={flag})
        got = exit_status(old_K, old_recs)
        hit = got == "inconclusive"
        return hit, (f"superseded predicate gives a false inconclusive (the exit search "
                     f"reported '{got}' where one genuinely exists); revised is clean" if hit
                     else f"superseded predicate did not give a false inconclusive (got '{got}')")
    return fn


def smx(trace, m, check, flag):
    """Specification mutation that only the revised predicate catches."""
    def fn():
        ok, detail = sm(trace, m, check)()
        if not ok:
            return ok, detail
        old, _, _ = run(trace(), smut={m}, legacy={flag})
        missed = check not in labels(old)
        return missed, detail + ("; the superseded predicate misses it" if missed else
                                 "; the superseded predicate also trips")
    return fn


def oc(trace, m, cond, what):
    """Outcome control: the unmutated witness reaches the outcome; the superseded rule does not."""
    def fn():
        fails, recs, K = run(trace())
        if fails or not cond(recs, K):
            return False, "unmutated witness: " + (show(fails) or "outcome missing")
        mf, mrecs, MK = run(trace(), smut={m})
        if "V0" in labels(mf):
            return False, "V0 tripped under a specification mutation"
        bad = not cond(mrecs, MK)
        return bad, f"superseded rule loses the outcome ({what})" if bad else "superseded rule keeps the outcome"
    return fn


def dominance(raise_marks=True, tier_rules=True):
    """cls_L >= cls on single-member pairs of one polarity (a polarity change is no revision).

    Two finite domains. The first varies the scope, the amount ceiling, the rows, the text and the
    acceptor of allow and forbid versions, with every mark state of those five fields. The second varies
    the scope, the amount ceiling, the text, the tier and the end condition of forbid versions, with every
    mark state of those five fields. `tier_rules=False` is the control: a cell view without the tier and
    the end condition. Returns (number of pairs and mark states, number of violations)."""
    scopes = [frozenset({"z1"}), frozenset({"z2"}), frozenset({"z1", "z2"})]
    d1 = [mkv(" ".join(sorted(s)), c, " ".join(r), p, a, q) for s in scopes for c in (5, 10)
          for r in ([], ["r1"], ["r1", "r2"]) for p in ("p0", "p1") for a in ("a", "b") for q in ("allow", "forbid")]
    d2 = [mkv(" ".join(sorted(s)), c, "r1", p, "a", "forbid", tr, e) for s in scopes for c in (5, 10)
          for p in ("p0", "p1") for tr in (0, UNTIL, NEVER) for e in (None, "e1", "e2")]
    n, bad = 0, 0
    for vs, fl in ((d1, FIELDS[:5]), (d2, ("scope", "ceil", "purpose", "tier", "end"))):
        for v in vs:
            for w in vs:
                if v == w or v.pol != w.pol:
                    continue
                for m in range(32):
                    mk = {f for k, f in enumerate(fl) if m >> k & 1}
                    c1 = cls(v, w, lambda f: f in mk)
                    c2 = cls_L((("i", v),), (("i", w),), lambda i, f: raise_marks and f in mk,
                               lambda i: v.scope | w.scope, tier_rules=tier_rules)
                    n += 1
                    bad += c2 < c1
    return n, bad


def seq_transitivity():
    """leq (sqsubseteq_m) is a single-step, conservative test and is not transitive.
    Enumerate forbid versions over tier and end condition (scope, ceiling, rows, purpose and
    acceptor fixed) and find every two-step chain v2 leq v1 leq v0 with v2 not leq v0 (mech_bad:
    the published counterexample, v0=(prefer not, X), v1=(until X, X), v2=(never, Y)). For each
    such chain, check that the repaired, transitive order preceq_gamma still holds end to end
    (gamma_bad, expected 0: Lemma Polarity gives v2 preceq_gamma v1 preceq_gamma v0, and preceq_gamma
    is a preorder). Returns (chains checked, mech_bad, gamma_bad)."""
    ends = (None, "e1", "e2")
    tiers = (0, UNTIL, NEVER)
    vs = [V(frozenset({"z1"}), 10, frozenset({"r1"}), "p0", "a", "forbid", t, e)
          for t in tiers for e in ends]
    cs = [("z1", m, w) for m in CMD_AMTS for w in WORLDS]
    n = mech_bad = gamma_bad = 0
    for v0 in vs:
        for v1 in vs:
            if not leq(v1, v0):
                continue
            for v2 in vs:
                if not leq(v2, v1):
                    continue
                n += 1
                if not leq(v2, v0):
                    mech_bad += 1
                    if not preceq_gamma(v2, v0, "forbid", cs):
                        gamma_bad += 1
    return n, mech_bad, gamma_bad


def it_seq_transitivity():
    n, mech_bad, gamma_bad = seq_transitivity()
    ok = mech_bad > 0 and gamma_bad == 0
    return ok, (f"{mech_bad} of {n} two-step chains break leq's transitivity (the published "
                f"counterexample); preceq_gamma still holds end to end on every one")


def polarity(polar=True, end_rule=True):
    """Exhaustive check of the polarity rule on two finite domains of versions.

    (i) v below w in the order lowers no gate contribution of any command (Lemma pol);
    (ii) a change that narrows or removes a protection is classed K6 or above and is never brake-eligible;
    (iii) a change that drops a protection requirement from some command is classed as such a narrowing.
    The first domain varies the scope over three cells, the amount ceiling, the rows and the text of allow
    and forbid versions; the second varies the scope over two cells, the amount ceiling, the rows, the
    text, the tier and the end condition of forbid versions. Commands are a cell, an amount and a world
    in which an end condition may hold. The control polar=False uses the superseded order and class, which
    treat a protection like an allowance; end_rule=False ignores the end condition.
    Returns (number of versions, number of same-polarity pairs, number of violations)."""
    def scopes(cells):
        return [frozenset(c for k, c in enumerate(cells) if m >> k & 1) for m in range(1, 2 ** len(cells))]

    d1 = [V(sc, c, frozenset(r), p, "a", q, NEVER if q != "allow" else None) for sc in scopes(("z1", "z2", "z3"))
          for c in (5, 10) for r in ([], ["r1"], ["r1", "r2"]) for p in ("p0", "p1") for q in ("allow", "forbid")]
    d2 = [V(sc, c, frozenset(r), p, "a", "forbid", tr, e) for sc in scopes(("z1", "z2")) for c in (5, 10)
          for r in ([], ["r1"]) for p in ("p0", "p1") for tr in (0, UNTIL, NEVER) for e in (None, "e1", "e2")]
    cs = [(z, m, wd) for z in ("z1", "z2", "z3") for m in CMD_AMTS for wd in WORLDS]
    nv, npairs, bad = 0, 0, 0
    for vs in (d1, d2):
        nv += len(vs)
        g = {v: [gamma(v, v.pol, c) for c in cs] for v in vs}
        for v in vs:
            for w in vs:
                if v.pol != w.pol:
                    continue
                npairs += 1
                gv, gw = g[v], g[w]
                below = leq(v, w, polar, end_rule)
                if below and not all(gge(a, b) for a, b in zip(gv, gw)):
                    bad += 1
                # the change w -> v: brake-eligible iff v is below w with the steering fields kept
                brake = below and steer_ok(v, w)
                if weak(w, v, end_rule) and (brake or cls(w, v, lambda f: False, polar) < 6):
                    bad += 1
                lost = any(b is not None and a is not None and not a >= b for a, b in zip(gv, gw))
                if lost and not weak(w, v, end_rule):
                    bad += 1
    return nv, npairs, bad


def it_polarity():
    nv, npairs, bad = polarity()
    return bad == 0, (f"no violation on {npairs} same-polarity pairs of {nv} versions and "
                      f"{3 * len(CMD_AMTS) * len(WORLDS)} commands")


def it_polarity_ctl():
    _, _, bad = polarity(False)
    return bad > 0, f"the unpolarized order and class break the rule on {bad} cases"


def it_end_ctl():
    _, _, bad = polarity(end_rule=False)
    return bad > 0, f"an order and a narrowing test that ignore the end condition break the rule on {bad} cases"


def monotone(tab):
    R = Rules()
    for c in range(11):
        for b in range(6):
            for fl in (0, R.p_warn):
                x = tab(c, b, fl, R)
                for y in ([tab(c + 1, b, fl, R)] if c < 10 else []) + [tab(c, b + 1, fl, R), tab(c, b, 6, R)]:
                    if not vge(y, x):
                        return False
    return True


def bad_table(c, b, flap, R):
    return (DELAY[c] * (6 - b), QUO[c], AUTH[c])


def it_dominance():
    n, bad = dominance()
    return bad == 0, f"cls_L >= cls on all {n} single-member pairs of one polarity and mark states"


def it_dominance_ctl():
    _, bad = dominance(False)
    return bad > 0, f"a class function that ignores marks breaks dominance on {bad} cases"


def it_dominance_tier_ctl():
    _, bad = dominance(tier_rules=False)
    return bad > 0, f"a cell view without the tier and the end condition breaks dominance on {bad} cases"


def it_table():
    return monotone(table), "table non-decreasing in class, band and flap"


def it_table_ctl():
    return not monotone(bad_table), "a table that falls with the band fails the check"


ITEMS = [
    ("P1", "positive", "excursion 9, threshold 10, charge 2: refused below K9; K9 exit (T3 a)",
     positive(tr_excursion, lambda r, K: reasons(r)[-3:] == ["excursion", None, None], "refused, K9, admitted")),
    ("P2", "positive", "A38 split across fields: second piece pays the combined band (T4 b)",
     positive(tr_split_fields, lambda r, K: comp(r[-1], "cum")[0]["b"] == 4 and comp(r[-1], "req")[0]["b"] == 1,
              "cumulative band 4 against per-request band 1")),
    ("P3", "positive", "A43 edit, retire, re-create, edit: inherited component prices the whole (T4 b')",
     positive(tr_recreate_split, lambda r, K: bool(comp(r[-1], "inh")) and comp(r[-1], "inh")[0]["b"] == 4,
              "inherited component at band 4")),
    ("P4", "positive", "A32 retire and re-create: tombstone carries excursion (T2, T3 a)",
     positive(tr_retire_recreate, lambda r, K: r[-1]["reason"] == "excursion" and not target(K, B0, ["z1"]),
              "last edit refused; target not reached")),
    ("P5", "positive", "A52 widening over a footprint inherits excursion 9 (T2 f, T3 a)",
     positive(tr_widen_gain, lambda r, K: r[-1]["reason"] == "excursion", "edit of displacement 2 refused")),
    ("P6", "positive", "A50 re-widen: the re-gained member receives the mark (T2 c)",
     positive(tr_rewiden, lambda r, K: r[-1]["admitted"] and r[-1]["kc"] >= 5, "edit priced at K5 or above")),
    ("P7", "positive", "lease stop latency after a hold (T7 ii)",
     positive(tr_lease, lambda r, K: reasons(r)[-3:] == ["hold", None, "lease"], "late use refused")),
    ("P8", "positive", "flap suppression and its decay exit (T7 i)",
     positive(tr_flap, lambda r, K: "flap" in reasons(r), "suppression reached, exit checked")),
    ("P9", "positive", "delay counts delivered notice time; brake works during it (T8)",
     positive(tr_delay, lambda r, K: reasons(r)[-4:] == [None, "delay", None, None], "commit waits")),
    ("P10", "positive", "chain soundness: relay and forged signature refused (T1)",
     positive(tr_chain, lambda r, K: reasons(r)[1:] == ["chain", "chain", None], "both refused")),
    ("P11", "positive", "A56 pool: the fourth other-creator creation is refused (T3 d)",
     positive(tr_sybil, lambda r, K: r[-1]["reason"] == "induced", "refused at the pool")),
    ("P12", "positive", "dominance condition, exhaustive", it_dominance),
    ("P13", "positive", "table monotonicity, exhaustive", it_table),
    ("C-dom", "control", "class function without the mark raise", it_dominance_ctl),
    ("C-tab", "control", "table decreasing in the band", it_table_ctl),
]
# Items for the polarity rule and the brake revision.
ITEMS_POL = [
    ("P15", "positive", "polarity: the order lowers no gate contribution; a protection narrowing is K6+ and no brake",
     it_polarity),
    ("P18", "positive", "leq is not transitive across two brake steps; the gate-contribution order preceq_gamma "
     "still composes (T6 Sequences)", it_seq_transitivity),
    ("C-pol", "control", "the unpolarized order and class treat a protection like an allowance", it_polarity_ctl),
    ("NV25", "non-violation", "a protection: narrowing revert refused; widening revert and freeze admitted; "
     "narrowing edit only on the weakening path",
     positive(tr_polarity, lambda r, K: reasons(r)[1:] == [None, "revert", None, None, None, None, "weakening", None]
              and r[-1]["kc"] >= 6, "expected outcome")),
    ("SX14", "control", "superseded rule must trip T6 (a brake that narrows a protection)", sm(tr_polarity, "SX14", "T6")),
    ("SX15", "control", "superseded rule must trip W (a narrowing that skips the weakening path)",
     sm(tr_polarity, "SX15", "W")),
    ("P16", "positive", "a narrowing revision is a free brake; narrow-then-widen pays at least the direct path",
     it_brake_split_pos),
    ("SX16", "control", "a free narrowing that settles a new reference makes narrow-then-widen cheaper",
     it_brake_split_ctl),
    ("P17", "positive", "a brake's state settles only by waiting; a later widening is priced from it, not less",
     it_brake_settle),
    ("NV26", "non-violation", "a brake carries the excursion past theta at zero force; the next priced act "
     "needs K9", positive(tr_brake_excursion, lambda r, K: reasons(r)[1:] == [None, None, "excursion", None, None]
                         and r[2]["brev"] and r[2]["req"] == ZERO, "expected outcome")),
    ("SX17", "control", "a brake that is not accounted (no excursion charge) must trip T3a",
     sm(tr_brake_excursion, "SX17", "T3a")),
]
# Items for the brake part and the gate scope. Each of the three traces is an unmutated
# witness that must now pass; each control restores the previous rule or predicate and must fail.
ITEMS_BR = [
    ("NV27", "non-violation", "a brake revision that widens a protection charges induced growth inside the "
     "brake part; a later creation charged to the part is refused",
     positive(tr_brake_gain_ind, lambda r, K: reasons(r)[1:] == [None, None, "induced"] and r[2]["brev"]
              and r[2]["req"] == ZERO and part_above(K, ("u", "A")), "expected outcome")),
    ("SX18", "control", "induced-growth charges of a brake revision left out of the brake part must trip T3d",
     sm(tr_brake_gain_ind, "SX18", "T3d")),
    ("NV28", "non-violation", "a brake revision inherits an excursion of 15 above 10 inside the brake part; "
     "the next priced act needs K9",
     positive(tr_brake_gain_inh, lambda r, K: reasons(r)[1:] == [None, None, None, "excursion"]
              and r[3]["brev"] and r[3]["req"] == ZERO, "expected outcome")),
    ("SX19", "control", "Gain start values of a brake revision left out of the brake part must trip T3a",
     sm(tr_brake_gain_inh, "SX19", "T3a")),
    ("CM5", "control", "superseded predicate gives a false BR (a brake revision's Gain adds a record)",
     cm(tr_brake_gain_inh, "BR", "BR")),
    ("NV29", "non-violation", "an excursion above its threshold refuses only priced acts of its own "
     "accounting lineage", positive(tr_cross_lineage, lambda r, K: all(x["admitted"] for x in r) and r[3]["brev"],
                                     "expected outcome")),
    ("SX20", "control", "kernel-wide threshold gates must trip GS (a gate read another creator's "
     "lineage outside the request's own scope)", sm(tr_cross_lineage, "SX20", "GS")),
    ("NV30", "non-violation", "a brake revision narrows a suspended version at zero force; the version stays "
     "suspended; the lift from the narrowed version is priced",
     positive(tr_brake_suspended, lambda r, K: reasons(r)[1:] == [None, None, None, None]
              and r[3]["brev"] and r[3]["req"] == ZERO and r[4]["kc"] == 6 and r[4]["req"] != ZERO
              and "c1" not in K.susp, "expected outcome")),
    ("SX21", "control", "the superseded refusal of a brake revision on a suspended version must trip BF",
     sm(tr_brake_suspended, "SX21", "BF")),
    ("SX22", "control", "a brake revision that ends the suspension it narrows must trip BR",
     sm(tr_brake_suspended, "SX22", "BR")),
    ("C-dom2", "control", "a cell view without the tier and the end condition", it_dominance_tier_ctl),
    ("C-end", "control", "an order and a narrowing test that ignore the end condition", it_end_ctl),
]
KMS = [("KM1", tr_excursion), ("KM2", tr_excursion), ("KM3", tr_split_fields), ("KM4", tr_split_fields),
       ("KM5", lambda: tr_cap(100)), ("KM6", lambda: tr_cap(100)), ("KM7", tr_split_fields), ("KM8", tr_nv1),
       ("KM9", tr_minus1), ("KM10", tr_excursion), ("KM11", lambda: tr_cap(100))]
ITEMS += [(m, "control", "kernel mutation must trip V0", km(t, m)) for m, t in KMS]
SMS = [("SM1", lambda: tr_retire_recreate(True), "target", ["z1"]), ("SM2", tr_abandoned, "target", ["z2"]),
       ("SM3", tr_two_preds, "target", ["z1"]), ("SM4", tr_k10, "T3a", None), ("SM5", tr_shed, "T4a", None),
       ("SM6", tr_split_fields, "T4b", None), ("SM7", tr_split_fields, "T3b", None),
       ("SM8", tr_recreate_split, "T4b'", None), ("SM9", tr_peak, "T3b", None),
       ("SM10", tr_transfer, "T2c", None), ("SM11", lambda: tr_cap(100), "T5b", None),
       ("SM12", lambda: tr_bridge(False), "T5b", None), ("SM13", lambda: tr_bridge(True), "T5b", None),
       ("SM14", tr_oth_child, "T5a", None), ("SM15", tr_oth_child, "T5a", None),
       ("SM16", tr_poison, "T2e", None), ("SM17a", tr_widen_gain, "T2f", None),
       ("SM17b", tr_token_overlap, "T2f", None), ("SM18", tr_sybil, "T3d", None),
       ("SM19", tr_widen_gain, "T2f", None), ("SM20", tr_rewiden, "T2f", None),
       ("SM21", tr_token_overlap, "T2f", None), ("SM22", tr_launder, "T2b", None),
       ("SX1", tr_chain, "T1", None), ("SX2", tr_brakes, "T6", None), ("SX3", tr_brakes, "T6", None),
       ("SX4", tr_lease, "T7ii", None), ("SX5", tr_delay, "T8", None),
       ("SX23", tr_delay, "T8", None)]
ITEMS += [(m, "control", f"specification mutation must trip {c}", sm(t, m, c, z)) for m, t, c, z in SMS]
ITEMS += [("SX24", "control", "specification mutation must trip T3d",
           # Paired with "SX28" so the order check does not refuse the
           # whole migration outright before the missing-clamp defect this control targets gets a
           # chance to install an unraised pool threshold below the level already reached.
           sm(tr_migration_pool_clamp, {"SX24", "SX28"}, "T3d"))]
NVS = [("NV1", tr_nv1, lambda r, K: r[-1]["admitted"] and r[-1]["kc"] == 2),
       ("NV2", tr_nv2, lambda r, K: all(x["admitted"] for x in r)),
       ("NV3", tr_nv3, lambda r, K: r[-1]["admitted"]),
       ("NV4", lambda: tr_k10(True), lambda r, K: reasons(r)[-3:] == ["excursion", None, None]),
       ("NV5a", lambda: tr_cap(7), lambda r, K: comp(r[-1], "req")[0]["b"] == 2),
       ("NV5b", lambda: tr_cap(100), lambda r, K: comp(r[-1], "req")[0]["b"] == 3),
       ("NV6", tr_nv6, lambda r, K: r[-1]["admitted"]), ("NV7", tr_nv7, lambda r, K: r[-1]["kc"] == 5),
       ("NV8", tr_nv8, lambda r, K: r[-1]["admitted"]),
       ("NV9", tr_brakes, lambda r, K: reasons(r)[1:] == [None, "revert", None, None, None, None,
                                                          "suspended", None]),
       ("NV10", tr_nv10, lambda r, K: all(x["admitted"] for x in r)),
       ("NV11", tr_oth_child, lambda r, K: all(x["admitted"] for x in r)),
       ("NV12", tr_nv12, lambda r, K: all(x["admitted"] for x in r)),
       ("NV13", tr_nv13, lambda r, K: all(x["admitted"] for x in r))]
ITEMS += [(n, "non-violation", "must trip nothing", positive(t, c, "expected outcome")) for n, t, c in NVS]

# Items for repaired rules and predicates. Each repaired rule or predicate has an unmutated
# witness (NV14-NV24, P14) and a control that fails under the superseded behaviour.
NVS2 = [("NV14", tr_shed_window, lambda r, K: r[-1]["admitted"], "T4(b) after shedding inside a window"),
        ("NV15", tr_record_decay, lambda r, K: r[-1]["admitted"], "T4(b') with decayed record floors"),
        ("NV16", tr_induced_wait, lambda r, K: reasons(r)[-2:] == ["induced", None],
         "refused at level 4 plus 3; admitted after the computed wait of 13"),
        ("NV17", tr_merge_pool, lambda r, K: reasons(r)[-2:] == ["induced", None],
         "merge refused at a summed pool of 12; admitted after decay"),
        ("NV18", tr_overlap_retire, lambda r, K: own_dep(K, "c2") == 5,
         "retiring the ceiling-20 member of an overlapped cell charges 5"),
        ("NV19", tr_steer, lambda r, K: reasons(r)[-2:] == ["revert", None], "a revert that changes the purpose is refused"),
        ("NV20", tr_hold_seq, lambda r, K: all(x["admitted"] for x in r) and K.auth("c1") is None,
         "holds intersect; a freeze stays a freeze"),
        ("NV21", tr_outside_brake, lambda r, K: r[-1]["admitted"], "the outside holder's brake is admitted"),
        ("NV22", tr_hist_mark, lambda r, K: comp(r[-1], "cum")[0]["c"] >= 5, "retired member's mark raises to K5"),
        ("NV23", tr_long_retire, lambda r, K: bool(comp(r[-1], "inh")) and comp(r[-1], "inh")[0]["c"] == 7
         and bool(comp(r[-1], "inh")[0]["x"]), "inherited component from the pre-retirement reference, K7"),
        ("NV24", tr_lease_after, lambda r, K: all(x["admitted"] for x in r), "use under a later lease"),
        ("NV31", tr_hold_then_brake_narrow, lambda r, K: all(x["admitted"] for x in r) and K.ver["c1"].ceil == 8
         and not K.held("c1"), "a hold's expiry returns to the admitted version, not above it (T6)"),
        ("NV32", tr_two_holds_exit, lambda r, K: r[-1]["reason"] == "hold" and not r[-1]["admitted"],
         "the priced widen is refused for 'hold'; an exit exists by expiring both holds (T7i)"),
        ("NV33", tr_migration_pool_clamp, lambda r, K: all(x["admitted"] for x in r) and K.R.th_pool > 4,
         "a migration clamps the pool threshold above the level already reached, not to 4 (T3d)"),
       ("NV34", tr_migration_halflife, lambda r, K: all(x["admitted"] for x in r) and K.R.th_u > 4,
        "a migration with no threshold named still clamps th_u above a level a rate change alone "
        "would raise past it (T3d)"),
       ("NV35", tr_migration_own_conflation,
        lambda r, K: all(x["admitted"] for x in r) and K.R.th_u == 2 and K.R.th_u < K.R.th_pool,
        "a migration clamps th_u from the per-creator parts alone, not from the unrelated Own "
        "part, so th_u reaches the named 2, still below th_pool"),
       ("NV36", tr_brake_end_overlay,
        lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"],
        "a second end-condition change against an already-held never tier is refused, not a free "
        "brake (T6)"),
       ("NV37", tr_retire_then_hold_root, lambda r, K: all(x["admitted"] for x in r),
        "holding the root after an unrelated retirement reports nothing for the retired, no "
        "longer live, identifier (T6)"),
       ("NV38", tr_hold_then_weakening, lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"],
        "the exit search follows the changed reason from 'hold' to 'weakening' and finds it "
        "(T7i)"),
       ("NV39", tr_hold_root_then_create, lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"],
        "the exit search expires the held parent, not the proposed child's own id (T7i)"),
       ("NV40", tr_suspend_hold_weaken_lift, lambda r, K: reasons(r)[-1] == "suspended" and not r[-1]["admitted"],
        "the exit search's own lift of the suspension carries weak_ok, so a narrowing lift is "
        "not itself refused for weakening (T7i, adversarial self-probe)"),
       ("NV41", tr_migration_order,
        lambda r, K: r[-1]["reason"] == "order" and not r[-1]["admitted"] and K.R.th_u == 4 and K.R.th_pool == 10,
        "a migration whose two independent clamps would collide is refused outright, with "
        "neither threshold changed (T3d)"),
       ("NV42", tr_two_holds_incomparable,
        lambda r, K: r[-1]["reason"] == "overlay" and not r[-1]["admitted"] and len(K.holds.get("f1", [])) == 1,
        "a second hold target incomparable with the first active one is refused, not silently "
        "composed (T6)"),
       ("NV43", tr_three_holds_exit,
        lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"]
        and K._exits and K._exits[-1][-1] == "found",
        "a third active hold is still found by successive expiries, each reporting the same "
        "reason at the same time (T7i)"),
       ("NV44", tr_susp_parent_then_create,
        lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"]
        and K._exits and K._exits[-1][-1] == "found",
        "a creation blocked by a suspended parent is repaired by the parent's own lift, not by "
        "expiring a (non-existent) hold (T7i)"),
       ("NV46", tr_lease_retired,
        lambda r, K: reasons(r)[-1] == "hold" and not r[-1]["admitted"]
        and K._inconclusive == [("lease", "hold", 3)],
        "a lease on a retired identifier is refused for 'hold' with neither a hold nor a "
        "suspension to repair; the search correctly reports inconclusive, not a violation, and "
        "this reach limit is actually reached, not only hypothetical (T7i)"),
       ("NV47", tr_hold_chain_defeats_step_check,
        lambda r, K: (r[2]["admitted"] and r[3]["admitted"] and r[4]["admitted"]
                      and reasons(r)[-1] == "hold" and not r[-1]["admitted"]
                      and K.holds.get("f1") == [mkv("z1 z2", pol="forbid", tier=0, end="e1"),
                                                 mkv("z1 z2", pol="forbid", tier=1, end="e1")]
                      and K.ver["f1"] == mkv("z1", pol="forbid", tier=1, end="e1")),
        "both holds and the first, zero-force brake revision are admitted; a second revision "
        "that the overlay-only check would license by the until-to-never exception firing "
        "twice is refused directly against the first hold's own retained target, as a held "
        "edit, not a free brake, leaving both hold targets and the version unchanged from the "
        "first revision (T6)"),
       ]
ITEMS += [(n, "non-violation", d, positive(t, c, "expected outcome")) for n, t, c, d in NVS2]


# NV45, NV48, NV49 and NV51 are pulled out of NVS2's plain `positive()`
# predicates and rebuilt with `positive_tr` plus the shared `distinguishing_cause` helper: each
# one's own paired legacy flag (CM12/T7i8, CM13/T7i4, CM14/T7i4, CM17/T7i12 respectively) must
# give the superseded "failure" outcome on this exact supplied trace, at this same admission
# record, distinct from the revised search's own "found" -- not merely "some T7i label trips
# somewhere in a second, independently-run control" (CM12-CM14/CM17 already check that; this
# closes the same gap one level down, inside the witness item's own predicate, so a replacement
# trace fed only to the NV item, never to its paired CM, cannot pass by coincidence either).
def _nv45_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "suspended" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            and refused_in_call(K, r, "lift", "induced", idx)
            and distinguishing_cause(tr, idx, "T7i8", "failure"))


def _nv48_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "suspended" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            and refused_in_call(K, r, "lift", "excursion", idx)
            and distinguishing_cause(tr, idx, "T7i4", "failure"))


def _nv49_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "hold" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            and refused_in_call(K, r, "lift", "flap", idx)
            and distinguishing_cause(tr, idx, "T7i4", "failure"))


def _nv51_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "excursion" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            # Read the merge's own `id`/`id2` from the admission record
            # actually submitted (`r[-1]`, which `Kernel.submit` carries into every record),
            # never by calling the trace generator a second time.
            and all(o["dep"] <= o["th"] for o in K.lins[K.lin(r[-1]["id"])]["ob"])
            and any(o["dep"] > o["th"] for o in K.lins[K.lin(r[-1]["id2"])]["ob"])
            and distinguishing_cause(tr, idx, "T7i12", "failure"))


ITEMS += [("NV45", "non-violation",
           "the lift straight to the wide target is refused for 'induced'; waiting out its own "
           "charge, as for any other induced-growth refusal, then admits it (T7i); the paired "
           "legacy flag T7i8 (CM12) gives 'failure' on this exact trace",
           positive_tr(tr_suspend_wait_widen, _nv45_cond, "expected outcome")),
          ("NV48", "non-violation",
           "the lift straight to the wide target is refused for 'excursion'; an unchanged-"
           "version lift adds no displacement, though not a zero-force change (its own required "
           "force (6, 2, 2) is met by the full force the search's own lift carries by default), "
           "ends the suspension, a rebase repairs the excursion, and the wide target is then "
           "admitted as a plain edit, no longer suspended (T7i; also asserts that the "
           "intermediate lift refusal actually happened); the paired legacy flag T7i4 (CM13) "
           "gives 'failure' on this exact trace",
           positive_tr(tr_excursion_after_suspend, _nv48_cond, "expected outcome")),
          ("NV49", "non-violation",
           "the suspended parent's own repair lift is refused for 'flap' (the sixth of the six "
           "flip-flopping edits that precede it is itself admitted, as a brake revision bypasses "
           "the price gate, leaving the committed flap level at 6.8 against the suppression "
           "threshold 6, not one short of it); waiting out the decay, exactly as for any other "
           "flap refusal, then admits the lift and the creation (T7i; also asserts that the "
           "intermediate lift refusal actually happened); the paired legacy flag T7i4 (CM14) "
           "gives 'failure' on this exact trace",
           positive_tr(tr_flap_blocked_parent_lift, _nv49_cond, "expected outcome")),
          ("NV51", "non-violation",
           "a merge's own excursion belongs to its second input, c2 (id2), not its first, c1 "
           "(id) -- asserted directly, by the merge's own id/id2 fields read from the admission "
           "record itself, against each input's own pre-merge obligation levels; rebasing both "
           "admits it; the paired legacy flag T7i12 (CM17) gives 'failure' on this exact trace",
           positive_tr(tr_merge_excursion_second_input, _nv51_cond, "expected outcome"))]


def _nv50_cond(r, K, tr):
    """NV50's own witness condition: every claim is tied to the one
    admission record and the one exit-search call that triggered it (`idx`), including the
    legacy differential, which now runs on the exact trace `tr` this call was given, never a
    second, freshly generated `tr_flap_wait_decay()` -- a predicate that recomputed its own
    reference run from the named trace generator instead of the trace it was actually handed
    still passed when fed a different run's own records and kernel entirely."""
    idx = len(r) - 1
    return (reasons(r)[-1] == "suspended" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            and refused_in_call(K, r, "edit", "excursion", idx)
            and refused_in_call(K, r, "edit", "flap", idx)
            # Assert the inherited contribution itself, not only that
            # some edit was refused for flap -- an altered witness that drops c2 entirely and
            # instead raises c1's own flap by three unchanged edits of c1 also trips a 'flap'
            # subrefusal, with no inheritance at all. c2's own, separately accumulated flap
            # level must exceed c1's own, confirming the scope gain's max() genuinely pulls
            # from the other lineage.
            and K.flap(K.lin("c2"), 7) > K.flap(K.lin("c1"), 7)
            # The two levels can both be true for
            # unrelated reasons (an altered witness: c2 moved off the final
            # target's scope entirely, c1's own flap raised instead by three unchanged edits of
            # its own, no inheritance at all, and the comparison above still holds by
            # coincidence). Tie the claim to the one thing that actually depends on a genuinely
            # decaying, inherited level, not a flat deposit: under the superseded decomposition
            # (`T7i11`), run on this exact `tr`, the same admission record must give a
            # different outcome (`inconclusive`), because that formula is wrong only when the
            # forced charge it holds fixed is itself a quantity that keeps decaying after the
            # original failure time, which happens only when the scope gain actually pulled in
            # another lineage's own, still-decaying flap level (`Kernel._gain`'s `max` match)
            # -- never for a flap level raised entirely by the acting lineage's own,
            # already-settled edits, where the superseded formula is exact. This folds
            # into the shared `distinguishing_cause` helper, used identically by NV45,
            # NV48, NV49, NV51, NV54, NV55 and NV56 below.
            and distinguishing_cause(tr, idx, "T7i11", "inconclusive"))


ITEMS += [("NV50", "non-violation",
           "the search's own excursion "
           "repair clears first, then the retried edit is refused 'flap' against a level the "
           "scope gain inherited from an unrelated lineage -- c2's own flap level, asserted "
           "above c1's own, with the superseded decomposition giving a different, genuinely "
           "wrong 'inconclusive' outcome on this same trace -- which the bounded, "
           "directly-simulated wait finds the exit the superseded decomposition could never "
           "terminate on",
           positive_tr(tr_flap_wait_decay, _nv50_cond, "expected outcome"))]
ITEMS += [("SX24b", "control", "specification mutation must trip T3d",
           sm(tr_migration_halflife, "SX24", "T3d")),
          ("SX25", "control", "specification mutation must trip T3d",
           # Paired with "SX28" so the order check does not refuse the
           # whole migration outright before the Own-conflation defect this control targets gets
           # a chance to install its own, separately wrong, th_u.
           sm(tr_migration_own_conflation, {"SX25", "SX28"}, "T3d")),
          ("SX26", "control", "specification mutation must trip T6",
           sm(tr_brake_end_overlay, "SX26", "T6")),
          ("SX27", "control", "specification mutation must trip T6",
           sm(tr_retire_then_hold_root, "SX27", "T6")),
          ("SX28", "control", "specification mutation must trip T3d",
           sm(tr_migration_order, "SX28", "T3d")),
          ("SX29", "control", "specification mutation must trip T6",
           sm(tr_two_holds_incomparable, "SX29", "T6")),
          ("SX30", "control", "specification mutation must trip T6",
           sm(tr_hold_chain_defeats_step_check, "SX30", "T6"))]
ITEMS += [("P14", "positive", "C7 fails: a charge equal to its threshold over a positive level never passes",
           positive(tr_c7_equal, lambda r, K: reasons(r)[-2:] == ["induced", "induced"],
                    "refused at t=2 and at t=1000"))]
ITEMS += [("P20", "positive", "C7 fails on an incomparable scope replacement exactly as on a widening",
           positive(tr_c7_incomparable_replace, lambda r, K: reasons(r)[-2:] == ["induced", "induced"],
                    "refused at t=2 and at t=1000"))]
ITEMS += [("P19", "positive", "one other creator fills the pool above its threshold with a free brake "
           "revision; the priced-only count bound would need ceil(th_pool/th_u)=3 creators (T3d)",
           positive(tr_pool_brake_one_creator, lambda r, K: all(x["admitted"] for x in r)
                    and part_above(K, "pool") and len({x["by"] for x in r if x.get("by") not in (None, "X")}) == 1,
                    "pool above threshold from one creator"))]
ITEMS += [(m, "control", f"superseded rule must trip {c}", sm(t, m, c))
          for m, t, c in [("SX6", tr_overlap_retire, "T3a"), ("SX7", tr_steer, "T6"), ("SX8", tr_hold_seq, "T6"),
                          ("SX9", tr_merge_pool, "T3d"), ("SX10", tr_outside_brake, "T8")]]
ITEMS += [("SX11", "control", "class from snapshot identifiers only loses the retired member's mark",
           oc(tr_hist_mark, "SX11", NVS2[8][2], "K5")),
          ("SX12", "control", "tombstones that settle lose the pre-retirement reference",
           oc(tr_long_retire, "SX12", NVS2[9][2], "K7 from the old reference")),
          ("SX13", "control", "no stored record floors and no transfer must trip T3b",
           smx(tr_rec_one, "SX13", "T3b", "T3b"))]
ITEMS += [(n, "control", f"superseded predicate gives a false {c}", cm(t, f, c))
          for n, t, f, c in [("CM1", tr_shed_window, "T4b", "T4b"), ("CM2", tr_record_decay, "T4b", "T4b'"),
                             ("CM3", tr_induced_wait, "T7i", "T7i"), ("CM4", tr_lease_after, "T7ii", "T7ii"),
                             ("CM6", tr_hold_then_brake_narrow, "T6seq", "T6"),
                             ("CM7", tr_two_holds_exit, "T7i10", "T7i"),
                             ("CM8", tr_hold_then_weakening, "T7i10", "T7i"),
                             ("CM9", tr_hold_root_then_create, "T7i10", "T7i"),
                             ("CM10", tr_suspend_hold_weaken_lift, "T7i10c", "T7i"),
                             ("CM11", tr_three_holds_exit, "T7i9", "T7i"),
                             ("CM12", tr_suspend_wait_widen, "T7i8", "T7i")]]
ITEMS += [(n, "control", f"superseded predicate gives a false {c}; the revised search also "
           "reports 'found', not merely a clean absence of T7i",
           cm(t, f, c, require_found=True))
          for n, t, f, c in [("CM13", tr_excursion_after_suspend, "T7i4", "T7i"),
                             ("CM14", tr_flap_blocked_parent_lift, "T7i4", "T7i")]]
ITEMS += [("CM15", "control",
           "superseded predicate gives a false inconclusive (a repair step's own retry, "
           "copied not re-signed, fails chain_ok and the search gives up at once)",
           cm_exit(tr_suspend_wait_widen, "T7i0"))]
ITEMS += [("CM16", "control",
           "superseded predicate gives a false inconclusive (the superseded flap-wait "
           "decomposition holds the forced charge fixed at the original failure time instead "
           "of decaying it to the candidate retry time, bounded here so the control observes "
           "this safely rather than by letting the suite hang on the unbounded original)",
           cm_exit(tr_flap_wait_decay, "T7i11"))]
ITEMS += [("CM17", "control", "superseded predicate gives a false T7i; the revised search also "
           "reports 'found', not merely a clean absence of T7i",
           cm(tr_merge_excursion_second_input, "T7i12", "T7i", require_found=True))]
ITEMS += [("CM18", "control", "GS and 'no exit' are distinct: the gate-scope check trips while "
           "the exit search finds the same refusal's exit",
           gs_distinct(tr_cross_lineage_found))]
ITEMS += [("NV52", "non-violation", "a decaying rate near 1 needs a wait beyond the search's "
           "own horizon; it reports inconclusive, never a retry admitted past the deadline",
           # Tie the outcome to this witness's
           # own refusal and exact migration rate, not only the search's own last-call status,
           # which NV46's unrelated retired-lease trace (a different reason, a different rate,
           # no migration at all) also reaches -- and read the attempted-submissions log
           # straight from this one call's own instrumentation (`search_log`, every non-forced
           # `submit` the search kernel made, logged by the kernel itself, not only through the
           # top-level loop's own one call site), so a submission any other line of code makes
           # during this call, including one a defect or an injected test mutation adds right
           # before this same "inconclusive" return, is caught too: for this exact rate the
           # very first wait already exceeds the remaining horizon, so no submission of any
           # kind is ever attempted during this call, not merely none admitted.
           positive(tr_horizon_rate_999, lambda r, K: reasons(r)[-1] == "induced"
                    and not r[-1]["admitted"] and K.R.r_ind == Fr(999, 1000)
                    and exit_status(K, r) == "inconclusive"
                    and search_log(K, r)["attempted"] == [],
                    "inconclusive on 'induced' at rate 999/1000, no submission ever attempted")),
          ("NV53", "non-violation", "a decay rate within 1/10**18 of 1 does not crash the "
           "exact-rational search; it reports inconclusive cleanly, with no exception",
           # Likewise tied to this witness's own
           # refusal, its exact, float-rounding-sensitive rate, and this one call's own
           # instrumented log, with no submission of any kind ever attempted; the no-exception
           # property is witnessed by `run` itself completing and returning here at all,
           # rather than raising. The superseded formula whose own `ZeroDivisionError` this
           # trace was built to reproduce (the earlier induced-growth wait, replaced by
           # the exact-rational `wait_bound`) is no longer present in this file at all, under
           # any legacy flag, to run as a control against this rate: "T7i10" and "T7i" (the
           # two math.log-based legacy formulas this catalogue still carries) both compute
           # their own wait from `R.r_h`, the flap half-life, never `R.r_ind`, so neither ever
           # divides by a value this rate could send to zero (no legacy
           # control here reproduces that exception; none is added, since none reaches it).
           positive(tr_horizon_rate_near1, lambda r, K: reasons(r)[-1] == "induced"
                    and not r[-1]["admitted"] and K.R.r_ind == 1 - Fr(1, 10 ** 18)
                    and exit_status(K, r) == "inconclusive"
                    and search_log(K, r)["attempted"] == [],
                    "inconclusive on 'induced' at rate 1-10**-18, no exception, no submission "
                    "ever attempted"))]
def _nv54_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "induced" and not r[-1]["admitted"]
            and K.R.r_ind == Fr(9999, 10000)
            # A replacement witness
            # (`tr_horizon_c7_masked()[:2] + tr_horizon_c7_masked()[-1:]`) drops A's and C's own
            # pool-filling creations entirely, so nothing masks B's genuine C7 exclusion in the
            # first place -- B's own part alone already decides it. Require A's ("s1") and C's
            # ("s2") own creations to have actually been admitted earlier in this exact run
            # (read from the records `r` themselves, not assumed from the trace's name).
            and {"s1", "s2"} <= {rec.get("id") for rec in r[:-1] if rec["admitted"]}
            and exit_status(K, r, idx) == "c7fail"
            # A second replacement witness
            # (`t[:2] + [cr(2,"A","s1","z1"), cr(3,"C","s2","z4")] + t[-1:]`) keeps A's and C's
            # own creations admitted, but shrinks them so far that the pool never approaches
            # its own threshold at all -- both the revised and the paired legacy scan then reach
            # B's own c>=th check first and report "c7fail" identically, with no pool-horizon
            # exhaustion anywhere for the legacy flag's own bug to mask. The distinguishing
            # cause this item is actually about -- a part whose own horizon the legacy scan
            # exhausts and reports "inconclusive" on, before it ever reaches B's own genuine
            # exclusion, which the revised scan still finds -- is what the differential below
            # requires: T7i14 (CM19), run on this exact trace, must give "inconclusive", not
            # merely some status different from "c7fail".
            and distinguishing_cause(tr, idx, "T7i14", "inconclusive"))


ITEMS += [("NV54", "non-violation",
           "a later part's own genuine C7 exclusion is reported even though an earlier part's "
           "own horizon is exceeded first; the paired legacy flag T7i14 (CM19) gives "
           "'inconclusive' on this exact trace, at the pool's own horizon, before it ever "
           "reaches B's own exclusion",
           positive_tr(tr_horizon_c7_masked, _nv54_cond, "expected outcome"))]
ITEMS += [("CM19", "control",
           "superseded predicate gives a false inconclusive (the superseded scan returns at "
           "the first part whose own horizon is exceeded, never reaching a later part's own "
           "genuine C7 exclusion)",
           cm_c7(tr_horizon_c7_masked, "T7i14"))]
def _nv55_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "hold" and not r[-1]["admitted"]
            and exit_status(K, r, idx) == "found"
            # A replacement witness
            # (`tr_flap_blocked_parent_lift()`, which this item's own setup is built on top of)
            # keeps the parent lift's own 'flap' refusal but drops the later, retried creation's
            # own 'induced' refusal entirely -- the second wait this item is actually about,
            # which the superseded, stale-time bug would get wrong. Require both refusals in
            # this exact call's own log, not only the one every setup they share produces.
            and refused_in_call(K, r, "lift", "flap", idx)
            and refused_in_call(K, r, "create", "induced", idx)
            # A further replacement witness (the same setup, at
            # a decay rate of 999/1000 instead of 9993075/10**7) still establishes both
            # intermediate refusals, but the retried creation's own true minimal wait, at that
            # rate, is short enough that the stale-time bug's own double-counted wait no longer
            # overruns the horizon either -- both the revised and the stale-time implementation
            # find "found" on it; the intermediate refusals and the final status coincide,
            # although the successful retry times differ (tick 694 revised, tick 696 under
            # T7i13). The differential below requires T7i13 (CM20), run on
            # this exact trace, to give "inconclusive", the superseded search's own genuinely
            # different outcome, not merely "found" by a different, unrelated route.
            and distinguishing_cause(tr, idx, "T7i13", "inconclusive"))


ITEMS += [("NV55", "non-violation",
           "a later induced-growth wait, inside a successive repair, reads the current retry "
           "time, not the original request's own stale one; the paired legacy flag T7i13 "
           "(CM20) gives 'inconclusive' on this exact trace, double-counting the decay already "
           "spent",
           positive_tr(tr_successive_wait_boundary, _nv55_cond, "expected outcome"))]
ITEMS += [("CM20", "control",
           "superseded predicate gives a false inconclusive (the outer loop never updates the "
           "original request's own stale time before a later wait, which then double-counts "
           "the decay already spent)",
           cm_exit(tr_successive_wait_boundary, "T7i13"))]
def _nv56_cond(r, K, tr):
    idx = len(r) - 1
    return (reasons(r)[-1] == "induced" and not r[-1]["admitted"]
            # Read this exact call's own status via `exit_status`, tied
            # to this admission record's index, never the superseded whole-run
            # `K._exits[-1][-1]` lookup, which a trace with a later, unrelated exit-search call
            # can point at the wrong one entirely.
            and exit_status(K, r, idx) == "c7fail"
            # A replacement witness
            # (`tr_horizon_c7_masked()` unchanged) charges B's own part at five cells against a
            # threshold of four -- one *over*, not *at*, the threshold, so it contains no
            # equality boundary at all. Both the revised and the paired legacy test report
            # "c7fail" identically on it (`c > th` fires regardless of the T7i15 flag), so
            # nothing distinguishes the fix. The differential below requires T7i15 (CM21), run
            # on this exact trace, to give "inconclusive" -- the superseded test's own genuinely
            # different outcome at an exact, zero-baseline equality, not merely "some status"
            # or "c7fail" reached by an unrelated, strictly-greater charge.
            and distinguishing_cause(tr, idx, "T7i15", "inconclusive"))


ITEMS += [("NV56", "non-violation",
           "a brand-new per-creator part's own charge, exactly at the threshold, fails "
           "condition C7 even though its own baseline starts at zero; the paired legacy flag "
           "T7i15 (CM21) gives 'inconclusive' on this exact trace, reading b+c<=th as "
           "satisfied at b=0",
           positive_tr(tr_c7_equal_from_zero, _nv56_cond, "expected outcome"))]
ITEMS += [("CM21", "control",
           "superseded predicate gives a false inconclusive (the superseded strict-headroom "
           "test read the combined charge-and-baseline, b+c<=th -- true at b=0 -- instead of "
           "the charge alone)",
           cm_c7(tr_c7_equal_from_zero, "T7i15"))]


# Authority levels on a declared partial order (Definition 22, item 3). (a, b) means a is at least b.
LEVELS = {"finance", "engineering", "board"}
LEVEL_ORDER = {("board", "finance"), ("board", "engineering")}


def level_ge(a, b):
    return a == b or (a, b) in LEVEL_ORDER


def level_ge_not_below(a, b):
    """Superseded reading (AL2): a level counts as at least b unless it is strictly below b."""
    return not (level_ge(b, a) and a != b)


def level_join(xs):
    ubs = [u for u in LEVELS if all(level_ge(u, x) for x in xs)]
    least = [u for u in ubs if all(level_ge(v, u) for v in ubs)]
    return least[0] if len(least) == 1 else None


def force_meets(phi, req, ge=level_ge):
    """Gate 2 on (delay, quorum, authority level): at least the price in every component."""
    return phi[0] >= req[0] and phi[1] >= req[1] and ge(phi[2], req[2])


def al1():
    req_e, req_f = (2, 1, "engineering"), (1, 2, "finance")
    joined = (2, 2, level_join(["engineering", "finance"]))
    ok = (not force_meets((5, 5, "finance"), req_e) and force_meets((5, 5, "board"), req_e)
          and joined[2] == "board" and force_meets(joined, req_e) and force_meets(joined, req_f))
    return ok, ("a finance force does not meet an engineering price (incomparable); a board force does; "
                "the join of the two prices exists and meets both")


def al2():
    wrong = force_meets((5, 5, "finance"), (2, 1, "engineering"), ge=level_ge_not_below)
    return wrong, ("counting an incomparable level as at least admits a finance force against an engineering "
                   "price" if wrong else "the superseded comparison did not admit the force")


ITEMS += [("AL1", "positive", "an incomparable authority level does not meet a price", al1),
          ("AL2", "control", "an incomparable level counted as at least must admit the force", al2)]

ITEMS += ITEMS_POL + ITEMS_BR


def main():
    ap = argparse.ArgumentParser(description="Intent-inertia reference model: checks and controls.",
                                 epilog="Items: " + " ".join(n for n, _, _, _ in ITEMS))
    ap.add_argument("--only", help="run one item by name")
    args = ap.parse_args()
    items = [x for x in ITEMS if args.only in (None, x[0])]
    if not items:
        ap.error("unknown item")
    passed = 0
    for name, kind, desc, fn in items:
        ok, detail = fn()
        passed += ok
        print(f"{'PASS' if ok else 'FAIL'} {kind} {name}: {desc} -- {detail}")
    # Reported separately, every run, never folded into the pass count and
    # always printed before the final "N/N PASS" line -- neither is a T7(i) violation, but a
    # silent count of zero is not the same claim as "never reached" (NV46 is a reached, reachable
    # inconclusive case; P14 and P20 are reached c7fail cases, among others).
    print(f"{len(ALL_INCONCLUSIVE)} T7(i) exit-search calls reported inconclusive (a known reach "
          "limit, never a violation)")
    print(f"{len(ALL_C7FAIL)} T7(i) exit-search calls reported c7fail (condition C7 excluded, "
          "no exit claim made, never a violation)")
    print(f"{passed}/{len(items)} PASS")
    return 0 if passed == len(items) else 1


if __name__ == "__main__":
    sys.exit(main())
