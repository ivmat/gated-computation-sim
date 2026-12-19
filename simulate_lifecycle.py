#!/usr/bin/env python3
"""Finite lifecycle traces for "Least Authority per Work Item: Ceilings, Grants and Revocation in Gated Computation".

This script uses the Python standard library only. All times and clock
readings are exact fractions.

It is a restricted lifecycle model of one enforcing broker under the rules
of the paper's mechanism section: per-operation checks against the effective
grant (M1), leases renewed on use and capped at the expiry stamp of the epoch
certificate relied on (M2), ending of affected generations at events (M3),
extension with request states, the pending-fault rule, one charge per request
at its begin step, escalation to the parent, and a fixed delivery step at
which the request becomes terminal (M4), child derivation (M5), monotone shed
sets (M6), permanent termination with the certificate check before every
other guard at every broker step for the instance, the begin step of a fault
request included (M7), and certificates with issue and expiry stamps (M8).
In the paper a fault is always an authority fault: a request by an instance
for a right that it does not hold.
Broker steps carry unique, ordered identifiers. Within a step, housekeeping
comes first, and each housekeeping recording (a lease lapse) gets its own
identifier, which precedes the identifier of the step's action.

A fault request has a terminal state. At its begin step, after housekeeping
and the certificate check, it gets the terminated response or the exhausted
response (both uncharged and terminal), or it is charged once and becomes
pending. A pending request becomes terminal exactly once, at its delivery
step: a broker step at the delivery deadline, a fixed delay after the begin
step on the broker's clock (the delay is fixed per instance). At that step the
request is refused (a timeout) if its evaluation has not finished; otherwise
every guard is evaluated under the state at that step, and an authorization
is created only there. So nothing that a request creates exists before its
delivery step, and nothing is committed for a terminal request later. A
request for a right that the instance already holds live creates nothing.
A child request whose only failing guard at its begin step is the parent's
grant escalates: a nested request of the parent is begun in the same step,
charged to the parent, with the child's deadline; its delivery step comes
first, and the child's guards then read the parent's new grant. The script
gives the nested request its own step identifier inside the child's begin
step; the paper's "same step" means that no other step comes between them.

Restrictions: one broker; a scalar epoch instead of a version vector; no
approved extension (M9) and no need judge; no quantity part and no aggregate
accumulators (M10); no successor admission. The worker observes only
"created" or "refused"; refusal reasons stay in the broker's log.

Positive traces (each must PASS). A trace that follows a case of the
paper's retained-handle gate shows the pattern of that case on this model;
it is not the gate, and no prototype exists.
  ceiling              a fault for a right outside the instance ceiling is
                       refused, for a root and for a child (no escalation),
                       and no authorization lies outside a ceiling (C1)
  positive-lifecycle   trim, parent reauthorization, child reauthorization,
                       permitted use (fresh and retained handle); a fault begun
                       at the lapse timestamp is ordered after the lapse
  stale-generation     after a trim: (i) use through a retained handle is
                       refused; (ii) a child fault before the parent is
                       reauthorized escalates, creates nothing for the child
                       before the parent's reauthorization, then creates a
                       generation above m that reads the parent's new one;
                       (ii') if the nested request is refused, the child is
                       refused; (iii) a fault pending at the event is refused;
                       (iv) a redundant request of the root, begun before its
                       lease lapses and delivered after it with no step in
                       between, is refused (the lapse has its own identifier)
  propagation          creations after the issuer cutoff t_c under a valid
                       old-epoch certificate succeed; no use is admitted
                       after t_c + D_rev; no creation after local termination
  push                 a pushed superseding certificate ends use earlier
  shed                 a shed right never returns, in the instance or a child
                       (the r not in S_j guard of M4)
  expiry-recovery      certificate expiry, a refused fault (terminates), then a
                       new same-epoch certificate: no revival of the identity
  split-expiry         certificate expiry, a fault request begun (the begin
                       step terminates), a new same-epoch certificate, then
                       the finish of that request: nothing is created
  budget               refused probes are charged; after F decisions the
                       exhausted response; observations are binary
  timeout              a request not decided by its delivery deadline gets
                       one final, charged refusal; its late finish commits
                       nothing; with F = 1 the next request is exhausted
  fixed-delivery       an evaluation that finishes before the delivery
                       deadline creates nothing until the delivery step: a
                       use probe between the finish and the deadline is
                       refused, and two finish times give the same
                       observations, creation time and lease end

Able-to-fail controls (each broker variant flips one rule and must FAIL the
named trace):
  permanent-refusal         refuses r for the rest of the instance after a
                            trim; must fail positive-lifecycle
  descriptor-passing        a retained handle skips the check after it is
                            opened; must fail stale-generation
  no-pending-rule           honours a fault that was pending at an event;
                            must fail stale-generation
  uncapped-lease            does not cap leases at certificate expiry; must
                            fail propagation
  guard-before-certificate  evaluates the ceiling and shed guards before the
                            certificate check; must fail expiry-recovery
  no-begin-check            omits the certificate check at the begin step of
                            a fault request; must fail split-expiry
  charge-on-success         charges the fault budget only on creation; must
                            fail budget
  late-commit               records the timeout but still commits a creation
                            at a later finish; must fail timeout
  uncharged-timeout         refunds the charge of a timed-out request; must
                            fail timeout
  early-commit              commits the creation when the evaluation
                            finishes, before the delivery step; must fail
                            fixed-delivery
  shared-housekeeping-id    records a housekeeping event at the identifier of
                            the step's action; must fail stale-generation
  no-ceiling-guard          skips the guard r in C_I at the delivery step;
                            must fail ceiling
  no-shed-guard             skips the guard r not in S_j at the delivery step;
                            must fail shed
  ignore-superseding        ignores a held superseding certificate (checks
                            only expiry); must fail push

The C2 invariant check (eff of a child within eff of its parent) is
definitional: eff is defined by that intersection, so the check cannot fail
in this model. It guards only the code of eff, and no control targets it.

The script prints PASS or FAIL per item and exits with status 0 only if
every positive trace passes and every control fails its trace as required.
These finite traces do not replace the proofs in the paper, are not a model
check, and say nothing about any implementation.
"""

import argparse
import sys
from fractions import Fraction as Fr


class Clock:
    """A clock c(t) = offset + rate * t over real time t."""

    def __init__(self, rate, offset=0):
        self.rate = Fr(rate)
        self.offset = Fr(offset)

    def read(self, t):
        return self.offset + self.rate * Fr(t)

    def real_time_of(self, reading):
        return (Fr(reading) - self.offset) / self.rate


class Cert:
    """Epoch certificate: issue stamp s = c_I(t_iss), expiry stamp x = s + V."""

    def __init__(self, epoch, t_iss, issuer_clock, V):
        self.epoch = epoch
        self.t_iss = Fr(t_iss)
        self.stamp = issuer_clock.read(t_iss)
        self.expiry = self.stamp + Fr(V)


class Auth:
    """Authorization a = (i, r, n) with its basis and lease end."""

    def __init__(self, inst, right, gen, t_create, began_seq, lease_end, cert):
        self.inst = inst
        self.right = right
        self.gen = gen
        self.t_create = Fr(t_create)
        self.began_seq = began_seq
        self.created_seq = None
        self.lease_end = Fr(lease_end)
        self.cert = cert
        self.ended = False
        self.t_end = None


class Instance:
    def __init__(self, name, parent, ceiling, epoch, tau, budget=20, delay=None):
        self.name = name
        self.parent = parent
        self.ceiling = frozenset(ceiling)
        self.epoch = epoch
        self.tau = Fr(tau)
        self.budget = budget
        self.delay = None if delay is None else Fr(delay)  # fixed delivery delay
        self.shed = set()
        self.terminated = False
        self.t_l = None
        self.gen = {}
        self.auths = []
        self.children = []

    def ancestors(self):
        out, p = [], self.parent
        while p is not None:
            out.append(p)
            p = p.parent
        return out

    def descendants(self):
        out = []
        for c in self.children:
            out.append(c)
            out.extend(c.descendants())
        return out


class Handle:
    def __init__(self, inst, right):
        self.inst = inst
        self.right = right
        self.validated = False


class Request:
    """A fault request with a terminal state (M4).

    state is "pending", "created" or "refused". deadline is the delivery
    deadline on the broker's clock: the begin reading plus the instance's
    fixed delay. ready_t is the real time at which its evaluation finished
    (None while it has not finished).
    """

    def __init__(self, inst, right, began_seq, t_begin, deadline):
        self.inst = inst
        self.right = right
        self.began_seq = began_seq
        self.t_begin = Fr(t_begin)
        self.deadline = Fr(deadline)
        self.depth = len(inst.ancestors())
        self.state = "pending"
        self.reason = None
        self.charged = False
        self.ready_t = None
        self.t_final = None
        self.final_seq = None
        self.auth = None
        self.nested = None
        self.nested_for = None


class Broker:
    """The broker of the paper's mechanism section (restricted model).

    Steps are totally ordered by identifiers (self.seq) and real time never
    decreases. Every step first takes the delivery steps that are due (M4),
    each at its own time. Within a step, housekeeping comes first: each lease
    lapse is recorded with its own identifier before the step's own action.
    At every step for an instance, the begin and delivery steps of a fault
    request included, the certificate check (M7) comes first, after the lease
    check of M1 at a use boundary, and terminates the instance if no valid
    certificate is held.
    """

    CAP = True                    # leases capped at certificate expiry (M2)
    PENDING_RULE = True           # a fault pending at an event is refused (M4)
    CERT_FIRST = True             # certificate check before other guards (M7)
    BEGIN_CHECK = True            # certificate check at the begin step (M4, M7)
    CHARGE_ALL = True             # every request charged once at its begin (M4)
    TIMEOUT_FINAL = True          # a timed-out request commits nothing later (M4)
    CHARGE_TIMEOUT = True         # a timeout keeps its begin-step charge (M4)
    COMMIT_AT_DELIVERY = True     # creation only at the delivery step (M4)
    HK_OWN_ID = True              # housekeeping recordings get their own ids (broker steps)
    CEILING_GUARD = True          # guard r in C_I at the delivery step (M4)
    SHED_GUARD = True             # guard r not in S_j at the delivery step (M4)
    SUPERSEDE_CHECK = True        # a held superseding certificate ends the epoch (M1, M7)
    PERMANENT_AFTER_TRIM = False  # control only
    HANDLE_BYPASS = False         # control only

    def __init__(self, clock, delta_op, delay=5):
        self.clock = clock
        self.delta_op = Fr(delta_op)
        self.delay = Fr(delay)  # default fixed delivery delay, broker-clock units
        self.certs = []
        self.instances = {}
        self.events = []      # (step id, event time, instance name, right or None)
        self.banned = set()   # control only
        self.admitted = []    # (check time, instance name, right, support)
        self.log = []         # kernel-side fault log: (step id, instance, right, outcome, reason, charged)
        self.requests = []
        self.violations = []
        self.seq = 0
        self.now = None

    # -- steps --------------------------------------------------------
    def _next(self):
        self.seq += 1
        return self.seq

    def _step(self, t):
        t = Fr(t)
        if self.now is not None and t < self.now:
            raise ValueError(f"time went backwards: {t} < {self.now}")
        self._deliver_due(t)
        self.now = t
        self._process(t)
        return t

    def tick(self, t):
        """A broker step with no action (it takes the delivery steps due)."""
        self._step(t)

    def _due_time(self, req):
        return self.clock.real_time_of(req.deadline)

    def _deliver_due(self, t):
        """Take every delivery step due at or before t, in time order; at equal
        times along an escalation chain, the ancestor's request first."""
        while True:
            due = [q for q in self.requests
                   if q.state == "pending" and self._due_time(q) <= t]
            if not due:
                return
            q = min(due, key=lambda q: (self._due_time(q), q.depth, q.began_seq))
            td = self._due_time(q)
            self.now = td
            self._process(td)
            self._deliver(q, td)

    # -- certificates -------------------------------------------------
    def receive(self, cert, t_recv=None):
        """Store a certificate; it is held from real time t_recv on."""
        self.certs.append((cert.t_iss if t_recv is None else Fr(t_recv), cert))

    def held(self, t):
        return [c for (tr, c) in self.certs if tr <= Fr(t)]

    def superseded(self, epoch, t):
        if not self.SUPERSEDE_CHECK:  # control only: pushes are ignored
            return False
        return any(c.epoch > epoch for c in self.held(t))

    def valid_cert(self, epoch, t):
        if self.superseded(epoch, t):
            return None
        reading = self.clock.read(t)
        cands = [c for c in self.held(t) if c.epoch == epoch and reading < c.expiry]
        return max(cands, key=lambda c: c.expiry) if cands else None

    def _cert_check(self, inst, t):
        """M7: terminate inst if no valid certificate of its epoch is held."""
        if not inst.terminated and self.valid_cert(inst.epoch, t) is None:
            self._terminate(inst, t)
        return not inst.terminated

    # -- grants -------------------------------------------------------
    def live(self, a, t):
        inst = self.instances[a.inst]
        return (not a.ended and not inst.terminated
                and self.clock.read(t) < a.lease_end
                and not self.superseded(a.cert.epoch, t))

    def eff(self, inst, t):
        own = {a.right for a in inst.auths if self.live(a, t)}
        if inst.parent is not None:
            own &= self.eff(inst.parent, t)
        return own

    def current(self, inst, r, t):
        cands = [a for a in inst.auths if a.right == r and self.live(a, t)]
        return max(cands, key=lambda a: a.gen) if cands else None

    def support(self, inst, r, t):
        return [(j.name, self.current(j, r, t).gen) for j in [inst] + inst.ancestors()]

    # -- events -------------------------------------------------------
    def _end_right(self, inst, r, t_e, kind, housekeeping=False):
        if housekeeping and not self.HK_OWN_ID:  # control only: share the action's id
            sid = self.seq + 1
        else:
            sid = self._next()
        for j in [inst] + inst.descendants():
            for a in j.auths:
                if a.right == r and not a.ended:
                    a.ended = True
                    a.t_end = Fr(t_e)
            self.events.append((sid, Fr(t_e), j.name, r))
            if kind == "trim" and self.PERMANENT_AFTER_TRIM:
                self.banned.add((j.name, r))
        return sid

    def _terminate(self, inst, t):
        sid = self._next()
        for j in [inst] + inst.descendants():
            if j.terminated:
                continue
            j.terminated = True
            j.t_l = Fr(t)
            for a in j.auths:
                if not a.ended:
                    a.ended = True
                    a.t_end = Fr(t)
            self.events.append((sid, Fr(t), j.name, None))

    def _process(self, t):
        """Housekeeping: record lease lapses (trim events) up to time t, each
        at its own identifier."""
        reading = self.clock.read(t)
        for inst in list(self.instances.values()):
            for a in list(inst.auths):
                if not a.ended and reading >= a.lease_end:
                    t_lapse = self.clock.real_time_of(a.lease_end)
                    self._end_right(inst, a.right, t_lapse, "trim", housekeeping=True)

    def _final(self, req, outcome, reason, t):
        """Make a request terminal (once) and log it."""
        req.state = outcome
        req.reason = reason
        req.t_final = Fr(t)
        req.final_seq = self.seq
        self.log.append((self.seq, req.inst.name, req.right, outcome, reason, req.charged))

    def _check_invariants(self, t):
        for inst in self.instances.values():
            for a in inst.auths:
                if a.right not in inst.ceiling:
                    self.violations.append(f"C1: {inst.name} holds {a.right} outside its ceiling")
            # Definitional (cannot fail here): eff is defined by this intersection.
            if inst.parent is not None and not self.eff(inst, t) <= self.eff(inst.parent, t):
                self.violations.append(f"C2: eff({inst.name}) not within eff(parent) at {t}")
            live = [a.right for a in inst.auths if self.live(a, t)]
            if len(live) != len(set(live)):
                self.violations.append(f"M4: {inst.name} holds two live generations of one right")

    # -- operations ---------------------------------------------------
    def _create(self, inst, r, t, began_seq, cert):
        n = inst.gen.get(r, 0) + 1
        inst.gen[r] = n
        end = self.clock.read(t) + inst.tau
        if self.CAP:
            end = min(end, cert.expiry)
        a = Auth(inst.name, r, n, t, began_seq, end, cert)
        a.created_seq = self.seq
        inst.auths.append(a)
        return a

    def seed(self, name, ceiling, rights, t, epoch, tau, budget=20, delay=None):
        t = self._step(t)
        self._next()
        inst = Instance(name, None, ceiling, epoch, tau, budget, delay)
        self.instances[name] = inst
        if not self._cert_check(inst, t):
            return inst
        cert = self.valid_cert(epoch, t)
        for r in sorted(inst.ceiling & set(rights)):
            self._create(inst, r, t, self.seq, cert)
        self._check_invariants(t)
        return inst

    def derive(self, parent, name, ceiling, t, tau=None, delay=None):
        t = self._step(t)
        self._next()
        if parent.terminated or not self._cert_check(parent, t):
            return None
        cert = self.valid_cert(parent.epoch, t)
        child = Instance(name, parent, ceiling, parent.epoch,
                         parent.tau if tau is None else tau, delay=delay)
        parent.children.append(child)
        self.instances[name] = child
        for r in sorted(child.ceiling & self.eff(parent, t)):
            self._create(child, r, t, self.seq, cert)
        self._check_invariants(t)
        return child

    def _guard(self, inst, r, t, began_seq, finish_seq):
        """Guards at the delivery step. None means every guard passed.
        The budget is not read here: it was charged at the begin step."""
        if self.CERT_FIRST and not self._cert_check(inst, t):
            return "no valid epoch certificate; terminated"
        if inst.terminated:
            return "terminated"
        if self.CEILING_GUARD and r not in inst.ceiling:
            return "outside ceiling"
        if self.SHED_GUARD and r in inst.shed:
            return "shed"
        if not self.CERT_FIRST and not self._cert_check(inst, t):
            return "no valid epoch certificate; terminated"
        if (inst.name, r) in self.banned:
            return "refused permanently (control)"
        if inst.parent is not None and r not in self.eff(inst.parent, t):
            return "right not in parent's effective grant"
        if self.PENDING_RULE:
            chain = {inst.name} | {a.name for a in inst.ancestors()}
            for (sid, te, name, right) in self.events:
                if began_seq < sid < finish_seq and name in chain and right in (r, None):
                    return "pending at an event"
        return None

    def _commit(self, req, t, sid):
        """Evaluate every guard under the state at step sid and create, or refuse."""
        inst, r = req.inst, req.right
        reason = self._guard(inst, r, t, req.began_seq, sid)
        if reason is None:
            if self.current(inst, r, t) is not None:
                reason = "created: right already held; nothing created"
            else:
                req.auth = self._create(inst, r, t, req.began_seq, self.valid_cert(inst.epoch, t))
                reason = "created"
            if not req.charged:  # charge-on-success control only
                inst.budget -= 1
                req.charged = True
        outcome = "created" if reason.startswith("created") else "refused"
        self._final(req, outcome, reason, t)
        self._check_invariants(t)

    def _deliver(self, req, t):
        """The delivery step of a pending request (M4): a timeout if its
        evaluation has not finished; otherwise the decision, made here."""
        sid = self._next()
        if req.ready_t is None:
            if self.CERT_FIRST:
                self._cert_check(req.inst, t)  # M7 at the delivery step too
            if req.charged and not self.CHARGE_TIMEOUT:  # control only
                req.inst.budget += 1
                req.charged = False
            self._final(req, "refused", "timeout", t)
            return
        self._commit(req, t, sid)

    def _begin(self, inst, r, t, deadline=None, ready=True):
        req = Request(inst, r, self._next(), t,
                      deadline if deadline is not None else
                      self.clock.read(t) + (self.delay if inst.delay is None else inst.delay))
        self.requests.append(req)
        if not self.CERT_FIRST and not inst.terminated:
            # control only: a fast-path refusal by the ceiling and shed guards,
            # made before the certificate check
            if r not in inst.ceiling or r in inst.shed:
                inst.budget -= 1
                req.charged = True
                self._final(req, "refused", "outside ceiling or shed (fast path)", t)
                return req
        if self.BEGIN_CHECK:
            self._cert_check(inst, t)
        if inst.terminated:
            self._final(req, "refused", "terminated (terminated response)", t)
            return req
        if inst.budget <= 0:
            self._final(req, "refused", "budget exhausted (exhausted response)", t)
            return req
        if self.CHARGE_ALL:
            inst.budget -= 1
            req.charged = True
        if ready:
            req.ready_t = Fr(t)
        # Escalation (M4): the only failing guard at the begin step is the
        # parent's grant. A nested request of the parent is begun in the same
        # step, with this request's deadline; it is delivered first.
        if (inst.parent is not None and r in inst.ceiling and r not in inst.shed
                and (inst.name, r) not in self.banned
                and r not in self.eff(inst.parent, t)):
            req.nested = self._begin(inst.parent, r, t, deadline=req.deadline)
            req.nested.nested_for = req
            self.log.append((self.seq, inst.name, r, "escalated", "nested request of the parent", req.charged))
        return req

    def fault_begin(self, inst, r, t, ready=True):
        """Begin a fault request (M4): housekeeping, certificate check (M7),
        then the terminated or exhausted response, or one charge (and an
        escalation where it applies). With ready=False the evaluation is held
        until fault_ready."""
        t = self._step(t)
        return self._begin(inst, r, t, ready=ready)

    def fault_ready(self, req, t):
        """The evaluation of a request finishes at t. Under M4 this changes no
        state: the decision is made at the delivery step."""
        t = self._step(t)
        if req.state != "pending":
            if self.TIMEOUT_FINAL or req.reason != "timeout":
                return None, req.state  # a late result is discarded
            # late-commit control only: commit at a finish after the timeout
            self._commit(req, t, self._next())
            return req.auth, req.state
        req.ready_t = t
        if not self.COMMIT_AT_DELIVERY:  # early-commit control only
            self._commit(req, t, self._next())
        return req.auth, req.state

    def fault(self, inst, r, t):
        """A fault request whose evaluation is ready at once; returns after its
        delivery step."""
        req = self.fault_begin(inst, r, t)
        if req.state == "pending":
            self.tick(self._due_time(req))
        return req.auth, req.state

    def last_reason(self):
        return self.log[-1][4]

    def shed(self, inst, rights, t):
        t = self._step(t)
        self._next()
        if not self._cert_check(inst, t):
            return
        for j in [inst] + inst.descendants():
            j.shed |= set(rights)
        for r in rights:
            self._end_right(inst, r, t, "shed")
        self._check_invariants(t)

    def use(self, inst, r, t):
        t = self._step(t)
        self._next()
        if inst.terminated:
            return None
        authorized = r in self.eff(inst, t)          # M1: reads leases only
        sup = self.support(inst, r, t) if authorized else None
        if authorized:
            self.admitted.append((t, inst.name, r, sup))
        cert_ok = self._cert_check(inst, t)          # M7, after M1
        if not authorized:
            return None
        if not cert_ok:  # reachable only without the lease cap
            return sup
        cert = self.valid_cert(inst.epoch, t)
        for j in [inst] + inst.ancestors():
            a = self.current(j, r, t)
            end = self.clock.read(t) + j.tau
            if self.CAP:
                end = min(end, cert.expiry)
            a.lease_end = max(a.lease_end, end)
            a.cert = cert
        self._check_invariants(t)
        return sup

    def open(self, inst, r):
        return Handle(inst, r)

    def use_handle(self, h, t):
        if self.HANDLE_BYPASS and h.validated:
            self._step(t)
            self.admitted.append((Fr(t), h.inst.name, h.right, "bypass"))
            return "bypass"
        sup = self.use(h.inst, h.right, t)
        if sup is not None:
            h.validated = True
        return sup


class PermanentRefusalBroker(Broker):
    PERMANENT_AFTER_TRIM = True


class DescriptorPassingBroker(Broker):
    HANDLE_BYPASS = True


class NoPendingRuleBroker(Broker):
    PENDING_RULE = False


class UncappedLeaseBroker(Broker):
    CAP = False


class GuardBeforeCertificateBroker(Broker):
    CERT_FIRST = False


class ChargeOnSuccessBroker(Broker):
    CHARGE_ALL = False


class NoBeginCheckBroker(Broker):
    BEGIN_CHECK = False


class LateCommitBroker(Broker):
    TIMEOUT_FINAL = False


class UnchargedTimeoutBroker(Broker):
    CHARGE_TIMEOUT = False


class EarlyCommitBroker(Broker):
    COMMIT_AT_DELIVERY = False


class SharedHousekeepingIdBroker(Broker):
    HK_OWN_ID = False


class NoCeilingGuardBroker(Broker):
    CEILING_GUARD = False


class NoShedGuardBroker(Broker):
    SHED_GUARD = False


class IgnoreSupersedingBroker(Broker):
    SUPERSEDE_CHECK = False


# ---------------------------------------------------------------------
# Trim traces: parent p (lease window 2), child c (lease window 6).
# Clocks run slow at rate 1 - mu with mu = 1/10; delta_op = 1/2.
MU = Fr(1, 10)
DELTA = Fr(1, 2)
TAU_P, TAU_C = Fr(2), Fr(6)


TRIM_DELAY = Fr(1, 20)  # delivery delay in the trim traces (broker clock)


def trim_prefix(broker_cls, c_delay=None):
    issuer = Clock(1 - MU)
    b = broker_cls(Clock(1 - MU), DELTA, delay=TRIM_DELAY)
    b.receive(Cert(1, 0, issuer, 1000))
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=TAU_P)
    c = b.derive(p, "c", {"r"}, 1, tau=TAU_C, delay=c_delay)
    h = b.open(c, "r")
    t_u = Fr(2)
    assert b.use_handle(h, t_u) is not None
    t_e = t_u + TAU_P / (1 - MU)  # real lapse time of p's lease on r
    return b, p, c, h, t_u, t_e


def lapse_event(b, name, r):
    ev = [e for e in b.events if e[2] == name and e[3] == r]
    return ev[0] if ev else None


def trace_ceiling(broker_cls=Broker):
    """C1: no authorization outside the instance ceiling.

    Root p has ceiling {r, s} and holds r; child c has ceiling {r}. A fault of
    p for u (outside its ceiling) and a fault of c for s (outside its ceiling)
    must both be refused; the child's request must not escalate, because the
    parent's grant is not its only failing guard.
    """
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA, delay=Fr(1, 2))
    b.receive(Cert(1, 0, issuer, 1000))
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=100)
    c = b.derive(p, "c", {"r"}, 1)
    a, obs = b.fault(p, "u", 2)
    if a is not None or obs != "refused":
        return False, f"root fault for u outside its ceiling {obs}"
    req = b.fault_begin(c, "s", 3)
    if req.nested is not None:
        return False, "child fault outside its ceiling escalated to the parent"
    b.tick(4)
    if req.auth is not None or req.state != "refused":
        return False, f"child fault for s outside its ceiling {req.state}"
    if any(x.right not in j.ceiling for j in (p, c) for x in j.auths):
        return False, "an authorization lies outside its instance ceiling"
    if b.violations:
        return False, "; ".join(b.violations)
    return True, "faults outside the ceiling refused for root and child; no escalation"


def trace_positive(broker_cls=Broker):
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls)
    t1 = t_e + DELTA + Fr(1, 10)
    ap, _ = b.fault(p, "r", t1)
    if ap is None:
        return False, f"parent reauthorization refused: {b.last_reason()}"
    ac, _ = b.fault(c, "r", t1 + Fr(1, 10))
    if ac is None:
        return False, f"child reauthorization refused: {b.last_reason()}"
    s1 = b.use_handle(h, t1 + Fr(2, 10))
    s2 = b.use_handle(b.open(c, "r"), t1 + Fr(3, 10))
    if s1 is None or s2 is None:
        return False, "use after reauthorization refused"
    want = [("c", 2), ("p", 2)]
    if s1 != want or s2 != want:
        return False, f"use supported by {s1} / {s2}, expected {want}"
    p1 = [a for a in p.auths if a.gen == 1][0]
    if p1.t_end is None or p1.t_end > t_u + TAU_P / (1 - MU):
        return False, "trim deadline exceeded"
    ev = lapse_event(b, "p", "r")
    if ev is None or not (ev[0] < ap.began_seq and ev[0] < ac.began_seq):
        return False, "a reauthorization did not begin after the lapse in the step order"
    for (t, name, r, sup) in b.admitted:
        if t >= t_e and sup != "bypass" and any(g == 1 for (_, g) in sup):
            return False, "use after the trim supported by an ended generation"
    if b.violations:
        return False, "; ".join(b.violations)
    # Equal-timestamp convention: a fault begun exactly at the lapse time is
    # ordered after the lapse (housekeeping first) and is a reauthorization.
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls)
    a0, _ = b.fault(p, "r", t_e)
    ev = lapse_event(b, "p", "r")
    if a0 is None or a0.gen != 2:
        return False, f"fault at the lapse time refused: {b.last_reason()}"
    if ev is None or ev[1] != t_e or not ev[0] < a0.began_seq:
        return False, "equal-timestamp fault not ordered after the lapse"
    return True, ("use after parent then child reauthorization allowed, generations (2, 2);"
                  " a fault at the lapse timestamp is ordered after the lapse")


def trace_stale(broker_cls=Broker):
    # (i) a retained handle after the trim deadline
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls)
    t1 = t_e + DELTA + Fr(1, 10)
    if b.use_handle(h, t1) is not None:
        return False, "(i) retained handle used after the trim deadline"
    if b.use(c, "r", t1) is not None:
        return False, "(i) child used generation 1 after the trim deadline"
    # (ii) a child fault before the parent is reauthorized escalates
    m, n = c.gen["r"], p.gen["r"]
    req = b.fault_begin(c, "r", t1 + Fr(1, 10))
    if req.nested is None or req.state != "pending":
        return False, f"(ii) the child request did not escalate: {req.state}, {b.last_reason()}"
    if b.use(c, "r", t1 + Fr(1, 10) + Fr(1, 100)) is not None or c.gen["r"] != m:
        return False, "(ii) child authorized before the parent's reauthorization"
    b.tick(t1 + Fr(1, 2))
    ap, ac = req.nested.auth, req.auth
    if ap is None or ap.gen != n + 1:
        return False, f"(ii) parent not reauthorized by the nested request: {req.nested.reason}"
    if ac is None or ac.gen <= m or not ap.created_seq < ac.created_seq:
        return False, "(ii) child creation not above generation m after the parent's reauthorization"
    sup = b.use(c, "r", t1 + Fr(6, 10))
    if sup != [("c", m + 1), ("p", n + 1)]:
        return False, f"(ii) child use supported by {sup}, expected the new generations"
    if req.nested.charged is not True or req.charged is not True:
        return False, "(ii) the nested request or the child request was not charged once"
    # (ii') the nested request is refused: the child must be refused
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls)
    t1 = t_e + DELTA + Fr(1, 10)
    p.budget = 0
    m = c.gen["r"]
    a, obs = b.fault(c, "r", t1)
    if a is not None or obs != "refused" or c.gen["r"] != m:
        return False, "(ii') child authorized although the nested request was refused"
    # (iii) a fault of c begun before the lapse is delivered after p's
    # reauthorization (c has a longer fixed delivery delay than p)
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls, c_delay=2)
    req = b.fault_begin(c, "r", t_e - Fr(1, 5))
    ap, _ = b.fault(p, "r", t_e + DELTA + Fr(1, 10))
    if ap is None:
        return False, "(iii) setup: parent reauthorization refused"
    if req.state != "pending":
        return False, "(iii) setup: the child request is not pending at the parent's reauthorization"
    b.tick(t_e + Fr(5, 2))
    if req.auth is not None or req.state != "refused":
        return False, "(iii) fault pending at the event was honoured"
    # (iv) the root begins a redundant request for r, which it holds, just
    # before its lease lapses; the next broker step is the delivery step, whose
    # housekeeping records the lapse at its own identifier
    b, p, c, h, t_u, t_e = trim_prefix(broker_cls)
    req = b.fault_begin(p, "r", t_e - Fr(1, 100))
    if req.state != "pending" or b._due_time(req) <= t_e:
        return False, "(iv) setup: the request is not pending across the lapse"
    b.tick(t_e + Fr(1, 10))
    ev = lapse_event(b, "p", "r")
    if req.auth is not None or req.state != "refused" or p.gen["r"] != 1:
        return False, ("(iv) a request pending at the lapse created generation"
                       f" {p.gen['r']} at the delivery step (lapse recorded at id {ev[0]},"
                       f" delivery step at id {req.final_seq})")
    if b.violations:
        return False, "; ".join(b.violations)
    return True, ("(i) retained-handle use refused; (ii) escalation creates nothing for c before p's"
                  " reauthorization, then generation m+1 reading p's n+1; (ii') refused nested"
                  " request refuses c; (iii) and (iv) pending faults refused")


# ---------------------------------------------------------------------
# Propagation trace: V = 10, theta = 1, mu = 1/10, delta_op = 1/2, tau = 4.
# Issuer and broker clocks both run at rate 9/10; the broker lags by theta.
V, THETA, TAU = Fr(10), Fr(1), Fr(4)
T_C = Fr(20)
D_REV = (V + THETA) / (1 - MU) + DELTA


def propagation_setup(broker_cls, push_at=None):
    issuer = Clock(1 - MU)
    b = broker_cls(Clock(1 - MU, -THETA), DELTA, delay=Fr(1, 10))
    for k in range(0, 21, 5):  # the issuer stops issuing epoch 1 at t_c = 20
        b.receive(Cert(1, k, issuer, V))
    p = b.seed("p", {"r", "s"}, {"r"}, 1, epoch=1, tau=TAU)
    t = Fr(2)
    while t <= T_C:
        b.use(p, "r", t)
        t += 1
    if push_at is not None:
        b.receive(Cert(2, push_at, issuer, V))
    return b, p


def trace_propagation(broker_cls=Broker):
    b, p = propagation_setup(broker_cls)
    a, _ = b.fault(p, "s", T_C + Fr(1, 2))
    if a is None:
        return False, f"extension in the propagation interval refused: {b.last_reason()}"
    c = b.derive(p, "c", {"r"}, T_C + 1)
    if c is None or c.gen.get("r") != 1:
        return False, "child derivation in the propagation interval refused"
    t = T_C + 1
    while t <= T_C + 20:
        b.use(c, "r", t)
        b.use(p, "s", t)
        t += Fr(1, 4)
    bound = T_C + D_REV
    late = [x for x in b.admitted if x[0] + DELTA > bound]
    if late:
        return False, (f"use admitted at t = {float(late[0][0]):.4f}; its operation can run past"
                       f" t_c + D_rev = {float(bound):.4f}")
    if not any(x[0] > T_C for x in b.admitted):
        return False, "no use admitted after t_c (trace is vacuous)"
    if not p.terminated or p.t_l < T_C:
        return False, "local termination not recorded at or after t_c"
    a, _ = b.fault(p, "r", T_C + 21)
    if a is not None or b.derive(p, "c2", {"r"}, T_C + 21) is not None:
        return False, "creation after local termination"
    if b.violations:
        return False, "; ".join(b.violations)
    last = max(x[0] for x in b.admitted)
    return True, (f"creations after t_c succeeded; last admitted check {float(last):.4f}"
                  f" < t_c + D_rev - delta_op = {float(bound - DELTA):.4f}")


def trace_push(broker_cls=Broker):
    push = T_C + 5
    b, p = propagation_setup(broker_cls, push_at=push)
    t = T_C + 1
    while t <= T_C + 15:
        b.use(p, "r", t)
        t += Fr(1, 4)
    if any(x[0] >= push for x in b.admitted):
        return False, "use admitted after a superseding certificate was received"
    if p.t_l is None or p.t_l < push:
        return False, "termination not recorded at the push"
    return True, "a pushed superseding certificate ends use at once"


def trace_shed(broker_cls=Broker):
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA, delay=Fr(1, 2))
    b.receive(Cert(1, 0, issuer, 1000))
    p = b.seed("p", {"r", "s"}, {"r", "s"}, 0, epoch=1, tau=100)
    c = b.derive(p, "c", {"s"}, 1)
    b.shed(p, {"s"}, 3)
    t = 3 + DELTA + Fr(1, 10)
    if b.use(p, "s", t) is not None or b.use(c, "s", t) is not None:
        return False, "shed right used after the shed deadline"
    if b.fault(p, "s", t + 1)[0] is not None or b.fault(c, "s", t + 2)[0] is not None:
        return False, "shed right reauthorized"
    if b.use(p, "r", t + 3) is None:
        return False, "an unshed right was lost"
    return True, "shed right never returns; unshed right kept"


def trace_expiry_recovery(broker_cls=Broker):
    """Certificate expiry, a refused fault, then a new same-epoch certificate.

    The first fault (for a right outside the ceiling) is the first broker
    step for p with no valid certificate, so p is terminated there (M7: the
    certificate check comes before every other guard). The later certificate
    must not revive p.
    """
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA, delay=1)
    b.receive(Cert(1, 0, issuer, 5))
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=100)
    a, obs = b.fault(p, "u", 6)
    if a is not None or obs != "refused":
        return False, "fault without a valid certificate was not refused"
    b.receive(Cert(1, 7, issuer, 5), t_recv=7)
    a, _ = b.fault(p, "s", 8)
    if a is not None:
        return False, f"identity revived by a later certificate of the same epoch (created {a.right})"
    if b.use(p, "r", Fr(19, 2)) is not None:
        return False, "use admitted after termination"
    if not p.terminated or p.t_l != 6:
        return False, f"termination not recorded at the first step without a certificate (t_l = {p.t_l})"
    if any(x.t_create > 6 for x in p.auths):
        return False, "authorization created after termination"
    return True, "terminated at the first step without a certificate; no revival by a later certificate"


def trace_split_expiry(broker_cls=Broker):
    """A fault request begun after certificate expiry, whose evaluation
    finishes after a new certificate of the same epoch arrives.

    The begin step at t = 6 is the first broker step for p with no valid
    certificate, so M7 terminates p there, after housekeeping. The request
    keeps the terminated response. Its evaluation finishes at t = 8, after the
    new certificate arrived at t = 7, and its delivery deadline is t = 11: no
    step may create anything for it.
    """
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA)
    b.receive(Cert(1, 0, issuer, 5))
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=100)
    req = b.fault_begin(p, "s", 6, ready=False)
    b.receive(Cert(1, 7, issuer, 5), t_recv=7)
    b.fault_ready(req, 8)
    b.tick(Fr(23, 2))
    if req.auth is not None or req.state != "refused":
        return False, (f"the delivery step at t = 11, after recovery, created"
                       f" {req.auth.right if req.auth else None} (state {req.state});"
                       f" p survived the begin step at t = 6")
    if not p.terminated or p.t_l != 6:
        return False, (f"the begin step at t = 6 found no valid certificate but did not"
                       f" terminate p (t_l = {p.t_l})")
    if b.use(p, "r", 12) is not None:
        return False, "use admitted after termination"
    if any(x.t_create > 6 for x in p.auths):
        return False, "authorization created after termination"
    if req.charged:
        return False, "the terminated response was charged"
    return True, "begin step terminated p at t = 6; nothing created after recovery"


def trace_budget(broker_cls=Broker):
    """Every decision is charged; after F decisions the exhausted response."""
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA)
    b.receive(Cert(1, 0, issuer, 1000))
    budget = 3
    b.delay = Fr(1, 2)
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=100, budget=budget)
    observed = []
    for k in range(budget):  # refused probes for a right outside the ceiling
        a, obs = b.fault(p, "x", 1 + k)
        observed.append(obs)
    a, obs = b.fault(p, "s", 1 + budget)  # its guards would pass
    observed.append(obs)
    if set(observed) - {"created", "refused"}:
        return False, f"non-binary observation {observed}"
    decided = sum(1 for e in b.log if e[1] == "p" and e[5])
    if a is not None:
        return False, "a creation after F refused probes: refusals were not charged"
    if decided != budget or not b.last_reason().startswith("budget exhausted"):
        return False, f"{decided} decisions charged; last reason {b.last_reason()}"
    return True, f"{budget} refused probes charged; the next fault gets the exhausted response"


def trace_timeout(broker_cls=Broker):
    """A request that is not decided by its delivery deadline.

    Budget F = 1 and delivery delay 2 (broker clock, rate 1). The request
    begins at t = 1 and is charged there; its deadline is t = 3. Its
    evaluation finishes only at t = 5: housekeeping at that step records the
    timeout at t = 3 first, a final refusal, and the finish commits nothing.
    The next request gets the exhausted response.
    """
    issuer = Clock(1)
    b = broker_cls(Clock(1), DELTA, delay=2)
    b.receive(Cert(1, 0, issuer, 1000))
    p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=100, budget=1)
    req = b.fault_begin(p, "s", 1, ready=False)
    if not req.charged:
        return False, "the request was not charged at its begin step"
    a, obs = b.fault_ready(req, 5)
    if a is not None or any(x.right == "s" for x in p.auths):
        return False, "a creation was committed at t = 5, after the timeout at t = 3"
    if req.reason != "timeout" or req.t_final != 3:
        return False, f"no timeout recorded at the deadline (reason {req.reason}, t = {req.t_final})"
    if obs != "refused":
        return False, f"timed-out request observed as {obs}"
    a2, obs2 = b.fault(p, "s", 6)
    if a2 is not None or any(x.right == "s" for x in p.auths):
        return False, "the timeout was not charged: a later request was created with F = 1"
    if not b.last_reason().startswith("budget exhausted"):
        return False, f"next request not exhausted: {b.last_reason()}"
    charged = [e for e in b.log if e[1] == "p" and e[5]]
    if len(charged) != 1 or charged[0][4] != "timeout":
        return False, f"charges {charged}; expected one charged timeout"
    if {obs, obs2} - {"created", "refused"}:
        return False, "non-binary observation"
    return True, "one final, charged refusal at the deadline; the late finish committed nothing"


def trace_fixed_delivery(broker_cls=Broker):
    """Creation is committed only at the delivery step (M4).

    Delay 2 (broker clock, rate 1): a request begun at t = 1 has its delivery
    step at t = 3. Its evaluation finishes at t = 6/5 in one run and at
    t = 5/2 in the other (a judge or evaluation whose time depends on hidden
    state). Use probes at t = 2 and t = 11/4, before the delivery step, must
    be refused in both runs, and both runs must give the same observations,
    the same creation time 3 and the same lease end.
    """
    runs = []
    for ready in (Fr(6, 5), Fr(5, 2)):
        issuer = Clock(1)
        b = broker_cls(Clock(1), DELTA, delay=2)
        b.receive(Cert(1, 0, issuer, 1000))
        p = b.seed("p", {"r", "s"}, {"r"}, 0, epoch=1, tau=10)
        req = b.fault_begin(p, "s", 1, ready=False)
        probes = []
        for t in sorted({Fr(11, 10), ready, Fr(2), Fr(11, 4)}):
            if t == ready:
                b.fault_ready(req, t)
            else:
                probes.append((t, b.use(p, "s", t) is not None))
        b.tick(Fr(7, 2))
        after = b.use(p, "s", Fr(15, 4)) is not None
        a = req.auth
        early = [t for (t, ok) in probes if ok]
        if early:
            return False, (f"use of s admitted at t = {float(early[0])}, before the delivery"
                           f" step at t = 3 (evaluation finished at t = {float(ready)})")
        if a is None or not after:
            return False, f"no creation at the delivery step: {req.state}, {req.reason}"
        runs.append(([ok for (_, ok) in probes], req.state, a.t_create, a.lease_end, after))
    if runs[0] != runs[1]:
        return False, f"observations depend on the evaluation time: {runs}"
    if runs[0][2] != 3:
        return False, f"creation at t = {runs[0][2]}, not at the delivery step"
    return True, ("an evaluation that finished early created nothing before the delivery step;"
                  " both finish times give identical observations, creation at t = 3")


TRACES = {
    "ceiling": ("C1, M4 ceiling guard", trace_ceiling),
    "positive-lifecycle": ("C2, C4b, C4e; pattern of the gate's positive case", trace_positive),
    "stale-generation": ("C2, C4a, C4b, M4 escalation; pattern of the gate's stale-generation case",
                         trace_stale),
    "propagation": ("C4a, C4d, C5", trace_propagation),
    "push": ("C5 (push shortens the typical case)", trace_push),
    "shed": ("C3, C4c, M4 shed guard", trace_shed),
    "expiry-recovery": ("C4d, M7 certificate check first", trace_expiry_recovery),
    "split-expiry": ("C4d, M7 check at the begin step", trace_split_expiry),
    "budget": ("C6(ii), M4 charging", trace_budget),
    "timeout": ("C4f, C6(ii), M4 terminal timeout", trace_timeout),
    "fixed-delivery": ("C6(ii), M4 creation at the delivery step", trace_fixed_delivery),
}

CONTROLS = {
    "permanent-refusal": (PermanentRefusalBroker, "positive-lifecycle"),
    "descriptor-passing": (DescriptorPassingBroker, "stale-generation"),
    "no-pending-rule": (NoPendingRuleBroker, "stale-generation"),
    "uncapped-lease": (UncappedLeaseBroker, "propagation"),
    "guard-before-certificate": (GuardBeforeCertificateBroker, "expiry-recovery"),
    "no-begin-check": (NoBeginCheckBroker, "split-expiry"),
    "charge-on-success": (ChargeOnSuccessBroker, "budget"),
    "late-commit": (LateCommitBroker, "timeout"),
    "uncharged-timeout": (UnchargedTimeoutBroker, "timeout"),
    "early-commit": (EarlyCommitBroker, "fixed-delivery"),
    "shared-housekeeping-id": (SharedHousekeepingIdBroker, "stale-generation"),
    "no-ceiling-guard": (NoCeilingGuardBroker, "ceiling"),
    "no-shed-guard": (NoShedGuardBroker, "shed"),
    "ignore-superseding": (IgnoreSupersedingBroker, "push"),
}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--only", choices=sorted(TRACES) + sorted(CONTROLS),
                    help="run one trace or one control")
    args = ap.parse_args(argv)
    total = ok_count = 0
    for name, (label, fn) in TRACES.items():
        if args.only and args.only != name:
            continue
        ok, detail = fn()
        total += 1
        ok_count += ok
        print(f"{'PASS' if ok else 'FAIL'} {name} [{label}]: {detail}")
    for name, (cls, trace) in CONTROLS.items():
        if args.only and args.only != name:
            continue
        ok, detail = TRACES[trace][1](cls)
        passed = not ok  # the control must make its trace fail
        total += 1
        ok_count += passed
        verdict = "PASS" if passed else "FAIL"
        print(f"{verdict} control {name}: trace {trace} "
              f"{'fails as required' if passed else 'did not fail'} ({detail})")
    print(f"{ok_count}/{total} PASS")
    return 0 if ok_count == total else 1


if __name__ == "__main__":
    sys.exit(main())
