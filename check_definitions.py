#!/usr/bin/env python3
"""Checks for "The Foundry Engine: Definitions" (Part XV of the gated-computation series).

This script uses the Python standard library only. It is a small toy model of the
definitions, not of any built system. It does two things.

1. It replays the trace of one work item (Section "One work item, end to end")
   through a toy kernel. At every stamp of the history it checks the marked
   conditions that the toy model can express: WF1, WF2, WF3, FE1, FE3 (metering),
   FE4, FE5, FE6 (the mechanical brake test and the price of a non-brake), FE8,
   FE9, FE10 and FE11, and the acceptance relation Acc with its audit clause on
   the records. It also checks the non-degenerate profile, the kernel indexed by
   state and stamp, rule P5 as a predicate of the state and the request, and the
   classing of a revocation of a control grant. It also checks FE12: the return
   path, the attribution of a finding to a gated claim or row, to the not-verified
   list or to an uncovered requirement, the ratchet's closure-state transitions (not a ratchet on
   the measured share), and that silence is recorded as silence, never as
   acceptance. The checks run on prefixes of
   the history, as "meets at stamp t" is defined. The toy model does
   not express FE2 (program structure), FE7's audited promotion test itself, or
   the trust assumptions of an instance.

2. Each control names one rule of the note and applies a variant that negates
   that rule to the same input. The control passes only when the variant gives
   the wrong result that the rule exists to prevent; a control whose variant
   gives the right result is reported as FAIL.

No check is a constant: each check reads the toy state, or is paired with a
probe input on which it must fail.

Every PASS line is one check or one control. The script exits 0 only when all
lines pass.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field, replace
from fractions import Fraction

RESULTS: list[tuple[bool, str]] = []


def check(name: str, ok: bool, detail: str = "") -> None:
    RESULTS.append((ok, f"check {name}" + (f": {detail}" if detail else "")))


def control(name: str, negated_rule_wrong: bool, rule: str, reason: str) -> None:
    """A control passes when the variant that negates `rule` gives the wrong result."""
    text = f"control {name} (negates: {rule})"
    if negated_rule_wrong:
        RESULTS.append((True, f"{text}: the negated rule fails as required ({reason})"))
    else:
        RESULTS.append((False, f"{text}: the negated rule did not fail ({reason})"))


# ---------------------------------------------------------------------------
# FE6: the mechanical brake test (Part XIII Def. 20; Part XIV Defs. 2 and 24).
# ---------------------------------------------------------------------------

TIERS = {"prefer-not": 0, "until-x": 1, "never": 2}


@dataclass(frozen=True)
class Version:
    """A toy version: an allow part (authority scope) and protecting fields."""

    allow_scope: frozenset
    prot_scope: frozenset
    text: str
    tier: str
    end: str | None
    rows: frozenset
    steering: tuple  # purpose, polarity, acceptor, policy binding
    control_classes: frozenset  # classes of control grants that rest on the version
    ended: bool = False  # the content 'ended' (Part XIII, Def. 3)


def narrows_protection(old: Version, new: Version) -> bool:
    """The list of Part XIV, Def. 2, item 3 (syntactic and conservative). This list, and this
    function, apply only to a predecessor `old` that is not ended, and to no active hold on the
    intent. The toy model does not represent a revival from ended content (Def. 2, item 4; Def. 24,
    item 5) or an active hold's own retained-target comparison (Def. 24, item 5); a profile with
    those cases needs its own test, scoped as this one is to live versions with no active holds."""
    assert not old.ended, "narrows_protection is scoped to a live (not ended) predecessor"
    end_changed = new.end != old.end and not (old.tier == "until-x" and new.tier == "never")
    return (
        not new.rows >= old.rows
        or not new.prot_scope >= old.prot_scope
        or new.text != old.text
        or TIERS[new.tier] < TIERS[old.tier]
        or end_changed
    )


def allows_more(old: Version, new: Version) -> bool:
    return not new.allow_scope <= old.allow_scope


def mechanical_brake(old: Version, new: Version) -> bool:
    """FE6: allows no more, narrows no protection, keeps every class of control and every steering
    field, and the result is not ended. Lowering no gate contribution follows by construction in
    Part XIV (Lemma 3); the toy model does not compute gate contributions. Scoped, like
    narrows_protection, to a live `old` (not ended) with no active hold on the intent; a revival
    from ended content, or a brake revision under an active hold, is out of this toy's scope."""
    return (
        not allows_more(old, new)
        and not narrows_protection(old, new)
        and new.control_classes >= old.control_classes
        and new.steering == old.steering
        and not new.ended
    )


def brake_ignores_ended(old: Version, new: Version) -> bool:
    """Negates 'the result of a mechanical brake is not ended'."""
    return (
        not allows_more(old, new)
        and not narrows_protection(old, new)
        and new.control_classes >= old.control_classes
        and new.steering == old.steering
    )


def revocation_is_brake(grants: dict, revoked: str) -> bool:
    """FE6 classes a revocation of a control grant by the mechanical-brake test, over the
    control-grant relation (union coverage): it is a brake when every request that some
    surviving-or-revoked grant covers before the revocation is still covered by the union of the
    surviving grants' classes after it, whether that coverage comes from one surviving grant or
    jointly from several -- g0={a,b} revoked while g1={a} and g2={b} survive is a brake, although
    neither g1 nor g2 alone contains {a,b}. `grants` maps a grant name to (holder, request
    class)."""
    before = set().union(*(cls for _, cls in grants.values())) if grants else set()
    after = set().union(*(cls for name, (_, cls) in grants.items() if name != revoked))
    return before <= after


def control_change_class(before: dict, after: dict) -> str:
    """FE6 on the control-grant relation: only a revocation can be a brake; every other change, such
    as the issuance of a grant, is a steer. A revocation that uncovers a request is priced."""
    gone = [name for name in before if name not in after]
    if len(gone) == 1 and all(before.get(name) == grant for name, grant in after.items()):
        return "brake" if revocation_is_brake(before, gone[0]) else "steer"
    return "steer"


def revocation_is_brake_single_grant(grants: dict, revoked: str) -> bool:
    """Negates revocation_is_brake's union coverage: requires each original grant's class to be
    contained in one single surviving grant's class."""
    after = [cls for name, (_, cls) in grants.items() if name != revoked]
    return all(any(cls <= other for other in after) for _, cls in grants.values())


def revocation_kernel_as_whole(grants: dict, revoked: str) -> bool:
    """Negates the classing by the test: K is priced as a whole, so a revocation is free only
    when the set of kernel instances stays the same."""
    before = {holder for holder, _ in grants.values()}
    after = {holder for name, (holder, _) in grants.items() if name != revoked}
    return before == after


def brake_protection_only(old: Version, new: Version) -> bool:
    """Negates 'a mechanical brake allows no more': reads the protecting fields only."""
    return not narrows_protection(old, new)


def brake_ignores_steering(old: Version, new: Version) -> bool:
    """Negates 'a mechanical brake keeps every steering field'."""
    return (
        not allows_more(old, new)
        and not narrows_protection(old, new)
        and new.control_classes >= old.control_classes
    )


def brake_ignores_control(old: Version, new: Version) -> bool:
    """Negates 'a mechanical brake keeps every class of control'."""
    return not allows_more(old, new) and not narrows_protection(old, new) and new.steering == old.steering


MEANING = {
    "never delete the release archive": "keep(archive)",
    "the release archive must never be deleted": "keep(archive)",
}


def brake_by_meaning(old: Version, new: Version) -> bool:
    """Negates 'the brake test is mechanical': judges a text change by its meaning."""
    return (
        MEANING[new.text] == MEANING[old.text]
        and not allows_more(old, new)
        and new.prot_scope >= old.prot_scope
        and TIERS[new.tier] >= TIERS[old.tier]
        and new.rows >= old.rows
    )


def fe6_free(old: Version, new: Version, *, xiv_exception: bool = False) -> bool:
    """FE6: an admitted mechanical brake is free; in the four cases that Part XIV states, the request is refused."""
    return mechanical_brake(old, new) and not xiv_exception


def steering_class(kind: str, old: dict, new: dict, predicates: dict) -> str:
    """FE6 for a steering object that is neither an intent nor the control-grant relation: its class
    comes from the predicates that the profile declares for its kind. With none, it is a steer."""
    brake, weakening = predicates.get(kind, (None, None))
    if brake is not None and brake(old, new):
        return "brake"
    if weakening is not None and weakening(old, new):
        return "weakening"
    return "steer"


def request_class(changes: list, predicates: dict) -> str:
    """FE6: a request that changes several steering objects is classed for each of them. It is free
    only as a brake for every one, and takes the weakening path when any one is weakened."""
    classes = {steering_class(kind, old, new, predicates) for kind, old, new in changes}
    return "weakening" if "weakening" in classes else "brake" if classes == {"brake"} else "steer"


def run_fe6() -> None:
    declared = {"profile": (lambda o, n: n["fe9"] > o["fe9"], lambda o, n: n["fe9"] < o["fe9"])}
    low, high = {"fe9": Fraction(7, 10)}, {"fe9": Fraction(9, 10)}
    check("fe6-kind-predicates",
          steering_class("profile", low, high, declared) == "brake"
          and steering_class("profile", high, low, declared) == "weakening"
          and steering_class("profile", low, low, declared) == "steer"
          and steering_class("policy", low, high, declared) == "steer",
          "a change of a profile field is classed by the predicates declared for its kind; a kind "
          "with no declared predicate has no free brake")
    both = dict(declared, policy=(lambda o, n: n["rows"] > o["rows"], lambda o, n: n["rows"] < o["rows"]))
    raise_rows = ("policy", {"rows": 1}, {"rows": 2})
    check("fe6-several-objects",
          request_class([raise_rows, ("profile", low, high)], both) == "brake"
          and request_class([raise_rows, ("profile", high, low)], both) == "weakening"
          and request_class([raise_rows, ("profile", low, low)], both) == "steer",
          "one request that changes a policy and another field is free only as a brake for both")
    control("fe6-several-objects-any-brake",
            any(steering_class(*c, both) == "brake" for c in [raise_rows, ("profile", high, low)]),
            "a request is free only when it is a brake for every object that it changes",
            "freeing a request for one brake in it hides a lowered threshold behind a stricter policy")
    always = {"profile": (lambda o, n: True, lambda o, n: False)}
    control("fe6-brake-predicate-always-true",
            steering_class("profile", high, low, always) == "brake",
            "a declared brake predicate lowers no threshold of the old record",
            "a predicate that passes every change makes a lowered threshold free")
    base = Version(
        allow_scope=frozenset({"repo"}),
        prot_scope=frozenset({"archive"}),
        text="never delete the release archive",
        tier="until-x",
        end="project-closed",
        rows=frozenset({"r1"}),
        steering=("keep archive", "keep", "acceptor", "Pol1"),
        control_classes=frozenset({"release"}),
    )
    reword = replace(base, text="the release archive must never be deleted")
    add_row = replace(base, rows=frozenset({"r1", "r2"}))
    narrow_prot = replace(base, prot_scope=frozenset())
    narrow_allow = replace(base, allow_scope=frozenset())
    tier_to_never = replace(base, tier="never", end=None)
    widen_allow = replace(base, allow_scope=frozenset({"repo", "infra"}))
    new_policy = replace(base, steering=("keep archive", "keep", "acceptor", "Pol2"))
    drop_control = replace(base, control_classes=frozenset())

    check("fe6-mechanical-brake",
          fe6_free(base, add_row) and fe6_free(base, narrow_allow) and fe6_free(base, tier_to_never)
          and not fe6_free(base, reword) and not fe6_free(base, narrow_prot),
          "an added row, a narrower authority scope and a rise to 'never' are free; "
          "a rewording and a narrower protected scope are priced")
    check("fe6-not-a-brake",
          not mechanical_brake(base, widen_allow) and not mechanical_brake(base, new_policy)
          and not mechanical_brake(base, drop_control),
          "a wider authority scope, a new policy binding and a dropped class of control are not brakes")
    check("fe6-part-xiv-exceptions", not fe6_free(base, add_row, xiv_exception=True),
          "in the four cases that Part XIV states (an under-forced suspension of a guard intent; a hold or a "
          "suspension past its account threshold; an incompatible new hold on a protection; a brake revision "
          "while a weakening pends), a brake request is refused outright, neither free nor priced")
    control("fe6-semantic-brake", brake_by_meaning(base, reword) and not mechanical_brake(base, reword),
            "the brake test is mechanical",
            "a rewording with the same meaning becomes free, but Parts XIII and XIV price it")
    control("fe6-protection-only",
            brake_protection_only(base, widen_allow) and not mechanical_brake(base, widen_allow),
            "a mechanical brake allows no more",
            "a version that widens the authority scope and keeps the protecting fields becomes free")
    control("fe6-steering-field",
            brake_ignores_steering(base, new_policy) and not mechanical_brake(base, new_policy),
            "a mechanical brake keeps every steering field",
            "a change of the policy binding becomes free")
    control("fe6-class-of-control",
            brake_ignores_control(base, drop_control) and not mechanical_brake(base, drop_control),
            "a mechanical brake keeps every class of control",
            "a version that removes the class of a control grant becomes free")
    ended = replace(base, ended=True)
    check("fe6-ended-not-a-brake", not mechanical_brake(base, ended) and mechanical_brake(base, add_row),
          "a change whose result is ended is not a mechanical brake; an added row is")
    control("fe6-ended-content", brake_ignores_ended(base, ended) and not mechanical_brake(base, ended),
            "the result of a mechanical brake is not ended",
            "a change that ends the protection with all other fields kept becomes free")

    grants = {"g0": ("k", frozenset({"issue", "release"})), "g2": ("k2", frozenset({"release"})),
              "g3": ("k3", frozenset({"deploy"}))}
    issued = dict(grants, g9=("k9", frozenset({"issue"})))
    without_g2 = {name: grant for name, grant in grants.items() if name != "g2"}
    check("fe6-issuance-is-a-steer",
          control_change_class(grants, issued) == "steer" and control_change_class(grants, without_g2) == "brake",
          "a new control grant is priced; a revocation that leaves every request covered is a brake")
    covered = set().union(*(cls for _, cls in grants.values()))
    control("fe6-coverage-test-on-issuance",
            covered <= set().union(*(cls for _, cls in issued.values())),
            "only a revocation is judged by the coverage test",
            "an issuance keeps everything covered, so the coverage test would make every new grant free")
    check("fe6-revocation-classed",
          revocation_is_brake(grants, "g2") and not revocation_is_brake(grants, "g3"),
          "revoking k2's grant keeps the class 'release' (g0 covers it), so it is a brake; "
          "revoking the last grant of 'deploy' is priced")
    control("fe6-revocation-kernel-as-whole",
            not revocation_kernel_as_whole(grants, "g2") and revocation_is_brake(grants, "g2"),
            "a revocation of a control grant is classed by the mechanical-brake test",
            "pricing K as a whole prices the removal of k2, a bad party whose class stays covered")

    # Union coverage, not single-grant containment. g0={a,b} revoked while g1={a} and g2={b}
    # survive: every request g0 covered is still covered, jointly, though neither g1 nor g2 alone
    # contains {a,b}.
    union_grants = {"g0": ("k0", frozenset({"a", "b"})), "g1": ("k1", frozenset({"a"})),
                     "g2": ("k2", frozenset({"b"}))}
    check("fe6-revocation-union-coverage",
          revocation_is_brake(union_grants, "g0"),
          "revoking g0={a,b} while g1={a} and g2={b} survive is a brake: every request g0 "
          "covered is still covered by the union of the surviving classes")
    control("fe6-revocation-single-grant-containment",
            not revocation_is_brake_single_grant(union_grants, "g0") and revocation_is_brake(union_grants, "g0"),
            "coverage after a revocation reads the union of the surviving grants' classes, not "
            "containment in any one of them",
            "single-grant containment wrongly prices revoking g0={a,b}, because neither g1={a} "
            "nor g2={b} alone contains {a,b}")


# ---------------------------------------------------------------------------
# FE9: Part II, Thm. 2 lower bound and Prop. 1 as corrected (errata II-2, II-4, II-5).
# Lebesgue measure on [0, 1]; a set is a list of disjoint intervals (lo, hi).
# ---------------------------------------------------------------------------

Intervals = list[tuple[Fraction, Fraction]]


def measure(intervals: Intervals) -> Fraction:
    return sum((hi - lo for lo, hi in intervals), Fraction(0))


def intersect(a: Intervals, b: Intervals) -> Intervals:
    out = []
    for lo1, hi1 in a:
        for lo2, hi2 in b:
            lo, hi = max(lo1, lo2), min(hi1, hi2)
            if lo < hi:
                out.append((lo, hi))
    return out


def run_fe9() -> None:
    half, quarter = Fraction(1, 2), Fraction(1, 4)
    sigma_f: Intervals = [(Fraction(0), half)]  # blind spots of family F; lambda_F = 1/2
    lam_f = measure(sigma_f)
    # A closure rooted in F: every gate is built within F, so each blind set contains Sigma_F.
    stack: list[Intervals] = [
        [(Fraction(0), Fraction(1))],
        [(Fraction(0), Fraction(3, 4))],
        sigma_f + [(Fraction(3, 4), Fraction(1))],
    ]
    escape = stack[0]
    for blind in stack[1:]:
        escape = intersect(escape, blind)
    e_star = measure(escape)
    check("fe9-lower-bound", e_star >= lam_f,
          f"the escape of a stack of F-gates is E* = {e_star} >= lambda_F = {lam_f}")
    one_gate = measure(stack[0])
    control("fe9-equality", one_gate != lam_f, "FE9 uses only the lower bound (erratum II-4)",
            f"the equality E* = lambda_F fails for one all-accepting gate: E* = {one_gate}")

    # Sigma_N = [0, 1/2) and Sigma_F = [0, 1/2]: the difference is one point, of mass 0.
    diff_mass = measure([(half, half)])
    check("fe9-exogenous-strict-iff-positive-mass", diff_mass == 0,
          "mu(Sigma_F minus Sigma_N) = 0, so N is not exogenous and the floor is not lowered")
    sigma_n2: Intervals = [(quarter, Fraction(1))]
    lowered = measure(intersect(sigma_f, sigma_n2))
    check("fe9-exogenous-lowers", lowered < lam_f,
          f"an exogenous N with Sigma_N = [1/4, 1] lowers the floor to {lowered}")
    control("fe9-exogenous-containment", diff_mass == 0,
            "exogenous means positive mass of Sigma_F minus Sigma_N (errata II-2, II-5)",
            "the reading 'Sigma_N does not contain Sigma_F' predicts a strict reduction, but the mass stays 1/2")


# ---------------------------------------------------------------------------
# FE12: progressive mechanization from outside acceptance.
# ---------------------------------------------------------------------------


def fe12_entry_ok(record: dict) -> bool:
    """FE12(1): an outside verdict enters only as an observed record; it is not admitted as a
    change and it grants no authority."""
    return record["kind"] == "observation" and not record.get("admitted_as_change") and not record.get("grants")


def fe12_entry_as_change(record: dict) -> bool:
    """Negates FE12(1): reads only the record kind, ignoring whether it was admitted as a change
    or granted authority."""
    return record["kind"] == "observation"


def fe12_category(finding: dict, release: dict) -> str:
    """The category of a finding against one release record. U is read first; FE1 keeps U and the
    decided claims disjoint, so the order does not matter for a package that meets FE1."""
    target = finding.get("target")
    if target in release["U"]:
        return "stated-gap"
    if target in release["decided"]:
        return "gated-claim"
    return "uncovered"


def fe12_attribute_finding(finding: dict, releases: list) -> str | None:
    """FE12(ii): a finding is attributed to the release record that it identifies, or, when it gives
    only a content commitment, to every release record that matches, into one of three disjoint
    categories: a gated claim (decided by an eligible judgment and not in U), a stated gap (an item
    of U), or an uncovered requirement (neither). It is refused as unattributed (None) when no
    release record matches, or when the matching packages give different categories."""
    matches = [r for r in releases if r.get("commitment") == finding.get("commitment")]
    if finding.get("release") is not None:
        matches = [r for r in matches if r.get("release") == finding["release"]]
    categories = {fe12_category(finding, r) for r in matches}
    return categories.pop() if len(categories) == 1 else None


def fe12_attribute_verdict(verdict: dict, releases: list) -> list:
    """A verdict may carry several findings; attribution is per finding (FE12)."""
    return [fe12_attribute_finding(f, releases) for f in verdict["findings"]]


def fe12_attribution_first_match(finding: dict, releases: list) -> str | None:
    """Negates 'refused when the matching packages give different categories': attributes against
    the first release on file whose commitment matches, whatever the other matches say."""
    for r in releases:
        if r.get("commitment") == finding.get("commitment"):
            target = finding.get("target")
            if target in r["U"]:
                return "stated-gap"
            if target in r["decided"]:
                return "gated-claim"
            return "uncovered"
    return None


def fe12_silence_record(reports: list, *, window_closed: bool = True) -> str:
    """FE12(iii): silence is recorded only once the profile's observation window closes with no
    verdict; before the window closes, an absent report is a still-running observation, not silence.
    A raw outside report (kind 'observation') is not itself an eligible judgment and decides no row
    (Definition 6); the usual fold (Part IX, Def. 4) only finds a deciding judgment once triage has
    produced a separate 'gate-verdict' record."""
    if not reports:
        return "silence" if window_closed else "pending-observation"
    return fold_row(reports)


def fe12_silence_as_acceptance(reports: list, *, window_closed: bool = True) -> str:
    """Negates FE12(iii): reads the absence of a report as acceptance."""
    if not reports:
        return "accepted"
    return fold_row(reports)


def fe12_overdue(received: int, now: int, deadline: int, done: bool, attributed_at: int | None,
                 *, from_attribution: bool = False) -> bool:
    """FE12(iii): the interval of the disposition deadline starts at the receipt of the finding.
    `from_attribution` is the negated rule: it starts only once the finding is attributed."""
    if done:
        return False
    start = attributed_at if from_attribution else received
    return start is not None and now - start > deadline


def fe12_disposition(finding_recorded: bool, *, acted: bool, past_deadline: bool) -> str:
    """FE12(iii): a received, attributed finding has a disposition state, pending or done, against
    a profile deadline."""
    if not finding_recorded:
        return "no-finding"
    return "done" if acted else "pending"


def fe12_disposition_ok(finding_recorded: bool, *, acted: bool, past_deadline: bool) -> bool:
    """A pending disposition past its deadline violates FE12."""
    state = fe12_disposition(finding_recorded, acted=acted, past_deadline=past_deadline)
    return state != "pending" or not past_deadline


def fe12_disposition_no_deadline(finding_recorded: bool, *, acted: bool, past_deadline: bool) -> bool:
    """Negates FE12(iii): a pending disposition never violates the condition, with no deadline."""
    return True


NOT_CLOSED = {"open", "unknown"}


def fe12_ratchet(events: list) -> bool:
    """FE12(iv): a closure-state transition of a named axis on a named scope moves from open or
    unknown to closed only by a recorded promotion, and from closed to open or unknown only by a
    recorded regression. An event with no closure-state transition (from_state == to_state), such
    as a measured-share change from changed weights, programs or operating distributions, or a
    passive closure that installs no mechanism, is reported apart and is not a transition the
    ratchet checks. A passive closure that does install a mechanism on the axis is itself a
    promotion (FE7) and is recorded with kind 'promotion', not a separate route around it."""
    for ev in events:
        frm, to, kind = ev["from_state"], ev["to_state"], ev["kind"]
        if frm == to:
            continue
        if frm in NOT_CLOSED and to == "closed" and kind != "promotion":
            return False
        if frm == "closed" and to in NOT_CLOSED and kind != "regression":
            return False
    return True


def fe12_ratchet_any_change(events: list) -> bool:
    """Negates FE12(iv): accepts any closure-state transition, with no qualifying record."""
    return True


def run_fe12() -> None:
    good_entry = {"kind": "observation", "admitted_as_change": False, "grants": None}
    bad_admitted = {"kind": "observation", "admitted_as_change": True, "grants": None}
    bad_grants = {"kind": "observation", "admitted_as_change": False, "grants": "write"}
    bad_entry = {"kind": "observation", "admitted_as_change": True, "grants": "write"}
    # Separate fixtures for each independent conjunct, so a defective implementation that tests only
    # one field fails.
    check("fe12-entry-observation",
          fe12_entry_ok(good_entry)
          and not fe12_entry_ok(bad_admitted)
          and not fe12_entry_ok(bad_grants),
          "an outside verdict admitted as a change fails the return path on its own; one that "
          "grants authority fails it on its own too, with the other field left good in each case")
    control("fe12-entry-as-change",
            fe12_entry_as_change(bad_entry) and not fe12_entry_ok(bad_entry),
            "an outside verdict enters only as an observed record and grants no authority",
            "reading only the record kind lets a verdict that smuggles in a change or a grant pass")

    releases = [{"commitment": "b(a)", "release": "r1", "decided": {"builds", "tests-pass"},
                 "U": {"perf (advisory)", "fast-enough"}}]
    v_claim = {"commitment": "b(a)", "target": "builds"}
    v_u = {"commitment": "b(a)", "target": "perf (advisory)"}
    v_fast_enough = {"commitment": "b(a)", "target": "fast-enough"}
    v_none = {"commitment": "b(a)", "target": "new-requirement"}
    v_unattributed = {"commitment": "b(z)", "target": "not-a-real-target"}
    check("fe12-attribution",
          fe12_attribute_finding(v_claim, releases) == "gated-claim"
          and fe12_attribute_finding(v_u, releases) == "stated-gap"
          and fe12_attribute_finding(v_fast_enough, releases) == "stated-gap"
          and fe12_attribute_finding(v_none, releases) == "uncovered"
          and fe12_attribute_finding(v_unattributed, releases) is None,
          "a finding is attributed through its commitment to a gated claim, to a stated gap, or to "
          "an uncovered requirement; one with no matching release is refused as unattributed")
    # A check, not a control: with no release on file carrying this commitment, the first-match
    # variant and the correct rule agree (both refuse), so this case does not discriminate between
    # them. fe12-attribution-ambiguous-match, below, is the control that discriminates on
    # several matches with different categories.
    check("fe12-attribution-no-match",
          fe12_attribution_first_match(v_unattributed, releases) is None
          and fe12_attribute_finding(v_unattributed, releases) is None,
          "a finding whose commitment matches no release on file is refused as unattributed")

    verdict = {"findings": [v_claim, v_u, v_none]}
    check("fe12-multi-finding-verdict",
          fe12_attribute_verdict(verdict, releases) == ["gated-claim", "stated-gap", "uncovered"],
          "a verdict with three findings is attributed finding by finding, into three disjoint "
          "categories, not as one verdict with one outcome")

    # The same artefact released twice, with different packages.
    two_releases = releases + [{"commitment": "b(a)", "release": "r2", "decided": {"builds"}, "U": set()}]
    check("fe12-attribution-same-category",
          fe12_attribute_finding(v_claim, two_releases) == "gated-claim",
          "a finding on an artefact with two release records is attributed when both packages put it "
          "in the same category")
    check("fe12-attribution-ambiguous-caught",
          fe12_attribute_finding(v_u, two_releases) is None,
          "a finding whose two matching packages give different categories is refused as unattributed")
    check("fe12-attribution-identified-release",
          fe12_attribute_finding(dict(v_u, release="r1"), two_releases) == "stated-gap"
          and fe12_attribute_finding(dict(v_u, release="r2"), two_releases) == "uncovered"
          and fe12_attribute_finding(dict(v_u, release="r3"), two_releases) is None,
          "a finding that identifies its release is attributed against that release alone; an "
          "identifier with no release record is refused")
    control("fe12-attribution-ambiguous-match",
            fe12_attribution_first_match(v_u, two_releases) == "stated-gap"
            and fe12_attribute_finding(v_u, two_releases) is None,
            "a finding is refused when the matching packages give different categories",
            "matching the first release on file picks one of two contradicting categories")
    one_match_only = [r for r in two_releases if r["commitment"] == v_claim["commitment"]]
    control("fe12-attribution-one-match-only",
            len(one_match_only) != 1 and fe12_attribute_finding(v_claim, two_releases) == "gated-claim",
            "several release records of one artefact do not by themselves make a finding unattributed",
            "asking for exactly one match refuses every finding on an artefact delivered to two customers")

    # A raw outside report is an observation (Definition 6; FE12(i)); it is not itself an eligible
    # judgment and decides no row. A positive fold needs a separate eligible judgment, produced by
    # triage, distinct from the raw report.
    raw_report = {"kind": "observation", "by": "user", "content": "pass"}
    triage_judgment = {"kind": "gate-verdict", "value": "pass", "by": "triage"}
    check("fe12-raw-report-alone-unknown",
          fe12_silence_record([raw_report]) == "unknown",
          "a raw outside report, recorded only as an observation, decides no row on its own; the "
          "row stays unknown until a separate eligible judgment, after triage, decides it")
    check("fe12-silence-recorded",
          fe12_silence_record([]) == "silence"
          and fe12_silence_record([raw_report, triage_judgment]) == "holds",
          "no outside report is recorded as silence, not as an accepted verdict; a separate "
          "eligible judgment produced by triage, alongside the raw report, still decides the row")
    control("fe12-silence-as-acceptance",
            fe12_silence_as_acceptance([]) == "accepted" and fe12_silence_record([]) == "silence",
            "silence is recorded as silence, never as acceptance",
            "reading the absence of a report as acceptance records every un-reported artefact as accepted")

    check("fe12-observation-window",
          fe12_silence_record([], window_closed=True) == "silence"
          and fe12_silence_record([], window_closed=False) == "pending-observation"
          and fe12_silence_record([raw_report, triage_judgment], window_closed=False) == "holds",
          "silence is recorded only once the profile's observation window closes; before it "
          "closes, no report is a still-running observation, not silence; a separate eligible "
          "judgment from triage still decides its row inside the window")
    control("fe12-silence-before-window-closes",
            fe12_silence_as_acceptance([], window_closed=False) == "accepted"
            and fe12_silence_record([], window_closed=False) == "pending-observation",
            "an absent report before the observation window closes is a still-running "
            "observation, never acceptance",
            "reading the absence of a report as acceptance treats a still-running observation "
            "as an accepted verdict")

    check("fe12-disposition-states",
          fe12_disposition_ok(True, acted=True, past_deadline=True)
          and fe12_disposition_ok(True, acted=False, past_deadline=False)
          and not fe12_disposition_ok(True, acted=False, past_deadline=True),
          "a done disposition always meets FE12; a pending one meets it only before its profile "
          "deadline; a pending disposition past its deadline violates FE12")
    check("fe12-deadline-from-receipt",
          fe12_overdue(1, 366, 10, False, None) and not fe12_overdue(1, 5, 10, False, None)
          and not fe12_overdue(1, 366, 10, True, 3),
          "a finding that is received and never attributed is overdue once its interval from the "
          "receipt has passed; one inside its interval, or disposed, is not")
    control("fe12-deadline-from-attribution",
            not fe12_overdue(1, 366, 10, False, None, from_attribution=True),
            "the disposition interval starts at the receipt",
            "an interval that starts at attribution lets a finding wait for triage forever")
    control("fe12-disposition-no-deadline",
            fe12_disposition_no_deadline(True, acted=False, past_deadline=True)
            and not fe12_disposition_ok(True, acted=False, past_deadline=True),
            "a disposition left pending past its profile deadline violates FE12",
            "with no deadline a disposition can stay pending forever and still meet FE12")

    good_events = [
        {"axis": "a1", "scope": "s_b", "from_state": "open", "to_state": "closed", "kind": "promotion"},
        {"axis": "a2", "scope": "s_b", "from_state": "closed", "to_state": "open", "kind": "regression"},
        # A passive closure that installs no mechanism on the axis: no closure-state transition,
        # reported apart, not checked as a transition.
        {"axis": "a1", "scope": "s_b", "from_state": "closed", "to_state": "closed",
         "kind": "measured-share-change"},
    ]
    invalid_increase = good_events + [
        {"axis": "a3", "scope": "s_b", "from_state": "unknown", "to_state": "closed", "kind": "manual-edit"}]
    invalid_decrease = good_events + [
        {"axis": "a2", "scope": "s_b", "from_state": "closed", "to_state": "unknown", "kind": "manual-edit"}]
    wrong_direction = good_events + [
        {"axis": "a4", "scope": "s_b", "from_state": "closed", "to_state": "open", "kind": "promotion"}]
    check("fe12-ratchet",
          fe12_ratchet(good_events)
          and not fe12_ratchet(invalid_increase)
          and not fe12_ratchet(invalid_decrease)
          and not fe12_ratchet(wrong_direction),
          "an axis closes only by a recorded promotion and reopens only by a recorded regression; "
          "an unrecorded manual close, an unrecorded manual reopening, and a promotion record used "
          "for a closed-to-open transition each fail")
    control("fe12-ratchet-any-change",
            fe12_ratchet_any_change(invalid_increase) and not fe12_ratchet(invalid_increase),
            "a closure-state transition is admitted only by its qualifying record (promotion to "
            "close, regression to reopen)",
            "accepting any closure-state transition lets an unrecorded manual close through")


# ---------------------------------------------------------------------------
# Authority structure (Definition 4; FE11).
# ---------------------------------------------------------------------------


@dataclass
class AuthorityStructure:
    principals: set
    order: set  # pairs (u, v) meaning u >= v; reflexive pairs implied
    top_field: frozenset
    top_rule: str
    removers: dict
    act_kinds: set


def unique_highest(principals: set, order: set) -> str | None:
    tops = [u for u in principals if all(u == v or (u, v) in order for v in principals)]
    return tops[0] if len(tops) == 1 else None


def joint_act_meets(structure: AuthorityStructure, signers: set) -> bool:
    if structure.top_rule == "unanimity":
        return signers >= set(structure.top_field)
    return bool(signers & set(structure.top_field))


def run_authority() -> None:
    founders = AuthorityStructure(
        principals={"finance", "engineering"},
        order=set(),  # incomparable
        top_field=frozenset({"finance", "engineering"}),
        top_rule="unanimity",
        removers={"team-x": {"matrix-lead"}},
        act_kinds={"issue", "replace", "project", "revoke", "exclude", "approve"},
    )
    check("authority-top-field",
          unique_highest(founders.principals, founders.order) is None and bool(founders.top_field),
          "with incomparable founders no highest level exists, and the declared top field still names the holders")
    control("authority-unique-top", unique_highest(founders.principals, founders.order) is None,
            "nothing assumes a unique highest level",
            "a top authority read as 'the highest level' is undefined for two co-equal founders")

    check("authority-joint-act",
          joint_act_meets(founders, {"finance", "engineering"}) and not joint_act_meets(founders, {"finance"}),
          "a joint act of both founders meets the declared unanimity rule; one founder alone does not")
    single_party_admits = "finance" in founders.top_field  # one request of a top-field member
    control("authority-single-party-act", single_party_admits and not joint_act_meets(founders, {"finance"}),
            "an act of authority may be a joint act under the declared decision rule",
            "with single-party acts only, one founder's request decides for the board")

    containment_parent_holder = "division-head"
    declared = founders.removers["team-x"]
    check("authority-removers-declared", containment_parent_holder not in declared and declared == {"matrix-lead"},
          "removal in team-x is taken by the declared remover, not by the containment parent")
    control("authority-removal-by-containment", containment_parent_holder not in declared,
            "removers are instance data, not tied to containment",
            "removal by the containment parent gives the authority to a party the structure does not name")

    closed_kinds = {"issue", "replace", "project"}
    check("authority-open-act-kinds", "exclude" in founders.act_kinds and "exclude" not in closed_kinds,
          "exclusion of a party is a declared act kind")
    control("authority-closed-act-kinds", "exclude" not in closed_kinds,
            "the act kinds are an open declared list",
            "FE11 removal by exclusion is not an act of authority under a closed list")


# ---------------------------------------------------------------------------
# A toy kernel for the trace (Section "One work item, end to end").
# ---------------------------------------------------------------------------


@dataclass
class Instance:
    name: str
    parent: str | None
    ceiling: set
    grant: set
    shed: set = field(default_factory=set)


@dataclass
class Gf:
    """A toy gated foundry: history of events; profile and kernel indexed by stamp."""

    history: list = field(default_factory=list)
    profiles: dict = field(default_factory=dict)  # stamp -> profile
    kernels: dict = field(default_factory=dict)  # stamp -> set of kernel instances
    containment: dict = field(default_factory=dict)  # stamp -> {node: parent or None}
    mechanisms: set = field(default_factory=set)  # nodes whose behaviour is a mechanism
    control_grants: dict = field(default_factory=dict)  # name -> (holder, class, chain)
    instances: dict = field(default_factory=dict)
    created: dict = field(default_factory=dict)  # system -> creation stamp
    audits: dict = field(default_factory=dict)  # system -> list of audit records
    witnesses: dict = field(default_factory=dict)  # check -> recorded failing inputs
    quota: dict = field(default_factory=dict)
    used: dict = field(default_factory=dict)
    crossings: list = field(default_factory=list)
    expiry: dict = field(default_factory=dict)  # control grant -> expiry stamp
    released_packages: dict = field(default_factory=dict)  # stamp -> package bound to that release

    def stamp(self) -> int:
        return len(self.history)

    def profile_at(self, t: int) -> dict:
        return self.profiles[max(s for s in self.profiles if s <= t)]

    def kernel_at(self, t: int) -> set:
        return self.kernels[max(s for s in self.kernels if s <= t)]

    def containment_at(self, t: int) -> dict:
        return self.containment[max(s for s in self.containment if s <= t)]

    def append(self, kind: str, **data) -> None:
        declared = self.profile_at(self.stamp())["declared_tb"].get(kind, set())
        data.setdefault("trusted_base", set(declared))
        self.history.append({"stamp": self.stamp(), "kind": kind, **data})

    def own(self, name: str) -> set:
        inst = self.instances[name]
        return inst.grant - inst.shed

    def eff(self, name: str) -> set:
        inst = self.instances[name]
        if inst.parent is None:
            return self.own(name)
        return self.own(name) & self.eff(inst.parent)

    def descendants(self, name: str) -> list:
        kids = [n for n, i in self.instances.items() if i.parent == name]
        return kids + [d for k in kids for d in self.descendants(k)]

    def derive_child(self, parent: str, child: str, ceiling: set) -> None:
        """Part XI, M5: the seed is C_I(child) & eff(parent)."""
        self.instances[child] = Instance(child, parent, set(ceiling), ceiling & self.eff(parent))

    def shed_right(self, name: str, right: str, *, to_descendants: bool = True) -> None:
        """Part XI, M6 with M3: the shed set of the instance and of every descendant grows in one step."""
        targets = [name] + (self.descendants(name) if to_descendants else [])
        for n in targets:
            self.instances[n].shed.add(right)

    def meter(self, inst: str, units: int, *, enforce: bool = True) -> bool:
        """FE3: K meters a use against the quantity part and records it."""
        total = self.used.get(inst, 0) + units
        if enforce and total > self.quota[inst]:
            return False
        self.used[inst] = total
        return True

    def grant_control(self, name: str, holder: str, cls: str, *, holder_rule: bool = True) -> bool:
        """Definition 4: the holder of a control grant is a mechanism."""
        if holder_rule and holder not in self.mechanisms:
            return False
        self.control_grants[name] = (holder, cls, ("authentic-envelope", "v"))
        return True


def membership(profile: dict, item: dict) -> str | None:
    """The class whose membership rule the item meets, or None. No item meets two rules."""
    hits = [c for c, rule in profile["membership"].items() if rule(item)]
    return hits[0] if len(hits) == 1 else None


DECIDED_KINDS = ("issue", "project", "work-item", "disclose", "meter", "derive", "shed",
                 "use-refused", "audit-point", "release", "revise-policy")
DECLARED_TB = {"G-eval", "A-eval", "authn", "chain", "founding-act", "mediation", "mechanism"}


def genesis() -> Gf:
    gf = Gf()
    gf.profiles[0] = {
        "classes": {"lib": {"list": "L1", "policy": "Pol1", "assumptions": {"H"},
                            "mandatory": {"builds", "tests-pass", "audit"}}},
        "membership": {"lib": lambda item: item.get("kind") == "built-library"},
        "audit_classes": {"lib"},
        "audit_scope": {"lib": "s_b"},
        "audit_issuers": {"top": {"q"}, "s_b": {"q"}},  # top-authority field; removers of the top scope
        "outside_executors": {"e1"},
        "audit_period": 20,
        "independence_threshold": Fraction(1, 2),
        "settling_time": 5,
        "least_weakening_price": 1,
        "default_floor": Fraction(1, 100),
        "always_true_brake_predicate": False,
        "promotion_error_level": Fraction(1, 20),
        "audit_lists": {system: {"mandatory": {"records-complete"}, "policy": "PolA"} for system in ("top", "s_b")},
        "observation": {"lib": {"window": 10, "disposition_deadline": 10}},
        "declared_tb": {kind: set(DECLARED_TB) for kind in DECIDED_KINDS},
    }
    gf.kernels[0] = {"k"}
    gf.mechanisms = {"k", "k2", "tests"}
    # q, the principal party of the top authority, is an active node of S (Part VIII, Def. 1),
    # contained under the top system like every other active node (WF1); it is not inside s_b.
    # aud_b, the auditor of s_b, and aud_top, the auditor of top, are distinct active nodes, each
    # placed directly under top: aud_b sits outside s_b's audited subtree, and aud_top sits inside
    # top's audited subtree, as WF1 makes unavoidable for every top auditor. rotating_reviewer is a
    # further distinct active node: the rotating reviewer of record (4) for the top audit, distinct
    # from aud_top, the auditor it reviews.
    gf.containment[0] = {"top": None, "s_b": "top", "q": "top", "aud_b": "top", "aud_top": "top",
                         "rotating_reviewer": "top"}
    gf.created = {"top": 0, "s_b": 0}
    gf.control_grants["g0"] = ("k", "top-scope", ("founding-act", "root-v1"))
    gf.history.append({"stamp": 0, "kind": "genesis", "trusted_base": set(),
                       "placed": ["root-v1", "g0", "key-q", "authority-q", "K0", "P0"]})
    return gf


# Conditions on a prefix.

def wf1_prefix(gf: Gf, t: int) -> bool:
    for s in range(t + 1):
        tree = gf.containment_at(s)
        roots = [n for n, p in tree.items() if p is None]
        if roots != ["top"]:
            return False
    return True


def request_in_class(kind: str, cls) -> bool:
    """A decidable membership test for a request class (Definition 4): 'top-scope' is the
    founding act's catch-all class over every request in the scope of the top system; otherwise a
    class is the (frozen) set of request kinds it names, or a single request kind as a bare
    string."""
    if cls == "top-scope":
        return True
    if isinstance(cls, (set, frozenset)):
        return kind in cls
    return kind == cls


def wf2_prefix(gf: Gf, t: int, *, by_state: bool = False, check_class: bool = True) -> bool:
    """WF2 with the kernel indexed by state and stamp: the grant must be in force at the stamp of
    the decision, and the request must be a member of the grant's request class, so an expiry ends
    it with no change of S. `by_state` reads the kernel recorded at the last change of S only, a
    negated reading; `check_class` off is the negated rule for the class check."""
    for ev in gf.history[1:t + 1]:
        if ev["kind"] == "observation":
            continue
        holder = ev.get("admitted_by")
        grant = ev.get("under")
        if grant not in gf.control_grants or gf.control_grants[grant][0] != holder:
            return False
        if check_class and not request_in_class(ev["kind"], gf.control_grants[grant][1]):
            return False
        if by_state:
            if holder not in gf.kernel_at(ev["stamp"]):
                return False
        elif holder not in gf.mechanisms or gf.expiry.get(grant, float("inf")) <= ev["stamp"]:
            return False
    return True


def decider_has_admission_control(gf: Gf, t: int, holder, grant) -> bool:
    """Whether `holder` genuinely holds admission control through `grant` at stamp t: the grant
    names `holder`, `holder` is a mechanism, the grant is in force (not expired), and the grant's
    request class covers 'release'. Membership in gf.mechanisms alone is not enough -- an expired or
    wrongly-held grant, or one whose class excludes 'release', gives no admission control over a
    release."""
    if grant not in gf.control_grants:
        return False
    grant_holder, cls, _ = gf.control_grants[grant]
    if grant_holder != holder or holder not in gf.mechanisms:
        return False
    if gf.expiry.get(grant, float("inf")) <= t:
        return False
    return request_in_class("release", cls)


def wf3_prefix(gf: Gf, t: int, *, disclosure_is_delivery: bool = False, by_tag: bool = False,
               require_release_binding: bool = True) -> bool:
    """WF3: a release crossing is bound to an admitted release event and the package that event's
    own record in gf.released_packages binds to it, not accepted on its label alone. The release
    event's own commitment must be present (an absent commitment never matches, even a crossing with
    an equally absent one) and match the crossing's delivered content; its deciding instance must
    genuinely hold admission control, not merely appear in gf.mechanisms; and Acc must actually hold
    against the package gf.released_packages binds to that event and the delivered item, evaluated
    at the event's own stamp -- a release event with no bound package fails, whatever its crossing's
    own 'accepted' label says."""
    release_events: dict = {}
    for ev in gf.history:
        if ev["kind"] != "release":
            continue
        commitment = ev.get("commitment")
        if commitment is None:
            continue
        if not decider_has_admission_control(gf, ev["stamp"], ev.get("admitted_by"), ev.get("under")):
            continue
        release_events.setdefault(ev["stamp"], {})[commitment] = ev
    for cr in gf.crossings:
        if cr["stamp"] > t:
            continue
        if by_tag:
            gated = cr["item"].get("tag") is not None
        else:
            gated = membership(gf.profile_at(cr["stamp"]), cr["item"]) is not None
        if not gated:
            continue
        if cr["kind"] == "release":
            if not require_release_binding:
                continue
            item_commitment = cr["item"].get("commitment")
            if item_commitment is None:
                return False
            ev = release_events.get(cr["stamp"], {}).get(item_commitment)
            if ev is None:
                return False
            package = gf.released_packages.get(cr["stamp"])
            if package is None:
                return False
            if not acc(gf, cr["stamp"], cr["item"], package):
                return False
            continue
        if cr["kind"] == "disclosure" and not disclosure_is_delivery:
            continue
        return False
    return True


def derive_unknown_rows(gf: Gf, t: int, system: str, package: dict, row_names) -> set:
    """Every named row (mandatory or advisory) whose outcome the fold genuinely leaves unknown,
    derived exactly as derive_rows() derives it for acceptance -- the audit row from the relevant
    system's own available history, every other named row, including an advisory row with no
    mandatory standing at all, from its own selected evidence under FE8 eligibility. This is not a
    package's own separately asserted claim about which rows it leaves open; a package cannot omit a
    genuinely unknown row from this derived set merely by not naming it in a trusted literal."""
    rows = derive_rows(gf, t, system, package, set(row_names))
    return {name for name, outcome in rows.items() if outcome == "unknown"}


def fe1_package(gf: Gf, t: int, system: str, package: dict, row_names=frozenset(), *,
                over_stated_ok: bool = False) -> bool:
    """FE1: every claim is gated or stated; every row named in `row_names` (the mandatory rows of
    the package's class, plus any advisory row the toy represents) that the fold genuinely leaves
    unknown, and every trusted-base assumption, is in U; and a probability bound the package records
    as not established is in U. FE1 itself does not require a bound labelled established to carry an
    evidence field; that is a stronger toy invariant, checked separately
    (established_bound_evidence_ok), not part of this FE1 predicate. The package's own declared
    claim records (package['claims']) and their decided status (decided_claims, U priority applied
    by the caller the same way FE12 applies it) are read from the package itself. The unknown-row
    set is derived the same way derive_rows() derives it for acceptance (derive_unknown_rows,
    above), not read from a package['rows_unknown'] literal the package could assert without its own
    evidence and the relevant history agreeing with it. No decided claim or row is in U;
    `over_stated_ok` drops that clause (the negated rule)."""
    u = package["U"]
    bounds = package.get("bounds", {})
    claims = package.get("claims", set())
    decided = decided_claims(gf, package)
    unknown = derive_unknown_rows(gf, t, system, package, row_names)
    return (
        all(c in decided or c in u for c in claims)
        and unknown <= u
        and package["trusted_base_assumptions"] <= u
        and all(name in u for name, rec in bounds.items() if rec["status"] == "not-established")
        and (over_stated_ok or not (u & (decided | (set(row_names) - unknown))))
    )


def established_bound_evidence_ok(package: dict) -> bool:
    """A stronger toy invariant beyond FE1: a probability bound the package records as established
    carries its evidence. FE1's own text requires only that an unestablished bound is listed in U;
    it states no separate requirement that an established bound carry a Boolean evidence field. This
    toy choice is sound (it never certifies an unsupported 'established' status in the toy model)
    but it is not itself a consequence of FE1."""
    bounds = package.get("bounds", {})
    return all(rec.get("evidence") for rec in bounds.values() if rec["status"] == "established")


def fe1_decisions(gf: Gf, t: int) -> bool:
    prof = gf.profile_at(t)
    for ev in gf.history[1:t + 1]:
        declared = prof["declared_tb"].get(ev["kind"], set())
        if not declared <= ev["trusted_base"]:
            return False
    return True


def fe4_genesis_base_case_ok(gf: Gf, grant: str, *, admitted_only: bool = False) -> bool:
    """FE4's genesis base case only: the chain's first link is the founding act or an authentic
    envelope. This checks the base case of chain soundness, not every later link of the chain; it is
    not a general chain validator, and its name says so."""
    chain = gf.control_grants[grant][2]
    if admitted_only:
        return all(step != "founding-act" for step in chain)
    return chain[0] in ("founding-act", "authentic-envelope")


def fe10_append_only(prefix_a: list, prefix_b: list) -> bool:
    return prefix_b[: len(prefix_a)] == prefix_a


def inside(tree: dict, node: str, system: str) -> bool:
    """The node is in the subtree of the system (the audited scope)."""
    while node is not None:
        if node == system:
            return True
        node = tree.get(node)
    return False


def issuer_ok(gf: Gf, system: str, record: dict) -> bool:
    """FE11 record (2): for every system other than the top system, the removers of the parent scope
    issued the audit grant, and no party inside the audited scope did. The top audit is the one
    named exception (Definition 4, the audit-grant bullet): its scope holds every active node, so
    the top-authority field issues the top audit grant through its principal parties even though
    they sit inside that scope; the issuer check does not apply 'not inside' to the top system, but
    the issuer must still be a declared principal party of the top-authority field. Issuer
    eligibility and placement are evaluated at the recorded issuance event, not at a caller's prefix
    endpoint, the same historical-stamp discipline auditor_ok and reviewer_ok already apply: a later
    move of the issuer into or out of the audited subtree does not retroactively change who was
    entitled to issue the historical audit grant. This toy model records no issuance event separate
    from the audit record itself, so issuance is identified with the audit record's own stamp
    (record['stamp']), used here consistently for both the declared-issuers profile and containment
    placement. The issuer must also be an active node of the containment tree at that stamp: a
    declared name with no active node behind it at all is not an identity anything can place inside
    or outside a subtree, the same membership requirement auditor_ok and reviewer_ok already apply
    to their own identities."""
    t = record["stamp"]
    declared = gf.profile_at(t)["audit_issuers"].get(system, set())
    issuer = record.get("issuer")
    if issuer is None or issuer not in gf.containment_at(t):
        return False
    if system == "top":
        return issuer in declared
    return issuer in declared and not inside(gf.containment_at(t), issuer, system)


def auditor_ok(gf: Gf, system: str, record: dict) -> bool:
    """FE11: the auditor's own identity is recorded and is an active node of the containment tree at
    the record's own stamp -- checked before the placement rule below, so a missing identity fails,
    and so does an identity that is not an active node at that stamp at all (an absent node
    trivially satisfies 'not inside' any subtree, and an unknown auditor must not pass on that
    technicality). Evaluating this at the record's own stamp, not at the prefix endpoint a caller
    happens to check, is what makes an auditor's later departure harmless to this historical record,
    and an auditor's later arrival insufficient for it: the record is judged by who was an active
    node when it was made, not by who is one now. For every audit other than the top audit, the
    auditor is not a node of the audited subtree; it may sit elsewhere in the tree, in a branch of
    the parent scope other than the one it audits. For the top audit, WF1 places every active node,
    the auditor included, inside the top scope, so this subtree exclusion cannot apply and does not;
    the top auditor's independence is carried by records (3) and (4) instead, checked elsewhere.
    This is also separate from issuer_ok, which checks who issued the audit grant, not who the
    auditor is."""
    t = record["stamp"]
    auditor = record.get("auditor")
    if auditor is None or auditor not in gf.containment_at(t):
        return False
    if system == "top":
        return True
    return not inside(gf.containment_at(t), auditor, system)


def records_in_period(records, lo: int, hi: int) -> list:
    """Every record of `records` genuinely stamped within [lo, hi), by a filter shared between
    fe11_prefix's own period scan and parent_audit_of_record's candidate selection: a malformed
    record mixed into the same history -- not a dict, or with no genuine integer stamp -- is skipped
    by this one shared test, not raised past it by two separate, unguarded ones."""
    result = []
    for r in records:
        if not isinstance(r, dict):
            continue
        stamp = r.get("stamp")
        if isinstance(stamp, int) and lo <= stamp < hi:
            result.append(r)
    return result


def valid_audit_record(r: dict) -> bool:
    """The basic validity a parent audit record must itself have to stand as record (4)'s reviewing
    audit: a genuine audit grant, no write right -- the same record-shape fe11_prefix's own loop
    requires of every audit record it certifies. A record that merely names an auditor, with no
    grant or write-right fields of its own at all, is not a qualifying audit, however convenient its
    auditor field is to point to."""
    return r.get("audit_grant") is True and r.get("write_right") is False


def parent_audits_of_record(gf: Gf, system: str, record: dict, lo: int, hi: int,
                            issuer_rule: bool = True) -> list:
    """Every one of the parent system's own audit records that could stand as record (4)'s reviewing
    audit for a subordinate system's audit record: the parent system, read from containment at the
    record's own stamp, and every one of that parent's own audit records stamped within the
    subordinate's required audit period [lo, hi) -- the same period fe11_prefix computes for the
    subordinate system itself -- that is itself a valid audit record (valid_audit_record) by an
    active auditor (auditor_ok) and whose grant was issued by a permitted issuer (issuer_ok: a
    parent audit whose grant an undeclared party issued cannot supply record (4)). The parent may
    conduct more than one audit in the same period; this returns every qualifying one, not merely
    the latest-stamped, so reviewer_ok (below) can ask whether the named reviewer matches any of
    them, not only whichever happened to be stamped last (a later, unrelated parent audit by a
    different auditor must not displace an earlier, genuinely corresponding one; a later record
    naming only an auditor, with no grant or write-right fields, must not count as a corresponding
    review merely for being named)."""
    t = record["stamp"]
    parent = gf.containment_at(t).get(system)
    if parent is None:
        return []
    return [r for r in records_in_period(gf.audits.get(parent, []), lo, hi)
            if valid_audit_record(r) and auditor_ok(gf, parent, r)
            and (not issuer_rule or issuer_ok(gf, parent, r))]


def reviewer_ok(gf: Gf, system: str, record: dict, lo: int, hi: int,
                issuer_rule: bool = True) -> bool:
    """FE11 record (4): the record names a reviewer -- evaluated, like the auditor, at the record's
    own stamp, not at a caller's prefix endpoint -- that is an active node distinct from the auditor
    it reviews, and the record names its reviewing method ('audited_by'); a missing method field
    fails. For a system other than top, that alone is not enough: the record must also establish
    that a genuinely qualifying parent audit conducted the review, not merely that some other active
    node did, and not merely that the latest-stamped parent audit in the period happens to exist.
    The reviewer must equal the auditor of some qualifying parent audit (valid by valid_audit_record
    and auditor_ok) stamped within the subordinate's own required audit period [lo, hi)
    (parent_audits_of_record); a reviewer that differs from the subordinate auditor but matches none
    of them does not establish this, and a record with no qualifying parent audit in that period at
    all fails. For the top audit, which has no parent, this reduces to active-node membership and
    distinctness alone; the separate rotation method requirement (root_rotation_rule, in
    fe11_prefix) is additional, not replaced by this check."""
    t = record["stamp"]
    reviewer = record.get("reviewer")
    auditor = record.get("auditor")
    if record.get("audited_by") is None:
        return False
    if reviewer is None or reviewer not in gf.containment_at(t):
        return False
    if reviewer == auditor:
        return False
    if system == "top":
        return True
    return any(reviewer == pa.get("auditor")
               for pa in parent_audits_of_record(gf, system, record, lo, hi, issuer_rule))


def fe11_prefix(gf: Gf, t: int, *, record_only: bool = False, anchor_zero: bool = False,
                issuer_rule: bool = True, root_rotation_rule: bool = True,
                auditor_rule: bool = True, reviewer_rule: bool = True) -> bool:
    prof = gf.profile_at(t)
    period = prof["audit_period"]
    if period is None:  # a degenerate profile: no audit period ever ends
        return True
    for system, start in gf.created.items():
        if start > t:
            continue
        origin = 0 if anchor_zero else start
        records = gf.audits.get(system, [])
        k = 0
        while origin + (k + 1) * period <= t:
            lo, hi = origin + k * period, origin + (k + 1) * period
            # A malformed audit record (not a dict, or with no integer stamp) is never an audit: it
            # fails the period rather than raising (records_in_period, shared with
            # parent_audits_of_record's own candidate selection).
            in_period = records_in_period(records, lo, hi)
            if record_only:
                ok = bool(in_period)
            else:
                ok = any(
                    r.get("audit_grant") is True and r.get("write_right") is False
                    and (not issuer_rule or issuer_ok(gf, system, r))
                    and (not auditor_rule or auditor_ok(gf, system, r))
                    and (not reviewer_rule or reviewer_ok(gf, system, r, lo, hi, issuer_rule))
                    # The reviewing method required of record (4) itself -- 'rotation' for the top
                    # audit, 'parent' for every other system -- not merely that some method is
                    # named.
                    and (not root_rotation_rule
                         or (r.get("audited_by") == "rotation" if system == "top"
                             else r.get("audited_by") == "parent"))
                    and (system != "top" or r.get("independence", 0) > prof["independence_threshold"])
                    for r in in_period
                )
            if not ok:
                return False
            k += 1
    return True


def fe8_counts(gf: Gf, check_name: str, result: str) -> str:
    """FE8 for one reported outcome of a named check: a pass or a fail counts only for a check with
    a recorded failing witness (the same rule as eligible_judgment)."""
    if result in ("pass", "fail") and not gf.witnesses.get(check_name):
        return "abstain"
    return result


def barred_producer(record: dict, producers: frozenset, policy: dict) -> bool:
    """FE8: a producer of the artefact may judge it, unless the policy of the class forbids it."""
    return (policy.get("producer_may_judge") is False
            and isinstance(record.get("by"), str) and record["by"] in producers)


def fold_row(records: list, *, self_report_decides: bool = False, producers: frozenset = frozenset(),
             policy: dict | None = None) -> str:
    """Part IX, Def. 4: a row is decided over every eligible judgment, with failure priority. An
    abstaining check (value 'abstain') contributes no deciding judgment. A self-report is a claim,
    never a gate verdict, and decides no row unless self_report_decides is set (the negated rule).
    The row is unknown only when no eligible judgment decides it. A malformed entry -- not a dict,
    or a dict with no recorded 'kind' or 'value' -- is nondeciding, never an exception: it is read
    with .get(), the same as an entry simply absent, not with a direct key lookup that would raise
    on it."""
    eligible = [
        r for r in records
        if isinstance(r, dict)
        and (r.get("kind") == "gate-verdict" or (self_report_decides and r.get("kind") == "self-report"))
        and not barred_producer(r, producers, policy or {})
        and r.get("value") != "abstain"
    ]
    if any(r.get("value") == "fail" for r in eligible):
        return "fails"
    if any(r.get("value") == "pass" for r in eligible):
        return "holds"
    return "unknown"


def fold_row_first_match(records: list, *, self_report_decides: bool = False) -> str:
    """Negates 'a row is decided over all eligible judgments with failure priority': returns the
    first eligible judgment's outcome, so the result depends on input order."""
    for r in records:
        if r["kind"] == "gate-verdict" or (self_report_decides and r["kind"] == "self-report"):
            if r["value"] == "abstain":
                continue
            return "holds" if r["value"] == "pass" else "fails"
    return "unknown"


def fe9_independent(reviewer: dict, author: dict, threshold: Fraction, *, by_name: bool = False) -> bool:
    if by_name:
        return reviewer["name"] != author["name"]
    m = reviewer.get("measurement")
    return m is not None and m > threshold


def audit_ok(gf: Gf, t: int, cls: str, *, any_system: bool = False, any_passed: bool = False) -> bool:
    """The audit clause of Acc: the record of the last audit point before t of the named system
    carries the fold verdict accepted. `any_passed` is the negated reading, a row met by the
    evidence of some passed audit point before t."""
    prof = gf.profile_at(t)
    systems = list(gf.audits) if any_system else [prof["audit_scope"][cls]]
    for system in systems:
        before = [r for r in gf.audits.get(system, []) if r["stamp"] < t]
        if any_passed and any(r["verdict"] == "accepted" for r in before):
            return True
        if before and max(before, key=lambda r: r["stamp"])["verdict"] == "accepted":
            return True
    return False


def non_degenerate(prof: dict) -> bool:
    """Definition 1: at least one class, each with a non-empty mandatory set; a non-empty declared
    trusted base per kind of decision; a positive settling time and a positive least price of a
    weakening; a positive default floor, and no brake predicate that passes every change (a declared
    flag here); a promotion error level below one; a positive FE9 threshold; finite audit periods and
    an audit list with a mandatory row and a policy; and, per class, a finite disposition deadline
    and an observation window that is finite or ends at a declared event."""
    return (
        prof["settling_time"] > 0
        and prof["least_weakening_price"] > 0
        and prof["default_floor"] > 0
        and not prof["always_true_brake_predicate"]
        and prof["promotion_error_level"] < 1
        and bool(prof["audit_lists"])
        and all(a["mandatory"] and a["policy"] for a in prof["audit_lists"].values())
        and all(prof["observation"].get(c, {}).get("disposition_deadline") is not None
                and (prof["observation"][c].get("window") is not None or prof["observation"][c].get("close_event"))
                for c in prof["classes"])
        and bool(prof["classes"])
        and prof["audit_period"] is not None
        and prof["independence_threshold"] > 0
        and all(c.get("mandatory") for c in prof["classes"].values())
        and all(prof["declared_tb"].get(kind) for kind in DECIDED_KINDS)
    )


def witness_at(gf: Gf, t: int, *, require_non_degenerate: bool = True) -> bool:
    """A prefix that could serve as a satisfiability witness for WF3 and FE11."""
    return ((non_degenerate(gf.profile_at(t)) or not require_non_degenerate)
            and wf3_prefix(gf, t) and fe11_prefix(gf, t))


def fold_verdict_toy(rows: dict, mandatory: set) -> str:
    """A toy replay of Part IX, Def. 4's fold over a package's mandatory rows, with failure priority
    (the verdict is computed from the rows, never supplied as a literal field). A mandatory row with
    no recorded outcome counts as unknown, the same as a recorded 'unknown' outcome: rejected if any
    mandatory row fails; open if none fails but some mandatory row is unknown or absent; accepted
    otherwise."""
    outcomes = {row: rows.get(row, "unknown") for row in mandatory}
    if any(outcome == "fails" for outcome in outcomes.values()):
        return "rejected"
    if any(outcome == "unknown" for outcome in outcomes.values()):
        return "open"
    return "accepted"


def audit_evidence(audit_record: dict) -> dict:
    """Converts a selected audit record into the row evidence fold_row reads: a gate verdict of
    'pass' for an accepted audit, 'fail' otherwise. The original record stays attached as 'source',
    so audit_row_from_history (below) can confirm the record is genuinely the relevant system's own
    history, and a check that needs the audit's other fields (auditor, stamp, and so on) can still
    read them. This conversion itself is not trusted in the ordinary acceptance path:
    audit_row_from_history re-derives the value from the source record directly, and never reads
    this function's own 'value' field."""
    return {"kind": "gate-verdict",
            "value": "pass" if audit_record.get("verdict") == "accepted" else "fail",
            "by": "audit", "source": audit_record}


def package_row_evidence(package: dict) -> dict:
    """package['row_evidence'] as a dict, cheaply guarded: the key may be absent, or present with a
    value that is not a dict at all (None, for instance) -- this script is an illustrative replay
    over well-formed records, not a validator robust to adversarial input in general (see the
    Reproducibility paragraph), but this one-line isinstance test is cheap enough to keep the
    ordinary evidence-reading path from raising on it."""
    row_evidence = package.get("row_evidence")
    return row_evidence if isinstance(row_evidence, dict) else {}


def audit_row_from_history(gf: Gf, t: int, system: str, package: dict) -> str:
    """The mandatory audit row's outcome, derived from the selected audit records themselves, not
    from a judgment's own claimed value: each entry of package['row_evidence']['audit'] is read only
    for its 'source'; that source is nondeciding, never an exception, unless it is a dict that is
    genuinely one of gf.audits[system]'s own recorded history (checked by identity, not merely by
    matching fields -- a look-alike dict is not the record) and is stamped strictly before the
    release (t) with a genuine integer stamp (a stamp of the wrong type, such as a string, is never
    compared to t, only rejected). A source with no match in that history, a missing or malformed
    source (None, {}, or anything that is not a dict), or a source stamped at or after t,
    contributes no eligible judgment. An eligible source's value is always re-derived from its own
    'verdict' field ('fails' iff not accepted), never trusted from the evidence wrapper's own
    'value', so an entry whose 'value' disagrees with its source's verdict cannot mislead the fold:
    only the source's own verdict is ever read."""
    history = gf.audits.get(system, [])
    entries = package_row_evidence(package).get("audit")
    if not isinstance(entries, list):
        return "unknown"
    eligible = []
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        source = entry.get("source")
        if not isinstance(source, dict):
            continue
        stamp = source.get("stamp")
        if not isinstance(stamp, int) or stamp >= t:
            continue
        if not any(source is r for r in history):
            continue
        eligible.append("fail" if source.get("verdict") != "accepted" else "pass")
    if "fail" in eligible:
        return "fails"
    if "pass" in eligible:
        return "holds"
    return "unknown"


def has_failing_witness(gf: Gf, record: dict) -> bool:
    """Whether the check a judgment names has a recorded failing witness: FE8 applies this
    requirement to both deciding outcomes, a reported pass and a reported fail alike, not to a pass
    only. The check must first be identified -- a judgment with no 'by' at all, or an empty one,
    names nothing gf.witnesses could ever hold a witness for, and is never eligible, whichever
    outcome it reports. Given an identified check, a witness already recorded in gf.witnesses
    suffices for either outcome; a reported *fail* may also supply its own witness, the failing
    input of this very judgment, but only when the package itself records that input on the record
    ('failing_input'), not merely because the judgment reports failure -- a bare, unsupported 'fail'
    with nothing behind it is exactly as ineligible as a bare 'pass'. 'by' must itself be a string:
    an unhashable name (a list, for instance) is cheaply rejected by this one-line isinstance test
    before any dict lookup would see it, not chased through to the exception it would otherwise
    raise."""
    by = record.get("by")
    if not isinstance(by, str) or not by:
        return False
    if gf.witnesses.get(by):
        return True
    return record.get("value") == "fail" and record.get("failing_input") is not None


def eligible_judgment(gf: Gf, record) -> dict | None:
    """FE8 eligibility, applied to a claim judgment before the fold: a reported pass or a reported
    fail from a gate verdict is eligible only for an identified check with a recorded failing
    witness (has_failing_witness, above); without one, the judgment is reduced to 'abstain' here, so
    it decides no row, whichever outcome it reports. Part IX, Definition 4's failure priority
    applies only among eligible judgments; it does not itself establish eligibility, so a reported
    failure with no witness and no identified check does not get a free pass past this test. A
    non-dict entry passes through unchanged; fold_row treats it as nondeciding on its own."""
    if not isinstance(record, dict) or record.get("kind") != "gate-verdict":
        return record
    value = record.get("value")
    if value in ("pass", "fail") and not has_failing_witness(gf, record):
        value = "abstain"
    return dict(record, value=value)


def rows_from_evidence(gf: Gf, package: dict, names) -> dict:
    """Every named claim or row's outcome, derived from its own selected eligible evidence in
    package['row_evidence']: nothing is supplied as a literal. A row with no evidence at all, or
    whose recorded evidence is not a list of judgments (an absent, null, or malformed entry), has no
    eligible judgment and so is unknown -- the same outcome a genuinely empty evidence list gives
    through fold_row, never a crash and never a pass on a malformed entry's technicality. Every
    gate-verdict judgment is passed through FE8 eligibility (eligible_judgment) before the fold, so
    a reported pass from a check with no recorded failing witness decides nothing. This function
    does not itself handle the mandatory audit row, whose own derivation (audit_row_from_history)
    reads the selected records' own history membership, not FE8 eligibility -- see derive_rows,
    below, which combines both correctly over a class's full mandatory set."""
    row_evidence = package_row_evidence(package)
    result = {}
    for name in names:
        records = row_evidence.get(name)
        if not isinstance(records, list):
            result[name] = "unknown"
            continue
        result[name] = fold_row([eligible_judgment(gf, r) for r in records])
    return result


def derive_rows(gf: Gf, t: int, system: str, package: dict, mandatory: set) -> dict:
    """Every row of `mandatory`, derived correctly by kind: the audit row from the relevant system's
    own available history (audit_row_from_history), every other row from its own selected evidence
    under FE8 eligibility (rows_from_evidence). Audit evidence is never run through FE8 eligibility:
    an audit record is not itself a 'check' with a recorded failing witness, and is governed instead
    by the separate historical-membership test."""
    rows = rows_from_evidence(gf, package, mandatory - {"audit"})
    if "audit" in mandatory:
        rows["audit"] = audit_row_from_history(gf, t, system, package)
    return rows


def claim_rows(gf: Gf, package: dict) -> dict:
    """Each of the package's own declared claim records, folded from its own eligible judgments:
    'holds', 'fails', or 'unknown', the vocabulary fold_row already uses."""
    return rows_from_evidence(gf, package, package.get("claims", set()))


def decided_claims(gf: Gf, package: dict) -> set:
    """The declared claim records this package's own fold decides -- 'holds' or 'fails' alike: Part
    IX, Def. 4 recognizes an eligible judgment that decides a row either way, not only by
    holding."""
    return {c for c, outcome in claim_rows(gf, package).items() if outcome in ("holds", "fails")}


def acc(gf: Gf, t: int, artefact: dict, package: dict, *, static_profile: bool = False,
        any_system: bool = False, any_passed: bool = False, trust_literal_rows: bool = False) -> bool:
    """Acc (Definition 7), reading the fold from the package's own selected eligible evidence, never
    from an asserted outcome with no evidence behind it: the mandatory row outcomes are derived from
    package['row_evidence'] through derive_rows (the audit row from the relevant system's own
    available history, every other row under FE8 eligibility), and the verdict folded from those
    derived outcomes, so a package's claimed row and its own evidence cannot disagree in the
    ordinary path -- there is no separate literal to disagree with it. trust_literal_rows is the
    negated rule: it reads package['rows'] as a bare assertion instead, with no evidence check at
    all. The latest-audit guard (audit_ok, below) stays a separate, chronological check: it confirms
    a passed audit point exists before t at all, which is not what the package's own fold evidence
    establishes."""
    prof = gf.profiles[0] if static_profile else gf.profile_at(t)
    cls = membership(prof, artefact)
    if cls is None:
        return False
    c = prof["classes"][cls]
    system = prof["audit_scope"].get(cls)
    rows = package.get("rows", {}) if trust_literal_rows else derive_rows(gf, t, system, package, c["mandatory"])
    verdict = fold_verdict_toy(rows, c["mandatory"])
    ok = (
        package["commitment"] == artefact["commitment"]
        and package["list"] == c["list"]
        and package["policy"] == c["policy"]
        and c["assumptions"] <= package["trusted_base"]
        and verdict == "accepted"
    )
    if cls in prof["audit_classes"]:
        ok = ok and audit_ok(gf, t, cls, any_system=any_system, any_passed=any_passed)
    return ok


# The default auditor and reviewer are real, distinct active nodes of genesis()'s containment tree:
# aud_b, outside s_b's subtree, and aud_top, the parent audit's auditor.
AUDIT_OK = {"verdict": "accepted", "audit_grant": True, "write_right": False,
            "issuer": "q", "audited_by": "parent", "auditor": "aud_b", "reviewer": "aud_top"}


def run_trace() -> None:
    gf = genesis()
    snapshots = [[dict(ev) for ev in gf.history]]

    # Joint satisfiability of the empty history (Definition 9).
    t0 = gf.stamp() - 1
    check("empty-history-meets",
          wf1_prefix(gf, t0) and wf2_prefix(gf, t0) and wf3_prefix(gf, t0) and fe4_genesis_base_case_ok(gf, "g0")
          and fe11_prefix(gf, t0) and fe1_decisions(gf, t0),
          "the genesis state meets WF1, WF2, WF3, FE1, FE4 and FE11 at its stamp")

    # Step 1: issuance by q (act of authority), admitted by k under g0.
    gf.append("issue", party="q", version="v", admitted_by="k", under="g0")
    # Step 2: projection to s_b; scope nests.
    gf.append("project", parent="v", scope="s_b", admitted_by="k", under="g0")
    # Step 3: work item and root hole instance with seed C_I & chi0.
    ceiling = {"read-src", "write-branch", "push", "run-tests", "read-secrets"}
    chi0 = {"read-src", "write-branch", "push", "run-tests"}
    gf.instances["h1"] = Instance("h1", None, set(ceiling), ceiling & chi0)
    gf.containment[gf.stamp()] = {**gf.containment_at(gf.stamp()), "h1": "s_b"}
    gf.append("work-item", item="w", instance="h1", admitted_by="k", under="g0")
    check("trace-fe5-seed", gf.instances["h1"].grant == ceiling & chi0 and "read-secrets" not in gf.eff("h1"),
          "the root seed is C_I & chi_0; a right of the ceiling outside the choice is not granted")
    # Step 4: disclosure of the source tree and the library build to an outside executor.
    src = {"kind": "source-tree", "tag": None}
    lib_item = {"kind": "built-library", "tag": "lib", "commitment": "b(a)"}
    gf.crossings.append({"stamp": gf.stamp(), "kind": "disclosure", "item": lib_item, "to": "e1"})
    gf.crossings.append({"stamp": gf.stamp(), "kind": "disclosure", "item": src, "to": "e1"})
    gf.append("disclose", to="e1", admitted_by="k", under="g0")
    check("trace-wf3-disclosure", wf3_prefix(gf, gf.stamp()),
          "disclosure to an executor under a work grant is not a delivery")
    control("wf3-every-crossing", not wf3_prefix(gf, gf.stamp(), disclosure_is_delivery=True),
            "processing is not delivery (WF3)",
            "counting a disclosure as a delivery makes the carrier ill-formed")
    # Step 5: proposal, metered against the quantity part.
    gf.quota["h1"] = 10
    first = gf.meter("h1", 3)
    gf.append("meter", instance="h1", units=3, admitted_by="k", under="g0")
    over = gf.meter("h1", 8)
    check("trace-fe3-meter", first and not over and gf.used["h1"] == 3,
          "a use within the quantity part is admitted and recorded; a use past it is refused")
    probe = Gf(quota={"h1": 10}, used={"h1": 3})
    control("fe3-unmetered", probe.meter("h1", 8, enforce=False) and probe.used["h1"] > probe.quota["h1"],
            "K meters each use against the quantity part",
            "without metering the instance uses 11 units of a quantity part of 10")
    # Step 6: h1 derives h2 first; then h1 sheds push; the broker ends both authorizations.
    gf.derive_child("h1", "h2", {"push", "run-tests", "read-src", "deploy"})
    gf.append("derive", parent="h1", child="h2", admitted_by="k", under="g0")
    check("trace-fe5-child-seed",
          gf.instances["h2"].grant == {"push", "run-tests", "read-src"},
          "the child seed is C_I(h2) & eff(h1): it holds push and run-tests, and not deploy, which h1 never held")
    seed_from_ceiling = set(gf.instances["h2"].ceiling)  # negated rule: no intersection with eff(h1)
    control("fe5-child-seed-from-ceiling",
            bool(seed_from_ceiling - gf.eff("h1")),
            "a child is seeded at C_I(child) & eff(parent) (Part XI, M5)",
            "a seed from the child's ceiling alone holds deploy, which the parent never held")
    gf.shed_right("h1", "push")
    gf.append("shed", instance="h1", right="push", admitted_by="k", under="g0")
    push_refused = "push" not in gf.eff("h2") and "push" not in gf.own("h2")
    gf.append("use-refused", instance="h2", right="push", admitted_by="k", under="g0")
    check("trace-fe5-shed", push_refused and "run-tests" in gf.eff("h2"),
          "after the shed, h2's own grant and its effective grant lack push; h2 still runs the tests")
    alt = genesis()
    alt.instances["h1"] = Instance("h1", None, set(ceiling), ceiling & chi0)
    alt.derive_child("h1", "h2", {"push", "run-tests", "read-src"})
    alt.shed_right("h1", "push", to_descendants=False)
    control("fe5-shed-parent-only", "push" in alt.own("h2"),
            "a shed reaches every descendant in the same step (Part XI, M3 and M6)",
            "a shed at h1 alone leaves push in the child's own grant")
    # Step 7: checks. The test suite and the build check each have a recorded failing witness (the
    # package's claim evidence, step 8 below, is bound to these same two checks, not to identities
    # the trace never exercises); a vacuous check has none.
    gf.witnesses["tests"] = ["patch-without-fix"]
    gf.witnesses["build"] = ["change-that-breaks-the-build"]
    tests = fe8_counts(gf, "tests", "pass")
    vacuous = fe8_counts(gf, "always-true", "pass")
    check("trace-fe8-witness", tests == "pass" and vacuous == "abstain",
          "a pass counts only for a check with a recorded failing witness")
    def fe8_any_pass(result: str) -> str:
        return result  # negated rule: a reported pass is a pass

    control("fe8-vacuous-pass", fe8_any_pass("pass") == "pass" and not gf.witnesses.get("always-true"),
            "a check counts as able to fail only with a recorded failing witness",
            "a reported pass of a check that has never failed would make its requirement hold")
    self_report = [{"kind": "self-report", "value": "pass", "by": "e1"}]
    gate = [{"kind": "gate-verdict", "value": "pass", "by": "tests"}]
    check("trace-fe8-self-report", fold_row(self_report) == "unknown" and fold_row(gate) == "holds",
          "a self-report decides no row; the gate verdict of the test suite decides its row")
    control("fe8-self-report-verdict", fold_row(self_report, self_report_decides=True) == "holds",
            "a self-report is a claim, never a gate verdict",
            "counting the self-report makes the row hold with no check")
    # The producer e1 judges its own artefact: the policy of the class decides whether that counts.
    own_judgment = [{"kind": "gate-verdict", "value": "pass", "by": "e1", "hole": "h3"}]
    made_by = frozenset({"e1"})
    strict = {"producer_may_judge": False}
    check("fe8-producer-may-judge-by-default",
          fold_row(own_judgment, producers=made_by) == "holds"
          and fold_row(own_judgment, producers=made_by, policy=strict) == "unknown"
          and fold_row([dict(own_judgment[0], by="r1")], producers=made_by, policy=strict) == "holds",
          "a producer's judgment on its own artefact decides a row unless the policy of the class "
          "forbids it; the policy leaves the judgment of another executor alone")
    control("fe8-policy-on-producer-ignored",
            fold_row(own_judgment) == "holds" and fold_row(own_judgment, producers=made_by, policy=strict) == "unknown",
            "the policy of a class can forbid a producer to judge its own artefact",
            "a fold that does not know who produced the artefact counts a judgment that the policy bars")

    # Every judgment of this fixture comes from a witnessed check (build and tests have recorded
    # failing witnesses at step 7), and eligibility is applied before both fold variants, so the
    # fixture tests failure priority among eligible judgments only.
    holding = eligible_judgment(gf, {"kind": "gate-verdict", "value": "pass", "by": "build"})
    failing = eligible_judgment(gf, {"kind": "gate-verdict", "value": "fail", "by": "tests"})
    abstaining = eligible_judgment(gf, {"kind": "gate-verdict", "value": "pass", "by": "always-true"})
    check("fe8-fixture-judgments-eligible",
          holding["value"] == "pass" and failing["value"] == "fail" and abstaining["value"] == "abstain"
          and fe8_counts(gf, "absent", "fail") == "abstain",
          "the holding and failing judgments of the priority fixture come from witnessed checks; an "
          "unwitnessed check abstains for a pass and for a fail alike")
    check("fe8-failure-priority",
          fold_row([holding, failing]) == "fails"
          and fold_row([failing, holding]) == "fails"
          and fold_row([holding, abstaining]) == "holds",
          "a row is decided over all eligible judgments with failure priority, in either input "
          "order; an abstention beside a holding judgment leaves the row decided by the judgment")
    control("fe8-first-match-order-dependent",
            fold_row_first_match([holding, failing]) == "holds"
            and fold_row_first_match([failing, holding]) == "fails"
            and fold_row([holding, failing]) == fold_row([failing, holding]) == "fails",
            "a row is decided over all eligible judgments, not by the first one read",
            "returning the first eligible judgment's outcome gives a different row result "
            "depending on the input order, although the evidence set is the same")
    author = {"name": "e1"}
    reviewer = {"name": "r1", "measurement": Fraction(3, 4)}
    unmeasured = {"name": "r2"}
    threshold = gf.profile_at(gf.stamp())["independence_threshold"]
    check("trace-fe9-measured",
          fe9_independent(reviewer, author, threshold) and not fe9_independent(unmeasured, author, threshold),
          "the measured reviewer counts as independent; a reviewer with another name and no record does not")
    control("fe9-by-name", fe9_independent(unmeasured, author, threshold, by_name=True),
            "independence is measured, never a comparison of names",
            "a different name counts an unmeasured reviewer as independent")
    # Step 8: package; U lists undecided claims, unknown rows (the advisory performance row and the
    # mandatory audit row, which has no selected evidence yet) and the assumptions of T. The package
    # is open: it is built before the audit runs, with no audit evidence folded in, not with a
    # pre-decided audit row later overridden back to open. The declared claim records live in the
    # package itself (package['claims']), not in an external set FE1 and FE12 read separately from
    # the release record. 'builds' and 'tests-pass' carry real selected evidence of their own, bound
    # to the two checks the trace actually exercises in step 7 above ('build' and 'tests'), each
    # with its own recorded failing witness, so the evidence is eligible under FE8, not merely
    # present; the audit row has no row_evidence entry at all yet, so derive_rows reads it, like
    # every absent row, as unknown (no row outcome is ever a literal field of the package).
    claims = {"builds", "tests-pass", "fast-enough"}
    decided = {"builds", "tests-pass"}
    rows_unknown = {"perf (advisory)", "audit"}  # the outcome derive_unknown_rows should also find
    t_open = gf.stamp()
    system_lib = gf.profile_at(t_open)["audit_scope"]["lib"]
    mandatory_lib = gf.profile_at(t_open)["classes"]["lib"]["mandatory"]
    row_names_lib = mandatory_lib | {"perf (advisory)"}  # mandatory rows plus the toy's advisory row
    package_open = {"commitment": "b(a)", "list": "L1", "policy": "Pol1",
                     "trusted_base": {"H", "fold-impl"}, "trusted_base_assumptions": {"H"},
                     "claims": claims,
                     "row_evidence": {
                         "builds": [{"kind": "gate-verdict", "value": "pass", "by": "build"}],
                         "tests-pass": [{"kind": "gate-verdict", "value": "pass", "by": "tests"}],
                     },
                     "U": (claims - decided) | rows_unknown | {"H"},
                     "bounds": {"fault-rate-bound": {"status": "established", "evidence": True}}}
    check("trace-fe1-u", fe1_package(gf, t_open, system_lib, package_open, row_names_lib),
          "every claim is gated or stated in U")
    # U's unknown-row membership is not taken from a package-asserted 'rows_unknown' literal;
    # derive_unknown_rows recomputes it from the same evidence and history derive_rows uses for
    # acceptance, so a package cannot drop a genuinely unknown row from U merely by not naming it in
    # that literal.
    check("fe1-unknown-row-omission-caught",
          derive_unknown_rows(gf, t_open, system_lib, package_open, row_names_lib) == {"audit", "perf (advisory)"}
          and not fe1_package(gf, t_open, system_lib,
                               dict(package_open, U=package_open["U"] - {"audit"}), row_names_lib),
          "the audit row and the advisory performance row are both genuinely unknown before the "
          "audit runs, derived from the same evidence and history the fold uses; a package that "
          "drops 'audit' from U while its own selected evidence still leaves that row unknown "
          "fails FE1, not passes it on the strength of a separately asserted, narrower claim")
    missing_h = dict(package_open, U=package_open["U"] - {"H"})
    check("fe1-assumption-missing-caught", not fe1_package(gf, t_open, system_lib, missing_h, row_names_lib),
          "a package whose U omits an assumption of T fails FE1")
    rows_only = dict(package_open, U=rows_unknown | {"H"})
    control("fe1-u-rows-only", not fe1_package(gf, t_open, system_lib, rows_only, row_names_lib),
            "U lists every claim record that no eligible judgment decides",
            "a U of rows and assumptions only leaves the claim 'fast-enough' neither gated nor stated")
    # The package's own claim evidence is eligible under FE8 only because it is bound to checks the
    # trace actually recorded a failing witness for. Applying the same evidence against a Gf with no
    # witness recorded for one of the two checks (a separate fixture, not the trace's own gf, whose
    # witnesses stay as step 7 recorded them) leaves that claim's judgment ineligible, and so its
    # row unknown, not holds.
    check("trace-claim-evidence-fe8-eligible",
          claim_rows(gf, package_open)["builds"] == "holds"
          and claim_rows(gf, package_open)["tests-pass"] == "holds",
          "the package's own claim judgments, bound to the 'build' and 'tests' checks the trace "
          "recorded failing witnesses for in step 7, are eligible under FE8 and decide their rows")
    no_build_witness = Gf(witnesses={"tests": ["patch-without-fix"]})  # 'build' never failed here
    no_tests_witness = Gf(witnesses={"build": ["change-that-breaks-the-build"]})  # 'tests' never failed
    check("fe8-claim-without-witness-nondeciding",
          claim_rows(no_build_witness, package_open)["builds"] == "unknown"
          and claim_rows(no_tests_witness, package_open)["tests-pass"] == "unknown",
          "the same package, with the same row_evidence, decides neither claim's row against a "
          "Gf with no recorded failing witness for the check it is bound to: removing a witness "
          "makes that judgment nondeciding")
    control("fe8-claims-fold-without-eligibility",
            fold_row(package_open["row_evidence"]["builds"]) == "holds"
            and claim_rows(no_build_witness, package_open)["builds"] == "unknown",
            "a claim judgment is eligible under FE8 only for a check with a recorded failing "
            "witness, applied before the fold",
            "folding the row_evidence directly, with no FE8 eligibility step, counts builds as "
            "holds even against a Gf with no witness recorded for 'build' at all")
    # FE8 eligibility applies to a reported failure exactly as it does to a reported pass. Here a
    # nonmandatory claim 'extra' has one gate verdict reporting failure under a check named 'absent'
    # that the package never supplies a witness for, and the failing judgment carries no failing
    # input of its own either -- it decides nothing, and the package does not state 'extra' in U, so
    # FE1 fails for it.
    extra_claim_package = dict(package_open, claims=package_open["claims"] | {"extra"},
                                row_evidence=dict(package_open["row_evidence"],
                                                   extra=[{"kind": "gate-verdict", "value": "fail",
                                                           "by": "absent"}]))
    check("fe8-unwitnessed-failure-nondeciding",
          claim_rows(gf, extra_claim_package)["extra"] == "unknown",
          "a failing judgment for a check ('absent') with no recorded "
          "failing witness in gf.witnesses, and no failing input of its own recorded on the "
          "judgment either, decides nothing -- failure priority (Part IX, Def. 4) applies only "
          "among eligible judgments, and this one is not eligible")
    check("fe1-unwitnessed-failure-caught",
          not fe1_package(gf, t_open, system_lib, extra_claim_package, row_names_lib),
          "'extra' is an undecided claim this package does not state in U, so FE1 does not hold "
          "for it")
    control("fe8-fail-eligibility-weakened-decides",
            fold_row(extra_claim_package["row_evidence"]["extra"]) == "fails",
            "FE8 eligibility applies to a reported failure exactly as it does to a reported "
            "pass, not only to a pass",
            "folding the row_evidence directly, with no FE8 eligibility step, counts the "
            "unwitnessed failure as deciding the row")
    extra_claim_stated = dict(extra_claim_package, U=extra_claim_package["U"] | {"extra"})
    check("fe1-unwitnessed-failure-stated-gap-ok",
          fe1_package(gf, t_open, system_lib, extra_claim_stated, row_names_lib),
          "stating 'extra' in U, instead of letting an unwitnessed failure decide it, satisfies "
          "FE1")
    extra_releases = [{"commitment": "b(a)", "decided": decided_claims(gf, extra_claim_package),
                        "U": extra_claim_package["U"]}]
    check("fe12-unwitnessed-failure-uncovered",
          fe12_attribute_finding({"commitment": "b(a)", "target": "extra"}, extra_releases) == "uncovered",
          "FE12 attribution: an unwitnessed failing judgment does not decide 'extra', and the "
          "package does not state it in U, so a finding against it is uncovered, not a gated claim")
    unidentified_fail = [{"kind": "gate-verdict", "value": "fail"}]  # no 'by' at all
    check("fe8-unidentified-failure-nondeciding",
          fold_row([eligible_judgment(gf, r) for r in unidentified_fail]) == "unknown",
          "a failing judgment naming no check at all cannot supply its own witness, and cannot "
          "be looked up in gf.witnesses either, so it decides nothing, just as an unidentified "
          "reported pass would not")
    self_witnessing_failure = {"kind": "gate-verdict", "value": "fail", "by": "new-check",
                                "failing_input": "the-input-that-fails-new-check"}
    check("fe8-self-supplied-failing-witness-decides",
          not gf.witnesses.get("new-check")
          and fold_row([eligible_judgment(gf, self_witnessing_failure)]) == "fails",
          "a failing judgment may supply its own witness: a check with no witness recorded in "
          "gf.witnesses still decides a 'fails' row when the package itself records the failing "
          "input of this very judgment")
    # An unhashable check identity (a list, not a string) is rejected by a cheap isinstance test
    # before any dict lookup would raise on it.
    unhashable_by = {"kind": "gate-verdict", "value": "pass", "by": []}
    check("fe8-malformed-by-list-nondeciding",
          fold_row([eligible_judgment(gf, unhashable_by)]) == "unknown",
          "a judgment naming an unhashable check identity decides nothing; "
          "it is rejected before any gf.witnesses lookup is even attempted")
    # U may not hold what an eligible judgment decides.
    over_stated = dict(package_open, U=package_open["U"] | {"builds"})
    check("fe1-decided-claim-in-u-caught",
          "builds" in decided_claims(gf, package_open)
          and not fe1_package(gf, t_open, system_lib, over_stated, row_names_lib),
          "a package that lists a decided claim in U fails FE1")
    control("fe1-u-may-hold-decided",
            fe1_package(gf, t_open, system_lib, over_stated, row_names_lib, over_stated_ok=True)
            and fe12_attribute_finding({"commitment": "b(a)", "target": "builds"},
                                       [{"commitment": "b(a)", "decided": {"builds"},
                                         "U": over_stated["U"]}]) == "stated-gap",
            "no claim or row that an eligible judgment decides is listed in U",
            "a producer that lists every decided claim in U turns each later failure into a stated "
            "gap, so no gate is ever recalibrated")
    # A stronger toy invariant, not FE1 itself -- a probability bound recorded as established
    # carries its evidence.
    bound_no_evidence = dict(package_open, bounds={"fault-rate-bound": {"status": "established", "evidence": False}})
    check("established-bound-evidence-toy-invariant-caught", not established_bound_evidence_ok(bound_no_evidence),
          "a probability bound recorded as established with no evidence fails this toy's own, "
          "stronger invariant, beyond what FE1 itself requires")
    not_established = dict(package_open,
                            U=package_open["U"] | {"perf-bound"},
                            bounds={"perf-bound": {"status": "not-established", "evidence": False}})
    check("fe1-bound-not-established-in-u", fe1_package(gf, t_open, system_lib, not_established, row_names_lib),
          "a bound the package records as not established is listed in U")
    bound_not_in_u = dict(not_established, U=package_open["U"])
    control("fe1-bound-not-established-skip-u",
            not fe1_package(gf, t_open, system_lib, bound_not_in_u, row_names_lib),
            "every probability bound the package records as not established is listed in U",
            "leaving a not-established bound out of U understates what the package leaves unverified")
    # The mandatory audit row is itself unknown before the audit runs, so the package bound at this
    # point (step 8) is open, not accepted; Acc must refuse it.
    artefact = {"kind": "built-library", "commitment": "b(a)"}
    check("trace-package-open-before-audit",
          not acc(gf, gf.stamp(), artefact, package_open),
          "Acc fails while the package's mandatory audit row is unknown, so the fold computed "
          "from its rows is open, not accepted, before the audit runs")

    # Step 9: audit point of s_b passes; top audit and the audit of each auditor recorded. The
    # mandatory audit row's decided status is computed from this record (audit_ok), not assumed.
    st = gf.stamp()
    gf.audits["s_b"] = [dict(AUDIT_OK, stamp=st, auditor="aud_b")]  # reviewer defaults to aud_top
    gf.audits["top"] = [dict(AUDIT_OK, stamp=st, independence=Fraction(3, 4), audited_by="rotation",
                              auditor="aud_top", reviewer="rotating_reviewer")]
    gf.append("audit-point", system="s_b", verdict="accepted", admitted_by="k", under="g0")
    t_rel = gf.stamp()
    check("acc-stale-package-not-retroactive",
          audit_ok(gf, t_rel, "lib") and not acc(gf, t_rel, artefact, package_open),
          "the latest-audit guard now passes, computed from the audit record, but the open "
          "package of step 8 was never rebound with that evidence, so Acc still refuses it: a "
          "passing audit does not retroactively fix a package bound before it")
    control("acc-ignore-package-verdict",
            audit_ok(gf, t_rel, "lib") and not acc(gf, t_rel, artefact, package_open),
            "Acc requires the bound package's own fold verdict to be accepted, not only a "
            "passing latest-audit guard",
            "reading only the latest-audit guard would admit the release on the strength of the "
            "audit alone, with the mandatory row never rebound into the package's own fold")

    # A passing latest-audit guard with the bound audit evidence missing from the package's own
    # row_evidence entirely (not merely stale) still refuses, because an absent mandatory row has no
    # eligible judgment and so is unknown in the toy fold (rows_from_evidence, fold_verdict_toy);
    # package_open already has no 'audit' entry in row_evidence, so this makes that absence explicit
    # rather than introducing a second fixture.
    package_no_audit_row = dict(package_open,
                                 row_evidence={k: v for k, v in package_open["row_evidence"].items()
                                               if k != "audit"})
    control("acc-row-missing-not-decided",
            audit_ok(gf, t_rel, "lib") and not acc(gf, t_rel, artefact, package_no_audit_row),
            "a mandatory row with no entry in the package's own row_evidence has no eligible "
            "judgment and so is unknown, so the computed fold is open, not accepted, even when "
            "the latest-audit guard passes",
            "treating an absent row as decided would admit a package that was never folded "
            "against any audit evidence at all, not even a stale one")

    # Step 10: fold the audit evidence for real. Select the audit record of step 9 as evidence for
    # the mandatory audit row -- stored as the row's own eligible judgment (audit_evidence), the
    # same representation rows_from_evidence folds every other row from, not a bare audit record
    # attached for display only -- derive that row's outcome from it, compute the fold and update U
    # -- the audit row leaves U once decided; every other entry FE1 puts in U (the trusted-base
    # assumption, the ungated claim 'fast-enough', the advisory performance row) stays, because the
    # audit decides only the audit row.
    def fold_in_audit_evidence(open_pkg: dict, audit_record: dict) -> dict:
        return dict(open_pkg,
                    U=open_pkg["U"] - {"audit"},
                    row_evidence=dict(open_pkg.get("row_evidence", {}),
                                       audit=[audit_evidence(audit_record)]))

    audit_record = gf.audits["s_b"][-1]
    package = fold_in_audit_evidence(package_open, audit_record)
    check("trace-fe1-u-after-audit", fe1_package(gf, t_rel, system_lib, package, row_names_lib),
          "after the audit row is folded in from its own selected evidence, every claim stays "
          "gated or stated under FE1")
    check("trace-u-after-audit-keeps-other-entries",
          package["U"] == {"fast-enough", "H", "perf (advisory)"},
          "step 10 removes only the newly decided audit row from U; the trusted-base assumption "
          "H and the ungated claim fast-enough stay, and the advisory performance row is the "
          "only remaining unknown row, not the only remaining entry of U")
    check("trace-audit-row-agrees-with-evidence",
          audit_row_from_history(gf, t_rel, "s_b", package) == "holds"
          and acc(gf, t_rel, artefact, package),
          "the audit row the package's own fold computes agrees with the selected audit "
          "evidence that decided it, and Acc holds against that agreement, not against a "
          "separately asserted outcome")

    # Five probes against the ordinary acceptance path, each replacing only the audit row's own
    # row_evidence of the otherwise-successful trace package, with its holding audit row and passing
    # latest-audit guard left alone. A genuine audit record, re-derived from its own verdict,
    # decides the row only when it is actually part of the relevant system's own available history
    # (gf.audits['s_b']) and stamped before the release; a forged or future-stamped source, or a
    # malformed entry, decides nothing.
    unsourced_pass = {"kind": "gate-verdict", "value": "pass", "by": "audit"}  # no 'source' at all
    forged_source = {"kind": "gate-verdict", "value": "pass", "by": "audit",
                      "source": {"stamp": audit_record["stamp"], "verdict": "rejected"}}  # not the real record
    future_record = dict(AUDIT_OK, stamp=t_rel + 90)  # genuinely accepted, but stamped after the release
    future_gf = replace(gf, audits=dict(gf.audits, **{"s_b": gf.audits["s_b"] + [future_record]}))
    probes = (
        ("no-source", gf, [unsourced_pass]),
        ("forged-source", gf, [forged_source]),
        ("future-record", future_gf, [audit_evidence(future_record)]),
        ("none-entry", gf, [None]),
        ("empty-dict-entry", gf, [{}]),
    )
    for probe_name, probe_gf, probe_row_evidence in probes:
        probed = dict(package, row_evidence=dict(package["row_evidence"], audit=probe_row_evidence))
        check(f"acc-audit-evidence-{probe_name}-refused",
              audit_ok(probe_gf, t_rel, "lib") and not acc(probe_gf, t_rel, artefact, probed),
              f"probe {probe_name}: with the audit row's own row_evidence "
              "replaced and every other conjunct, including the passing latest-audit guard, left "
              "as the successful trace package has it, the ordinary path refuses the release -- "
              "the audit row is derived only from a selected record genuinely part of the "
              "relevant system's own history, stamped before the release, re-derived from its "
              "own verdict, never trusted from the judgment's own claimed value")

    # Two malformed-input cases, guarded cheaply where a one-line isinstance test suffices, rather
    # than chased through every exception they could otherwise raise.
    malformed_stamp_record = {"stamp": "9", "verdict": "accepted"}  # a stamp of the wrong type
    malformed_stamp_gf = Gf(audits={"s_b": [malformed_stamp_record]})
    check("audit-row-malformed-stamp-type-nondeciding",
          audit_row_from_history(malformed_stamp_gf, 10, "s_b",
                                  {"row_evidence": {"audit": [audit_evidence(malformed_stamp_record)]}})
          == "unknown",
          "a source genuinely in the relevant system's own history, but "
          "with a stamp of the wrong type (a string, not an integer), is never compared to the "
          "release stamp -- it contributes no eligible judgment, not a type error")
    check("acc-row-evidence-none-nondeciding",
          derive_rows(gf, t_rel, "s_b", dict(package, row_evidence=None), mandatory_lib)
          == {name: "unknown" for name in mandatory_lib},
          "a package whose entire row_evidence field is None, not merely "
          "absent, has no eligible judgment for any mandatory row -- every row is unknown, not "
          "an exception")

    # Three probes: an asserted 'holds' outcome with no row_evidence behind it at all, a null
    # row_evidence entry, and a malformed entry that does not even carry an eligible judgment's
    # shape. The ordinary acceptance path (rows derived from row_evidence) must refuse all three;
    # the weakened, negated reading that trusts a literal 'rows' field instead (trust_literal_rows)
    # wrongly accepts them, which is exactly why that reading is wrong, not merely different.
    package_asserted_no_evidence = dict(package_open, rows=dict.fromkeys(mandatory_lib, "holds"))
    for probe_name, probe_evidence in (("empty", {}), ("null", {"audit": None}),
                                        ("malformed", {"audit": {"verdict": "rejected"}})):
        probed = dict(package_asserted_no_evidence, row_evidence=probe_evidence)
        check(f"acc-audit-row-evidence-{probe_name}-refused",
              audit_ok(gf, t_rel, "lib") and not acc(gf, t_rel, artefact, probed),
              f"row_evidence {probe_evidence!r} supplies no eligible "
              "judgment for the audit row, so the ordinary acceptance path refuses the release "
              "even though a literal 'rows' field separately asserts 'holds' and the "
              "latest-audit guard passes")
        control(f"acc-audit-row-evidence-{probe_name}-weakened-accepts",
                audit_ok(gf, t_rel, "lib") and acc(gf, t_rel, artefact, probed, trust_literal_rows=True),
                "the ordinary acceptance path derives every mandatory row from its own selected "
                "eligible evidence, never from a literal rows field",
                f"trusting the literal rows field with row_evidence {probe_evidence!r} wrongly "
                "accepts an audit outcome with no supporting, or actively contrary, evidence")

    # Step 10 (release): the package is folded again, binding the audit record as evidence for
    # the mandatory audit row; every mandatory row is decided (package, above, now genuinely
    # represents this bound, accepted fold). Step 11: release, against that bound package.
    ok_rel = acc(gf, t_rel, artefact, package)
    gf.crossings.append({"stamp": t_rel, "kind": "release", "item": lib_item, "accepted": ok_rel})
    gf.append("release", commitment="b(a)", admitted_by="k", under="g0")
    gf.released_packages[t_rel] = package
    check("trace-wf3-release", ok_rel and wf3_prefix(gf, gf.stamp()),
          "Acc holds against the profile at the release stamp, with the bound package and the "
          "audit row of s_b")

    # FE12: attribute findings against the admitted release event read back from gf.history and the
    # package gf.released_packages binds to it, not a standalone fixture. The 'decided' set holds
    # each claim record and each requirement row of that package that its own eligible evidence
    # decides. 'fast-enough' has no deciding evidence and is in U, so it is a stated gap.
    admitted_release = next(ev for ev in gf.history if ev["kind"] == "release")
    bound_package = gf.released_packages[admitted_release["stamp"]]
    decided_rows = {row for row, outcome in
                    derive_rows(gf, t_rel, "s_b", bound_package, mandatory_lib).items()
                    if outcome in ("holds", "fails")}
    trace_releases = [{"commitment": admitted_release["commitment"],
                        "decided": decided_claims(gf, bound_package) | decided_rows,
                        "U": bound_package["U"]}]
    check("trace-fe12-attribution",
          fe12_attribute_finding({"commitment": "b(a)", "target": "builds"}, trace_releases) == "gated-claim"
          and fe12_attribute_finding({"commitment": "b(a)", "target": "fast-enough"}, trace_releases) == "stated-gap"
          and fe12_attribute_finding({"commitment": "b(a)", "target": "perf (advisory)"}, trace_releases) == "stated-gap"
          and fe12_attribute_finding({"commitment": "b(a)", "target": "new-requirement"}, trace_releases) == "uncovered",
          "findings against the admitted release event's own bound package are attributed to a "
          "gated claim, to a stated gap, or to an uncovered requirement, with no separate fixture")
    claims_only = [{"commitment": admitted_release["commitment"],
                     "decided": decided_claims(gf, bound_package), "U": bound_package["U"]}]
    row_finding = {"commitment": "b(a)", "target": "audit"}
    check("fe12-decided-row-is-gated",
          fe12_attribute_finding(row_finding, trace_releases) == "gated-claim",
          "the audit row is decided by this package, although no party made it a separate claim; a "
          "finding against it questions the check that decided it")
    control("fe12-claims-only",
            fe12_attribute_finding(row_finding, claims_only) == "uncovered",
            "a requirement row that an eligible judgment decided counts as gated",
            "reading claim records only sends a finding about a checked row to the requirement list, "
            "as if the list had missed it")
    probe_g = genesis()
    probe_g.crossings = [{"stamp": 0, "kind": "delivery", "item": {"kind": "built-library", "tag": None}}]
    check("wf3-delivery-without-release-caught", not wf3_prefix(probe_g, 0),
          "a delivery of an item that meets the class rule, without a release, violates WF3")
    relabeled = genesis()
    relabeled.crossings = [{"stamp": 0, "kind": "release", "item": {"kind": "built-library", "tag": "x"}}]
    check("wf3-relabeled-release-caught", not wf3_prefix(relabeled, 0),
          "a crossing labelled release, with no admitted release event and no accepted package "
          "behind it, fails WF3")
    control("wf3-release-label-only", wf3_prefix(relabeled, 0, require_release_binding=False),
            "a release crossing is bound to an admitted release event and an accepted package, "
            "not accepted on its label alone",
            "accepting any crossing labelled release lets an unauthorized delivery bypass WF3 by "
            "relabeling it")

    # Three negative cases, each mutating exactly one conjunct of one otherwise-successful baseline
    # release. genesis() already appends the genesis record at stamp 0, so a single further
    # gf.append("release", ...) creates the release event at stamp 1, not stamp 0; every fixture
    # below uses that stamp, matching the event it creates, so each one isolates its own advertised
    # conjunct instead of lacking a release event at its crossing's stamp altogether.
    def baseline_release_gf() -> Gf:
        """The audit record this baseline's own package folds in as the audit row's evidence lies in
        this same fixture's own history, before the release -- the stamp-0 record of
        base.audits['s_b'], not an outcome asserted with nothing behind it. The claim evidence is
        bound to checks this same fixture's own Gf records a failing witness for ('build', 'tests'),
        the same eligibility the main trace's package meets, not identities with no witness this Gf
        ever recorded."""
        base = genesis()
        base.created = {"top": 0}
        base.witnesses["build"] = ["change-that-breaks-the-build"]
        base.witnesses["tests"] = ["patch-without-fix"]
        audit_record = {"stamp": 0, "verdict": "accepted"}
        base.audits["s_b"] = [audit_record]  # audit_ok(base, 1, "lib") reads this
        item = {"kind": "built-library", "tag": "x", "commitment": "b(a)"}
        base.crossings = [{"stamp": 1, "kind": "release", "item": item, "accepted": True}]
        base.append("release", commitment="b(a)", admitted_by="k", under="g0")
        base.released_packages[1] = {
            "commitment": "b(a)", "list": "L1", "policy": "Pol1", "trusted_base": {"H"},
            "claims": {"builds", "tests-pass"},
            "row_evidence": {
                "builds": [{"kind": "gate-verdict", "value": "pass", "by": "build"}],
                "tests-pass": [{"kind": "gate-verdict", "value": "pass", "by": "tests"}],
                "audit": [audit_evidence(audit_record)],
            }}
        return base

    baseline = baseline_release_gf()
    check("trace-wf3-baseline-release-ok", wf3_prefix(baseline, 1),
          "the baseline fixture that the negative cases below each mutate in one conjunct is "
          "itself a genuinely successful release, matching stamp, content, package and decider")

    mismatched_content = baseline_release_gf()
    mismatched_content.crossings[0]["item"]["commitment"] = "b(other)"
    check("wf3-mismatched-content-caught", not wf3_prefix(mismatched_content, 1),
          "a crossing delivering a different content commitment than the one the admitted "
          "release event names fails WF3, with every other conjunct (stamp, package, decider) "
          "left exactly as the successful baseline has it")

    missing_package = baseline_release_gf()
    del missing_package.released_packages[1]
    check("wf3-missing-package-caught", not wf3_prefix(missing_package, 1),
          "a release event with no package bound to it in gf.released_packages fails WF3, with "
          "every other conjunct (stamp, content, decider) left exactly as the successful "
          "baseline has it")

    def decider_mechanisms_membership_only(gf: Gf, holder) -> bool:
        """Negates decider_has_admission_control: membership in gf.mechanisms alone, with no check
        that the holder actually holds the named grant."""
        return holder in gf.mechanisms

    unauthorized_decider = baseline_release_gf()
    unauthorized_decider.history[1]["admitted_by"] = "k2"
    # k2 is a mechanism, but it does not hold g0 (k does): membership in gf.mechanisms alone is
    # not admission control.
    check("wf3-unauthorized-decider-caught", not wf3_prefix(unauthorized_decider, 1),
          "a release event 'admitted by' a mechanism that does not hold the grant it names has "
          "no genuine admission control over the release, with every other conjunct (stamp, "
          "content, package) left exactly as the successful baseline has it")
    control("wf3-mechanisms-membership-only",
            decider_mechanisms_membership_only(unauthorized_decider, "k2")
            and not decider_has_admission_control(unauthorized_decider, 1, "k2", "g0"),
            "the deciding instance of a release event genuinely holds the grant it names, not "
            "merely membership in gf.mechanisms",
            "checking only membership in gf.mechanisms accepts k2 as this release's decider, "
            "although k2 does not hold g0 (k does); the weakened predicate is run directly on "
            "this fixture's own holder, not merely shown to differ from the correct one")

    # A release event with no bound package.
    unbound_release = genesis()
    unbound_release.created = {"top": 0}
    unbound_release.crossings = [{"stamp": 1, "kind": "release",
                                  "item": {"kind": "built-library", "tag": "x", "commitment": "b(a)"},
                                  "accepted": True}]
    unbound_release.append("release", commitment="b(a)", admitted_by="k", under="g0")
    check("wf3-unbound-release-caught", not wf3_prefix(unbound_release, 1),
          "a release at stamp 1 under k and g0, matching content, marked "
          "accepted, with gf.released_packages left empty, fails WF3")
    # Derived from the otherwise-successful baseline, removing exactly one conjunct -- the
    # commitment, on both the release event and the crossing's own item -- not built as a separate,
    # minimal construction.
    absent_commitments = baseline_release_gf()
    del absent_commitments.history[1]["commitment"]
    del absent_commitments.crossings[0]["item"]["commitment"]
    check("wf3-absent-commitments-caught", not wf3_prefix(absent_commitments, 1),
          "a release event with no recorded commitment does not match a "
          "crossing whose own item also carries no commitment -- an absent commitment is never "
          "treated as matching an equally absent one")

    def wf3_absent_commitment_matches(gf: Gf, t: int) -> bool:
        """Negates WF3's commitment-presence requirement, isolating the binding step alone: an
        absent commitment, on either side, is used as an ordinary dict key instead of being refused
        outright, so a release event with no recorded commitment is found to match a crossing whose
        own item also carries none."""
        release_events: dict = {}
        for ev in gf.history:
            if ev["kind"] != "release":
                continue
            if not decider_has_admission_control(gf, ev["stamp"], ev.get("admitted_by"), ev.get("under")):
                continue
            release_events.setdefault(ev["stamp"], {})[ev.get("commitment")] = ev
        for cr in gf.crossings:
            if cr["stamp"] > t or cr["kind"] != "release":
                continue
            if membership(gf.profile_at(cr["stamp"]), cr["item"]) is None:
                continue
            if release_events.get(cr["stamp"], {}).get(cr["item"].get("commitment")) is None:
                return False
        return True

    control("wf3-absent-commitment-presence-omitted",
            wf3_absent_commitment_matches(absent_commitments, 1),
            "an absent commitment, on either side, is refused outright, never used as an "
            "ordinary dict key that could equal another absent one",
            "omitting that presence requirement wrongly finds this fixture's equally-absent "
            "commitments to match each other, which the full presence-checked WF3 refuses "
            "before the package or its evidence is even reached")
    control("wf3-assignment-by-tag", wf3_prefix(probe_g, 0, by_tag=True),
            "WF3 binds content that meets a membership rule of the profile",
            "with class by assignment, an untagged built library leaves as other content and WF3 holds vacuously")
    # probe2 does not reuse the main trace's package (whose selected audit evidence is stamped 9 --
    # evidence from the future relative to a release checked at stamp 1, with only a top audit
    # stamped 0 in probe2's own history). A package's own row-evidence binding and the audit-scope
    # guard are two different conjuncts; this fixture isolates the guard alone (audit_ok), tested
    # directly, rather than threading an unrelated package's evidence through acc() to exercise it.
    probe2 = genesis()
    probe2.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4), audited_by="rotation")]
    check("acc-audit-scope-caught", not audit_ok(probe2, 1, "lib"),
          "with no passed audit point of s_b, the release of the class fails the audit-scope guard")
    control("acc-any-system-audit", audit_ok(probe2, 1, "lib", any_system=True),
            "the audit clause reads the audit point of the system that P names for the class",
            "a passed audit of another system (top, at stamp 0, probe2's own history) lets the "
            "guard through when any system is accepted instead of the one the class names")
    # Fold the audit at stamp 2 into probe3's own package, not the main trace's package (whose own
    # selected audit record is stamped 9 -- evidence from the future relative to a release checked
    # at stamp 4 or 8 here). The same probe3_package, folded once from probe3's own stamp-2 record,
    # is reused for both the stamp-4 and the stamp-8 checks.
    probe3 = genesis()
    probe3.witnesses["build"] = ["change-that-breaks-the-build"]  # FE8 eligibility
    probe3.witnesses["tests"] = ["patch-without-fix"]
    probe3.audits["s_b"] = [dict(AUDIT_OK, stamp=2), dict(AUDIT_OK, stamp=5, verdict="rejected")]
    probe3_package = fold_in_audit_evidence(package_open, probe3.audits["s_b"][0])
    check("acc-last-audit-point",
          acc(probe3, 4, artefact, probe3_package) and not acc(probe3, 8, artefact, probe3_package),
          "a release at 4 follows the passed audit point at 2, against a package whose own audit "
          "row is folded from that same stamp-2 record; at 8 the last audit point (5) did not pass")
    control("acc-audit-row-evidence", acc(probe3, 8, artefact, probe3_package, any_passed=True),
            "the audit clause reads the record of the last audit point before t",
            "a row met by the evidence of the passed audit point at 2 lets a release through after "
            "the audit point at 5 was rejected")
    # Step 12: policy revision; P indexed by state; priced, since it is not a mechanical brake.
    t_rev = gf.stamp()
    new_prof = dict(gf.profile_at(t_rev))
    new_prof["classes"] = {"lib": {"list": "L1", "policy": "Pol2", "assumptions": {"H"},
                                   "mandatory": {"builds", "tests-pass", "audit"}}}
    gf.profiles[t_rev] = new_prof
    old_v = Version(frozenset({"lib"}), frozenset(), "policy", "prefer-not", None, frozenset(),
                    ("policy", "allow", "acceptor", "Pol1"), frozenset())
    new_v = replace(old_v, steering=("policy", "allow", "acceptor", "Pol2"))
    price = 0 if mechanical_brake(old_v, new_v) else 3
    force = 5
    admitted = admit({"well_formed": True, "p5": True, "p6": True, "authorized": True,
                      "force": force, "price": price})
    gf.append("revise-policy", admitted_by="k", under="g0", price=price, force=force)
    check("trace-fe6-priced", price > 0 and admitted,
          "the policy revision is not a mechanical brake, so it is priced; the force meets the price")
    package2 = dict(package, policy="Pol2")
    t_rel2 = gf.stamp()
    check("trace-acc-profile-at-stamp", acc(gf, t_rel2, artefact, package2),
          "a later package under the revised policy is accepted at its release stamp")
    control("acc-static-profile", not acc(gf, t_rel2, artefact, package2, static_profile=True),
            "P is indexed by state and Acc reads it at the release stamp",
            "with a static profile every package that uses the revised policy fails Acc")
    # Step 13: the reworded protection is priced (see run_fe6).

    # Prefix checks over the whole trace.
    final = gf.stamp() - 1
    check("trace-wf1-every-prefix", wf1_prefix(gf, final), "every state has exactly one containment root")
    two_roots = genesis()
    two_roots.containment[0] = {"top": None, "other": None}
    check("wf1-two-roots-caught", not wf1_prefix(two_roots, 0), "a state with two roots fails WF1")
    check("trace-wf2-every-prefix", all(wf2_prefix(gf, t) for t in range(final + 1)),
          "every change after genesis is admitted by a kernel instance under a control grant")
    rogue = genesis()
    rogue.append("issue", party="q", version="v", admitted_by="h1", under="g0")
    check("wf2-unadmitted-caught", not wf2_prefix(rogue, 1),
          "a change recorded by a node that is not a kernel instance fails WF2")
    check("trace-fe1-decision-records", fe1_decisions(gf, final),
          "every decision record carries at least the declared trusted base")
    thin = genesis()
    thin.append("issue", party="q", version="v", admitted_by="k", under="g0", trusted_base={"G-eval"})
    check("fe1-thin-trusted-base-caught", not fe1_decisions(thin, 1),
          "a decision record without the declared trusted base fails FE1")
    check("trace-fe4-chain", fe4_genesis_base_case_ok(gf, "g0"), "the control grant traces to the founding act")
    control("fe4-admitted-only", not fe4_genesis_base_case_ok(gf, "g0", admitted_only=True),
            "a chain step is admitted or placed by the founding act",
            "a genesis control grant is placed, not admitted, so requiring admitted steps rejects it")
    snapshots.append([dict(ev) for ev in gf.history])
    check("trace-fe10-append-only", fe10_append_only(snapshots[0], snapshots[1]),
          "the later history extends the earlier one")
    rewritten = [dict(ev) for ev in snapshots[1]]
    rewritten[0]["placed"] = ["root-v1"]
    check("fe10-rewrite-caught", not fe10_append_only(snapshots[0], rewritten),
          "a history that changes a record in place fails the append-only test")
    # Extend the trace past the end of the first audit period (stamp 20), with harmless filler
    # events, so the four-record conjunction is exercised over an ended period, not vacuously.
    while gf.stamp() <= gf.profile_at(gf.stamp())["audit_period"]:
        gf.append("meter", instance="h1", units=0, admitted_by="k", under="g0")
    final_ended_period = gf.stamp() - 1
    check("trace-fe11-audit-records", fe11_prefix(gf, final_ended_period),
          "every system has the four audit records within each ended period, on a trace that "
          "extends past the end of the first period")
    late = final + 2 * gf.profile_at(final)["audit_period"]
    check("fe11-missed-period-caught", not fe11_prefix(gf, late),
          "a system with no audit record in an ended period fails FE11")
    self_audit = genesis()
    self_audit.created = {"s_b": 0}
    # The reviewer is the auditor itself -- a self-review, not a genuine one -- in addition to the
    # write right, so this record fails both record (1) and record (4).
    self_audit.audits["s_b"] = [dict(AUDIT_OK, stamp=5, write_right=True, reviewer="aud_b")]
    check("fe11-self-audit-caught", not fe11_prefix(self_audit, 20),
          "an audit record by an auditor with a write right, never itself audited, fails FE11")
    control("fe11-record-conjunction", fe11_prefix(self_audit, 20, record_only=True),
            "FE11's record criterion is a conjunction of four records",
            "a record alone accepts an audit with a write right and no record of the auditor's "
            "own audit")

    # The auditor's own identity, for an audit other than the top audit. lead_b, the auditor, is
    # itself a party inside s_b's audited scope: the audited party wrote its own audit. This
    # exclusion applies only to a non-top audit (auditor_ok). The fixture carries an otherwise valid
    # parent review (a top audit within s_b's own period, naming the reviewer s_b's own record
    # already names), so the auditor_rule isolation control below attributes the failure to the
    # auditor's identity alone.
    auditor_is_audited_party = genesis()
    auditor_is_audited_party.created = {"s_b": 0}
    auditor_is_audited_party.containment[0] = {"top": None, "s_b": "top", "lead_b": "s_b",
                                                "aud_top": "top", "rotating_reviewer": "top", "q": "top"}
    auditor_is_audited_party.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                                    audited_by="rotation", auditor="aud_top",
                                                    reviewer="rotating_reviewer")]
    auditor_is_audited_party.audits["s_b"] = [dict(AUDIT_OK, stamp=5, auditor="lead_b")]
    check("fe11-auditor-identity-caught", not fe11_prefix(auditor_is_audited_party, 20),
          "a non-top auditor that is itself a party inside the audited scope fails FE11: the "
          "audited party did not write the audit")
    control("fe11-record-only", fe11_prefix(auditor_is_audited_party, 20, record_only=True),
            "FE11's record criterion checks the auditor's own identity, not only that some "
            "record exists",
            "a record alone accepts an audit that lead_b, a party inside s_b, wrote on s_b itself")
    check("fe11-auditor-rule-isolated",
          fe11_prefix(auditor_is_audited_party, 20, auditor_rule=False),
          "with an otherwise valid parent review in place, disabling only the auditor-identity "
          "rule isolates lead_b's own defect: nothing else in this record also fails")

    # The top audit is the one case where the auditor is necessarily inside the audited scope (WF1),
    # so no subtree exclusion applies there; a top auditor inside the tree still passes, carried by
    # record (3), the FE9 measurement, and record (4), rotation.
    top_auditor_inside = genesis()
    top_auditor_inside.created = {"top": 0}
    top_auditor_inside.containment[0] = {"top": None, "aud_top": "top", "rotating_reviewer": "top", "q": "top"}
    top_auditor_inside.audits["top"] = [dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4),
                                              audited_by="rotation", auditor="aud_top",
                                              reviewer="rotating_reviewer")]
    check("fe11-top-auditor-inside-tree-ok", fe11_prefix(top_auditor_inside, 20),
          "a top auditor inside the top scope, as WF1 makes unavoidable, still meets FE11 when "
          "records (3) and (4) are present: the FE9 measurement, and a rotating reviewer, an "
          "active node distinct from the auditor it reviews")

    # A missing auditor identity is rejected, for the top audit too. Built from the otherwise
    # fully-passing top_auditor_inside baseline above, changing exactly one conjunct -- the auditor
    # identity removed, reviewer, audited_by and containment all left as the valid baseline has them
    # -- so the failure cannot be attributed to the reviewer or any other field also being absent or
    # unknown.
    missing_identity = genesis()
    missing_identity.created = {"top": 0}
    missing_identity.containment[0] = {"top": None, "aud_top": "top", "rotating_reviewer": "top", "q": "top"}
    no_auditor = dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4), audited_by="rotation",
                       auditor="aud_top", reviewer="rotating_reviewer")
    del no_auditor["auditor"]
    missing_identity.audits["top"] = [no_auditor]
    check("fe11-missing-auditor-identity-caught", not fe11_prefix(missing_identity, 20),
          "an audit record with no recorded auditor identity fails FE11, top audit included, "
          "with every other record (3) and (4) field left at an otherwise-passing baseline's "
          "values")

    # A malformed audit record (None, an empty dict, or a record with no audit_grant or write_right
    # field) is never an audit. FE11 must fail on it and must not raise.
    def fe11_safe(g, t):
        try:
            return fe11_prefix(g, t)
        except Exception:  # an exception is itself a defect of the check
            return "raised"
    for label, recs in (("none", [None]), ("empty", [{}]),
                        ("no-grant-field", [{k: v for k, v in dict(
                            AUDIT_OK, stamp=5, independence=Fraction(3, 4), audited_by="rotation",
                            auditor="aud_top", reviewer="rotating_reviewer").items()
                            if k != "audit_grant"}])):
        bad = genesis()
        bad.created = {"top": 0}
        bad.audits["top"] = recs
        check(f"fe11-malformed-record-{label}-fails", fe11_safe(bad, 20) is False,
              "a malformed audit record is no audit: FE11 fails for the period and does not raise")

    # Active-node membership is checked before the placement rule -- an unknown identity, absent
    # from the containment tree, must not pass 'not inside' on the technicality that an absent node
    # is never inside anything. Here both systems name the same absent auditor 'ghost'.
    ghost = genesis()
    ghost.created = {"top": 0, "s_b": 0}
    ghost.audits["s_b"] = [dict(AUDIT_OK, stamp=5, auditor="ghost")]  # reviewer defaults to aud_top
    ghost.audits["top"] = [dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4), audited_by="rotation",
                                 auditor="ghost", reviewer="rotating_reviewer")]
    check("fe11-unknown-auditor-caught", not fe11_prefix(ghost, 20),
          "both s_b and top naming the same absent auditor 'ghost' "
          "fails FE11, because an unknown identity does not pass the non-top "
          "subtree test or the top audit's own active-node requirement")

    # An unknown reviewer identity fails record (4), the same as an unknown auditor identity fails
    # auditor_ok. An otherwise valid parent review (a top audit within s_b's own period) is
    # included, so this fixture's only defect is its advertised one, not also the absence of any
    # corresponding parent audit at all.
    top_parent_review = dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                              audited_by="rotation", auditor="aud_top", reviewer="rotating_reviewer")
    unknown_reviewer = genesis()
    unknown_reviewer.created = {"s_b": 0}
    unknown_reviewer.audits["top"] = [top_parent_review]
    unknown_reviewer.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="ghost_reviewer")]
    check("fe11-unknown-reviewer-identity-caught", not fe11_prefix(unknown_reviewer, 20),
          "an unknown reviewer identity, absent from the containment tree, fails record (4), "
          "with an otherwise valid parent review in place")
    unknown_reviewer_corrected = genesis()
    unknown_reviewer_corrected.created = {"s_b": 0}
    unknown_reviewer_corrected.audits["top"] = [top_parent_review]
    unknown_reviewer_corrected.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="aud_top")]
    check("fe11-unknown-reviewer-corrected-ok", fe11_prefix(unknown_reviewer_corrected, 20),
          "correcting only the reviewer identity -- naming the parent audit's own auditor "
          "(aud_top) instead of an absent one -- makes this record pass, with nothing else "
          "about the fixture changed")

    # Record (4) requires the reviewer to be distinct from the auditor it reviews -- the parent
    # audit may not purport to audit its own auditor as the subordinate auditor. Both fields name
    # aud_top, the valid parent review's own auditor, so the parent-auditor binding is otherwise
    # satisfiable; the only defect is that the reviewer and the auditor are the same identity.
    same_reviewer = genesis()
    same_reviewer.created = {"s_b": 0}
    same_reviewer.audits["top"] = [top_parent_review]
    same_reviewer.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="aud_top", auditor="aud_top")]
    check("fe11-reviewer-same-as-auditor-caught", not fe11_prefix(same_reviewer, 20),
          "a reviewer identical to the auditor it reviews fails record (4), even though that "
          "same identity genuinely is the parent audit's own auditor")
    control("fe11-reviewer-rule-isolated", fe11_prefix(same_reviewer, 20, reviewer_rule=False),
            "record (4) names the reviewer, an active node distinct from the auditor it reviews, "
            "bound to a genuinely qualifying parent audit",
            "disabling the whole reviewer check lets a reviewer identical to the auditor it "
            "reviews pass anyway")
    # Keeping the parent-auditor binding satisfied (the reviewer still names aud_top, the valid
    # parent review's own auditor), varying only the subordinate's own auditor identity so it
    # differs from the reviewer, makes this record pass -- correcting only the distinctness defect,
    # not the reviewer field the parent binding itself depends on.
    same_reviewer_corrected = genesis()
    same_reviewer_corrected.created = {"s_b": 0}
    same_reviewer_corrected.audits["top"] = [top_parent_review]
    same_reviewer_corrected.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="aud_top", auditor="aud_b")]
    check("fe11-reviewer-distinctness-corrected-ok", fe11_prefix(same_reviewer_corrected, 20),
          "varying only the subordinate's own auditor identity (aud_b, distinct from the "
          "reviewer aud_top), with the parent-auditor binding left exactly as satisfied as "
          "before, makes this record pass")

    # auditor_ok and reviewer_ok evaluate active-node membership at the audit record's own stamp,
    # not at the prefix endpoint a caller happens to check. An auditor absent from containment at
    # the audit's own stamp (9), added only at stamp 19, must fail.
    auditor_delayed_entry = genesis()
    auditor_delayed_entry.created = {"top": 0}
    auditor_delayed_entry.containment[0] = {"top": None, "rotating_reviewer": "top", "q": "top"}  # aud_top absent
    auditor_delayed_entry.containment[19] = {"top": None, "rotating_reviewer": "top", "aud_top": "top"}
    auditor_delayed_entry.audits["top"] = [dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4),
                                                 audited_by="rotation", auditor="aud_top",
                                                 reviewer="rotating_reviewer")]
    check("fe11-auditor-enters-after-audit-caught", not fe11_prefix(auditor_delayed_entry, 20),
          "an auditor absent from containment at the audit's own stamp (9), who enters only "
          "later (19), fails FE11 even though the prefix is checked (20) after the auditor has "
          "entered")

    # Conversely: an auditor present at the audit's own stamp, who leaves the organization only
    # afterward, must not have that historical, validly-conducted audit invalidated by a later
    # departure.
    auditor_departs_after = genesis()
    auditor_departs_after.created = {"top": 0}
    auditor_departs_after.containment[0] = {"top": None, "aud_top": "top", "rotating_reviewer": "top", "q": "top"}
    auditor_departs_after.containment[19] = {"top": None, "rotating_reviewer": "top", "q": "top"}  # aud_top leaves
    auditor_departs_after.audits["top"] = [dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4),
                                                 audited_by="rotation", auditor="aud_top",
                                                 reviewer="rotating_reviewer")]
    check("fe11-auditor-departs-after-audit-still-ok", fe11_prefix(auditor_departs_after, 20),
          "an auditor present at the audit's own stamp (9), who leaves the organization only "
          "afterward (19), does not retroactively invalidate that historical audit when the "
          "prefix is checked later (20)")

    # The same case, for the reviewer rather than the auditor.
    reviewer_delayed_entry = genesis()
    reviewer_delayed_entry.created = {"top": 0}
    reviewer_delayed_entry.containment[0] = {"top": None, "aud_top": "top", "q": "top"}  # rotating_reviewer absent
    reviewer_delayed_entry.containment[19] = {"top": None, "aud_top": "top", "rotating_reviewer": "top"}
    reviewer_delayed_entry.audits["top"] = [dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4),
                                                  audited_by="rotation", auditor="aud_top",
                                                  reviewer="rotating_reviewer")]
    check("fe11-reviewer-enters-after-audit-caught", not fe11_prefix(reviewer_delayed_entry, 20),
          "a reviewer absent from containment at the audit's own stamp (9), who enters only "
          "later (19), fails FE11 even though the prefix is checked (20) after the reviewer has "
          "entered")

    # Record (4), for a subordinate audit, must bind to the parent audit of the required period, not
    # merely name some other active node distinct from the subordinate auditor. Here s_b names q as
    # reviewer, although the parent (top) audit's own recorded auditor is aud_top -- q never
    # conducted any parent audit at all.
    unbound_parent_review = genesis()
    unbound_parent_review.created = {"top": 0, "s_b": 0}
    unbound_parent_review.audits["s_b"] = [dict(AUDIT_OK, stamp=9, auditor="aud_top", reviewer="q",
                                                 audited_by="parent")]
    unbound_parent_review.audits["top"] = [dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4),
                                                 audited_by="rotation", auditor="aud_top",
                                                 reviewer="rotating_reviewer")]
    check("fe11-reviewer-not-parent-auditor-caught", not fe11_prefix(unbound_parent_review, 20),
          "a subordinate record naming an active node distinct from its own auditor as reviewer "
          "still fails record (4) when that named reviewer is not the parent audit's own auditor")
    control("fe11-reviewer-distinctness-alone-insufficient",
            fe11_prefix(unbound_parent_review, 20, record_only=True),
            "record (4), for a subordinate audit, binds the reviewer to the parent audit's own "
            "auditor",
            "a record alone, or distinctness from the subordinate auditor alone, accepts a "
            "reviewer the parent audit never named")

    # The parent review bound to s_new's own record must itself fall within s_new's own required
    # period [30, 50), not merely be some audit of the parent system at any earlier stamp. A lone
    # stamp-0 top audit, before s_new even existed, cannot be that review.
    later = genesis()
    later.created = {"s_new": 30}
    later.containment[0] = dict(later.containment[0], **{"s_new": "top"})
    later.profiles[0]["audit_issuers"]["s_new"] = {"q"}
    later.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                 audited_by="rotation", auditor="aud_top",
                                 reviewer="rotating_reviewer"),
                            dict(AUDIT_OK, stamp=40, independence=Fraction(3, 4),
                                 audited_by="rotation", auditor="aud_top",
                                 reviewer="rotating_reviewer")]  # within s_new's own period [30, 50)
    later.audits["s_new"] = [dict(AUDIT_OK, stamp=35)]
    check("fe11-created-later", fe11_prefix(later, 50),
          "a system created at stamp 30 has its first period from 30 to 50, and its record at 35 "
          "meets it, with the parent review bound to a parent audit within that same period (40)")
    control("fe11-anchor-zero", not fe11_prefix(later, 50, anchor_zero=True),
            "a system created later is anchored at its creation stamp",
            "periods anchored at stamp 0 demand records from before the system existed")
    issued_inside = genesis()
    issued_inside.created = {"s_b": 0}
    issued_inside.containment[0] = {"top": None, "s_b": "top", "lead_b": "s_b",
                                     "aud_b": "top", "aud_top": "top", "rotating_reviewer": "top"}
    issued_inside.profiles[0]["audit_issuers"]["s_b"] = {"q", "lead_b"}  # misdeclared
    issued_inside.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                         audited_by="rotation", auditor="aud_top",
                                         reviewer="rotating_reviewer")]  # the record's parent audit
    issued_inside.audits["s_b"] = [dict(AUDIT_OK, stamp=5, issuer="lead_b")]
    issued_by_q = genesis()
    issued_by_q.created = {"s_b": 0}
    issued_by_q.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                       audited_by="rotation", auditor="aud_top",
                                       reviewer="rotating_reviewer")]  # the record's parent audit
    issued_by_q.audits["s_b"] = [dict(AUDIT_OK, stamp=5)]
    check("fe11-issuer-inside-caught",
          not fe11_prefix(issued_inside, 20) and fe11_prefix(issued_by_q, 20),
          "an audit grant issued by lead_b, a party inside s_b, fails record (2); one issued by q passes")
    control("fe11-any-issuer", fe11_prefix(issued_inside, 20, issuer_rule=False),
            "no party inside the audited scope issues its audit grant",
            "record (2) without the issuer accepts an audit grant that the audited system gave itself")

    # Two movement directions against issued_by_q's own subordinate audit, stamped 5. Issuer
    # eligibility and placement are evaluated at the recorded issuance event (the audit record's own
    # stamp), never at a later move.
    issuer_moves_outside = genesis()
    issuer_moves_outside.created = {"s_b": 0}
    issuer_moves_outside.containment[0] = dict(issuer_moves_outside.containment[0], q="s_b")  # inside at 5
    issuer_moves_outside.containment[19] = dict(issuer_moves_outside.containment[0], q="top")  # out later
    issuer_moves_outside.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                                audited_by="rotation", auditor="aud_top",
                                                reviewer="rotating_reviewer")]
    issuer_moves_outside.audits["s_b"] = [dict(AUDIT_OK, stamp=5)]  # issuer q, inside at its own stamp
    check("fe11-issuer-moves-outside-after-caught", not fe11_prefix(issuer_moves_outside, 20),
          "q, inside s_b's audited subtree at the audit's own stamp (5), "
          "moved outside only later (19), still fails record (2) -- a later departure from the "
          "subtree does not retroactively authorize an issuance that was, at its own stamp, "
          "self-dealing")

    issuer_moves_inside = genesis()
    issuer_moves_inside.created = {"s_b": 0}
    issuer_moves_inside.containment[19] = dict(issuer_moves_inside.containment[0], q="s_b")  # moves in later
    issuer_moves_inside.audits["top"] = [dict(AUDIT_OK, stamp=0, independence=Fraction(3, 4),
                                               audited_by="rotation", auditor="aud_top",
                                               reviewer="rotating_reviewer")]
    issuer_moves_inside.audits["s_b"] = [dict(AUDIT_OK, stamp=5)]  # issuer q, outside at its own stamp
    check("fe11-issuer-moves-inside-after-still-ok", fe11_prefix(issuer_moves_inside, 20),
          "q, outside s_b's audited subtree at the audit's own stamp (5), "
          "moved inside only later (19), still meets record (2) -- a later move into the subtree "
          "does not retroactively disqualify an issuance that was, at its own stamp, genuinely "
          "outside it")

    # The two-period control. The subordinate's first-period record (stamp 5, period [0, 20)) names
    # aud_top, the first period's own parent auditor (audit at 9); its second-period record (stamp
    # 25, period [20, 40)) names q, the second period's own parent auditor (audit at 30, later in
    # that period than the subordinate's own record -- FE11 requires the review within the period,
    # not that it precede the subordinate audit).
    two_period_parent = genesis()
    two_period_parent.created = {"top": 0, "s_b": 0}
    two_period_parent.audits["top"] = [
        dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4), audited_by="rotation",
             auditor="aud_top", reviewer="rotating_reviewer"),
        dict(AUDIT_OK, stamp=30, independence=Fraction(3, 4), audited_by="rotation",
             auditor="q", reviewer="rotating_reviewer"),
    ]
    two_period_parent.audits["s_b"] = [
        dict(AUDIT_OK, stamp=5, reviewer="aud_top"),
        dict(AUDIT_OK, stamp=25, reviewer="q"),
    ]
    check("fe11-parent-review-matches-own-period", fe11_prefix(two_period_parent, 40),
          "the subordinate's first-period record names aud_top, the first period's own parent "
          "auditor, as reviewer; its second-period record names q, the second period's own "
          "parent auditor, later in the same period than the subordinate's own record -- both "
          "match their own period's parent audit")

    # Record (4) binds to a genuinely qualifying parent audit found among every valid candidate in
    # the period, not merely the one with the latest stamp.
    multiple_audits_same_period = genesis()
    multiple_audits_same_period.created = {"top": 0, "s_b": 0}
    multiple_audits_same_period.audits["top"] = [
        dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4), audited_by="rotation",
             auditor="aud_top", reviewer="rotating_reviewer"),
        dict(AUDIT_OK, stamp=12, independence=Fraction(3, 4), audited_by="rotation",
             auditor="q", reviewer="rotating_reviewer"),  # a second, later, equally valid audit
    ]
    multiple_audits_same_period.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="aud_top")]
    check("fe11-multiple-parent-audits-matches-earlier-ok", fe11_prefix(multiple_audits_same_period, 20),
          "a later, unrelated parent audit by a different auditor (q, at "
          "12) does not displace an earlier, genuinely corresponding parent review (aud_top, at "
          "9); the subordinate's own record, naming aud_top as reviewer, still matches a "
          "qualifying parent audit in the period")

    # The parent audit that supplies record (4) must itself have an authorized issuer. Here a later
    # top audit at 12 by q, issued by aud_b (an active node but not a declared issuer of the top
    # audit grant), is named as the subordinate's reviewer; the valid audit at 9 still satisfies the
    # top system's own period.
    def unauthorized_parent(issuer: str) -> Gf:
        g = genesis()
        g.created = {"top": 0, "s_b": 0}
        g.audits["top"] = [
            dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4), audited_by="rotation",
                 auditor="aud_top", reviewer="rotating_reviewer"),
            dict(AUDIT_OK, stamp=12, independence=Fraction(3, 4), audited_by="rotation",
                 auditor="q", reviewer="rotating_reviewer", issuer=issuer),
        ]
        g.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="q")]
        return g
    bad_issuer = unauthorized_parent("aud_b")
    check("fe11-parent-review-unauthorized-issuer-caught",
          not issuer_ok(bad_issuer, "top", bad_issuer.audits["top"][1])
          and not fe11_prefix(bad_issuer, 20),
          "a parent audit whose grant aud_b issued (an active node, not a "
          "declared issuer of the top audit grant) cannot supply record (4), although a valid "
          "parent audit at 9 satisfies the top system's own period")
    check("fe11-parent-review-authorized-issuer-ok", fe11_prefix(unauthorized_parent("q"), 20),
          "the same fixture with only the issuer changed to q, a declared issuer, passes: the "
          "issuer alone decided the previous result")

    incomplete_parent_stand_in = genesis()
    incomplete_parent_stand_in.created = {"top": 0, "s_b": 0}
    incomplete_parent_stand_in.audits["top"] = [
        dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4), audited_by="rotation",
             auditor="aud_top", reviewer="rotating_reviewer"),
        {"stamp": 12, "auditor": "rotating_reviewer"},  # no audit_grant, no write_right at all
    ]
    incomplete_parent_stand_in.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="rotating_reviewer")]
    check("fe11-incomplete-parent-stand-in-caught", not fe11_prefix(incomplete_parent_stand_in, 20),
          "a later record naming only an auditor, with no grant or "
          "write-right fields of its own, is not a qualifying parent audit; naming its auditor "
          "as the subordinate's own reviewer does not establish record (4), although a "
          "genuinely valid parent audit (stamp 9) is in the same period")

    # A malformed record (None, or {}) mixed into the parent system's own audit history, alongside a
    # genuinely valid parent review, is skipped by the shared period filter (records_in_period)
    # rather than raised past it.
    mixed_malformed_parent_history = genesis()
    mixed_malformed_parent_history.created = {"top": 0, "s_b": 0}
    mixed_malformed_parent_history.audits["top"] = [top_parent_review, None, {}]
    mixed_malformed_parent_history.audits["s_b"] = [dict(AUDIT_OK, stamp=5, reviewer="aud_top")]
    check("fe11-mixed-malformed-parent-history-still-matches",
          fe11_prefix(mixed_malformed_parent_history, 20),
          "None and {} mixed into the parent system's own audit history, "
          "alongside the genuinely valid parent review, are skipped, not raised past; the "
          "genuinely valid review still matches")

    wrong_period_reviewer = genesis()
    wrong_period_reviewer.created = {"top": 0, "s_b": 0}
    wrong_period_reviewer.audits["top"] = [
        dict(AUDIT_OK, stamp=9, independence=Fraction(3, 4), audited_by="rotation",
             auditor="aud_top", reviewer="rotating_reviewer"),
        dict(AUDIT_OK, stamp=30, independence=Fraction(3, 4), audited_by="rotation",
             auditor="q", reviewer="rotating_reviewer"),
    ]
    wrong_period_reviewer.audits["s_b"] = [
        dict(AUDIT_OK, stamp=5, reviewer="aud_top"),
        dict(AUDIT_OK, stamp=25, reviewer="aud_top"),  # names the first period's parent auditor instead
    ]
    check("fe11-parent-review-wrong-period-caught", not fe11_prefix(wrong_period_reviewer, 40),
          "the subordinate's second-period record names aud_top -- the first period's own "
          "parent auditor, not the second period's (q) -- so it fails record (4), even though "
          "aud_top genuinely conducted a parent audit in some other period")

    top_by_parent = genesis()
    top_by_parent.created = {"top": 0}
    top_by_parent.audits["top"] = [dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4))]
    top_by_rotation = genesis()
    top_by_rotation.created = {"top": 0}
    top_by_rotation.audits["top"] = [dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4), audited_by="rotation")]
    check("fe11-top-by-rotation",
          not fe11_prefix(top_by_parent, 20) and fe11_prefix(top_by_rotation, 20),
          "a top auditor recorded as audited by a parent scope fails record (4); one audited by rotation passes")
    control("fe11-top-parent-scope", fe11_prefix(top_by_parent, 20, root_rotation_rule=False),
            "at the top, record (4) is met only by rotation",
            "the record names an audit by a parent scope that the top system does not have")

    # The top audit grant is issued by the top-authority field through its principal parties, even
    # though q is an active node inside the top scope (the one named exception).
    check("fe11-top-issuer-exception",
          fe11_prefix(top_by_rotation, 20) and inside(top_by_rotation.containment_at(20), "q", "top"),
          "the top audit grant, issued by q, passes although q is an active node inside the top "
          "scope: the top audit is the one named exception to 'no party inside the audited scope'")
    top_non_principal = genesis()
    top_non_principal.created = {"top": 0}
    top_non_principal.audits["top"] = [dict(AUDIT_OK, stamp=5, independence=Fraction(3, 4),
                                            audited_by="rotation", issuer="lead_b")]
    check("fe11-top-issuer-not-principal-caught",
          not fe11_prefix(top_non_principal, 20),
          "a top audit grant issued by a party that is not a declared principal party of the "
          "top-authority field fails record (2); the exception excuses only the 'inside' test")

    # The non-degenerate profile (Definition 1) and vacuous satisfaction (Definition 9).
    deg = genesis()
    deg.profiles[0] = dict(deg.profiles[0], classes={}, membership={}, audit_classes=set(), audit_scope={},
                           audit_period=None, independence_threshold=Fraction(0))
    deg.crossings = [{"stamp": 0, "kind": "delivery", "item": {"kind": "built-library", "tag": None}}]
    check("profile-non-degenerate",
          non_degenerate(gf.profile_at(final)) and not non_degenerate(deg.profile_at(0))
          and wf3_prefix(deg, 50) and fe11_prefix(deg, 50),
          "the trace profile is non-degenerate; under the degenerate profile WF3 and FE11 hold vacuously "
          "while a built library leaves with no release and no audit runs")
    good = gf.profile_at(final)
    broken = {
        "settling time of zero": {"settling_time": 0},
        "price of zero": {"least_weakening_price": 0},
        "default floor of zero": {"default_floor": Fraction(0)},
        "brake predicate that passes every change": {"always_true_brake_predicate": True},
        "error level of one": {"promotion_error_level": Fraction(1)},
        "audit list with no mandatory row": {"audit_lists": {"top": {"mandatory": set(), "policy": "PolA"}}},
        "disposition deadline that never comes": {
            "observation": {"lib": {"window": 10, "disposition_deadline": None}}},
        "observation window that never closes": {
            "observation": {"lib": {"window": None, "disposition_deadline": 10}}},
        "audit period that never ends": {"audit_period": None},
        "independence threshold of zero": {"independence_threshold": Fraction(0)},
        "no class": {"classes": {}},
    }
    for what, change in broken.items():
        check("profile-degenerate: " + what,
              non_degenerate(good) and not non_degenerate(dict(good, **change)),
              "one such field makes the profile degenerate")
    check("profile-close-event",
          non_degenerate(dict(good, observation={"lib": {"window": None, "close_event": "contract ends",
                                                         "disposition_deadline": 10}})),
          "an explicit observation-close event can take the place of a finite window")
    control("witness-any-profile",
            witness_at(deg, 50, require_non_degenerate=False) and not witness_at(deg, 50),
            "a satisfiability witness needs a non-degenerate profile",
            "without the clause the degenerate history counts as a witness, though it constrains nothing")

    # The kernel indexed by state and stamp (Definition 5): an expiry is not a change of S. g1's
    # class is 'issue', matching the events admitted under it.
    exp = genesis()
    exp.control_grants["g1"] = ("k2", "issue", ("authentic-envelope", "v"))
    exp.expiry["g1"] = 3
    exp.kernels[1] = {"k", "k2"}  # recorded when g1 was placed; no change of S at its expiry
    exp.append("issue", party="q", version="v", admitted_by="k2", under="g1")
    exp.append("issue", party="q", version="v2", admitted_by="k", under="g0")
    exp.append("issue", party="q", version="v3", admitted_by="k", under="g0")
    exp.append("issue", party="q", version="v4", admitted_by="k2", under="g1")
    check("wf2-kernel-by-stamp", wf2_prefix(exp, 3) and not wf2_prefix(exp, 4),
          "k2 decides at stamp 1 under g1; at stamp 4 g1 has expired, so the decision fails WF2")
    control("wf2-kernel-by-state", wf2_prefix(exp, 4, by_state=True),
            "whether a grant is in force reads the stamp",
            "a kernel read at the last change of S keeps k2 after its grant expired")

    # An empty kernel need not stay empty: the sole grant ends at 5; at 3 a weakening was admitted
    # that activates at 7, and its control bundle holds the successor grant.
    in_force = {"g_old": (0, 5), "g_new": (7, None)}

    def kernel_from(grants: dict, t: int) -> set:
        return {g for g, (start, end) in grants.items() if start <= t and (end is None or t < end)}

    admissions = [t for t in range(4, 9) if kernel_from(in_force, t) and t < 7]
    check("kernel-empty-then-pending-bundle",
          kernel_from(in_force, 3) == {"g_old"} and not kernel_from(in_force, 5)
          and not kernel_from(in_force, 6) and kernel_from(in_force, 7) == {"g_new"} and admissions == [4],
          "between 5 and 7 no request can be admitted; the change admitted at 3 activates at 7 and "
          "its successor grant ends the empty kernel with no new founding act")
    revoked = {g: v for g, v in in_force.items() if g != "g_new"}
    check("kernel-empty-no-pending-bundle", not kernel_from(revoked, 7) and not kernel_from(revoked, 100),
          "with no pending bundle the kernel stays empty")

    # WF2 checks request-class membership, not only the holder.
    out_of_class = genesis()
    out_of_class.control_grants["g1"] = ("k2", "deploy", ("authentic-envelope", "v"))
    out_of_class.append("issue", party="q", version="v", admitted_by="k2", under="g1")
    check("wf2-request-class-caught", not wf2_prefix(out_of_class, 1),
          "k2 decides an 'issue' request under a grant whose class is 'deploy'; the request is "
          "not a member of the grant's class, so the decision fails WF2")
    control("wf2-holder-only", wf2_prefix(out_of_class, 1, check_class=False),
            "the request is a member of the class that the deciding grant names",
            "checking only the holder, not the request class, admits an issue request under a "
            "grant that names only deploy")

    # Control grant holder rule (Definition 4).
    check("control-grant-holder-rule",
          not gf.grant_control("g-h1", "h1", "deploy") and gf.grant_control("g-k2", "k2", "deploy"),
          "a control grant to a hole instance, which is not a mechanism, is refused; to a mechanism it is placed")
    loose = genesis()
    control("control-grant-any-holder", loose.grant_control("g-h1", "h1", "deploy", holder_rule=False),
            "the holder of a control grant is a mechanism",
            "without the rule a hole instance holds admission control")


# ---------------------------------------------------------------------------
# Admission predicate (Definition 5): further conjuncts sit in G (Part XIII, G5).
# ---------------------------------------------------------------------------


def p5_holds(grants: dict, kernel: set, r: str) -> bool:
    """Conjunct G3, rule P5, as a predicate of the state and the request: some kernel instance of
    K at the stamp holds a control grant in force whose request class contains r."""
    return any(holder in kernel and r in cls for holder, cls in grants.values())


def p5_deciding(grants: dict, decider: str, r: str) -> bool:
    """The negated reading: 'the deciding kernel instance holds a control grant ...'."""
    return any(holder == decider and r in cls for holder, cls in grants.values())


def guard(req: dict) -> bool:
    """G with Part XIII's conjuncts: well-formed (G1), P5 (G3), P6 (G4), X = force >= price (G5)."""
    return req["well_formed"] and req["p5"] and req["p6"] and req["force"] >= req["price"]


def authz(req: dict) -> bool:
    return req["authorized"]


def admit(req: dict) -> bool:
    return guard(req) and authz(req)


def run_admission() -> None:
    req = {"well_formed": True, "p5": True, "p6": True, "authorized": True, "force": 2, "price": 5}
    check("admit-further-conjuncts", not admit(req) and admit(dict(req, force=5)),
          "a request whose force is below its price is refused; with force equal to the price it is admitted")

    def guard_without_x(r: dict) -> bool:
        return r["well_formed"] and r["p5"] and r["p6"]

    control("admit-two-conjuncts", guard_without_x(req) and authz(req),
            "every further conjunct of a part is a conjunct of G or A",
            "the predicate without the price conjunct admits it")

    grants = {"g0": ("k", frozenset({"issue"})), "g1": ("k2", frozenset({"deploy"}))}
    kernel = {"k", "k2"}
    check("admit-p5-predicate",
          p5_holds(grants, kernel, "deploy") and not p5_holds(grants, kernel, "delete"),
          "P5 holds for a request in the class of some grant in force, and fails for one in no class")
    control("admit-p5-deciding-instance",
            p5_deciding(grants, "k", "deploy") != p5_deciding(grants, "k2", "deploy"),
            "G3 is a predicate of the state and the request",
            "a G3 that names the deciding instance gives two values for one state and one request")


def main() -> int:
    run_fe6()
    run_fe9()
    run_fe12()
    run_authority()
    run_trace()
    run_admission()
    for ok, line in RESULTS:
        print(("PASS " if ok else "FAIL ") + line)
    n_ok = sum(ok for ok, _ in RESULTS)
    n_ctrl = sum(1 for _, line in RESULTS if line.startswith("control"))
    print(f"{n_ok}/{len(RESULTS)} PASS ({len(RESULTS) - n_ctrl} checks, {n_ctrl} controls)")
    return 0 if n_ok == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
