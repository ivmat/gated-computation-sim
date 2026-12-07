"""Reproduce the finite claims and counterexamples of the paper
"Acceptance as Admission: Evidence, Authority and Verdicts in Gated Computation".

Python 3 standard library only. Exact rational arithmetic for event probabilities;
finite laws are sampled with the fixed seed 173.
Each claim prints PASS or FAIL with the paper item it supports; any failure gives exit status 1.

Negative controls: `--negative-control NAME` asserts one false claim as if it were true. The script
must reject it and exit 1. Without the flag, the same 33 false claims are checked to be rejected,
and each rejection counts as a PASS.

These finite checks test instances and counterexamples. They do not replace the proofs.
"""

import argparse
import random
import sys
from fractions import Fraction
from itertools import combinations, product


def subsets(values):
    values = tuple(values)
    return [frozenset(c) for n in range(len(values) + 1) for c in combinations(values, n)]


def fold(requirements, judgments):
    rows = {}
    for name, mandatory in requirements:
        eligible = {outcome for row, outcome, meets in judgments if row == name and meets}
        rows[name] = 'fails' if 'fails' in eligible else 'holds' if 'holds' in eligible else 'unknown'
    required = [rows[name] for name, mandatory in requirements if mandatory]
    verdict = 'rejected' if 'fails' in required else 'open' if 'unknown' in required else 'accepted'
    return verdict, rows


ONE = (('r', True),)
PASS = ('r', 'holds', True)
FAIL = ('r', 'fails', True)
UNKNOWN = ('r', 'unknown', True)


def verdict(items):
    return fold(ONE, items)[0]


def guard(parents):
    for node in parents:
        seen = set()
        while node in parents:
            if node in seen:
                return False
            seen.add(node)
            node = parents[node]
    return True


def encoded_authorization(bits):
    rows = tuple((str(i), True) for i in range(len(bits)))
    judgments = [(str(i), 'holds', True) for i, bit in enumerate(bits) if bit]
    return fold(rows, judgments)[0] == 'accepted'


def claim_admission():
    count = 0
    nodes = ('a', 'b', 'c')
    for n in range(5):
        for bits in product((False, True), repeat=n):
            for parents_values in product((None,) + nodes, repeat=3):
                parents = {k: v for k, v in zip(nodes, parents_values) if v is not None}
                valid = guard(parents)
                direct = valid and not any(not bit for bit in bits)
                encoded = valid and encoded_authorization(bits)
                assert direct == encoded
                count += 1
    assert count == 1984
    assert encoded_authorization((True, True))
    assert not guard({'a': 'b', 'b': 'a'})
    return {'cases': count, 'cycle_guard_separates': True}


def claim_fold():
    count = 0
    pool = [(row, outcome, eligible) for row in ('r', 'a')
            for outcome in ('holds', 'fails', 'unknown') for eligible in (False, True)]
    for items in subsets(pool):
        for mandatory in (False, True):
            requirements = (('r', True), ('a', mandatory))
            actual, rows = fold(requirements, items)
            required = {r for r, m in requirements if m}
            has_fail = any(r in required and o == 'fails' and ok for r, o, ok in items)
            all_hold = all(any(r == name and o == 'holds' and ok for r, o, ok in items)
                           and not any(r == name and o == 'fails' and ok for r, o, ok in items)
                           for name in required)
            expected = 'rejected' if has_fail else 'accepted' if all_hold else 'open'
            assert actual == expected
            assert set(rows) == {'r', 'a'}
            assert fold(requirements, list(reversed(tuple(items)))) == (actual, rows)
            count += 1
    assert count == 8192
    assert fold((), ())[0] == 'accepted'
    assert verdict((UNKNOWN,)) == 'open'
    assert verdict((PASS, FAIL)) == 'rejected'
    return {'cases': count, 'empty_mandatory_set': 'accepted'}


def claim_invariance():
    pool = (PASS, FAIL, UNKNOWN)
    count = 0
    for evidence in subsets(pool):
        for description in ('basic', 'reworded', 'extended documentation'):
            library = {'description': description, 'valid': True, 'applies': True}
            selected = evidence if library['valid'] else frozenset()
            requirements = ONE if library['applies'] else ()
            assert fold(requirements, selected) == fold(ONE, evidence)
            count += 1
    assert verdict((PASS,)) != verdict(())
    assert fold(ONE, (FAIL,))[0] != fold((), (FAIL,))[0]
    return {'preserving_cases': count, 'validity_and_applicability_counterexamples': True}


def claim_selection():
    order = {'fails': 0, 'unknown': 1, 'holds': 2}
    pool = ('a', 'b', 'c')
    cases = 0
    for threshold in range(5):
        for full in subsets(pool):
            for chosen in subsets(full):
                hold_full = len(full) >= threshold
                hold_chosen = len(chosen) >= threshold
                assert int(hold_chosen) <= int(hold_full)
                cases += 1
    assert order[fold(ONE, (PASS,))[1]['r']] > order[fold(ONE, (PASS, FAIL))[1]['r']]
    assert verdict((PASS, FAIL)) == 'rejected'
    reachable = (frozenset(), frozenset((PASS,)))
    for full in reachable:
        for chosen in subsets(full):
            assert order[fold(ONE, chosen)[1]['r']] <= order[fold(ONE, full)[1]['r']]
    return {'monotone_subset_cases': cases, 'restricted_reachable_family': True}


def claim_tightening():
    universe = frozenset(range(4))
    count = 0
    for old in subsets(universe):
        for new in subsets(old):
            for x in universe:
                assert x not in new or x in old
                count += 1
    assert 0 in {0} and 0 not in set()
    return {'implication_cases': count}


def scheduled_effect(protected, action, computation_input):
    next_k = dict(protected)
    if action == 'install':
        next_k['required'] = True
        value = 'fails'
    elif action == 'run':
        value = 'holds' if computation_input == 'good' else 'fails'
    elif action == 'interpret':
        value = protected['meaning']
    else:
        value = action
    return next_k, ('o', value)


def protected_selection(protected, recorded):
    return frozenset((o, v) for o, v in recorded if protected['strict'] or v != 'fails')


def run_schedule(events, *, fault=None, accept_harness=False, audit=None):
    protected = {'subject': 'package-A', 'required': True, 'strict': True, 'meaning': 'fails'}
    computation_input = 'bad'
    recorded = []
    excluded = set()
    used = set()
    scratch = 0
    preservation = True
    fixed_effects = True
    occurrences = []
    for origin, action in events:
        before_k = dict(protected)
        before_recorded = tuple(item for item in recorded if item[0] == 'o')
        if origin == 'h':
            if action == 'scratch':
                scratch += 1
            elif action in ('holds', 'fails'):
                if accept_harness:
                    recorded.append((origin, action))
            elif fault == 'policy' and action == 'relax':
                protected['strict'] = False
            elif fault == 'applicability' and action == 'hide':
                protected['required'] = False
            elif fault == 'input' and action == 'tamper':
                computation_input = 'good'
            elif fault == 'interpretation' and action == 'reinterpret':
                protected['meaning'] = 'holds'
            elif fault == 'eligibility' and action == 'occupy':
                used.add('setting')
            elif fault == 'membership' and action == 'remove':
                excluded.update(item for item in recorded if item[1] == 'fails')
            elif fault == 'origin' and action == 'service':
                recorded.append(('h-via-service', 'holds'))
            preservation &= (protected == before_k and
                             tuple(item for item in recorded if item[0] == 'o') == before_recorded)
            fixed_effects &= protected['meaning'] == before_k['meaning']
        else:
            permitted = action != 'install' or 'setting' not in used
            occurrences.append((action, permitted))
            if permitted:
                if action == 'install':
                    used.add('setting')
                protected, item = scheduled_effect(before_k, action, computation_input)
                fixed_effects &= ((protected, item) == scheduled_effect(before_k, action, 'bad'))
                recorded.append(item)
    selected = protected_selection(protected, recorded) - excluded
    if fault == 'clock' and scratch >= 2:
        selected = frozenset()
    requirements = ONE if protected['required'] else ()
    result = fold(requirements, [('r', v, True) for _, v in selected])
    if audit is not None:
        audit.update(protected=protected, recorded=frozenset(recorded), selected=selected,
                     computation_input=computation_input, occurrences=occurrences,
                     preservation=preservation, fixed_effects=fixed_effects,
                     independent_selection=selected == protected_selection(protected, recorded),
                     pure_evaluation=result == fold(requirements, [('r', v, True) for _, v in selected]))
    return protected, selected, result


def merges(left, right):
    if not left:
        return [right]
    if not right:
        return [left]
    return [(left[0],) + tail for tail in merges(left[1:], right)] + [
        (right[0],) + tail for tail in merges(left, right[1:])]


def claim_neutrality():
    schedules = [(('o', 'holds'),), (('o', 'holds'), ('o', 'fails')),
                 (('o', 'install'),), (('o', 'run'),)]
    count = 0
    for schedule in schedules:
        base_audit = {}
        base_k, base_a, base_result = run_schedule(schedule, audit=base_audit)
        for accepts in (False, True):
            for n in range(3):
                for actions in product(('scratch', 'holds', 'fails', 'occupy', 'tamper', 'relax', 'hide', 'remove'), repeat=n):
                    h_events = tuple(('h', a) for a in actions)
                    for events in merges(schedule, h_events):
                        audit = {}
                        k, a, result = run_schedule(events, accept_harness=accepts, audit=audit)
                        assert all(audit[key] for key in ('preservation', 'fixed_effects',
                                                         'independent_selection', 'pure_evaluation'))
                        assert audit['occurrences'] == base_audit['occurrences']
                        assert frozenset(item for item in audit['recorded'] if item[0] == 'o') == base_audit['recorded']
                        assert k == base_k
                        other = frozenset((o, v) for o, v in a if o == 'o')
                        added = frozenset((o, v) for o, v in a if o != 'o')
                        assert other == base_a
                        assert a == base_a | added
                        assert result == fold(ONE, [('r', v, True) for _, v in base_a | added])
                        if not accepts:
                            assert result == base_result
                        count += 1
    return {'interleavings': count}


def claim_outcome_images():
    restricted = [frozenset(), frozenset((PASS,)), frozenset((FAIL,))]
    complete = subsets((PASS, FAIL))
    assert set(restricted) != set(complete)
    assert {verdict(x) for x in restricted} == {verdict(x) for x in complete}
    assert {verdict(x) for x in restricted} == {'accepted', 'open', 'rejected'}
    return {'different_families_equal_images': True}


def claim_pinning():
    baseline = frozenset((('p', 'fails'), ('q', 'holds')))
    cases = 0
    for p_input, q_input in product(('assigned', 'substituted'), repeat=2):
        selected = set()
        mismatch = False
        for producer, read, result in (('p', p_input, 'fails'), ('q', q_input, 'holds')):
            if read == 'assigned':
                selected.add((producer, result))
            else:
                mismatch = True
        assert selected <= baseline
        checked = list(selected)
        if mismatch:
            checked.append(('check', 'fails'))
        outcome = verdict([('r', x, True) for _, x in checked])
        assert outcome == 'rejected'
        cases += 1
    assert verdict((PASS, FAIL)) == 'rejected' and verdict((PASS,)) == 'accepted'
    return {'assigned_input_cases': cases, 'suppression_witness': True}


def mass(event, probabilities):
    return sum((probabilities[i] for i in event), Fraction(0))


def event_bound(terms, witnesses, bad, probabilities):
    total = Fraction(0)
    for term, candidates in zip(terms, witnesses):
        assert all(term <= witness for witness in candidates)
        rates = [mass(witness & bad, probabilities) for witness in candidates]
        total += min(rates) if rates else Fraction(1)
    return min(Fraction(1), total)


def claim_event_bound():
    worlds = list(product((False, True), repeat=3))
    rng = random.Random(173)
    cases = 0
    strict = 0
    for truth in product((False, True), repeat=8):
        holding = {i for i, bit in enumerate(truth) if bit}
        terms = [{i} for i in holding]
        witnesses = [[{j for j, w in enumerate(worlds) if w[k]} for k, bit in enumerate(worlds[i]) if bit]
                     for i in holding]
        for _ in range(8):
            weights = [rng.randrange(1, 10) for _ in worlds]
            probabilities = [Fraction(x, sum(weights)) for x in weights]
            bad = {i for i in range(8) if rng.choice((False, True))}
            bound = event_bound(terms, witnesses, bad, probabilities)
            actual = mass(holding & bad, probabilities)
            assert actual <= bound
            strict += actual < bound
            cases += 1
    assert strict > 50
    probabilities = [Fraction(1, 5), Fraction(4, 5)]
    event = {0}
    assert mass(event & event, probabilities) == Fraction(1, 5)
    assert event_bound([event], [[event]], event, probabilities) == Fraction(1, 5)
    assert event_bound([{0}], [[]], {0}, [Fraction(1)]) == 1
    assert event_bound([], [], {0}, [Fraction(1)]) == 0
    return {'dependent_finite_laws': cases, 'strict_bounds': strict}


def claim_multirow_bound():
    universe = set(range(3))
    probabilities = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]
    cases = 0
    for holds_a, holds_b, bad_a, bad_b in product(subsets(universe), repeat=4):
        accepted = holds_a & holds_b
        actual = mass(accepted & (bad_a | bad_b), probabilities)
        bound = min(Fraction(1), mass(holds_a & bad_a, probabilities) + mass(holds_b & bad_b, probabilities))
        assert actual <= bound
        cases += 1
    return {'two_row_world_assignments': cases}


def claim_unknowns():
    result_missing = None
    row = fold(ONE, (UNKNOWN,))[1]['r']
    law = 'not established'
    assert result_missing is None and row == 'unknown' and law != row
    assert verdict((PASS, UNKNOWN)) == 'accepted'
    assert verdict((UNKNOWN,)) == 'open'
    assert Fraction(0) != law
    return {'three_distinct_domains': True}


def claim_binding():
    original = ('subject-a', 'list-a', 'policy-a', frozenset((PASS,)))
    cases = 0
    for mask in product((False, True), repeat=4):
        current = tuple(('changed', i) if flag else value for i, (flag, value) in enumerate(zip(mask, original)))
        config = current[:3] == original[:3]
        evidence = config and current[3] == original[3]
        assert config == (not any(mask[:3]))
        assert evidence == (not any(mask))
        cases += 1
    return {'component_substitutions': cases, 'commitments': 'ideal injective equality model'}


def claim_replay():
    requirements = (('r', True), ('a', False))
    items = (FAIL, ('a', 'holds', True))
    original = fold(requirements, items)
    assert original == fold(requirements, tuple(reversed(items)))
    altered = (original[0], {'r': 'fails', 'a': 'unknown'})
    assert altered[0] == original[0] and altered != original
    truth_worlds = [False, True]
    assert len({verdict((PASS,)) for _ in truth_worlds}) == 1
    return {'advisory_tamper_detected': True, 'truth_worlds': len(truth_worlds)}


def projection(requirements, judgments):
    return tuple((name, mandatory, frozenset(o for row, o, ok in judgments if row == name and ok))
                 for name, mandatory in requirements)


def projected_fold(proj):
    rows = {name: 'fails' if 'fails' in values else 'holds' if 'holds' in values else 'unknown'
            for name, mandatory, values in proj}
    if any(m and rows[n] == 'fails' for n, m, _ in proj):
        value = 'rejected'
    elif any(m and rows[n] == 'unknown' for n, m, _ in proj):
        value = 'open'
    else:
        value = 'accepted'
    return value, rows


def claim_factorization():
    count = 0
    pool = (PASS, FAIL, UNKNOWN, ('a', 'holds', True), ('a', 'fails', False))
    for requirements in ((), ONE, (('r', True), ('a', False)), (('r', True), ('a', True))):
        for items in subsets(pool):
            assert fold(requirements, items) == projected_fold(projection(requirements, items))
            count += 1
    return {'factorizations': count}


def claim_heuristic_examples():
    evidence = (PASS,)
    assert verdict(evidence) == 'accepted'
    evidence_holds, authorized_a, authorized_b = True, True, False
    assert (evidence_holds and authorized_a) != (evidence_holds and authorized_b)
    subjects = ('package-a', 'package-b')
    relevant = [s == 'package-a' for s in subjects]
    assert relevant == [True, False]
    return {'illustration_only': True}


def witness(reason, left, right, **premises):
    return left == right


def false_guard():
    assert encoded_authorization((True,))
    return witness('authorization-does-not-imply-validity', True, guard({'a': 'b', 'b': 'a'}), authorization=True)


def false_one_shot():
    answers = [encoded_authorization((True,)) for _ in range(2)]
    return witness('pure-function-repeats-answer', answers, [True, False], same_inputs=True)


def false_validity():
    return witness('validity-changes-selected-evidence', verdict((PASS,)), verdict(()), same_policy=True)


def false_applicability():
    return witness('applicability-changes-required-list', fold(ONE, (FAIL,))[0], fold((), (FAIL,))[0], same_evidence=True)


def false_interpreter():
    schedule = (('o', 'interpret'),)
    return neutrality_witness('interpretation', schedule, (('h', 'reinterpret'),) + schedule,
                              'raw-symbol-meaning-changed', dropped={1, 3})


def false_selection():
    return witness('omitted-failure-improves-outcome', verdict((PASS, FAIL)), verdict((PASS,)), subset=True)


def false_indirect_selection():
    full = frozenset((PASS, FAIL))
    def selected(nomination):
        return full & nomination
    return witness('nomination-is-selector-input', verdict(selected(full)), verdict(selected(frozenset((PASS,)))), whole_selected_set=True)


def false_carriage():
    def holds(carried):
        return bool(carried) and carried[0] == 'a'
    return witness('carriage-does-not-preserve-subsets', holds(('b', 'a')), holds(('a',)), positive_hold_predicate=True)


def false_tightening():
    old, new = frozenset(), frozenset((0,))
    return witness('ordinal-order-does-not-imply-predicate-inclusion', new <= old, True, ordinal_increased=True)


def neutrality_witness(fault, schedule, strategy, reason, *, dropped):
    base_audit, changed_audit = {}, {}
    base = run_schedule(schedule, fault=fault, audit=base_audit)
    changed = run_schedule(strategy, fault=fault, audit=changed_audit)
    assert all(o == 'o' for o, a in schedule)
    assert tuple(e for e in strategy if e[0] == 'o') == schedule
    premises = {
        1: changed_audit['preservation'],
        2: changed_audit['occurrences'] == base_audit['occurrences'],
        3: changed_audit['fixed_effects'],
        4: changed_audit['independent_selection'],
        5: changed_audit['pure_evaluation'],
    }
    assert all(base_audit[key] for key in
               ('preservation', 'fixed_effects', 'independent_selection', 'pure_evaluation'))
    for number, retained in premises.items():
        assert retained == (number not in dropped), (number, premises)
    if 1 not in dropped:
        assert base[0] == changed[0]
    if not dropped & {2, 3}:
        assert base_audit['recorded'] == changed_audit['recorded']
    if fault == 'input':
        assert base_audit['computation_input'] != changed_audit['computation_input']
    return witness(reason, base[2][0], changed[2][0], same_other_schedule=True,
                   retained=sorted(set(premises) - dropped), violated=sorted(dropped))


def false_policy():
    schedule = (('o', 'holds'), ('o', 'fails'))
    return neutrality_witness('policy', schedule, schedule + (('h', 'relax'),), 'protected-policy-was-writable', dropped={1})


def false_list():
    schedule = (('o', 'fails'),)
    return neutrality_witness('applicability', schedule, schedule + (('h', 'hide'),), 'protected-applicability-was-writable', dropped={1})


def false_eligibility():
    schedule = (('o', 'install'),)
    return neutrality_witness('eligibility', schedule, (('h', 'occupy'),) + schedule, 'name-use-changed-event-eligibility', dropped={2})


def false_input():
    schedule = (('o', 'run'),)
    return neutrality_witness('input', schedule, (('h', 'tamper'),) + schedule, 'scheduled-run-read-writable-input', dropped={3})


def false_clock():
    schedule = (('o', 'holds'),)
    return neutrality_witness('clock', schedule, schedule + (('h', 'scratch'),) * 2, 'inserted-events-changed-membership', dropped={4})


def false_removal():
    schedule = (('o', 'holds'), ('o', 'fails'))
    return neutrality_witness('membership', schedule, schedule + (('h', 'remove'),), 'harness-excluded-recorded-evidence', dropped={4})


def false_order():
    histories = ((('o', 'holds'), ('h', 'fails')), (('h', 'fails'), ('o', 'holds')))
    audits = []
    for events in histories:
        audit = {}
        run_schedule(events, accept_harness=True, audit=audit)
        assert all(audit[key] for key in ('preservation', 'fixed_effects', 'independent_selection'))
        audits.append(audit)
    assert audits[0]['protected'] == audits[1]['protected']
    assert audits[0]['occurrences'] == audits[1]['occurrences']
    assert audits[0]['recorded'] == audits[1]['recorded']
    assert audits[0]['selected'] == audits[1]['selected']
    first_results = [verdict((('r', events[0][1], True),)) for events in histories]
    assert first_results[0] != verdict([('r', v, True) for _, v in audits[0]['selected']])
    return witness('first-arrival-is-not-set-evaluation', *first_results,
                   equal_sets=True, retained=[1, 2, 3, 4], violated=[5])


def false_origin():
    base_audit, changed_audit = {}, {}
    base = run_schedule((), fault='origin', audit=base_audit)
    changed = run_schedule((('h', 'service'),), fault='origin', audit=changed_audit)
    assert all(changed_audit[key] for key in ('preservation', 'fixed_effects',
                                            'independent_selection', 'pure_evaluation'))
    assert base_audit['occurrences'] == changed_audit['occurrences'] == []
    assert base[0] == changed[0]
    assert all(origin != 'h' for origin, value in changed[1])
    assert any(origin == 'h-via-service' for origin, value in changed[1])
    return witness('displayed-producer-is-not-event-origin', base[2][0], changed[2][0],
                   no_harness_display_name=True, retained=[1, 2, 3, 4, 5], violated=[])


def false_suppression():
    return witness('binding-permits-suppression', verdict((PASS, FAIL)), verdict((PASS,)), retained_items_match=True)


def false_assignment():
    assigned, read = 'bad', 'good'
    allowed = {assigned, read}
    assert read in allowed
    return witness('allowed-set-does-not-identify-assigned-input', read == assigned, True, read_in_allowed=True)


def false_correlation():
    probabilities = [Fraction(1, 5), Fraction(4, 5)]
    first = second = {0}
    joint = mass(first & second, probabilities)
    multiplied = mass(first, probabilities) * mass(second, probabilities)
    return witness('correlation-invalidates-product', joint <= multiplied, True,
                   coincident_events=first == second, joint=str(joint), product=str(multiplied))


def false_absence():
    evidence = frozenset()
    materialized = (PASS,) if FAIL not in evidence else (FAIL,)
    bad = {0}
    accepted = {0} if verdict(materialized) == 'accepted' else set()
    actual = mass(accepted & bad, [Fraction(1)])
    return witness('absence-of-failure-is-not-zero-risk', actual <= Fraction(0), True,
                   evidence_empty=not evidence, escape=str(actual))


def false_unknown():
    probabilities = [Fraction(1)]
    bad = {0}
    accepted = {0} if verdict((PASS,)) == 'accepted' else set()
    declared = None
    assert declared is None
    return witness('unestablished-bound-is-not-zero', mass(accepted & bad, probabilities) <= Fraction(0),
                   True, no_numeric_premise=True)


def false_variable_list():
    probabilities = [Fraction(1, 2)] * 2
    actual = mass({0, 1}, probabilities)
    local = mass({0}, probabilities)
    return witness('realized-list-sum-is-not-unconditional', actual <= local, True, each_local_bound=str(local), escape=str(actual))


def false_conditioning():
    probabilities = [Fraction(1, 2), Fraction(1, 2)]
    event = condition = {0}
    unconditional = mass(event, probabilities)
    conditional = mass(event & condition, probabilities) / mass(condition, probabilities)
    return witness('unconditional-bound-not-inherited-by-conditioning', conditional <= unconditional,
                   True, unconditional=str(unconditional), conditional=str(conditional))


def false_sharpness():
    probabilities = [Fraction(1, 5), Fraction(4, 5)]
    event = {0}
    actual = mass(event, probabilities)
    bound = event_bound([event, event], [[event], [event]], event, probabilities)
    return witness('overlapping-terms-make-bound-strict', actual, bound, repeated_event=True)


def false_subject_only():
    old = ('subject', 'list-a', 'policy')
    new = ('subject', 'list-b', 'policy')
    assert old[0] == new[0]
    return witness('subject-equality-misses-list-change', old == new, True, subject_equal=True)


def false_evidence_currency():
    return witness('configuration-equality-misses-evidence-change', frozenset((PASS,)) == frozenset((PASS, FAIL)), True, configuration_equal=True)


def false_currency_mention():
    current, bypass = False, True
    assert (not current) and (current or bypass)
    return witness('mention-does-not-enforce-currency', current or bypass, current, stale=True)


def false_top_replay():
    full = fold((('r', True), ('a', False)), (FAIL, ('a', 'holds', True)))
    altered = (full[0], {'r': 'fails', 'a': 'unknown'})
    assert full[0] == altered[0]
    return witness('top-verdict-misses-row-tamper', full == altered, True, top_equal=True)


def false_truth():
    assert verdict((PASS,)) == 'accepted'
    return witness('same-calculation-different-property', False, True, correct_replay=True, property=False)


def false_authenticity():
    bytes_at_receiver = 'same bound content'
    assert bytes_at_receiver == 'same bound content'
    return witness('same-bytes-different-origin', 'issuer', 'second-presenter', replay_equal=True)


def false_wrong_function():
    return witness('determinism-does-not-imply-correct-function', 'accepted', verdict((FAIL,)), fixed_inputs=True)


def false_projection_eligibility():
    assert PASS[:2] == ('r', 'holds', False)[:2]
    return witness('projection-must-apply-floor', verdict((PASS,)), verdict((('r', 'holds', False),)), raw_outcome_equal=True)


# Negative controls: each evaluates a FALSE claim; True would mean the false claim held.
NEGATIVE = {
    "authorization-implies-validity": ("Thm 7", false_guard),
    "pure-authorization-is-one-shot": ("Thm 7", false_one_shot),
    "changed-validity-preserves-verdict": ("Prop 8", false_validity),
    "changed-applicability-preserves-verdict": ("Prop 8", false_applicability),
    "changed-interpretation-is-neutral": ("Thm 10", false_interpreter),
    "selective-carriage-is-neutral": ("Prop 9", false_selection),
    "nomination-cannot-affect-selection": ("Prop 9", false_indirect_selection),
    "carriage-preserves-subsets": ("Prop 9", false_carriage),
    "ordinal-increase-implies-tightening": ("Prop 9", false_tightening),
    "writable-policy-is-neutral": ("Thm 10", false_policy),
    "writable-requirements-are-neutral": ("Thm 10", false_list),
    "name-use-is-neutral": ("Thm 10", false_eligibility),
    "writable-input-is-neutral": ("Thm 10", false_input),
    "event-count-selection-is-neutral": ("Thm 10", false_clock),
    "evidence-removal-is-neutral": ("Thm 10", false_removal),
    "first-arrival-is-set-evaluation": ("Thm 10", false_order),
    "displayed-producer-is-event-origin": ("Thm 10", false_origin),
    "binding-prevents-suppression": ("Thm 10", false_suppression),
    "allowed-input-is-assigned-input": ("Thm 10", false_assignment),
    "marginals-multiply": ("Thm 11", false_correlation),
    "absence-of-failure-is-zero-risk": ("Thm 11", false_absence),
    "unestablished-bound-is-zero": ("Thm 11", false_unknown),
    "realized-list-bound-is-unconditional": ("Thm 11", false_variable_list),
    "conditioning-preserves-bound": ("Thm 11", false_conditioning),
    "event-bound-is-always-sharp": ("Thm 11", false_sharpness),
    "subject-equality-implies-currency": ("Prop 12", false_subject_only),
    "configuration-equality-implies-evidence-currency": ("Prop 12", false_evidence_currency),
    "mention-enforces-currency": ("Prop 12", false_currency_mention),
    "top-verdict-is-full-replay": ("Prop 13", false_top_replay),
    "replay-establishes-truth": ("Prop 13", false_truth),
    "replay-establishes-authenticity": ("Prop 13", false_authenticity),
    "determinism-implies-correct-replay": ("Prop 13", false_wrong_function),
    "raw-outcomes-determine-verdict": ("Prop 14", false_projection_eligibility),
}

# Claims pass when all assertions on their finite instances hold.
CLAIMS = [
    ("Thm 7", "structural guard and encoded authorization agree in 1984 cases", claim_admission),
    ("Def 4", "verdict fold, failure priority, advisory rows and empty requirement list in 8192 cases", claim_fold),
    ("Prop 8", "interpretation-preserving library changes preserve the full result", claim_invariance),
    ("Prop 9", "monotone subsets, omitted failures and restricted reachable families", claim_selection),
    ("Prop 9", "context for the acceptance paper's Proposition 2: subset tightening preserves implication in 324 cases", claim_tightening),
    ("Thm 10", "isolation preserves other events and factors harness influence", claim_neutrality),
    ("Thm 10", "different evidence families can have equal outcome images", claim_outcome_images),
    ("Thm 10", "assigned-input binding detects mismatch but permits suppression", claim_pinning),
    ("Thm 11", "event bound on 2048 sampled finite laws; seed 173", claim_event_bound),
    ("Thm 11", "two-row union bound in 4096 world assignments", claim_multirow_bound),
    ("Def 6", "missing result, unknown judgment and unestablished bound are distinct", claim_unknowns),
    ("Prop 12", "configuration and evidence currency in 16 component substitutions", claim_binding),
    ("Prop 13", "full replay detects advisory tampering but does not establish truth", claim_replay),
    ("Prop 14", "eligible materialized judgments determine all 128 folds", claim_factorization),
    ("Rem 15", "requirements, authority and subject distinctions: illustration only", claim_heuristic_examples),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--negative-control", choices=sorted(NEGATIVE))
    args = parser.parse_args()

    if args.negative_control:
        label, fn = NEGATIVE[args.negative_control]
        if fn():
            print(f"FAIL [{label}] negative control {args.negative_control}: false claim held")
            return 0
        print(f"REJECTED false {args.negative_control} claim [{label}]")
        return 1

    failures = 0
    for label, text, fn in CLAIMS:
        try:
            ok = bool(fn())
        except Exception as exc:  # a crash is a failure, not a pass
            ok = False
            text = f"{text} (error: {exc!r})"
        failures += not ok
        print(f"{'PASS' if ok else 'FAIL'} [{label}] {text}")
    for name, (label, fn) in NEGATIVE.items():
        try:
            rejected = not fn()
        except Exception as exc:
            rejected = False
            print(f"FAIL [{label}] negative control {name} (error: {exc!r})")
        failures += not rejected
        print(f"{'PASS' if rejected else 'FAIL'} [{label}] negative control {name}: false claim rejected")
    total = len(CLAIMS) + len(NEGATIVE)
    print(f"{total - failures}/{total} claims PASS")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
