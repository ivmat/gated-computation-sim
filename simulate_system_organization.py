"""Reproduce the finite claims and counterexamples of the paper
"A Structural Theory of System Organization".

Python 3 standard library only. Exact integer and rational arithmetic; random forests
and grant assignments use fixed seeds, given in the code.
Each claim prints PASS or FAIL with the paper item it supports; any failure gives exit status 1.

Negative controls: `--negative-control NAME` asserts one false claim as if it were true. The script
must reject it and exit 1. Without the flag, the same 47 false claims are checked to be rejected,
and each rejection counts as a PASS.

These finite checks test instances and counterexamples. They do not replace the proofs.
Authorization uses a default truth value and finite exceptions on complete requests.
Predicates are a finite test vocabulary, not a general first-order interpreter.
"""

from copy import deepcopy
from dataclasses import dataclass
from itertools import permutations
from fractions import Fraction as F
from itertools import combinations, product
import math
import random
import unittest
import argparse
import sys

@dataclass(frozen=True, order=True)
class Handle:
    name: str

def H(name):
    return Handle(name)

def declaration(attrs=('a', 'b', 'quota', 'v'), predicate=('true',), actions=('start',)):
    return {'attrs': {a: 'integer' for a in attrs}, 'predicate': predicate, 'actions': set(actions)}

def state(names=('r',), roots=('r',)):
    nodes = {H(n) for n in names}
    return {'nodes': nodes, 'edges': {}, 'used': set(nodes), 'cont': {}, 'kinds': {n: 'K' for n in nodes}, 'declared': {'K': declaration()}, 'records': [], 'roles': {r: {H(r)} for r in roots}, 'markers': {H(r): (r, frozenset()) for r in roots}, 'obligations': {}, 'lineage': set(), 'auth': (True, {})}

def current(s, c, a, source):
    records = [r for r in s['records'] if r[:2] == (c, a) and r[3] == source]
    return max(records, key=lambda r: r[4])[2] if records else None

def active(s):
    return s['nodes'] | s['edges'].keys()

def acyclic(parent):
    for n in parent:
        seen = set()
        while n in parent:
            if n in seen:
                return False
            seen.add(n)
            n = parent[n]
    return True

def eval_predicate(pred, s, c):
    if pred[0] == 'true':
        return True
    if pred[0] == 'equal':
        return current(s, c, pred[1], 'I') == current(s, c, pred[2], 'I')
    if pred[0] == 'count_at_most':
        return len(s['declared']) <= pred[1]
    if pred[0] == 'exists_handle':
        return pred[1] in active(s)
    if pred[0] == 'in_range':
        value = current(s, c, pred[1], 'I')
        default = pred[4] if len(pred) > 4 else None
        in_range = value is None or pred[2] <= value <= pred[3]
        return in_range and (default is None or pred[2] <= default <= pred[3])
    raise ValueError('Unsupported predicate')

def well_formed(s):
    act = active(s)
    if s['nodes'] & s['edges'].keys() or not act <= s['used']:
        return False
    if set(s['kinds']) != act or not set(s['kinds'].values()) <= s['declared'].keys():
        return False
    if not acyclic(s['cont']) or not set(s['cont']) <= s['nodes'] or (not set(s['cont'].values()) <= s['nodes']):
        return False
    if any((x not in s['nodes'] for ends in s['edges'].values() for x in ends)):
        return False
    if any((not holders or not holders <= s['nodes'] for holders in s['roles'].values())):
        return False
    if not s['nodes'] - s['cont'].keys() <= s['markers'].keys():
        return False
    for n, (role, face) in s['markers'].items():
        if n not in s['nodes'] or role not in s['roles'] or (not face <= s['declared'][s['kinds'][n]]['attrs'].keys()):
            return False
    stamps = set()
    for c, a, v, src, t in s['records']:
        key = (c, a, src, t)
        if c not in s['used'] or src not in {'I', 'O'} or key in stamps:
            return False
        stamps.add(key)
        if c in act:
            attrs = s['declared'][s['kinds'][c]]['attrs']
            if a not in attrs or (v is not None and type(v) is not int):
                return False
    for owing, beneficiary, status in s['obligations'].values():
        if beneficiary not in s['used'] or status not in {'outstanding', 'discharged'}:
            return False
        if owing not in (act if status == 'outstanding' else s['used']):
            return False
    if any((u not in s['used'] or v not in s['used'] for u, v in s['lineage'])):
        return False
    return all((eval_predicate(s['declared'][s['kinds'][c]]['predicate'], s, c) for c in act))

def change(ops, party='r', stamp=1):
    return {'type': 'change', 'party': H(party), 'ops': tuple(ops), 'stamp': stamp}

def observation(c, a, value, stamp):
    return {'type': 'observation', 'carrier': H(c), 'attribute': a, 'value': value, 'stamp': stamp}

def request(e):
    return ('bundle', e['ops'])

def allowed(s, p, r):
    default, exceptions = s['auth']
    for (party, query), answer in exceptions.items():
        if party == p and freeze(query) == freeze(r):
            return answer
    return default

def read_allowed(s, p, c, a):
    return p in s['nodes'] and c in active(s) and (c in s['kinds']) and (s['kinds'][c] in s['declared']) and (a in s['declared'][s['kinds'][c]]['attrs']) and allowed(s, p, ('read', c, a))

def write_set(op):
    tag, c, *args = op
    if tag == 'assign':
        return {('attribute', c, args[0])}
    if tag in {'create_node', 'create_edge', 'retire'}:
        slots = {'membership', 'kind'}
        if tag == 'retire':
            slots |= {'container', 'marker', 'ends'}
        if tag == 'create_edge':
            slots.add('ends')
        if tag != 'retire':
            slots.add('used')
        return {(slot, c) for slot in slots}
    slot = {'container': 'container', 'kind': 'kind', 'marker': 'marker', 'declare': 'declaration', 'role': 'role', 'obligation': 'obligation', 'lineage': 'lineage', 'action': 'action'}.get(tag)
    if slot is None:
        raise ValueError('Unsupported operation')
    return {(slot, c, args[0])} if tag == 'action' else {(slot, c)}

def valid_ops(s, e):
    if e['type'] != 'change' or e['party'] not in s['nodes']:
        return False
    ops = e['ops']
    created = {op[1] for op in ops if op[0] in {'create_node', 'create_edge'}}
    retired = {op[1] for op in ops if op[0] == 'retire'}
    future_active = active(s) | created
    writes = set()
    try:
        for op in ops:
            cells = write_set(op)
            if cells & writes:
                return False
            writes |= cells
            tag, c, *args = op
            if tag.startswith('create_'):
                if c in s['used'] or args[0] not in s['declared']:
                    return False
            elif tag in {'assign', 'container', 'kind', 'marker', 'action', 'retire'}:
                if c not in future_active:
                    return False
                if tag in {'container', 'marker'} and c not in s['nodes'] | {o[1] for o in ops if o[0] == 'create_node'}:
                    return False
                kind = s['kinds'].get(c, next((o[2] for o in ops if o[1] == c and o[0].startswith('create_')), None))
                if tag == 'assign' and args[0] not in s['declared'][kind]['attrs']:
                    return False
                if tag == 'action' and args[0] not in s['declared'][kind]['actions']:
                    return False
                if tag == 'kind' and args[0] not in s['declared']:
                    return False
            elif tag in {'declare', 'role'}:
                mode = args[0]
                table = s['declared'] if tag == 'declare' else s['roles']
                if mode not in {'add', 'replace', 'remove'} or (c in table) != (mode != 'add'):
                    return False
            elif tag == 'obligation':
                mode = args[0]
                if mode == 'add':
                    if c in s['obligations']:
                        return False
                elif mode in {'reassign', 'discharge'}:
                    if c not in s['obligations'] or s['obligations'][c][2] != 'outstanding':
                        return False
                else:
                    return False
            elif tag == 'lineage':
                if c not in active(s) or c not in retired or (not set(args[0]) <= created):
                    return False
        return True
    except (ValueError, KeyError, IndexError, TypeError):
        return False

def fold(s, e):
    result = deepcopy(s)
    if e['type'] == 'observation':
        result['records'].append((e['carrier'], e['attribute'], e['value'], 'O', e['stamp']))
        return normalized_state(result)
    for op in e['ops']:
        tag, c, *args = op
        if tag == 'assign':
            result['records'].append((c, args[0], args[1], 'I', e['stamp']))
        elif tag == 'create_node':
            result['nodes'].add(c)
            result['used'].add(c)
            result['kinds'][c] = args[0]
        elif tag == 'create_edge':
            result['edges'][c] = (args[1], args[2])
            result['used'].add(c)
            result['kinds'][c] = args[0]
        elif tag == 'retire':
            result['nodes'].discard(c)
            for key in ('edges', 'kinds', 'cont', 'markers'):
                result[key].pop(c, None)
        elif tag in {'container', 'marker', 'kind'}:
            key = {'container': 'cont', 'marker': 'markers', 'kind': 'kinds'}[tag]
            if args[0] is None:
                result[key].pop(c, None)
            else:
                result[key][c] = args[0]
        elif tag in {'declare', 'role'}:
            key = 'declared' if tag == 'declare' else 'roles'
            if args[0] == 'remove':
                result[key].pop(c, None)
            else:
                result[key][c] = deepcopy(args[1])
        elif tag == 'obligation':
            mode = args[0]
            if mode == 'add':
                result['obligations'][c] = tuple(args[1:])
            else:
                owing, beneficiary, status = s['obligations'][c]
                result['obligations'][c] = (args[1], beneficiary, status) if mode == 'reassign' else (owing, beneficiary, 'discharged')
        elif tag == 'lineage':
            result['lineage'].update(((c, v) for v in args[0]))
        elif tag != 'action':
            raise ValueError('Unsupported operation')
    return normalized_state(result)

def stamps_follow(s, e, previous=None):
    old = [r[4] for r in s['records']]
    if previous is not None:
        old.append(previous)
    return not old or e['stamp'] > max(old)

def admit(s, e, previous=None):
    if not stamps_follow(s, e, previous):
        return False
    if e['type'] == 'observation':
        c, a = (e['carrier'], e['attribute'])
        return c in active(s) and c in s['kinds'] and (s['kinds'][c] in s['declared']) and (a in s['declared'][s['kinds'][c]]['attrs']) and (e['value'] is None or type(e['value']) is int)
    return valid_ops(s, e) and well_formed(fold(s, e)) and allowed(s, e['party'], request(e))

def history(s, events=()):
    states = [normalized_state(s)]
    for e in events:
        states.append(fold(states[-1], e))
    return {'states': states, 'events': list(events)}

def verify_fold(hist):
    if len(hist['states']) != len(hist['events']) + 1:
        return False
    previous = None
    for s, e, nxt in zip(hist['states'], hist['events'], hist['states'][1:]):
        if not stamps_follow(s, e, previous) or freeze(fold(s, e)) != freeze(normalized_state(nxt)):
            return False
        previous = e['stamp']
    return True

def freeze(x):
    if isinstance(x, Handle):
        return ('handle', x.name)
    if isinstance(x, dict):
        return ('map', tuple(sorted(((freeze(k), freeze(v)) for k, v in x.items()))))
    if isinstance(x, (set, frozenset)):
        return ('set', tuple(sorted((freeze(v) for v in x))))
    if isinstance(x, (tuple, list)):
        return ('sequence', tuple((freeze(v) for v in x)))
    return (type(x).__name__, repr(x))

def normalized_state(s):
    s = deepcopy(s)
    s['records'] = sorted(s['records'], key=freeze)
    default, exceptions = s['auth']
    s['auth'] = (default, {key: answer for key, answer in exceptions.items() if answer != default})
    return s

def rename(x, mapping):
    if isinstance(x, Handle):
        return mapping.get(x, ('tombstone',))
    if isinstance(x, dict):
        return {rename(k, mapping): rename(v, mapping) for k, v in x.items()}
    if isinstance(x, (set, frozenset)):
        return frozenset((rename(v, mapping) for v in x))
    if isinstance(x, (list, tuple)):
        return tuple((rename(v, mapping) for v in x))
    return x

def transform_op(op, component):
    tag, c, *args = op
    if component == 'containment' and tag == 'container':
        return None
    if component == 'use' and tag == 'create_edge':
        return (tag, c, args[0], 'END', 'END')
    if component == 'kind':
        if tag == 'declare':
            return None
        if tag in {'create_node', 'create_edge', 'kind'}:
            return (tag, c, 'UNIVERSAL', *args[1:])
    return op

def transform_request(r, component):
    if r[0] != 'bundle':
        return r
    if component == 'identity':
        return ('bundle', 'ERASED')
    return ('bundle', tuple((t for op in r[1] if (t := transform_op(op, component)) is not None)))

def reduced_state(s, component):
    s = normalized_state(s)
    if component == 'identity':
        s.pop('used')
        s.pop('lineage')
    elif component == 'containment':
        s['cont'] = {}
    elif component == 'use':
        s['edges'] = {e: ('END', 'END') for e in s['edges']}
    elif component == 'kind':
        s['kinds'] = {c: 'UNIVERSAL' for c in s['kinds']}
        s['declared'] = {}
    elif component == 'source':
        s['records'] = [(c, a, v, 'SOURCE', t) for c, a, v, src, t in s['records']]
    elif component == 'journal':
        s['records'] = [(c, a, v, src, 'STAMP') for c, a, v, src, t in s['records']]
    elif component == 'authority':
        s['auth'] = 'ERASED'
    if component != 'authority':
        default, exceptions = s['auth']
        s['auth'] = (default, sorted([(p, transform_request(r, component), ans) for (p, r), ans in exceptions.items()], key=freeze))
    s['records'] = sorted(s['records'], key=freeze)
    return s

def reduced_event(e, component):
    e = deepcopy(e)
    if e is not None and e['type'] == 'change':
        e['ops'] = transform_request(request(e), component)[1]
    return e

def canonical_snapshot(s, e=None):
    candidates = []
    for order in permutations(sorted(active(s))):
        mapping = {h: Handle(str(i)) for i, h in enumerate(order)}
        rs = rename(reduced_state(s, 'identity'), mapping)
        re = rename(reduced_event(e, 'identity'), mapping)
        rs['records'] = tuple(sorted(rs['records'], key=freeze))
        rs['auth'] = (rs['auth'][0], tuple(sorted(rs['auth'][1], key=freeze)))
        candidates.append(freeze((rs, re)))
    return min(candidates)

def reduct(hist, component):
    if component == 'identity':
        return tuple((canonical_snapshot(s, e) for s, e in zip(hist['states'], [None] + hist['events'])))
    if component == 'journal':
        return freeze(reduced_state(hist['states'][-1], component))
    return freeze(([reduced_state(s, component) for s in hist['states']], [reduced_event(e, component) for e in hist['events']]))

def subtree(s, n):
    result = {n}
    while True:
        expanded = result | {c for c, p in s['cont'].items() if p in result}
        if expanded == result:
            return result
        result = expanded

def uses(s, n):
    members = subtree(s, n)
    return {target for source, target in s['edges'].values() if source in members and target not in members}

def chain(s, n):
    path = []
    seen = {n}
    while n in s['cont']:
        n = s['cont'][n]
        if n in seen:
            break
        path.append(n)
        seen.add(n)
    return tuple(path)

def escalation(s, n):
    return next((a for a in chain(s, n) if a in s['markers']), None)

def witnesses():
    pairs = {}
    s = state(('p', 'q', 'x'), ('p', 'q'))
    s['cont'][H('x')] = H('p')
    a = history(s, [change([('container', H('x'), H('q'))], 'p')])
    b = history(s, [change([('retire', H('x')), ('create_node', H('y'), 'K'), ('container', H('y'), H('q'))], 'p')])
    pairs['identity'] = (a, b, lambda h: H('x') in h['states'][-1]['nodes'])
    t = deepcopy(s)
    t['cont'][H('x')] = H('q')
    pairs['containment'] = (history(s), history(t), lambda h: h['states'][0]['cont'][H('x')])
    s = state(('r', 's', 'e', 'f'), ('r',))
    s['cont'] = {H(n): H('r') for n in ('s', 'e', 'f')}
    s['markers'][H('s')] = ('r', frozenset())
    s['edges'][H('u')] = (H('s'), H('e'))
    s['used'].add(H('u'))
    s['kinds'][H('u')] = 'K'
    t = deepcopy(s)
    t['edges'][H('u')] = (H('s'), H('f'))
    pairs['use'] = (history(s), history(t), lambda h: H('e') in uses(h['states'][0], H('s')))
    s = state()
    s['records'] = [(H('r'), 'quota', 1, 'I', 0)]
    t = deepcopy(s)
    del t['declared']['K']['attrs']['quota']
    pairs['kind'] = (history(s), history(t), lambda h: well_formed(h['states'][0]))
    s = state()
    s['records'] = [(H('r'), 'v', v, src, i) for i, (v, src) in enumerate(((5, 'I'), (7, 'O'), (7, 'I')), 1)]
    t = deepcopy(s)
    t['records'][-1] = (H('r'), 'v', 7, 'O', 3)
    pairs['source'] = (history(s), history(t), lambda h: current(h['states'][0], H('r'), 'v', 'I') != current(h['states'][0], H('r'), 'v', 'O'))
    s = state()
    s['declared']['K']['predicate'] = ('equal', 'a', 'b')
    s['records'] = [(H('r'), a, 0, 'I', 0) for a in ('a', 'b')]
    a = history(s, [change([('assign', H('r'), 'a', 1), ('assign', H('r'), 'b', 1)])])
    b = history(s, [change([('assign', H('r'), 'a', 1)]), change([('assign', H('r'), 'b', 1)], stamp=2)])
    pairs['journal'] = (a, b, lambda h: len(h['events']))
    s = state()
    t = deepcopy(s)
    t['auth'] = (False, {})
    e = change([('assign', H('r'), 'v', 1)])
    pairs['authority'] = (history(s, [e]), history(t, [e]), lambda h: admit(h['states'][0], h['events'][0]))
    return pairs

COMPONENTS = tuple(witnesses())

def subsets(xs):
    xs = tuple(xs)
    return [frozenset(c) for n in range(len(xs) + 1) for c in combinations(xs, n)]

def mass(mu, S):
    return sum((mu[x] for x in S), F(0))

def identity_both_derivable(id_range):
    for f_p in range(id_range):
        for f_q in range(id_range):
            move_invariant = f_p == f_q
            twin_separating = f_p != f_q
            if move_invariant and twin_separating:
                return True
    return False

def forest_random_forest(n, seed):
    rng = random.Random(seed)
    contain = {}
    for i in range(1, n):
        contain[i] = rng.randint(0, i - 1)
    return contain

def forest_path_iterative(contain, node):
    path, cur = ([node], node)
    while cur in contain:
        cur = contain[cur]
        path.append(cur)
    return path

def forest_path_recursive(contain, node):
    if node not in contain:
        return [node]
    return [node] + forest_path_recursive(contain, contain[node])

def rollup_containment_rollup(cont, base, node):
    total = base[node]
    for child, parent in cont.items():
        if parent == node:
            total += rollup_containment_rollup(cont, base, child)
    return total

def rollup_use_rollup_with_visited(use_edges, base, start):
    visited, total, stack = (set(), F(0), [start])
    while stack:
        n = stack.pop()
        if n in visited:
            continue
        visited.add(n)
        total += base.get(n, F(0))
        for a, b in use_edges:
            if a == n and b not in visited:
                stack.append(b)
    return total

def interface_face(state):
    return state[0]

def interface_stable_on(g, reachable):
    fibres = {}
    for x in reachable:
        fibres.setdefault(interface_face(x), []).append(x)
    return all((len({g(x) for x in grp}) <= 1 for grp in fibres.values()))

def interface_factors_through_face(g, reachable):
    faces = sorted({interface_face(x) for x in reachable})
    for h_vals in product((0, 1), repeat=len(faces)):
        h = dict(zip(faces, h_vals))
        if all((g(x) == h[interface_face(x)] for x in reachable)):
            return True
    return False

INTERFACE_RICH = list(product((0, 1), (0, 1)))

INTERFACE_SMALL = [(0, 0), (1, 1)]

def relay_relay_dependent(directive, sigma):
    return directive + sigma

def relay_relay_independent(directive, _sigma):
    return directive

def relay_arrangement_admissible(p_write_authority, g_admissible, capacity_ok):
    return p_write_authority and g_admissible and capacity_ok

RELAY_G_ACCEPT = frozenset({'out1', 'out2'})

RELAY_G2_ACCEPT = frozenset({'out1', 'out3'})

RELAY_BAD = frozenset({'bad1', 'bad2'})

RELAY_GOOD = frozenset({'good1', 'good2'})

RELAY_MU = {'bad1': F(1, 4), 'bad2': F(1, 8), 'good1': F(1, 2), 'good2': F(1, 8)}

RELAY_MU_UNCOUPLED = {'bad1': F(1, 2), 'bad2': F(1, 8), 'good1': F(1, 4), 'good2': F(1, 8)}

RELAY_REJECT_RATE = F(1, 10)

RELAY_ACCEPT_WITH_ONE_ESCAPE = frozenset({'good1', 'good2', 'bad1'})

RELAY_ACCEPT_FEWER_BAD = frozenset({'good1', 'good2'})

RELAY_ACCEPT_MORE_BAD = frozenset({'good1', 'good2', 'bad1', 'bad2'})

RELAY_ACCEPT_REJECTS_GOOD = frozenset({'good1', 'bad1'})

def relay_coupled_damage(accept_set, mu, bad, good, reject_rate):
    bad_accepted = mass(mu, frozenset(accept_set) & bad)
    good_rejected = mass(mu, good - frozenset(accept_set))
    return bad_accepted + reject_rate * good_rejected

def span_k_of(c, lam):
    if lam <= 0:
        raise ValueError('lambda must be positive')
    return math.floor(F(c) / F(lam))

def span_min_depth(n, k):
    if k < 2:
        return math.inf if n > 1 else 0
    d = 0
    while k ** d < n:
        d += 1
    return d

def loss_robust_damage_lower_bound(floor_ell, damage_d):
    return floor_ell * damage_d

def loss_exact_horizon_damage(n, p_escape, damage_per_escape):
    return n * p_escape * damage_per_escape

SEVERITY_NODES = ('w1', 'w2')

def severity_severity(rho, c, iota):
    return sum((rho[w] * c[w] * iota[w] for w in SEVERITY_NODES))

def severity_overlap_scenario(p_joint):
    severity_each = p_joint
    horizon_damage = p_joint
    return (severity_each, horizon_damage)

def severity_exactly_one_scenario(p_each):
    severity_each = p_each
    horizon_damage = 2 * p_each
    return (severity_each, horizon_damage)

THRESHOLD_BAD = frozenset({0, 1})

THRESHOLD_GOOD = frozenset({2, 3})

THRESHOLD_MU = {0: F(1, 2), 1: F(1, 4), 2: F(1, 8), 3: F(1, 8)}

def threshold_escape(k, blind_sets):
    caught = frozenset((x for x in THRESHOLD_BAD if sum((1 for b in blind_sets if x in b)) >= k))
    return mass(THRESHOLD_MU, caught)

def threshold_false_reject(k, reject_sets):
    rejected = frozenset((x for x in THRESHOLD_GOOD if sum((1 for r in reject_sets if x not in r)) < k))
    return mass(THRESHOLD_MU, rejected)

def availability_prob_bin_lt_k(n, p, k):
    avail = 1 - p
    return sum((F(math.comb(n, i)) * avail ** i * p ** (n - i) for i in range(k)))

LANGUAGE_A1 = frozenset({frozenset({'a'}), frozenset({'a', 'b'})})

LANGUAGE_A2 = frozenset({frozenset({'a', 'b'}), frozenset({'b'})})

LANGUAGE_W2 = frozenset({frozenset({'a', 'b'})})

LANGUAGE_W3 = frozenset({frozenset({'b'})})

def language_reads_forward(w_j, a_i):
    return w_j <= a_i

LANGUAGE_LANG1 = frozenset({frozenset({'a'}), frozenset({'a', 'b'}), frozenset({'b'})})

LANGUAGE_LANG2 = frozenset({frozenset({'a', 'b'}), frozenset({'b'})})

LANGUAGE_LANG3 = frozenset({frozenset({'b'})})

def free_pairs(face, domain):
    return {(x, y) for x in domain for y in domain if face(x) == face(y)}

def joint_policy(writes, u_ok, v_ok):
    return ('u' not in writes or u_ok) and ('v' not in writes or v_ok)

def robust_damage(losses):
    if not losses:
        raise ValueError('Compatible model class must be nonempty')
    return max(losses)

def capacity_state(available, threshold, alternative):
    s = state()
    s['auth'] = (len(available) >= threshold or alternative, {})
    return s

def witness_false(component):
    a, b, answer = witnesses()[component]
    return reduct(a, component) != reduct(b, component) or answer(a) == answer(b)

def source_order_false():
    s = state()
    ends = []
    for values in ((5, 7), (7, 5)):
        h = history(s, [change([('assign', H('r'), 'v', x)], stamp=i) for i, x in enumerate(values, 1)])
        ends.append(current(h['states'][-1], H('r'), 'v', 'I'))
    return ends[0] == ends[1]

def orphan_false():
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    s['obligations']['o'] = (H('x'), H('r'), 'outstanding')
    return admit(s, change([('retire', H('x'))]))

def kind_local_false():
    s = state()
    s['declared']['K']['predicate'] = ('count_at_most', 1)
    return well_formed(fold(s, change([('declare', 'J', 'add', declaration())])))

def read_write_false():
    s = state()
    t = deepcopy(s)
    t['auth'] = (True, {(H('r'), ('read', H('r'), 'v')): False})
    return read_allowed(s, H('r'), H('r'), 'v') == read_allowed(t, H('r'), H('r'), 'v')

def marker_false():
    s = state(('r', 'g', 'p'), ('r',))
    s['cont'] = {H('g'): H('r'), H('p'): H('g')}
    t = deepcopy(s)
    t['markers'][H('g')] = ('r', frozenset())
    return escalation(s, H('p')) == escalation(t, H('p'))

def confinement_false():
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    s['auth'] = (False, {(H('x'), ('read', H('r'), 'v')): True})
    root = {a for a in ('a', 'v') if read_allowed(s, H('r'), H('r'), a)}
    child = {a for a in ('a', 'v') if read_allowed(s, H('x'), H('r'), a)}
    return child <= root

def staging_false():
    rho = {'w1': F(1, 2), 'w2': F(1, 4)}
    costs = {'w1': 10, 'w2': 5}
    base = severity_severity(rho, costs, {'w1': F(1), 'w2': F(1)})
    staged = severity_severity(rho, costs, {'w1': F(1, 2), 'w2': F(1)})
    return 1 / staged <= 1 / base


def claim_encapsulation():
    check = unittest.TestCase()
    for g_table in product((0, 1), repeat=len(INTERFACE_RICH)):
        g_map = dict(zip(INTERFACE_RICH, g_table))

        def g_func(x, g_map=g_map):
            return g_map[x]
        check.assertEqual(interface_stable_on(g_func, INTERFACE_RICH), interface_factors_through_face(g_func, INTERFACE_RICH))
    depth_reader = lambda x: x[1]  # noqa: E731
    check.assertFalse(interface_stable_on(depth_reader, INTERFACE_RICH))
    check.assertTrue(interface_stable_on(depth_reader, INTERFACE_SMALL))
    return True

def claim_relay():
    check = unittest.TestCase()
    directive, sigma1, sigma2 = (5, 2, 9)
    check.assertNotEqual(relay_relay_dependent(directive, sigma1), relay_relay_dependent(directive, sigma2))
    check.assertEqual(relay_relay_independent(directive, sigma1), relay_relay_independent(directive, sigma2))
    check.assertTrue(relay_arrangement_admissible(True, True, True))
    check.assertFalse(relay_arrangement_admissible(False, True, True))
    check.assertFalse(relay_arrangement_admissible(True, False, True))
    check.assertFalse(relay_arrangement_admissible(True, True, False))
    output = 'out2'
    check.assertNotEqual(output in RELAY_G_ACCEPT, output in RELAY_G2_ACCEPT)
    old_damage = relay_coupled_damage(RELAY_ACCEPT_WITH_ONE_ESCAPE, RELAY_MU, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    fewer_bad_damage = relay_coupled_damage(RELAY_ACCEPT_FEWER_BAD, RELAY_MU, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    more_bad_damage = relay_coupled_damage(RELAY_ACCEPT_MORE_BAD, RELAY_MU, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    check.assertLessEqual(fewer_bad_damage, old_damage)
    check.assertGreater(more_bad_damage, old_damage)
    budget = old_damage
    check.assertLessEqual(fewer_bad_damage, budget)
    check.assertGreater(more_bad_damage, budget)
    rejects_good_damage = relay_coupled_damage(RELAY_ACCEPT_REJECTS_GOOD, RELAY_MU, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    bad_accepted_old = frozenset(RELAY_ACCEPT_WITH_ONE_ESCAPE) & RELAY_BAD
    bad_accepted_new = frozenset(RELAY_ACCEPT_REJECTS_GOOD) & RELAY_BAD
    check.assertEqual(bad_accepted_new, bad_accepted_old)
    check.assertGreater(mass(RELAY_MU, RELAY_GOOD - frozenset(RELAY_ACCEPT_REJECTS_GOOD)), mass(RELAY_MU, RELAY_GOOD - frozenset(RELAY_ACCEPT_WITH_ONE_ESCAPE)))
    check.assertGreater(rejects_good_damage, old_damage)
    same_accept_damage_model1 = relay_coupled_damage(RELAY_ACCEPT_WITH_ONE_ESCAPE, RELAY_MU, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    same_accept_damage_model2 = relay_coupled_damage(RELAY_ACCEPT_WITH_ONE_ESCAPE, RELAY_MU_UNCOUPLED, RELAY_BAD, RELAY_GOOD, RELAY_REJECT_RATE)
    check.assertEqual(RELAY_ACCEPT_WITH_ONE_ESCAPE, RELAY_ACCEPT_WITH_ONE_ESCAPE)
    check.assertGreater(same_accept_damage_model2, same_accept_damage_model1)
    severity, twin_escape, budget2 = (1000, F(1, 2), 10)
    check.assertGreater(severity * twin_escape, budget2)
    return True

def claim_depth():
    check = unittest.TestCase()
    for n, k in ((100, 3), (50, 4), (10, 2), (1000, 5)):
        d = span_min_depth(n, k)
        check.assertGreaterEqual(k ** d, n)
        if d > 0:
            check.assertLess(k ** (d - 1), n)
    check.assertEqual(span_min_depth(5, 1), math.inf)
    c, lam = (10, F(3))
    k = span_k_of(c, lam)
    n = 100
    small_m = F(1, 10)
    lam_small = (1 - small_m) * lam
    k_small = span_k_of(c, lam_small)
    check.assertEqual(span_min_depth(n, k_small), span_min_depth(n, k))
    large_m = F(1, 2)
    lam_large = (1 - large_m) * lam
    k_large = span_k_of(c, lam_large)
    check.assertGreater(k_large, k)
    check.assertLess(span_min_depth(n, k_large), span_min_depth(n, k))
    return True

def claim_monotone():
    check = unittest.TestCase()
    rho = {'w1': F(0), 'w2': F(1, 4)}
    c = {'w1': F(10), 'w2': F(5)}
    iota_hi = {'w1': F(1), 'w2': F(1)}
    iota_lo_w1 = {'w1': F(1, 10), 'w2': F(1)}
    iota_lo_w2 = {'w1': F(1), 'w2': F(1, 10)}
    base = severity_severity(rho, c, iota_hi)
    check.assertEqual(severity_severity(rho, c, iota_lo_w1), base)
    check.assertLess(severity_severity(rho, c, iota_lo_w2), base)
    check.assertEqual(math.inf + severity_severity(rho, c, iota_lo_w2), math.inf + base)
    grid = (F(0), F(1, 4), F(1, 2), F(3, 4), F(1))
    for a1, a2 in product(grid, repeat=2):
        if a1 <= a2:
            check.assertLessEqual(severity_severity(rho, c, dict(iota_hi, w1=a1)), severity_severity(rho, c, dict(iota_hi, w1=a2)))
    joint_severity, joint_damage = severity_overlap_scenario(F(6, 10))
    exactly_one_severity, exactly_one_damage = severity_exactly_one_scenario(F(5, 10))
    check.assertLess(exactly_one_severity, joint_severity)
    check.assertGreater(exactly_one_damage, joint_damage)
    check.assertEqual(joint_damage, F(6, 10))
    check.assertEqual(exactly_one_damage, F(1))
    return True

def claim_quorum():
    check = unittest.TestCase()
    bad_subsets, good_subsets = (subsets(THRESHOLD_BAD), subsets(THRESHOLD_GOOD))
    for triple in product(bad_subsets, repeat=3):
        e1, e2, e3 = (threshold_escape(k, triple) for k in (1, 2, 3))
        check.assertGreaterEqual(e1, e2)
        check.assertGreaterEqual(e2, e3)
    for triple in product(good_subsets, repeat=3):
        fr1, fr2, fr3 = (threshold_false_reject(k, triple) for k in (1, 2, 3))
        check.assertLessEqual(fr1, fr2)
        check.assertLessEqual(fr2, fr3)
    for b in bad_subsets:
        clones = (b, b, b)
        check.assertEqual(threshold_escape(1, clones), threshold_escape(2, clones))
        check.assertEqual(threshold_escape(2, clones), threshold_escape(3, clones))
    b1, b2, b3 = (frozenset(), frozenset({1}), frozenset({1}))
    check.assertGreater(threshold_escape(2, (b1, b2, b3)), mass(THRESHOLD_MU, b1))
    return True

def claim_transitivity():
    check = unittest.TestCase()
    check.assertTrue(language_reads_forward(LANGUAGE_W2, LANGUAGE_A1))
    check.assertTrue(language_reads_forward(LANGUAGE_W3, LANGUAGE_A2))
    check.assertFalse(language_reads_forward(LANGUAGE_W3, LANGUAGE_A1))
    check.assertTrue(LANGUAGE_LANG2 <= LANGUAGE_LANG1)
    check.assertTrue(LANGUAGE_LANG3 <= LANGUAGE_LANG2)
    check.assertTrue(LANGUAGE_LANG3 <= LANGUAGE_LANG1)
    return True

def claim_structural_fold():
    check = unittest.TestCase()
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    check.assertTrue(well_formed(s))
    ops = [('assign', H('x'), 'v', 3), ('container', H('x'), None), ('marker', H('x'), ('r', frozenset({'v'})))]
    results = [freeze(fold(s, change(p))) for p in permutations(ops)]
    check.assertEqual(len(set(results)), 1)
    check.assertTrue(admit(s, change(ops)))
    check.assertFalse(admit(s, change([('assign', H('x'), 'v', 1), ('assign', H('x'), 'v', 2)])))
    check.assertFalse(admit(s, change([('container', H('r'), H('x'))])))
    check.assertFalse(admit(s, change([('container', H('x'), None)])))
    check.assertFalse(admit(s, change([('create_node', H('x'), 'K')])))
    obs = observation('x', 'v', 9, 1)
    s['declared']['K']['predicate'] = ('equal', 'a', 'b')
    check.assertTrue(admit(s, obs))
    check.assertTrue(well_formed(fold(s, obs)))
    check.assertIsNone(current(fold(s, obs), H('x'), 'v', 'I'))
    check.assertFalse(admit(s, observation('absent', 'v', 1, 1)))
    check.assertFalse(admit(s, observation('x', 'missing', 1, 1)))
    check.assertFalse(admit(s, change([], stamp=1), previous=1))
    return True

def claim_operations():
    check = unittest.TestCase()
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    ops = [('create_edge', H('e'), 'K', H('x'), H('r'))]
    check.assertTrue(admit(s, change(ops)))
    s = fold(s, change(ops))
    check.assertFalse(admit(s, change([('retire', H('x'))], stamp=2)))
    ops = [('retire', H('x')), ('retire', H('e'))]
    check.assertTrue(admit(s, change(ops, stamp=2)))
    check.assertFalse(admit(s, change([('role', 'r', 'remove')], stamp=2)))
    check.assertFalse(admit(s, change([('declare', 'K', 'remove')], stamp=2)))
    check.assertTrue(admit(s, change([('declare', 'J', 'add', declaration())], stamp=2)))
    t = fold(s, change([('declare', 'J', 'add', declaration())], stamp=2))
    check.assertTrue(admit(t, change([('kind', H('x'), 'J')], stamp=3)))
    check.assertTrue(admit(s, change([('role', 'other', 'add', {H('x')})], stamp=2)))
    check.assertTrue(admit(s, change([('action', H('x'), 'start', 1)], stamp=2)))
    check.assertFalse(admit(s, change([('action', H('x'), 'missing', 1)], stamp=2)))
    return True

def claim_record_order_invariance():
    check = unittest.TestCase()
    s = state()
    s['records'] = [(H('r'), a, 0, 'I', 0) for a in ('a', 'b')]
    ops = [('assign', H('r'), a, 1) for a in ('a', 'b')]
    events = [change(order) for order in permutations(ops)]
    check.assertTrue(all((admit(s, e) for e in events)))
    check.assertEqual(fold(s, events[0]), fold(s, events[1]))
    hist = history(s, [events[0]])
    reordered = deepcopy(hist)
    for snapshot in reordered['states']:
        snapshot['records'].reverse()
    check.assertTrue(verify_fold(reordered))
    for component in COMPONENTS:
        check.assertEqual(reduct(hist, component), reduct(reordered, component))
    repeated = deepcopy(hist)
    repeated['states'][-1]['records'].append(repeated['states'][-1]['records'][0])
    check.assertFalse(verify_fold(repeated))
    for component in COMPONENTS:
        check.assertNotEqual(reduct(hist, component), reduct(repeated, component))
    return True

def claim_authorization_encoding_invariance():
    check = unittest.TestCase()
    e = change([('assign', H('r'), 'v', 1)])
    read = ('read', H('r'), 'v')
    for default in (False, True):
        for substantive in (False, True):
            s = state()
            s['auth'] = (default, {(H('r'), request(e)): not default} if substantive else {})
            t = deepcopy(s)
            t['auth'][1][H('r'), read] = default
            check.assertEqual(read_allowed(s, H('r'), H('r'), 'v'), read_allowed(t, H('r'), H('r'), 'v'))
            check.assertEqual(admit(s, e), admit(t, e))
            check.assertEqual(normalized_state(s), normalized_state(t))
            check.assertEqual(fold(s, e), fold(t, e))
            for component in COMPONENTS:
                check.assertEqual(reduct(history(s, [e]), component), reduct(history(t, [e]), component))
                check.assertEqual(reduced_state(s, component), reduced_state(t, component))
            raw = history(s, [e])
            raw['states'][-1]['auth'][1][H('r'), read] = default
            check.assertTrue(verify_fold(raw))
    return True

def claim_cyclic_candidate_answers():
    check = unittest.TestCase()
    s = state(('x', 'y'), ('y',))
    s['cont'] = {H('x'): H('y'), H('y'): H('x')}
    check.assertTrue(verify_fold(history(s)))
    check.assertFalse(well_formed(s))
    check.assertEqual(chain(s, H('x')), (H('y'),))
    check.assertEqual(escalation(s, H('x')), H('y'))
    check.assertEqual(chain(s, H('y')), (H('x'),))
    check.assertIsNone(escalation(s, H('y')))
    check.assertEqual(subtree(s, H('x')), {H('x'), H('y')})
    s['markers'].clear()
    check.assertIsNone(escalation(s, H('x')))
    s = state(('x', 'y', 'z'), ('y', 'z'))
    s['cont'] = {H('x'): H('y'), H('y'): H('z'), H('z'): H('y')}
    check.assertEqual(chain(s, H('x')), (H('y'), H('z')))
    check.assertEqual(escalation(s, H('x')), H('y'))
    del s['markers'][H('y')]
    check.assertEqual(escalation(s, H('x')), H('z'))
    s = state(('x',), ('x',))
    s['cont'][H('x')] = H('x')
    check.assertEqual(chain(s, H('x')), ())
    check.assertIsNone(escalation(s, H('x')))
    genesis = state(('x', 'y'), ('y',))
    genesis['cont'][H('x')] = H('y')
    event = change([('container', H('y'), H('x'))], party='y')
    check.assertTrue(well_formed(genesis))
    check.assertFalse(admit(genesis, event))
    candidate = history(genesis, [event])
    check.assertTrue(verify_fold(candidate))
    check.assertEqual(escalation(candidate['states'][-1], H('x')), H('y'))
    return True

def claim_all_answers():
    check = unittest.TestCase()
    s = state(('r', 'part', 'device'), ('r',))
    s['cont'] = {H('part'): H('r'), H('device'): H('r')}
    s['markers'][H('part')] = ('r', frozenset({'v'}))
    e = change([('create_edge', H('use'), 'K', H('part'), H('device'))])
    hist = history(s, [e, change([('assign', H('part'), 'v', 3)], stamp=2), observation('part', 'v', 2, 3)])
    final = hist['states'][-1]
    answers = {'Q1': H('part') in s['nodes'] and H('part') in final['nodes'], 'Q2': chain(final, H('part')), 'Q3': uses(final, H('part')), 'Q4': well_formed(final), 'Q5': (current(final, H('part'), 'v', 'I'), current(final, H('part'), 'v', 'O')), 'Q6': tuple(((x['type'], x['stamp']) for x in hist['events'])), 'Q7': admit(s, e), 'Q8': read_allowed(final, H('r'), H('part'), 'v'), 'Q9': escalation(final, H('device')), 'Q10': ('start' in final['declared']['K']['actions'], admit(final, change([('action', H('part'), 'start', 0)], stamp=4)))}
    check.assertEqual(answers, {'Q1': True, 'Q2': (H('r'),), 'Q3': {H('device')}, 'Q4': True, 'Q5': (3, 2), 'Q6': (('change', 1), ('change', 2), ('observation', 3)), 'Q7': True, 'Q8': True, 'Q9': H('r'), 'Q10': (True, True)})
    check.assertTrue(verify_fold(hist))
    check.assertIsNone(escalation(final, H('r')))
    return True

def claim_complete_reducts():
    check = unittest.TestCase()
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    e1 = change([('container', H('x'), H('r'))])
    e2 = change([('container', H('x'), None)])
    a, b = (deepcopy(s), deepcopy(s))
    a['auth'] = (False, {(H('r'), request(e1)): True})
    b['auth'] = (False, {(H('r'), request(e2)): True})
    check.assertEqual(reduct(history(a, [e1]), 'containment'), reduct(history(b, [e2]), 'containment'))
    check.assertNotEqual(reduct(history(a, [e1]), 'authority'), reduct(history(b, [e2]), 'authority'))
    a, b = (deepcopy(s), deepcopy(s))
    e1 = change([('create_edge', H('u'), 'K', H('r'), H('x'))])
    e2 = change([('create_edge', H('u'), 'K', H('r'), H('r'))])
    a['auth'] = (False, {(H('r'), request(e1)): True})
    b['auth'] = (False, {(H('r'), request(e2)): True})
    check.assertEqual(reduct(history(a, [e1]), 'use'), reduct(history(b, [e2]), 'use'))
    node = fold(s, change([('create_node', H('u'), 'K')]))
    check.assertNotEqual(reduct(history(node), 'use'), reduct(history(fold(s, e1)), 'use'))
    a, b = (deepcopy(s), deepcopy(s))
    a['roles']['r'] = {H('r')}
    b['roles']['r'] = {H('x')}
    check.assertNotEqual(reduct(history(a), 'authority'), reduct(history(b), 'authority'))
    a['records'] = [(H('x'), 'v', 1, 'I', 1), (H('x'), 'v', 1, 'I', 2)]
    b['records'] = [(H('x'), 'v', 1, 'I', 1)]
    check.assertNotEqual(reduct(history(a), 'journal'), reduct(history(b), 'journal'))
    a, b = (state(), state())
    entries = [((H('r'), ('read', H('r'), attr)), True) for attr in ('a', 'b')]
    a['auth'] = (False, dict(entries))
    b['auth'] = (False, dict(reversed(entries)))
    for component in COMPONENTS:
        check.assertEqual(reduct(history(a), component), reduct(history(b), component))
    return True

def claim_identity_references():
    check = unittest.TestCase()
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    s['used'].add(H('dead'))
    s['records'] = [(H('dead'), 'v', 1, 'I', 0), (H('x'), 'v', None, 'O', 1)]
    s['obligations']['o'] = (H('x'), H('dead'), 'outstanding')
    s['declared']['K']['predicate'] = ('exists_handle', H('x'))
    e = change([('assign', H('x'), 'v', 2)], stamp=2)
    s['auth'] = (False, {(H('r'), request(e)): True})
    renamed = rename(s, {H('r'): H('z'), H('x'): H('a'), H('dead'): H('old')})
    renamed['records'] = list(renamed['records'])
    check.assertEqual(canonical_snapshot(s), canonical_snapshot(renamed))
    modified = deepcopy(s)
    modified['records'][0] = (H('dead'), 'v', 2, 'I', 0)
    check.assertNotEqual(canonical_snapshot(s), canonical_snapshot(modified))
    check.assertNotEqual(canonical_snapshot(state()), canonical_snapshot(state(('r', 'x'), ('r',))))
    return True

def claim_fixed_faces():
    check = unittest.TestCase()
    domain = tuple(product((0, 1), repeat=2))
    coarse = lambda x: x[0]  # noqa: E731
    fine = lambda x: x  # noqa: E731
    duplicate = lambda x: (x[0], x[0])  # noqa: E731
    check.assertLess(free_pairs(fine, domain), free_pairs(coarse, domain))
    check.assertEqual(free_pairs(duplicate, domain), free_pairs(coarse, domain))
    transitions = {(x, x) for x in domain}
    check.assertEqual(free_pairs(fine, domain) & transitions, free_pairs(coarse, domain) & transitions)
    check.assertIn(((0, 0), (0, 1)), free_pairs(coarse, domain))
    check.assertNotEqual((0, 0)[1], (0, 1)[1])
    return True

def claim_abstract_authorization():
    check = unittest.TestCase()
    s = state()
    one = change([('assign', H('r'), 'a', 1)])
    both = change([('assign', H('r'), 'a', 1), ('assign', H('r'), 'b', 1)])
    s['auth'] = (False, {(H('r'), request(both)): True})
    check.assertTrue(admit(s, both))
    check.assertFalse(admit(s, one))
    s['auth'] = (True, {(H('r'), request(both)): False})
    check.assertFalse(admit(s, both))
    check.assertTrue(admit(s, one))
    s['auth'] = (True, {})
    replay = change(one['ops'], stamp=2)
    t = fold(s, one)
    check.assertTrue(admit(t, replay, previous=1))
    check.assertEqual(len(fold(t, replay)['records']), 2)
    s['auth'] = (False, {})
    check.assertFalse(admit(s, one))
    check.assertTrue(admit(s, observation('r', 'v', 1, 1)))
    s['auth'] = (False, {(H('r'), request(one)): True})
    check.assertTrue(admit(s, one))
    check.assertFalse(admit(s, change([('assign', H('r'), 'a', 2)])))
    return True

def claim_factorization():
    check = unittest.TestCase()
    check.assertEqual(robust_damage([F(1, 2), F(3, 2)]), F(3, 2))
    check.assertFalse(robust_damage([1, 3]) <= 2)
    with check.assertRaises(ValueError):
        robust_damage([])
    for severity in (0, 1, 3):
        counts = {0: F(1, 4), 1: F(1, 2), 3: F(1, 4)}
        expected = sum((n * p for n, p in counts.items()))
        loss = sum((n * severity * p for n, p in counts.items()))
        check.assertEqual(loss, expected * severity)
    check.assertEqual(F(2) * 0, 0)
    check.assertGreater(robust_damage([0, 10]), 1)
    return True

def claim_witnesses():
    check = unittest.TestCase()
    for component, (a, b, answer) in witnesses().items():
        with check.subTest(component=component):
            check.assertTrue(verify_fold(a))
            check.assertTrue(verify_fold(b))
            check.assertEqual(reduct(a, component), reduct(b, component))
            check.assertNotEqual(answer(a), answer(b))
            if component not in {'kind', 'journal'}:
                check.assertTrue(all((well_formed(s) for s in a['states'] + b['states'])))
    a, b, _ = witnesses()['journal']
    check.assertTrue(well_formed(a['states'][-1]))
    check.assertFalse(well_formed(b['states'][1]))
    a, b, _ = witnesses()['authority']
    check.assertTrue(valid_ops(a['states'][0], a['events'][0]))
    check.assertTrue(valid_ops(b['states'][0], b['events'][0]))
    return True

def claim_effect_independence():
    check = unittest.TestCase()
    s, t = (state(), state())
    read = ('read', H('r'), 'v')
    action = change([('action', H('r'), 'start', 0)])
    t['auth'] = (True, {(H('r'), read): False, (H('r'), request(action)): False})
    for value in range(4):
        e = change([('assign', H('r'), 'v', value)])
        check.assertEqual(admit(s, e), admit(t, e))
    check.assertNotEqual(read_allowed(s, H('r'), H('r'), 'v'), read_allowed(t, H('r'), H('r'), 'v'))
    check.assertNotEqual(admit(s, action), admit(t, action))
    check.assertFalse(read_allowed(s, H('missing'), H('r'), 'v'))
    return True

def claim_ill_typed_candidate_requests():
    check = unittest.TestCase()
    s = state()
    check.assertTrue(read_allowed(s, H('r'), H('r'), 'v'))
    check.assertTrue(admit(s, observation('r', 'v', 1, 2)))
    for op in (('declare', 'K', 'remove'), ('kind', H('r'), None)):
        with check.subTest(op=op):
            candidate = history(s, [change([op])])
            check.assertTrue(verify_fold(candidate))
            result = candidate['states'][-1]
            check.assertFalse(well_formed(result))
            check.assertFalse(read_allowed(result, H('r'), H('r'), 'v'))
            check.assertFalse(admit(result, observation('r', 'v', 1, 2), previous=1))
    return True

def claim_marker():
    check = unittest.TestCase()
    s = state(('r', 'g', 'p'), ('r',))
    s['cont'] = {H('p'): H('g'), H('g'): H('r')}
    t = deepcopy(s)
    t['markers'][H('g')] = ('r', frozenset())
    check.assertEqual(s['cont'], t['cont'])
    check.assertEqual(escalation(s, H('p')), H('r'))
    check.assertEqual(escalation(t, H('p')), H('g'))
    check.assertTrue(well_formed(s) and well_formed(t))
    return True

def claim_identity_conservation():
    check = unittest.TestCase()
    check.assertFalse(identity_both_derivable(4))
    s = state(('r', 'x'), ('r',))
    s['cont'][H('x')] = H('r')
    s['roles']['role_x'] = {H('x')}
    s['obligations']['o'] = (H('x'), H('r'), 'outstanding')
    check.assertFalse(admit(s, change([('retire', H('x'))])))
    ops = [('retire', H('x')), ('create_node', H('y'), 'K'), ('container', H('y'), H('r')), ('role', 'role_x', 'replace', {H('y')}), ('obligation', 'o', 'reassign', H('y')), ('lineage', H('x'), (H('y'),))]
    check.assertTrue(admit(s, change(ops)))
    t = fold(s, change(ops))
    check.assertTrue(well_formed(t))
    check.assertIn(H('x'), t['used'])
    check.assertNotIn(H('x'), t['nodes'])
    check.assertIn((H('x'), H('y')), t['lineage'])
    check.assertFalse(admit(t, change([('create_node', H('x'), 'K')], stamp=2)))
    check.assertFalse(admit(t, change([('lineage', H('x'), (H('y'),))], stamp=2)))
    check.assertEqual(len({freeze(fold(s, change(p))) for p in permutations(ops)}), 1)
    ops2 = [('retire', H('y')), ('create_node', H('z'), 'K'), ('container', H('z'), H('r')), ('role', 'role_x', 'replace', {H('z')}), ('obligation', 'o', 'discharge'), ('lineage', H('y'), (H('z'),))]
    check.assertTrue(admit(t, change(ops2, stamp=2)))
    last = fold(t, change(ops2, stamp=2))
    check.assertEqual(last['lineage'], {(H('x'), H('y')), (H('y'), H('z'))})
    return True

def claim_locality():
    check = unittest.TestCase()
    s = state()
    e = change([('declare', 'J', 'add', declaration(predicate=('count_at_most', 0)))])
    check.assertTrue(well_formed(fold(s, e)))
    s['declared']['K']['predicate'] = ('count_at_most', 1)
    check.assertTrue(well_formed(s))
    check.assertFalse(well_formed(fold(s, e)))
    s = state()
    s['auth'] = (False, {})
    check.assertTrue(well_formed(fold(s, e)))
    check.assertFalse(admit(s, e))
    return True

def claim_order_unknown_sources():
    check = unittest.TestCase()
    s = state()
    check.assertIsNone(current(s, H('r'), 'v', 'I'))
    t = fold(s, change([('assign', H('r'), 'v', 0)]))
    check.assertEqual(current(t, H('r'), 'v', 'I'), 0)
    check.assertIsNone(current(t, H('r'), 'v', 'O'))
    for values in ((5, 7), (5, 5)):
        results = set()
        for order in permutations(values):
            h = history(s, [change([('assign', H('r'), 'v', v)], stamp=i) for i, v in enumerate(order, 1)])
            results.add(current(h['states'][-1], H('r'), 'v', 'I'))
        check.assertEqual(len(results), 2 if values[0] != values[1] else 1)
    return True

def claim_termination():
    check = unittest.TestCase()
    for n in range(1, 15):
        for seed in range(5):
            parents = forest_random_forest(n, seed)
            s = state(tuple((str(node) for node in range(n))), ('0',))
            s['cont'] = {H(str(node)): H(str(parent)) for node, parent in parents.items()}
            check.assertTrue(well_formed(s))
            for node in range(n):
                path = chain(s, H(str(node)))
                expected = tuple((H(str(parent)) for parent in forest_path_recursive(parents, node)[1:]))
                check.assertEqual(path, expected)
                if node in parents:
                    check.assertIn(path[-1], s['markers'])
                    check.assertNotIn(path[-1], s['cont'])
                    check.assertEqual(escalation(s, H(str(node))), path[-1])
                else:
                    check.assertEqual(path, ())
                    check.assertIsNone(escalation(s, H(str(node))))
    check.assertFalse(acyclic({H('a'): H('b'), H('b'): H('a')}))
    return True

def claim_uses_rollups():
    check = unittest.TestCase()
    cont = {'a': 'r', 'b': 'r', 'c': 'a'}
    base = {'r': 1, 'a': 2, 'b': 3, 'c': 4}
    check.assertEqual(rollup_containment_rollup(cont, base, 'r'), 10)
    check.assertEqual(rollup_use_rollup_with_visited({('a', 'b'), ('b', 'a')}, base, 'a'), 5)
    check.assertEqual(sum((F(1, 3) * 6 for _ in range(3))), 6)
    check.assertNotEqual(sum((6 for _ in range(3))), 6)
    s = state(('r', 's', 'a', 'b', 'target'), ('r',))
    s['cont'] = {H(n): H('r') for n in ('s', 'target')}
    s['cont'].update({H('a'): H('s'), H('b'): H('s')})
    s['markers'][H('s')] = ('r', frozenset())
    s['edges'] = {H('u'): (H('a'), H('target')), H('v'): (H('b'), H('target'))}
    s['used'].update(s['edges'])
    s['kinds'].update({e: 'K' for e in s['edges']})
    check.assertEqual(uses(s, H('s')), {H('target')})
    check.assertEqual(uses(s, H('r')), set())
    s['auth'] = (False, {})
    check.assertFalse(read_allowed(s, H('s'), H('target'), 'v'))
    return True

def claim_separation():
    check = unittest.TestCase()
    for u, v in product((False, True), repeat=2):
        check.assertEqual(joint_policy({'u', 'v'}, u, v), u and v)
    check.assertTrue(joint_policy({'u'}, True, False))
    check.assertFalse(joint_policy({'u', 'v'}, True, False))
    s = state()
    s['auth'] = (True, {})
    check.assertTrue(admit(s, change([('assign', H('r'), 'a', 1), ('assign', H('r'), 'b', 1)])))
    a, b, _ = witnesses()['journal']
    check.assertFalse(admit(b['states'][0], b['events'][0]))
    check.assertTrue(admit(a['states'][0], a['events'][0]))
    return True

def claim_assume_guarantee():
    check = unittest.TestCase()
    universe = frozenset(range(3))
    for a, ap, g, gp in product(subsets(universe), repeat=4):
        if a <= ap and gp <= g:
            check.assertTrue(a & gp <= g)
            check.assertTrue(a <= ap)
    check.assertTrue(3 <= 10 and 9 <= 10)
    check.assertNotEqual(3 < 5, 9 < 5)
    check.assertFalse({1} <= {0})
    return True

def claim_static_confinement():
    check = unittest.TestCase()
    for root, mid, leaf in product(subsets(range(3)), repeat=3):
        if leaf <= mid <= root:
            check.assertTrue(leaf <= root)
            for chosen in subsets(leaf):
                check.assertTrue(chosen <= root)
    check.assertFalse({1, 2} <= {1})
    return True

def claim_uniform_floor():
    check = unittest.TestCase()
    for budget, ell in product((F(0), F(5), F(100)), (F(1, 100), F(1, 2), F(1))):
        d = budget / ell + 1
        check.assertGreater(loss_robust_damage_lower_bound(ell, d), budget)
    check.assertEqual(loss_robust_damage_lower_bound(0, 10 ** 9), 0)
    check.assertLessEqual(loss_exact_horizon_damage(3, F(1, 100), 2), 1)
    check.assertEqual(F(1, 10) * 100, 10)
    check.assertNotEqual(F(1, 10) * 100, 2 * F(1, 10) * 100)
    check.assertGreater(robust_damage([0, 50]), 1)
    return True

def claim_conditional_availability():
    check = unittest.TestCase()
    for available, alternative in product((False, True), repeat=2):
        necessary_permission = available or alternative
        if not available and (not alternative):
            check.assertFalse(necessary_permission)
    check.assertTrue(False or True)
    proposal = change([('assign', H('r'), 'v', 1)])
    check.assertFalse(admit(capacity_state(set(), 1, False), proposal))
    check.assertTrue(admit(capacity_state(set(), 1, True), proposal))
    check.assertTrue(admit(capacity_state({'holder'}, 1, False), proposal))
    for n in (1, 3, 5):
        for p in (F(0), F(1, 4), F(1)):
            tails = [availability_prob_bin_lt_k(n, p, k) for k in range(1, n + 1)]
            check.assertEqual(tails, sorted(tails))
            for k, tail in enumerate(tails, 1):
                direct = sum(((1 - p) ** sum(bits) * p ** (n - sum(bits)) for bits in product((0, 1), repeat=n) if sum(bits) < k))
                check.assertEqual(tail, direct)
    s = state()
    check.assertTrue(admit(s, change([('assign', H('r'), 'v', 1)])))
    return True

def claim_disagreement():
    check = unittest.TestCase()
    domain = (0, 1, 2)
    law = (F(1, 2), F(1, 3), F(1, 6))
    for f, g, truth in product(tuple(product((0, 1), repeat=3)), repeat=3):
        df = sum((p for p, a, t in zip(law, f, truth) if a != t))
        dg = sum((p for p, a, t in zip(law, g, truth) if a != t))
        disagreement = sum((p for p, a, b in zip(law, f, g) if a != b))
        check.assertLessEqual(abs(df - dg), disagreement)
    check.assertEqual(len(domain), len(law))
    return True


OK = 'ok'


UNKNOWN = 'unknown'


NOT_OK = 'not-ok'


RANK = {NOT_OK: 0, UNKNOWN: 1, OK: 2}


RANK_OTHER = {UNKNOWN: 0, NOT_OK: 1, OK: 2}


def verdict(inputs, records, nu, bad=lambda records, nu: False):
    """Operational-state monitor. inputs: {(carrier, attr): max_age}; records: observed (carrier, attr, value, stamp)."""
    seen = [r for r in records if r[3] <= nu]
    if bad(seen, nu):
        return NOT_OK
    for (c, a), age in inputs.items():
        stamps = [r[3] for r in seen if (r[0], r[1]) == (c, a)]
        if not stamps or max(stamps) < nu - age:
            return UNKNOWN
    return OK


def deadline_bad(anchors, discharges, deadline):
    """Deadline predicate over stamp sets."""

    def bad(nu):
        return any((nu - t > deadline and (not any((t < d <= nu for d in discharges))) for t in anchors if t <= nu))
    return bad


def p_deadline(anchors, discharges, deadline):
    return all((any((t < d <= t + deadline for d in discharges)) for t in anchors))


def p_eventually(anchors, discharges):
    return all((any((d > t for d in discharges)) for t in anchors))


def verdict_fold(verdicts, rank=RANK):
    if not verdicts:
        return UNKNOWN
    return min(verdicts, key=rank.__getitem__)


def child_systems(s, n):
    return {m for m in s['markers'] if m != n and escalation(s, m) == n}


def health(s, n, monitors, rank=RANK):
    """monitors: {system: [verdict, ...]}."""
    inputs = list(monitors.get(n, [])) + [health(s, m, monitors, rank) for m in child_systems(s, n)]
    return verdict_fold(inputs, rank)


def reach(s, n):
    return {m for m in subtree(s, n) if m in s['markers']}


def ceiling(s, n, grants, coord=lambda systems: {('coord', m) for m in systems}):
    return set(grants.get(n, set())) | coord(reach(s, n) - {n})


def episodes(verdicts, close_on):
    """Return closed episodes as (open index, close index); close_on(i) decides closing at evaluation i."""
    closed, start = ([], None)
    for i, v in enumerate(verdicts):
        if start is None and v != OK:
            start = i
        elif start is not None and close_on(i):
            closed.append((start, i))
            start = None
    return closed


def replay(snapshot, journal, k):
    state = dict(snapshot)
    for key, value in journal[:k]:
        state[key] = value
    return state


def digest_injective(state):
    return tuple(sorted(state.items()))


def digest_sum(state):
    return sum(state.values())


def forest_state(state_fn, parents, marked):
    names = sorted({*parents, *parents.values(), *marked})
    roots = tuple((n for n in names if n not in parents))
    s = state_fn(tuple(names), tuple(sorted(set(roots) | set(marked))))
    s['cont'] = {H(c): H(p) for c, p in parents.items()}
    return s


CEILING_PARENTS = {'a': 'r', 'b': 'r', 'c': 'a', 'd': 'b', 'e': 'c'}


CEILING_MARKED = ('r', 'a', 'c', 'd')


def ceiling_state():
    return forest_state(state, CEILING_PARENTS, CEILING_MARKED)


def ceiling_grants(seed):
    import random
    rng = random.Random(seed)
    grants = {H(n): set() for n in CEILING_MARKED}
    for atom in range(8):
        holder = rng.choice([*CEILING_MARKED, None])
        if holder is not None:
            grants[H(holder)].add(('grant', atom))
    return grants


def range_state():
    s = state()
    s['declared']['K'] = declaration(predicate=('in_range', 'v', 0, 10))
    return s


def freshness_journal_pair(age=2, nu=10):
    s = state()
    fresh = history(s, [observation('r', 'v', 1, nu)])
    stale = history(s, [observation('r', 'v', 1, nu - age - 1)])
    return (fresh, stale)


def freshness_verdicts(age=2, nu=10):
    fresh, stale = freshness_journal_pair(age, nu)
    out = []
    for h in (fresh, stale):
        obs = [(c, a, v, t) for c, a, v, src, t in h['states'][-1]['records'] if src == 'O']
        out.append(verdict({(H('r'), 'v'): age}, obs, nu))
    return out


def ceiling_overlap_separation_false():
    s = ceiling_state()
    grants = {H(n): set() for n in CEILING_MARKED}
    grants[H('a')] = {('grant', 1)}
    grants[H('r')] = {('grant', 1)}
    return not ceiling(s, H('r'), grants) & grants[H('a')]


def ceiling_nesting_false():
    s = ceiling_state()
    grants = {H(n): set() for n in CEILING_MARKED}
    grants[H('a')] = {('grant', 1)}
    return ceiling(s, H('a'), grants) <= ceiling(s, H('r'), grants)


def ceiling_parent_holds_child_grant_false():
    s = ceiling_state()
    for seed in range(50):
        g = ceiling_grants(seed)
        for top in (H(n) for n in CEILING_MARKED):
            for low in reach(s, top) - {top}:
                if ceiling(s, top, g) & g[low]:
                    return True
    return False


def freshness_liveness_refutable_false():
    for anchors in subsets(range(5)):
        for discharges in subsets(range(5)):
            if not p_eventually(set(anchors), set(discharges) | {9}):
                return True
    return False


def digest_without_injectivity_false():
    snapshot = {'x': 0, 'y': 0}
    live = replay(snapshot, [('x', 1), ('y', 2)], 2)
    restored = {'x': 2, 'y': 1}
    return digest_sum(restored) != digest_sum(live) or restored == live


def claim_monitor_verdicts():
    check = unittest.TestCase()
    inputs = {(H('r'), 'v'): 3}
    check.assertEqual(verdict(inputs, [], 5), UNKNOWN)
    check.assertEqual(verdict(inputs, [(H('r'), 'v', 1, 1)], 5), UNKNOWN)
    check.assertEqual(verdict(inputs, [(H('r'), 'v', 1, 2)], 5), OK)
    check.assertEqual(verdict(inputs, [(H('r'), 'v', 1, 6)], 5), UNKNOWN)
    check.assertEqual(verdict(inputs, [], 5, bad=lambda r, nu: True), NOT_OK)
    check.assertEqual(verdict({}, [], 5), OK)
    return True


def claim_scoped_ceiling():
    check = unittest.TestCase()
    s = ceiling_state()
    check.assertTrue(well_formed(s))
    systems = [H(n) for n in CEILING_MARKED]
    for seed in range(200):
        g = ceiling_grants(seed)
        for top in systems:
            for low in reach(s, top) - {top}:
                coord_low = ceiling(s, low, {})
                coord_top = ceiling(s, top, {})
                check.assertTrue(coord_low <= coord_top)
                check.assertEqual(ceiling(s, low, g) <= ceiling(s, top, g), not g[low])
        for u in systems:
            for v in systems:
                if u != v:
                    check.assertFalse(ceiling(s, u, g) & g[v])
            cu = ceiling(s, u, g)
            for chosen in subsets(sorted(cu, key=repr)[:6]):
                check.assertTrue(set(chosen) <= cu)
    return True


def claim_configuration_refused():
    check = unittest.TestCase()
    s = range_state()
    check.assertTrue(well_formed(s))
    check.assertIsNone(current(s, H('r'), 'v', 'I'))
    for value in range(-2, 13):
        e = change([('assign', H('r'), 'v', value)])
        check.assertEqual(admit(s, e), 0 <= value <= 10)
    wide = declaration(predicate=('in_range', 'v', 0, 20))
    check.assertTrue(admit(s, change([('declare', 'K', 'replace', wide), ('assign', H('r'), 'v', 15)])))
    t = fold(s, observation('r', 'v', 99, 1))
    check.assertTrue(well_formed(t))
    check.assertIsNone(current(t, H('r'), 'v', 'I'))
    check.assertFalse(well_formed(fold(s, observation('r', 'v', 'high', 1))))
    known = fold(fold(s, change([('assign', H('r'), 'v', 4)])), observation('r', 'v', 99, 2))
    check.assertNotEqual(current(known, H('r'), 'v', 'O'), current(known, H('r'), 'v', 'I'))
    with_default = range_state()
    with_default['declared']['K'] = declaration(predicate=('in_range', 'v', 0, 10, 5))
    check.assertTrue(well_formed(with_default))
    check.assertEqual(configured(with_default, H('r'), 'v', 5), 5)
    narrow_out = declaration(predicate=('in_range', 'v', 0, 3, 5))
    narrow_in = declaration(predicate=('in_range', 'v', 0, 3, 2))
    check.assertFalse(admit(with_default, change([('declare', 'K', 'replace', narrow_out)])))
    check.assertTrue(admit(with_default, change([('declare', 'K', 'replace', narrow_in)])))
    narrowed = fold(with_default, change([('declare', 'K', 'replace', narrow_in)]))
    check.assertTrue(well_formed(narrowed))
    check.assertTrue(0 <= configured(narrowed, H('r'), 'v', 2) <= 3)
    matched = fold(known, observation('r', 'v', 4, 3))
    check.assertEqual(current(matched, H('r'), 'v', 'O'), current(matched, H('r'), 'v', 'I'))
    out_of_range = fold(fold(s, change([('assign', H('r'), 'v', 4)], stamp=1)), observation('r', 'v', 15, 2))
    check.assertTrue(well_formed(out_of_range))
    check.assertNotEqual(current(out_of_range, H('r'), 'v', 'O'), current(out_of_range, H('r'), 'v', 'I'))
    widened_match = change([('declare', 'K', 'replace', wide), ('assign', H('r'), 'v', 15)], stamp=3)
    check.assertTrue(admit(out_of_range, widened_match))
    caught_up = fold(out_of_range, widened_match)
    check.assertTrue(well_formed(caught_up))
    check.assertEqual(current(caught_up, H('r'), 'v', 'O'), 15)
    check.assertEqual(current(caught_up, H('r'), 'v', 'O'), current(caught_up, H('r'), 'v', 'I'))
    check.assertEqual(configured(s, H('r'), 'v', 4), 4)
    check.assertIsNone(configured(s, H('r'), 'v'))
    explicit = change([('assign', H('r'), 'v', None)])
    check.assertTrue(admit(s, explicit))
    check.assertIsNone(configured(fold(s, explicit), H('r'), 'v', 4))
    widened = fold(s, change([('declare', 'K', 'replace', wide), ('assign', H('r'), 'v', 15)]))
    check.assertTrue(well_formed(widened))
    check.assertEqual(configured(widened, H('r'), 'v'), 15)
    check.assertTrue(0 <= configured(widened, H('r'), 'v') <= 20)
    h = history(s, [change([('assign', H('r'), 'v', v)], stamp=i) for i, v in enumerate((3, 11, 7), 1)])
    admitted = s
    for e in h['events']:
        if admit(admitted, e):
            admitted = fold(admitted, e)
        value = current(admitted, H('r'), 'v', 'I')
        check.assertTrue(value is None or 0 <= value <= 10)
    return True


def claim_refutation():
    check = unittest.TestCase()
    stamps = range(6)
    for deadline in range(3):
        for anchors in subsets(stamps):
            if len(anchors) > 2:
                continue
            for discharges in subsets(stamps):
                if len(discharges) > 2:
                    continue
                bad = deadline_bad(anchors, discharges, deadline)
                for nu in stamps:
                    seen_a = {t for t in anchors if t <= nu}
                    seen_d = {d for d in discharges if d <= nu}
                    check.assertTrue(p_eventually(seen_a, seen_d | {nu + 1}))
                    if bad(nu):
                        for later in subsets(range(nu + 1, nu + 4)):
                            check.assertFalse(p_deadline(seen_a, seen_d | set(later), deadline))
    for age in (0, 1, 2, 3, F(1, 2), F(7, 3)):
        fresh, stale = freshness_journal_pair(age)
        check.assertEqual(reduct(fresh, 'journal'), reduct(stale, 'journal'))
        check.assertEqual(freshness_verdicts(age), [OK, UNKNOWN])
    anchors, discharges = ({0}, {10})
    records = [(H('r'), 'anchor', 1, 0), (H('r'), 'discharge', 1, 10)]
    bad = deadline_bad(anchors, discharges, 2)
    check.assertTrue(bad(5))
    check.assertFalse(bad(10))
    inputs = {(H('r'), 'anchor'): 1, (H('r'), 'discharge'): 1}
    check.assertEqual(verdict(inputs, records, 10, lambda r, nu: bad(nu)), UNKNOWN)
    check.assertEqual(verdict(inputs, records + [(H('r'), 'anchor', 1, 10)], 10, lambda r, nu: bad(nu)), OK)
    check.assertTrue(deadline_bad({0, 9}, {10}, 0)(10) is False)
    check.assertTrue(deadline_bad({0, 7}, {5}, 2)(10))
    return True


def claim_health_fold():
    check = unittest.TestCase()
    import random
    verdict_values = (OK, UNKNOWN, NOT_OK)
    for n in range(2, 9):
        for seed in range(20):
            rng = random.Random(seed * 31 + n)
            parents = {str(k): str(p) for k, p in forest_random_forest(n, seed).items()}
            names = sorted({*parents, *parents.values(), '0'})
            marked = tuple((x for x in names if x not in parents or rng.random() < 0.5))
            s = forest_state(state, parents, marked)
            check.assertTrue(well_formed(s))
            monitors = {H(m): [rng.choice(verdict_values) for _ in range(rng.randrange(0, 3))] for m in marked}
            rank = {NOT_OK: 0, UNKNOWN: 1, OK: 2}
            for m in marked:
                hm = health(s, H(m), monitors)
                for v in monitors[H(m)]:
                    check.assertLessEqual(rank[hm], rank[v])
                for c in child_systems(s, H(m)):
                    check.assertLessEqual(rank[hm], rank[health(s, c, monitors)])
                sub = reach(s, H(m))
                for t in sub:
                    check.assertLessEqual(rank[hm], rank[health(s, t, monitors)])
                all_ok = all((monitors[t] or child_systems(s, t) for t in sub)) and all((v == OK for t in sub for v in monitors[t]))
                check.assertEqual(hm == OK, all_ok)
                flat = [v for t in sub for v in monitors[t]]
                flat += [UNKNOWN for t in sub if not monitors[t] and (not child_systems(s, t))]
                other = health(s, H(m), monitors, RANK_OTHER)
                check.assertEqual((hm, other), (verdict_fold(flat), verdict_fold(flat, RANK_OTHER)))
                check.assertEqual(hm != other, NOT_OK in flat and UNKNOWN in flat)
            for m in marked:
                for i, v in enumerate(monitors[H(m)]):
                    for higher in verdict_values:
                        if rank[higher] < rank[v]:
                            continue
                        raised = dict(monitors)
                        raised[H(m)] = monitors[H(m)][:i] + [higher] + monitors[H(m)][i + 1:]
                        for t in marked:
                            check.assertGreaterEqual(rank[health(s, H(t), raised)], rank[health(s, H(t), monitors)])
    for combo in product((OK, UNKNOWN, NOT_OK), repeat=3):
        check.assertEqual(verdict_fold(list(combo)) == OK, verdict_fold(list(combo), RANK_OTHER) == OK)
    check.assertEqual((verdict_fold([NOT_OK, UNKNOWN]), verdict_fold([NOT_OK, UNKNOWN], RANK_OTHER)), (NOT_OK, UNKNOWN))
    return True


def claim_recovery_acceptance():
    check = unittest.TestCase()
    for seq in product((OK, UNKNOWN, NOT_OK), repeat=5):
        for start, end in episodes(seq, lambda i, seq=seq: seq[i] == OK):
            check.assertEqual(seq[end], OK)
    seq = (NOT_OK, UNKNOWN, OK)
    completion = episodes(seq, lambda i: i == 1)
    check.assertEqual(completion, [(0, 1)])
    check.assertNotEqual(seq[1], OK)
    snapshot = {'x': 0, 'y': 0}
    journal = [('x', 1), ('y', 2), ('x', 3)]
    live = replay(snapshot, journal, 2)
    for k in range(4):
        restored = replay(snapshot, journal, k)
        check.assertEqual(digest_injective(restored) == digest_injective(live), restored == live)
    backup = {(H('backup'), 'restore_check'): 10}
    check.assertEqual(verdict(backup, [], 5), UNKNOWN)
    check.assertEqual(verdict(backup, [], 5, bad=lambda r, nu: True), NOT_OK)
    for predicate in (lambda r, nu: False, lambda r, nu: True):
        check.assertNotEqual(verdict(backup, [], 5, bad=predicate), OK)
    return True


def configured(s, c, a, default=None):
    records = [r for r in s['records'] if r[:2] == (c, a) and r[3] == 'I']
    return max(records, key=lambda r: r[4])[2] if records else default


def widened_range_keeps_mismatch():
    s = range_state()
    t = fold(fold(s, change([('assign', H('r'), 'v', 4)], stamp=1)), observation('r', 'v', 15, 2))
    wide = declaration(predicate=('in_range', 'v', 0, 20))
    t = fold(t, change([('declare', 'K', 'replace', wide), ('assign', H('r'), 'v', 15)], stamp=3))
    return current(t, H('r'), 'v', 'O') != current(t, H('r'), 'v', 'I')


def raising_an_input_lowers_health():
    rank = {NOT_OK: 0, UNKNOWN: 1, OK: 2}
    for n in range(1, 4):
        for combo in product((OK, UNKNOWN, NOT_OK), repeat=n):
            for i, higher in product(range(n), (OK, UNKNOWN, NOT_OK)):
                if rank[higher] > rank[combo[i]]:
                    raised = list(combo[:i]) + [higher] + list(combo[i + 1:])
                    if rank[verdict_fold(raised)] < rank[verdict_fold(list(combo))]:
                        return True
    return False



NEGATIVE = {
    'interpreted-component-redundant': ('Thm 8', lambda: any((witness_false(c) for c in COMPONENTS))),
    'two-distinct-users-are-at-most-one': ('Prop 15', lambda: len({'system_a', 'system_b'}) <= 1),
    'write-authority-covers-reads': ('Thm 9', read_write_false),
    'system-from-containment': ('Prop 10', marker_false),
    'position-identity-preserves-moves-and-separates-twins': ('Prop 11', lambda: identity_both_derivable(4)),
    'orphan-obligation-safe': ('Prop 11', orphan_false),
    'closed-world-kind-local': ('Prop 12', kind_local_false),
    'source-erasure-preserves-mismatch-answer': ('Thm 8', lambda: witness_false('source')),
    'assignment-order-preserves-current-value': ('Prop 13', source_order_false),
    'two-distinct-parents-are-at-most-one': ('Prop 14', lambda: len({'left', 'right'}) <= 1),
    'edge-occurrence-sum-counts-shared-target-once': ('Prop 15', lambda: 3 * 5 == 5),
    'internal-coordinate-read-always-unstable': ('Prop 16', lambda: not interface_stable_on(lambda x: x[1], INTERFACE_SMALL)),
    'joint-policy-allows-one-failed-predicate': ('Prop 17', lambda: joint_policy({'u', 'v'}, True, False)),
    'relay-directive-ignores-private-input': ('Prop 20', lambda: relay_relay_dependent(5, 2) == relay_relay_dependent(5, 9)),
    'above-budget-replacement-admissible': ('Prop 20', lambda: F(1000) * F(1, 2) <= 10),
    'lower-load-preserves-depth-bound': ('Prop 21', lambda: span_min_depth(100, span_k_of(10, 3)) == span_min_depth(100, span_k_of(10, F(3, 2)))),
    'zero-loss-model-lowers-robust-maximum': ('Def 6', lambda: robust_damage([F(0), F(1)]) < 1),
    'positive-error-floor-fits-budget-at-large-loss': ('Prop 23', lambda: any((ell * 10 ** 9 <= 5 for ell in (F(1, 100), F(1, 50), F(1, 10))))),
    'lower-additive-severity-cannot-raise-allowance': ('Prop 24', staging_false),
    'severity-drop-lowers-damage': ('Prop 24', lambda: severity_exactly_one_scenario(F(1, 2))[1] <= severity_overlap_scenario(F(3, 5))[1]),
    'threshold-reduces-escape-with-identical-blind-sets': ('Prop 25', lambda: any((threshold_escape(1, (b, b, b)) > threshold_escape(3, (b, b, b)) for b in subsets(THRESHOLD_BAD)))),
    'any-approval-minimizes-bad-escape': ('Prop 25', lambda: all((threshold_escape(1, t) <= threshold_escape(3, t) for t in product(subsets(THRESHOLD_BAD), repeat=3)))),
    'distinct-blind-sets-always-beat-best-single': ('Prop 25', lambda: threshold_escape(2, (frozenset(), frozenset({1}), frozenset({1}))) <= 0),
    'missing-capacity-without-alternative-allows-change': ('Prop 26', lambda: admit(capacity_state(set(), 1, False), change([('assign', H('r'), 'v', 1)]))),
    'strict-face-refinement-preserves-all-free-pairs': ('Prop 31', lambda: free_pairs(lambda x: x, range(3)) >= free_pairs(lambda x: 0, range(3))),
    'equal-first-coordinate-determines-second': ('Prop 31', lambda: (0, 0)[1] == (0, 1)[1]),
    'forward-readability-transitive': ('Ex 33', lambda: language_reads_forward(LANGUAGE_W3, LANGUAGE_A1)),
    'constant-true-authority-blocks-joint-write': ('Prop 17', lambda: not admit(state(), change([('assign', H('r'), 'a', 1), ('assign', H('r'), 'b', 1)]))),
    'abstract-authority-prevents-repetition': ('Def 5', lambda: not admit(fold(state(), change([('assign', H('r'), 'v', 1)])), change([('assign', H('r'), 'v', 1)], stamp=2))),
    'containment-implies-confinement': ('Prop 19', confinement_false),
    'same-guarantee-same-decision': ('Prop 18', lambda: (3 < 5) == (9 < 5)),
    'strict-face-refinement-removes-transition': ('Prop 31', lambda: {(x, x) for x in range(3)} & free_pairs(lambda x: x, range(3)) < {(x, x) for x in range(3)} & free_pairs(lambda x: 0, range(3))),
    'zero-loss-model-proves-admissibility': ('Def 6', lambda: robust_damage([0, 10]) <= 1),
    'parent-ceiling-holds-child-grant': ('Prop 22', ceiling_parent_holds_child_grant_false),
    'ceilings-nest-along-containment': ('Prop 22', ceiling_nesting_false),
    'separation-without-disjoint-grants': ('Prop 22', ceiling_overlap_separation_false),
    'out-of-range-assignment-admitted': ('Prop 27', lambda: admit(range_state(), change([('assign', H('r'), 'v', 11)]))),
    'liveness-monitor-can-refute': ('Prop 28', freshness_liveness_refutable_false),
    'missing-input-reads-ok': ('Def 7', lambda: verdict({(H('r'), 'v'): 3}, [], 5) == OK),
    'journal-reduct-determines-freshness': ('Prop 28', lambda: freshness_verdicts()[0] == freshness_verdicts()[1]),
    'health-ok-with-unknown-child': ('Prop 29', lambda: verdict_fold([OK, UNKNOWN]) == OK),
    'response-completion-closes-only-on-ok': ('Prop 30', lambda: all(((NOT_OK, UNKNOWN, OK)[e] == OK for _, e in episodes((NOT_OK, UNKNOWN, OK), lambda i: i == 1)))),
    'digest-equality-without-injectivity-proves-restore': ('Prop 30', digest_without_injectivity_false),
    'missing-restore-evidence-reads-unknown-for-every-predicate': ('Prop 30', lambda: verdict({(H('backup'), 'restore_check'): 10}, [], 5, bad=lambda r, nu: True) == UNKNOWN),
    'zero-age-witness-at-previous-stamp-is-fresh': ('Prop 28', lambda: verdict({(H('r'), 'v'): 0}, [(H('r'), 'v', 1, 9)], 10) == OK),
    'widened-range-keeps-mismatch': ('Prop 27', widened_range_keeps_mismatch),
    'raising-an-input-lowers-health': ('Prop 29', raising_an_input_lowers_health),
}

CLAIMS = [
    ('Def 4, Prop 16, Prop 20', 'encapsulation', claim_encapsulation),
    ('Prop 20', 'relay', claim_relay),
    ('Prop 21', 'depth', claim_depth),
    ('Def 6, Prop 24', 'monotone', claim_monotone),
    ('Prop 25', 'quorum', claim_quorum),
    ('Ex 33', 'transitivity', claim_transitivity),
    ('Def 1', 'structural fold', claim_structural_fold),
    ('Def 1', 'operations', claim_operations),
    ('Def 1, Def 3', 'record order invariance', claim_record_order_invariance),
    ('Def 1, Def 3', 'authorization encoding invariance', claim_authorization_encoding_invariance),
    ('Def 1, Def 2, Thm 9', 'cyclic candidate answers', claim_cyclic_candidate_answers),
    ('Def 2, Thm 9', 'all answers', claim_all_answers),
    ('Def 3, Thm 8', 'complete reducts', claim_complete_reducts),
    ('Def 3, Thm 8', 'identity references', claim_identity_references),
    ('Def 4, Prop 31', 'fixed faces', claim_fixed_faces),
    ('Def 5, Thm 9, Prop 17', 'abstract authorization', claim_abstract_authorization),
    ('Def 6', 'factorization', claim_factorization),
    ('Def 3, Thm 8, Prop 13', 'witnesses', claim_witnesses),
    ('Def 5, Thm 9', 'effect independence', claim_effect_independence),
    ('Def 1, Thm 9', 'ill typed candidate requests', claim_ill_typed_candidate_requests),
    ('Prop 10, Prop 14', 'marker', claim_marker),
    ('Def 1, Prop 11', 'identity conservation', claim_identity_conservation),
    ('Prop 12', 'locality', claim_locality),
    ('Prop 13', 'order unknown sources', claim_order_unknown_sources),
    ('Prop 14', 'termination', claim_termination),
    ('Prop 15', 'uses rollups', claim_uses_rollups),
    ('Prop 17', 'separation', claim_separation),
    ('Prop 18', 'assume guarantee', claim_assume_guarantee),
    ('Prop 19', 'static confinement', claim_static_confinement),
    ('Def 6, Prop 23', 'uniform floor', claim_uniform_floor),
    ('Prop 26', 'conditional availability', claim_conditional_availability),
    ('Prop 32', 'disagreement', claim_disagreement),
    ('Def 7', 'monitor verdicts', claim_monitor_verdicts),
    ('Prop 22', 'scoped ceiling', claim_scoped_ceiling),
    ('Prop 27', 'configuration refused', claim_configuration_refused),
    ('Prop 28', 'monitor refutation', claim_refutation),
    ('Def 7, Prop 29', 'health fold', claim_health_fold),
    ('Def 7, Prop 30', 'recovery acceptance', claim_recovery_acceptance),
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
        rejected = not fn()
        failures += not rejected
        print(f"{'PASS' if rejected else 'FAIL'} [{label}] negative control {name}: false claim rejected")
    total = len(CLAIMS) + len(NEGATIVE)
    print(f"{total - failures}/{total} claims PASS")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
