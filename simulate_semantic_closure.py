"""Finite checks for "Semantic Closure at the Type Layer". Python 3.9 or later, standard library only.

Run without arguments to execute every positive check and negative control; each line is labelled by the paper
item it supports. Run with --negative-control NAME to run one false claim, which must be rejected (exit 1).
These finite checks do not replace the proofs.
"""
# Identifiers in the comments and docstrings below map to the paper's numbering:
#   D1 = Definition 1
#   D2 = Definition 2
#   D3 = Definition 3
#   D4 = Definition 4
#   D5 = Definition 5
#   D6 = Definition 6
#   D7 = Definition 7
#   D8 = Definition 8
#   C1 = Proposition 9
#   C2 = Theorem 10
#   C3 = Proposition 11
#   C4 = Theorem 12
#   C5 = Theorem 13
#   C6 = Proposition 14
#   C7 = Proposition 15
#   C8 = Proposition 16
#   C9 = Proposition 17
#   C10 = Proposition 18
#   C11 = Proposition 19
#   C12 = Theorem 20
#   C13 = Proposition 21
#   C14 = Proposition 22
# ---- finite checks and false-claim controls ----
import argparse
from itertools import combinations, product
import random
import sys
import unittest

sys.dont_write_bytecode = True

DOMAIN = (0, 1, 2)


# ---- formats, meanings, readers and decisions (D1–D3) ----

def instances(elements):
    """All instances of a one-record format: every assignment of stored values."""
    return [dict(zip(elements, values)) for values in product(DOMAIN, repeat=len(elements))]


def random_function(rng, elements, outputs=DOMAIN):
    """A random function of the stored values of the given elements, as a finite table."""
    table = {values: rng.choice(outputs) for values in product(DOMAIN, repeat=len(elements))}
    return lambda inst: table[tuple(inst[e] for e in elements)]


def stored(e):
    return lambda inst: inst[e]


def random_format(rng, n=3):
    """Elements, intended meanings, closed set, readers (some premature) and one decision."""
    elements = [f'e{i}' for i in range(n)]
    meanings = {e: random_function(rng, [e]) for e in elements}
    closed = {e for e in elements if rng.random() < 0.6}
    readers = {}
    for e in closed:
        readers[e] = meanings[e] if rng.random() < 0.7 else random_function(rng, [e])
    read_set = [e for e in elements if rng.random() < 0.7] or [elements[0]]
    rule = {vals: rng.choice((0, 1)) for vals in product(DOMAIN, repeat=len(read_set))}
    return dict(elements=elements, meanings=meanings, closed=closed, readers=readers,
                read_set=read_set, rule=rule)


def intended(fmt, inst):
    values = tuple(fmt['meanings'][e](inst) for e in fmt['read_set'])
    rule = fmt['rule']
    return rule(values) if callable(rule) else rule[values]


def correctness_set(fmt, insts, closed=None):
    closed = fmt['closed'] if closed is None else closed
    return [i for i in insts
            if all(fmt['readers'][e](i) == fmt['meanings'][e](i) for e in fmt['read_set'] if e in closed)]


def view(fmt, inst, closed=None):
    closed = fmt['closed'] if closed is None else closed
    return tuple(fmt['readers'][e](inst) for e in fmt['read_set'] if e in closed)


def format_closed(fmt, scope, closed=None):
    """D3 on a scope: the intended decision is constant on every fibre of the closed view over S ∩ J_d."""
    fibres = {}
    for i in correctness_set(fmt, scope, closed):
        fibres.setdefault(view(fmt, i, closed), set()).add(intended(fmt, i))
    return all(len(v) == 1 for v in fibres.values())


def best_view_function(fmt, scope, closed=None):
    """A function of the closed view: the majority value on each fibre within S ∩ J_d."""
    fibres = {}
    for i in correctness_set(fmt, scope, closed):
        fibres.setdefault(view(fmt, i, closed), []).append(intended(fmt, i))
    table = {k: max(set(v), key=v.count) for k, v in fibres.items()}
    return lambda inst: table.get(view(fmt, inst, closed), 0)


def has_view_mechanism(fmt, scope, closed=None):
    h = best_view_function(fmt, scope, closed)
    return all(h(i) == intended(fmt, i) for i in correctness_set(fmt, scope, closed))


def no_function_of_view_decides(observations, values):
    """Brute force over every function from the observed views to the observed values."""
    keys = sorted(set(observations), key=repr)
    outs = sorted(set(values), key=repr)
    for choice in product(outs, repeat=len(keys)):
        table = dict(zip(keys, choice))
        if all(table[o] == v for o, v in zip(observations, values)):
            return False
    return True


def disagreement(fmt, e, insts):
    return {k for k, i in enumerate(insts) if fmt['readers'][e](i) != fmt['meanings'][e](i)}


def proxy_model():
    """Closed x with a correct reader, open b, instances (0,0) and (1,1); the decision returns m_b."""
    insts = [{'x': 0, 'b': 0}, {'x': 1, 'b': 1}]
    meanings = {'x': stored('x'), 'b': stored('b')}
    return insts, dict(elements=['x', 'b'], meanings=meanings, closed={'x'}, readers={'x': stored('x')},
                       read_set=['b'], rule=lambda v: v[0])


# ---- graphs (D4) ----

def reaches(links, a, b):
    """True when b is reachable from a through one or more links."""
    edges = {}
    for u, v in links:
        edges.setdefault(u, []).append(v)
    seen, stack = set(), list(edges.get(a, ()))
    while stack:
        n = stack.pop()
        if n == b:
            return True
        if n not in seen:
            seen.add(n)
            stack.extend(edges.get(n, ()))
    return False


def cyclic(links):
    nodes = {n for link in links for n in link}
    return any(reaches(links, n, n) for n in nodes)


def transitive(links):
    """A derivation rule: the transitive closure of one link type."""
    closure = set(links)
    while True:
        extra = {(u, w) for u, v in closure for v2, w in closure if v == v2} - closure
        if not extra:
            return closure
        closure |= extra


def local_views(links, record_view, carrier_view):
    """D4: the local view of each link, without handles."""
    return [(carrier_view, record_view[u], record_view[v]) for u, v in links]


def link_views(links, record_view, carrier_view):
    """C7 (2): the local view of each link together with its handles."""
    return [((carrier_view, record_view[u], record_view[v]), u, v) for u, v in links]


def reachable_set(edges, start):
    seen, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for y in edges.get(x, ()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


# ---- protocols with tagged messages (D6) ----

def monitor(transitions, initial, trace, guards):
    """C11: the fold of one step over the trace; a step keeps targets of matching transitions whose guard holds."""
    def step(current, pair):
        role, (tag, value) = pair
        return frozenset(t[4] for t in transitions for q in current
                         if t[0] == q and t[1] == role and t[2] == tag and guards[t[3]](value))
    current = frozenset({initial})
    for pair in trace:
        current = step(current, pair)
    return bool(current)


def admissible(transitions, initial, trace, guards):
    """Admissibility by explicit search over runs."""
    def runs(state, rest):
        if not rest:
            return True
        role, (tag, value) = rest[0]
        return any(runs(t[4], rest[1:]) for t in transitions
                   if t[0] == state and t[1] == role and t[2] == tag and guards[t[3]](value))
    return runs(initial, trace)


def interleave(p1, p2, q1, q2):
    """D6 interleaving of two protocols given as transition lists with state sets q1 and q2."""
    out = []
    for (a, role, tag, g, b) in p1:
        out += [((a, s), role, tag, g, (b, s)) for s in q2]
    for (a, role, tag, g, b) in p2:
        out += [((s, a), role, tag, g, (s, b)) for s in q1]
    return out


def sequential(p1, p2, q_f, q0_2):
    """D6 sequential composition at state q_f of p1: identify q_f with p2's initial state q0_2."""
    def two(q):
        return ('1', q_f) if q == q0_2 else ('2', q)
    return ([(('1', a), r, tag, g, ('1', b)) for a, r, tag, g, b in p1]
            + [(two(a), r, tag, g, two(b)) for a, r, tag, g, b in p2])


def guard_spec(read, meanings, readers, closed, rule):
    """D6: a guard with a read set, intended meanings, readers of its closed elements and one rule h_t."""
    return dict(read=read, meanings=meanings, readers=readers, closed=closed, rule=rule)


def guard_intended(g, value):
    return bool(g['rule'](tuple(g['meanings'][e](value) for e in g['read'])))


def guard_declared(g, value):
    """The declared evaluation: the same rule applied to the readers (every read element closed)."""
    return bool(g['rule'](tuple(g['readers'][e](value) for e in g['read'])))


def guard_correct_on(g, value):
    """D3 correctness set of the guard: every closed reader in its read set agrees with its meaning."""
    return all(g['readers'][e](value) == g['meanings'][e](value) for e in g['read'] if e in g['closed'])


def correctly_checked(transitions, initial, trace, specs):
    """D6: the message lies in the correctness set of every matching guard leaving an intended-reached state."""
    current = {initial}
    for role, (tag, value) in trace:
        matching = [t for t in transitions if t[0] in current and t[1] == role and t[2] == tag]
        if not all(guard_correct_on(specs[t[3]], value) for t in matching):
            return False
        current = {t[4] for t in matching if guard_intended(specs[t[3]], value)}
    return True


def structural_observation(transitions, initial, trace, specs):
    """C11 (2): roles, tags, the structural run's length, and closed views over each covered step's guard."""
    state, views = initial, []
    for role, (tag, value) in trace:
        step = [t for t in transitions if t[0] == state and t[1] == role and t[2] == tag]
        if not step:
            break
        g = specs[step[0][3]]
        views.append(tuple(g['readers'][e](value) for e in g['read'] if e in g['closed']))
        state = step[0][4]
    return tuple((r, tag) for r, (tag, _v) in trace), len(views), tuple(views)


def open_guard_protocol():
    """Two states; q0 loops on a guard reading open b; unreachable q1 loops on a guard reading closed x."""
    ident = {'b': lambda m: m, 'x': lambda m: m}
    specs = {'gb': guard_spec(['b'], ident, {}, set(), lambda v: v[0] == 1),
             'gx': guard_spec(['x'], ident, {'x': ident['x']}, {'x'}, lambda v: v[0] == 1)}
    return [(0, 'a', 'F', 'gb', 0), (1, 'a', 'F', 'gx', 1)], specs


def random_spec(rng):
    meaning = random_function(rng, ['m'])
    reader = meaning if rng.random() < 0.6 else random_function(rng, ['m'])
    table = {v: rng.random() < 0.5 for v in DOMAIN}
    return guard_spec(['e'], {'e': lambda m, f=meaning: f({'m': m})}, {'e': lambda m, f=reader: f({'m': m})},
                      {'e'}, lambda v, t=table: t[v[0]])


# ---- typed work programs (D7) ----

def well_typed(program):
    """D7: every assembly of valid external inputs and passing predecessor outputs passes the input checkers."""
    for v, site in enumerate(program):
        choices = [sorted(y for (_x, y) in program[u]['sat_out']) for u in site['preds']]
        for ext in site['ext']:
            for outs in product(*choices):
                if site['alpha'][(ext, outs)] not in site['sat_in']:
                    return False
    return True


def random_program(rng, n=4, bias=0.8):
    program = []
    for v in range(n):
        preds = tuple(u for u in range(v) if rng.random() < 0.4)
        sat_in = set(rng.sample(DOMAIN, rng.randint(1, 3)))
        sat_out = {(x, y) for x in DOMAIN for y in DOMAIN if rng.random() < 0.5} or {(0, 0)}
        ext = set(rng.sample(DOMAIN, rng.randint(1, 2)))
        alpha = {}
        for e in DOMAIN:
            for outs in product(DOMAIN, repeat=len(preds)):
                good = rng.random() < bias
                alpha[(e, outs)] = rng.choice(sorted(sat_in) if good else DOMAIN)
        program.append(dict(preds=preds, sat_in=sat_in, sat_out=sat_out, ext=ext, alpha=alpha))
    return program


def random_run(rng, program):
    """Valid external inputs and output pairs that pass the output checkers; None if no such pair exists."""
    outputs, inputs = [], []
    for site in program:
        ext = rng.choice(sorted(site['ext']))
        x = site['alpha'][(ext, tuple(outputs[u] for u in site['preds']))]
        mechanism = site.get('servers', {}).get(('production', x))
        passing = sorted(y for (x2, y) in site['sat_out'] if x2 == x)
        if mechanism is None and not passing:
            return None
        inputs.append(x)
        outputs.append(mechanism(x) if mechanism else rng.choice(passing))
    return inputs


def extract_links(records, kind):
    """D4: the stored relation of one link type, extracted from stored link records."""
    return {(u, v) for k, u, v in records if k == kind}


def materialization_valid(records):
    """D4 rule for a stored derived type T over stored base B: T stores exactly the transitive closure of B."""
    return extract_links(records, 'T') == transitive(extract_links(records, 'B'))


def substitute(program, v, axis, scope, mechanism):
    """D7: install a mechanism as the server of one axis of site v on a scope; nothing else changes."""
    new = [dict(site, servers=dict(site.get('servers', {}))) for site in program]
    for x in scope:
        new[v]['servers'][(axis, x)] = mechanism
    return new


def valid_declaration(types):
    """D4: a stored derived type has only stored base types."""
    return all(not t['stored'] or all(types[b]['stored'] for b in t['bases']) for t in types.values())


def two_transition_protocol():
    """Two transitions from q0 with the same role and format; the second guard's reader is premature at 0."""
    zero = {'e': lambda m: 0}
    specs = {'ok': guard_spec(['e'], zero, dict(zero), {'e'}, lambda v: v[0] == 1),
             'bad': guard_spec(['e'], zero, {'e': lambda m: 1 if m == 0 else 0}, {'e'}, lambda v: v[0] == 1)}
    return [(0, 'a', 'F', 'ok', 1), (0, 'a', 'F', 'bad', 1)], specs


def execute(sites, verdicts):
    """C6 (2): a run over sites in topological order; each site uses some of three axes."""
    calls = 0
    for v, site in enumerate(sites):
        for axis in site['uses']:
            if not site['available'][axis]:
                return 'blocked', v, calls
            if site['state'][axis] != 'closed':
                calls += 1
        if not verdicts[v]:
            return 'rejected', v, calls
    return 'completed', None, calls


def acceptance_state(site):
    """D7 adoption: closed only when the type's mechanism is adopted, unblocked, with no executor serving."""
    if site['blocked']:
        return 'blocked'
    if site['type_closed'] and site['adopted'] and not site['executor']:
        return 'closed'
    return 'not closed'


# ---- vocabularies (D5) ----

def run_history(history):
    """Apply rulings; return the meaning table at each time and the codes current at each time."""
    mu, current, tables, actives = {}, set(), [], []
    for op, code, meaning in history:
        if op == 'add':
            mu[code] = meaning
            current.add(code)
        elif op == 'retire':
            current.discard(code)
        tables.append(dict(mu))
        actives.append(set(current))
    return tables, actives


def random_history(rng, length=6):
    history, ruled = [], []
    for k in range(length):
        if ruled and rng.random() < 0.3:
            history.append(('retire', rng.choice(ruled), None))
        else:
            code = f'K{k}'
            ruled.append(code)
            history.append(('add', code, f'meaning-{k}'))
    return history


class Checks(unittest.TestCase):
    # ---- C1 ----
    def test_c1_inheritance(self):
        rng = random.Random(1)
        masked = 0
        for _ in range(300):
            f = random_format(rng)
            f['closed'] |= set(f['read_set'])
            for e in f['read_set']:
                f['readers'].setdefault(e, f['meanings'][e])
            insts = instances(f['elements'])

            def mech(i):
                return f['rule'][tuple(f['readers'][e](i) for e in f['read_set'])]
            good = correctness_set(f, insts)
            self.assertTrue(all(mech(i) == intended(f, i) for i in good))
            faults = {k for k, i in enumerate(insts) if mech(i) != intended(f, i)}
            union = set().union(*(disagreement(f, e, insts) for e in f['read_set']))
            self.assertLessEqual(faults, union)
            masked += len(union - faults) > 0
        self.assertGreater(masked, 0)

    # ---- C2 ----
    def test_c2_factorization(self):
        rng = random.Random(2)
        seen = {True: 0, False: 0}
        for _ in range(400):
            f = random_format(rng)
            insts = instances(f['elements'])
            scope = insts if rng.random() < 0.5 else [i for i in insts if rng.random() < 0.6] or insts[:1]
            good = correctness_set(f, scope)
            closed = format_closed(f, scope)
            seen[closed] += 1
            self.assertEqual(closed, has_view_mechanism(f, scope))
            if not closed:
                obs = [view(f, i) for i in good]
                self.assertTrue(no_function_of_view_decides(obs, [intended(f, i) for i in good]))
        self.assertTrue(seen[True] and seen[False])

    # ---- C3 ----
    def test_c3_monotone_and_strict(self):
        rng = random.Random(3)
        strict = 0
        for _ in range(300):
            f = random_format(rng)
            insts = instances(f['elements'])
            extra = [e for e in f['elements'] if e not in f['closed']]
            if not extra:
                continue
            e = rng.choice(extra)
            f['readers'][e] = f['meanings'][e] if rng.random() < 0.7 else random_function(rng, [e])
            before = format_closed(f, insts)
            after = format_closed(f, insts, f['closed'] | {e})
            self.assertTrue(after or not before)
            strict += after and not before
        self.assertGreater(strict, 0)

    def test_c3_share_counts_vacuous_and_premature_closure(self):
        insts = instances(['e'])
        # A closed reader wrong on every instance empties J_d, so d counts as format-closed vacuously.
        f = dict(elements=['e'], meanings={'e': stored('e')}, closed={'e'}, readers={'e': lambda i: (i['e'] + 1) % 3},
                 read_set=['e'], rule=lambda v: v[0])
        self.assertEqual(correctness_set(f, insts), [])
        self.assertTrue(format_closed(f, insts))
        # A premature promotion makes a decision format-closed where a correct promotion of the same element does not.
        both = instances(['e', 'b'])
        h = dict(elements=['e', 'b'], meanings={'e': stored('e'), 'b': stored('b')}, closed=set(),
                 readers={'e': stored('e')}, read_set=['e', 'b'], rule=lambda v: v[1] if v[0] == 0 else 0)
        self.assertFalse(format_closed(h, both))
        self.assertFalse(format_closed(h, both, {'e'}))
        h['readers']['e'] = lambda i: 1 if i['e'] == 0 else i['e']
        self.assertTrue(format_closed(h, both, {'e'}))

    # ---- C4 ----
    def test_c4_bound_scoped_weighted(self):
        rng = random.Random(14)
        for _ in range(80):
            sites = []
            for _site in range(4):
                f = random_format(rng)
                insts = instances(f['elements'])
                scope = [i for i in insts if rng.random() < 0.6] or insts[:1]
                sites.append((f, scope, rng.randint(1, 9) * len(scope)))
            reach = sum(w for f, s, w in sites if has_view_mechanism(f, s))
            static = sum(w for f, s, w in sites if format_closed(f, s))
            self.assertEqual(reach, static)

    def test_c4_closed_proxy_outside_read_set(self):
        insts, f = proxy_model()
        self.assertFalse(format_closed(f, insts))
        self.assertTrue(all(f['readers']['x'](i) == intended(f, i) for i in insts))
        f['read_set'], f['rule'] = ['x', 'b'], (lambda v: v[1])
        self.assertTrue(format_closed(f, insts))

    def test_c4_scope_is_part_of_the_count(self):
        insts = instances(['b'])
        f = dict(elements=['b'], meanings={'b': stored('b')}, closed=set(), readers={}, read_set=['b'],
                 rule=lambda v: int(v[0] == 0))
        self.assertFalse(format_closed(f, insts))
        self.assertTrue(format_closed(f, [i for i in insts if i['b'] == 0]))

    def test_c4_reuse_fault_containment(self):
        rng = random.Random(24)
        masked = propagated = 0
        for _ in range(300):
            f = random_format(rng)
            insts = instances(f['elements'])
            f['closed'] = set(f['elements'])
            for e in f['elements']:
                f['readers'].setdefault(e, f['meanings'][e] if rng.random() < 0.5 else random_function(rng, [e]))
            for _site in range(2):  # two sites read the same premature readers
                site_rng = random.Random(rng.randrange(10 ** 9))
                site = dict(f, rule={k: site_rng.choice((0, 1)) for k in f['rule']})

                def mech(i, site=site):
                    return site['rule'][tuple(site['readers'][e](i) for e in site['read_set'])]
                faults = {k for k, i in enumerate(insts) if mech(i) != intended(site, i)}
                union = set().union(*(disagreement(site, e, insts) for e in site['read_set']))
                self.assertLessEqual(faults, union)
                propagated += bool(faults)
                masked += len(union - faults) > 0
        self.assertGreater(propagated, 0)
        self.assertGreater(masked, 0)
        # Fixed witnesses: e is stored 0 or 1, its meaning is 0, and its reader is the stored value.
        insts = [{'e': 0}, {'e': 1}]
        d = dict(elements=['e'], meanings={'e': lambda i: 0}, closed={'e'}, readers={'e': stored('e')},
                 read_set=['e'], rule=lambda v: v[0])

        def c1_mechanism(i):
            return d['rule']((d['readers']['e'](i),))
        self.assertEqual([i for i in insts if c1_mechanism(i) != intended(d, i)], [{'e': 1}])  # propagated
        d['rule'] = lambda v: 0
        self.assertEqual([i for i in insts if c1_mechanism(i) != intended(d, i)], [])  # masked: g_d insensitive
        self.assertEqual(correctness_set(d, insts), [{'e': 0}])

        def other_mechanism(i):  # a closed-view mechanism correct on J_d whose factor is not g_d
            return d['readers']['e'](i)
        self.assertTrue(all(other_mechanism(i) == intended(d, i) for i in correctness_set(d, insts)))
        self.assertEqual([i for i in insts if other_mechanism(i) != intended(d, i)], [{'e': 1}])

    # ---- C5 ----
    def test_c5_adoption_required(self):
        for flags in product((False, True), repeat=4):
            site = dict(zip(('type_closed', 'adopted', 'executor', 'blocked'), flags))
            closed = acceptance_state(site) == 'closed'
            self.assertEqual(closed, site['type_closed'] and site['adopted'] and not site['executor']
                             and not site['blocked'])
        self.assertNotEqual(acceptance_state(dict(type_closed=True, adopted=False, executor=True, blocked=False)),
                            'closed')

    def test_c5_fault_containment_and_site_scopes(self):
        rng = random.Random(15)
        pairs = instances(['x', 'y'])
        strict = 0
        for _ in range(200):
            rules = [random_function(rng, ['x', 'y'], (0, 1)) for _ in range(3)]
            checkers = [r if rng.random() < 0.6 else random_function(rng, ['x', 'y'], (0, 1)) for r in rules]
            e_acc = {k for k, p in enumerate(pairs)
                     if all(c(p) for c in checkers) != all(r(p) for r in rules)}
            union = {k for k, p in enumerate(pairs) if any(c(p) != r(p) for c, r in zip(checkers, rules))}
            self.assertLessEqual(e_acc, union)
            strict += e_acc < union
            scopes = [set(rng.sample(range(len(pairs)), 5)) for _ in range(2)]
            site_faults = [e_acc & s for s in scopes]
            self.assertTrue(all(sf <= e_acc for sf in site_faults))
            # changing one checker changes the conjunction only where every other checker returns 1
            new = random_function(rng, ['x', 'y'], (0, 1))
            for p in pairs:
                old_v = all(c(p) for c in checkers)
                new_v = all(c(p) for c in [new] + checkers[1:])
                if old_v != new_v:
                    self.assertTrue(all(c(p) for c in checkers[1:]))
        self.assertGreater(strict, 0)

    def test_c5_checker_correction_can_add_fault(self):
        # Intended values (1, 0), checker values (0, 1): no acceptance fault. Correcting the first checker adds one.
        intended_values, checker_values = (1, 0), (0, 1)
        self.assertEqual(all(checker_values), all(intended_values))
        corrected = (intended_values[0], checker_values[1])
        self.assertNotEqual(all(corrected), all(intended_values))

    def test_c5_open_rule_witness(self):
        pairs = instances(['x', 'y'])
        meanings = {'x': stored('x'), 'y': stored('y')}
        f = dict(elements=['x', 'y'], meanings=meanings, closed={'x'}, readers={'x': stored('x')},
                 read_set=['x', 'y'], rule=lambda v: int(v[1] == 2 and v[0] != 1))
        good = correctness_set(f, pairs)
        witness = [p for p in good if p['x'] == 0 and p['y'] in (0, 2)]
        self.assertEqual(len(witness), 2)
        self.assertEqual({intended(f, p) for p in witness}, {0, 1})
        self.assertFalse(format_closed(f, pairs))
        self.assertTrue(no_function_of_view_decides([view(f, p) for p in good], [intended(f, p) for p in good]))

    # ---- C6 ----
    def test_c6_preservation_with_assembly(self):
        rng = random.Random(16)
        typed = 0
        for _ in range(400):
            program = random_program(rng)
            if not well_typed(program):
                continue
            typed += 1
            for _run in range(10):
                inputs = random_run(rng, program)
                if inputs is not None:
                    self.assertTrue(all(x in site['sat_in'] for x, site in zip(inputs, program)))
        self.assertGreater(typed, 0)
        lone = [dict(preds=(), sat_in={0}, sat_out={(1, 0)}, ext={1}, alpha={(e, ()): e for e in DOMAIN})]
        self.assertFalse(well_typed(lone))

    def test_c6_progress_three_axes(self):
        rng = random.Random(26)
        axes = ('decision', 'production', 'acceptance')
        hits = {'completed': 0, 'rejected': 0}
        decision_open_calls = 0
        for _ in range(400):
            force = rng.random() < 0.4
            sites = []
            for _v in range(4):
                uses = [a for a in axes if a != 'decision' or rng.random() < 0.5]
                state = {a: 'closed' if force else rng.choice(('closed', 'closed', 'open', 'unknown')) for a in axes}
                available = {a: force or rng.random() < 0.95 for a in axes}
                sites.append(dict(uses=uses, state=state, available=available))
            verdicts = [rng.random() < 0.85 for _ in sites]
            outcome, where, calls = execute(sites, verdicts)
            reached = len(sites) if where is None else where + 1
            all_closed = all(s['state'][a] == 'closed' and s['available'][a]
                             for s in sites[:reached] for a in s['uses'])
            if all_closed:
                self.assertEqual(calls, 0)
                self.assertIn(outcome, ('completed', 'rejected'))
                hits[outcome] += 1
                if outcome == 'rejected':
                    self.assertEqual(where, verdicts.index(False))
            if any(s['state'][a] != 'closed' for s in sites[:reached] for a in s['uses']):
                self.assertTrue(calls > 0 or outcome == 'blocked')
            site = sites[0]
            if ('decision' in site['uses'] and site['state']['decision'] != 'closed'
                    and site['state']['production'] == site['state']['acceptance'] == 'closed'
                    and all(site['available'].values())):
                decision_open_calls += execute([site], [True])[2] > 0
        self.assertTrue(hits['completed'] and hits['rejected'])
        self.assertGreater(decision_open_calls, 0)
        closed = dict(uses=list(axes), state={a: 'closed' for a in axes}, available={a: True for a in axes})
        opened = dict(uses=list(axes), state={a: 'open' for a in axes}, available={a: True for a in axes})
        blocked = dict(uses=list(axes), state={a: 'closed' for a in axes}, available={a: False for a in axes})
        self.assertEqual(execute([closed] * 3, [True] * 3), ('completed', None, 0))
        self.assertEqual(execute([closed] * 3, [True, False, False]), ('rejected', 1, 0))
        self.assertEqual(execute([closed, closed, opened], [True, False, True]), ('rejected', 1, 0))
        self.assertEqual(execute([closed, closed, blocked], [True, False, True]), ('rejected', 1, 0))
        self.assertEqual(execute([closed, blocked], [True, True])[0], 'blocked')
        self.assertGreater(execute([closed, opened], [True, True])[2], 0)

    def test_c6_substitution(self):
        rng = random.Random(27)
        for _ in range(200):
            servers = {(v, a): set(rng.sample(DOMAIN, rng.randint(0, 2))) for v in range(3) for a in 'dpa'}

            def state(site, axis, scope, servers=servers):
                return 'closed' if scope <= servers[(site, axis)] else 'not closed'
            site, axis, scope = rng.randrange(3), rng.choice('dpa'), set(rng.sample(DOMAIN, rng.randint(1, 3)))
            was = state(site, axis, scope)
            others = {k: set(v) for k, v in servers.items() if k != (site, axis)}
            outside = set(DOMAIN) - scope
            outside_was = {x: x in servers[(site, axis)] for x in outside}
            servers[(site, axis)] |= scope  # install an authoritative mechanism on the scope
            self.assertEqual(state(site, axis, scope), 'closed')
            for k in range(1, len(scope) + 1):
                for sub in combinations(sorted(scope), k):
                    self.assertEqual(state(site, axis, set(sub)), 'closed')
            if was == 'closed':  # a replacement: the state is unchanged
                self.assertEqual(state(site, axis, scope), was)
            self.assertEqual(others, {k: v for k, v in servers.items() if k != (site, axis)})
            self.assertEqual(outside_was, {x: x in servers[(site, axis)] for x in outside})
        rng2 = random.Random(28)
        def total(p):  # every valid input of every site has an output that passes its checkers
            return all(any(x2 == x for x2, _y in s['sat_out']) for s in p for x in s['sat_in'])
        program = next(p for p in (random_program(rng2, bias=1.0) for _ in range(2000)) if well_typed(p) and total(p))
        site = 1

        def mechanism(x, site=site):
            return min(y for (x2, y) in program[site]['sat_out'] if x2 == x)
        scope = {x for (x, _y) in program[site]['sat_out']}
        new = substitute(program, site, 'production', scope, mechanism)
        keys = ('preds', 'sat_in', 'sat_out', 'ext', 'alpha')
        self.assertEqual([{k: s[k] for k in keys} for s in program], [{k: s[k] for k in keys} for s in new])
        self.assertTrue(well_typed(new))
        self.assertNotEqual(program[site].get('servers'), new[site]['servers'])
        runs = 0
        for _run in range(50):
            inputs = random_run(rng2, new)
            if inputs is not None:
                runs += 1
                self.assertTrue(all(x in s['sat_in'] for x, s in zip(inputs, new)))
        self.assertGreater(runs, 0)


    # ---- C7 ----
    def test_c7_edge_local_update_stable(self):
        rng = random.Random(17)
        for _ in range(200):
            links = [(rng.randrange(4), rng.randrange(4), rng.randrange(3)) for _ in range(rng.randrange(6))]

            def pred(local):
                return local != 2
            rule = all(pred(c) for _, _, c in links)
            new = (rng.randrange(4), rng.randrange(4), rng.randrange(3))
            self.assertEqual(rule and pred(new[2]), all(pred(c) for _, _, c in links + [new]))
            if links:
                self.assertTrue(not rule or all(pred(c) for _, _, c in links[1:]))
        # Without update-stability: a view that reports whether the store holds an even number of links.
        two = [('a', 'b'), ('b', 'c')]
        self.assertTrue(all(len(two) % 2 == 0 for _ in two))
        self.assertFalse(all(len(two[:1]) % 2 == 0 for _ in two[:1]))

    def test_c7_conjunction_fails_even_with_handles(self):
        rv = {n: 'x' for n in 'abc'}
        cycle = [('a', 'b'), ('b', 'c'), ('c', 'a')]
        singles = [[link] for link in cycle]
        views = link_views(cycle, rv, 'z')
        for single, v in zip(singles, views):
            self.assertEqual(link_views(single, rv, 'z'), [v])
        insts = singles + [cycle]
        deciders = 0
        for bits in product((False, True), repeat=len(views)):
            p = dict(zip(views, bits))
            if all(all(p[w] for w in link_views(i, rv, 'z')) == (not cyclic(i)) for i in insts):
                deciders += 1
        self.assertEqual(deciders, 0)

    def test_c7_multiset_witness(self):
        rv = {n: 'x' for n in 'abcd'}
        cycle = [('a', 'b'), ('b', 'c'), ('c', 'a')]
        chain = [('a', 'b'), ('b', 'c'), ('c', 'd')]
        self.assertEqual(sorted(local_views(cycle, rv, 'z')), sorted(local_views(chain, rv, 'z')))
        self.assertNotEqual(cyclic(cycle), cyclic(chain))
        self.assertNotEqual(reaches(cycle, 'a', 'a'), reaches(chain, 'a', 'a'))
        self.assertTrue(reaches(cycle, 'b', 'a'))
        self.assertFalse(reaches(chain, 'b', 'a'))
        # Identifying closed fields defeat the witness: the multisets then differ.
        ident = {n: n for n in 'abcd'}
        self.assertNotEqual(sorted(local_views(cycle, ident, 'z')), sorted(local_views(chain, ident, 'z')))

    # ---- C8 ----
    def test_c8_closed_relation_mechanizes(self):
        rng = random.Random(18)
        masked = 0
        for _ in range(300):
            nodes = range(5)
            intended_rel = {(u, v) for u in nodes for v in nodes if u != v and rng.random() < 0.3}
            reader = set(intended_rel)
            if rng.random() < 0.5 and intended_rel:
                reader.discard(rng.choice(sorted(intended_rel)))
            if reader == intended_rel:
                for u in nodes:
                    for v in nodes:
                        self.assertEqual(reaches(sorted(reader), u, v), reaches(sorted(intended_rel), u, v))
            if transitive(reader) != transitive(intended_rel):
                self.assertNotEqual(reader, intended_rel)
            elif reader != intended_rel:
                masked += 1
        self.assertGreater(masked, 0)
        base = {('a', 'b'), ('b', 'c'), ('a', 'c')}
        self.assertEqual(transitive(base - {('a', 'c')}), transitive(base))

    def test_c8_open_relation_and_open_record(self):
        # Two instances agree on every closed reader and differ in an open note; intended relations differ.
        worlds = [dict(closed_view=(), relation={('a', 'b')}), dict(closed_view=(), relation=set())]
        values = [reaches(sorted(w['relation']), 'a', 'b') for w in worlds]
        self.assertTrue(no_function_of_view_decides([w['closed_view'] for w in worlds], values))
        # A closed relation with an open record property: the decision still is not format-closed.
        rel = {('a', 'b')}
        worlds = [dict(closed_view=(tuple(sorted(rel)),), prop_b=True),
                  dict(closed_view=(tuple(sorted(rel)),), prop_b=False)]
        values = [any(w['prop_b'] for n in 'b' if reaches(sorted(rel), 'a', n)) for w in worlds]
        self.assertTrue(no_function_of_view_decides([w['closed_view'] for w in worlds], values))

    def test_c8_derived_virtual_and_stored(self):
        rng = random.Random(34)
        mismatched = 0
        for _ in range(300):
            nodes = range(4)
            base = {(u, v) for u in nodes for v in nodes if u != v and rng.random() < 0.3}
            derived = transitive(base) if rng.random() < 0.5 else {p for p in transitive(base) if rng.random() < 0.7}
            records = [('B', u, v) for u, v in base] + [('T', u, v) for u, v in derived]  # stored link records

            self.assertEqual(extract_links(records, 'B'), base)  # extraction recovers the stored relation
            self.assertEqual(extract_links(records, 'T'), derived)
            if materialization_valid(records):
                self.assertEqual(extract_links(records, 'T'), transitive(base))  # the composed reader's value
            else:
                mismatched += 1
        self.assertGreater(mismatched, 0)
        # Independently specified fixtures: the expected sets are written out, not computed by the extractor.
        valid = [('B', 'a', 'b'), ('B', 'b', 'c'), ('T', 'a', 'b'), ('T', 'b', 'c'), ('T', 'a', 'c')]
        invalid = [r for r in valid if r != ('T', 'a', 'c')]
        self.assertEqual(extract_links(valid, 'B'), {('a', 'b'), ('b', 'c')})
        self.assertEqual(extract_links(valid, 'T'), {('a', 'b'), ('b', 'c'), ('a', 'c')})
        self.assertEqual(extract_links(invalid, 'T'), {('a', 'b'), ('b', 'c')})
        self.assertTrue(materialization_valid(valid))
        self.assertFalse(materialization_valid(invalid))
        decl = {'B': dict(stored=True, bases=[]), 'V': dict(stored=False, bases=['B']),
                'W': dict(stored=True, bases=['V'])}
        self.assertFalse(valid_declaration(decl))  # a stored derivation over a virtual base is excluded
        self.assertTrue(valid_declaration({'B': decl['B'], 'V': decl['V']}))
        self.assertTrue(valid_declaration({'B': decl['B'], 'W': dict(stored=True, bases=['B'])}))
        stored_b, stored_w = {('a', 'b')}, set()
        self.assertNotEqual(stored_w, stored_b)  # why: extraction of W would differ from the composed reader

    # ---- C9 ----
    def test_c9_claim_witness_and_proxy(self):
        insts = [{'note': 0, 'g': 1}, {'note': 1, 'g': 0}]
        meanings = {'g': stored('g'), 'note': stored('note')}
        f = dict(elements=['note', 'g'], meanings=meanings, closed=set(), readers={}, read_set=['g'],
                 rule=lambda v: v[0])
        self.assertFalse(format_closed(f, insts))
        good = correctness_set(f, insts)
        self.assertTrue(no_function_of_view_decides([view(f, i) for i in good], [intended(f, i) for i in good]))
        # A closed proxy that duplicates the claim's meaning, declared in the read set, decides it.
        g = dict(elements=['x', 'g'], meanings={'x': stored('g'), 'g': stored('g')}, closed={'x'},
                 readers={'x': stored('g')}, read_set=['x', 'g'], rule=lambda v: v[1])
        self.assertTrue(format_closed(g, insts))

    # ---- C10 ----
    def test_c10_stability_historical_reader(self):
        rng = random.Random(30)
        dropped = 0
        for _ in range(200):
            history = random_history(rng)
            tables, actives = run_history(history)
            for s in range(len(history)):
                reader = dict(tables[s])  # historical from s: every code ruled by s, retired ones included
                records = list(tables[s])
                for t in range(s, len(history)):
                    self.assertTrue(all(reader[c] == tables[t][c] for c in records))
                current_exhaustive = {c: tables[-1][c] for c in actives[-1]}
                dropped += any(c not in current_exhaustive for c in records)
        self.assertGreater(dropped, 0)

    def test_c10_reuse_needs_an_existing_record(self):
        tables, _ = run_history([('add', 'A', 'alpha'), ('add', 'B', 'beta')])
        records = {'r1': ('A', 0)}  # one record stored at time 0 with code A; B is unused
        reassigned = dict(tables[-1], B='delta')
        self.assertTrue(all(reassigned[c] == tables[t][c] for c, t in records.values()))
        reassigned = dict(tables[-1], A='delta')
        self.assertTrue(any(reassigned[c] != tables[t][c] for c, t in records.values()))

    def test_c10_extension_observations(self):
        reader_text = (('B', 'beta'), ('C', 'gamma'), ('default', 'other'))
        sample = ('B', 'D', 'C')
        worlds = [dict(rulings={'D': 'other'}), dict(rulings={'D': 'delta'})]
        premature = [dict(reader_text)['default'] != w['rulings']['D'] for w in worlds]
        self.assertEqual(premature, [False, True])
        observations = [(reader_text, sample) for _w in worlds]
        self.assertTrue(no_function_of_view_decides(observations, premature))
        with_rulings = [(reader_text, sample, tuple(sorted(w['rulings'].items()))) for w in worlds]
        self.assertFalse(no_function_of_view_decides(with_rulings, premature))
        exhaustive = dict(reader_text[:2])
        self.assertNotIn('D', exhaustive)

    # ---- C11 ----
    def test_c11_monitor_tagged(self):
        rng = random.Random(6)
        guards = {'g0': lambda m: m % 2 == 0, 'g1': lambda m: m != 1, 'g2': lambda m: True}
        for _ in range(300):
            transitions = [(rng.randrange(3), rng.choice('ab'), rng.choice('FG'), rng.choice(('g0', 'g1', 'g2')),
                            rng.randrange(3)) for _ in range(6)]
            for _ in range(10):
                trace = [(rng.choice('ab'), (rng.choice('FG'), rng.randrange(3))) for _ in range(rng.randrange(5))]
                self.assertEqual(monitor(transitions, 0, trace, guards), admissible(transitions, 0, trace, guards))

    def test_c11_open_guard_needs_correct_prefix(self):
        transitions, specs = open_guard_protocol()
        intended_g = {g: (lambda m, s=s: guard_intended(s, m)) for g, s in specs.items()}
        traces = [[('a', ('F', m))] for m in (0, 1)]
        self.assertEqual([admissible(transitions, 0, t, intended_g) for t in traces], [False, True])
        self.assertTrue(all(correctly_checked(transitions, 0, t, specs) for t in traces))
        obs = [structural_observation(transitions, 0, t, specs) for t in traces]
        self.assertEqual(obs[0], obs[1])  # the closed view of x at the unreachable q1 is not observed
        self.assertTrue(no_function_of_view_decides(obs, [False, True]))
        # A state reached only through a premature earlier guard: no correctly checked trace reaches it.
        zero = {'e': lambda m: 0}
        prem = {'g0': guard_spec(['e'], zero, {'e': lambda m: 1}, {'e'}, lambda v: v[0] == 1),
                'g1': guard_spec(['e'], zero, dict(zero), {'e'}, lambda v: True)}
        chain = [(0, 'a', 'F', 'g0', 1), (1, 'b', 'G', 'g1', 2)]
        declared_g = {g: (lambda m, s=s: guard_declared(s, m)) for g, s in prem.items()}
        self.assertTrue(admissible(chain, 0, [('a', ('F', 0))], declared_g))
        self.assertFalse(any(correctly_checked(chain, 0, [('a', ('F', m))], prem) for m in DOMAIN))

    def test_c11_composition(self):
        rng = random.Random(31)
        guards = {'g0': lambda m: m % 2 == 0, 'g1': lambda m: m != 1}
        for _ in range(100):
            p1 = [(rng.randrange(2), 'a', 'F', rng.choice(('g0', 'g1')), rng.randrange(2)) for _ in range(3)]
            p2 = [(rng.randrange(2), 'b', 'G', rng.choice(('g0', 'g1')), rng.randrange(2)) for _ in range(3)]
            both = interleave(p1, p2, range(2), range(2))
            self.assertLessEqual({t[3] for t in both}, {t[3] for t in p1 + p2})
            for _ in range(10):
                trace = [(r, (tag, rng.randrange(3))) for r, tag in
                         (rng.choice((('a', 'F'), ('b', 'G'))) for _ in range(rng.randrange(5)))]
                self.assertEqual(monitor(both, (0, 0), trace, guards), admissible(both, (0, 0), trace, guards))
        p1 = [(0, 'a', 'F', 'g0', 1)]
        p2 = [(0, 'b', 'G', 'g1', 1)]
        seq = sequential(p1, p2, 1, 0)
        self.assertLessEqual({t[3] for t in seq}, {t[3] for t in p1 + p2})
        self.assertTrue(admissible(seq, ('1', 0), [('a', ('F', 0)), ('b', ('G', 0))], guards))
        self.assertFalse(admissible(seq, ('1', 0), [('b', ('G', 0))], guards))
        for _ in range(50):
            trace = [(r, (tag, rng.randrange(3))) for r, tag in
                     (rng.choice((('a', 'F'), ('b', 'G'))) for _ in range(rng.randrange(4)))]
            self.assertEqual(monitor(seq, ('1', 0), trace, guards), admissible(seq, ('1', 0), trace, guards))

    def test_c11_correctly_checked_nondeterministic(self):
        rng = random.Random(35)
        hits = 0
        for _ in range(300):
            specs = {g: random_spec(rng) for g in ('g0', 'g1', 'g2')}
            declared_g = {g: (lambda m, s=s: guard_declared(s, m)) for g, s in specs.items()}
            intended_g = {g: (lambda m, s=s: guard_intended(s, m)) for g, s in specs.items()}
            for s in specs.values():  # one rule h_t: on the correctness set, declared equals intended
                self.assertTrue(all(guard_declared(s, m) == guard_intended(s, m) for m in DOMAIN
                                    if guard_correct_on(s, m)))
            transitions = [(rng.randrange(3), rng.choice('ab'), rng.choice('FG'), rng.choice(sorted(specs)),
                            rng.randrange(3)) for _ in range(6)]
            for _ in range(10):
                trace = [(rng.choice('ab'), (rng.choice('FG'), rng.randrange(3))) for _ in range(rng.randrange(4))]
                if trace and correctly_checked(transitions, 0, trace, specs):
                    hits += 1
                    self.assertEqual(monitor(transitions, 0, trace, declared_g),
                                     admissible(transitions, 0, trace, intended_g))
        self.assertGreater(hits, 0)
        both, specs = two_transition_protocol()
        trace = [('a', ('F', 0))]
        self.assertFalse(correctly_checked(both, 0, trace, specs))
        self.assertTrue(monitor(both, 0, trace, {g: (lambda m, s=s: guard_declared(s, m)) for g, s in specs.items()}))
        self.assertFalse(admissible(both, 0, trace, {g: (lambda m, s=s: guard_intended(s, m))
                                                      for g, s in specs.items()}))

    # ---- C12 ----
    def test_c12_internal_check_blind(self):
        rng = random.Random(4)
        for _ in range(200):
            f = random_format(rng)
            if not f['closed']:
                continue
            e = sorted(f['closed'])[0]
            insts = instances(f['elements'])
            sample = rng.sample(insts, 3)
            reader = f['readers'][e]
            i0 = sample[0]
            y = next(v for v in DOMAIN if v != reader(i0))
            worlds = [dict(meaning=reader), dict(meaning=lambda i, i0=i0, y=y: y if i == i0 else reader(i))]
            premature = [any(reader(i) != w['meaning'](i) for i in insts) for w in worlds]
            self.assertEqual(premature, [False, True])

            def observation(world, text=('format', e, tuple(sorted(f['closed'])))):
                return (text, tuple(tuple(sorted(i.items())) for i in sample), tuple(reader(i) for i in sample))
            obs = [observation(w) for w in worlds]
            self.assertTrue(no_function_of_view_decides(obs, premature))
            evidence = [tuple(w['meaning'](i) for i in sample) for w in worlds]
            self.assertFalse(no_function_of_view_decides(evidence, premature))

    # ---- C13 ----
    def test_c13_cascading_regression(self):
        rng = random.Random(5)
        strict = 0
        for _ in range(300):
            f = random_format(rng, n=5)
            names = f['elements']
            f['closed'] = set(names)
            for e in names:
                f['readers'].setdefault(e, f['meanings'][e] if rng.random() < 0.7 else random_function(rng, [e]))
            edges = {a: [b for b in names if names.index(b) > names.index(a) and rng.random() < 0.3] for a in names}
            e = rng.choice(names)
            affected = reachable_set(edges, e)
            for g in names:
                if g not in affected:  # (1): no declared dependence path from e reaches g
                    self.assertFalse(any(g in reachable_set(edges, a) for a in affected))
            after = f['closed'] - affected
            insts = instances(names)
            for _d in range(4):
                d = dict(f, read_set=rng.sample(names, 2))
                d['rule'] = {k: rng.choice((0, 1)) for k in product(DOMAIN, repeat=2)}
                j_before = correctness_set(d, insts)
                j_after = correctness_set(d, insts, after)
                if not set(d['read_set']) & affected:
                    self.assertEqual(j_before, j_after)
                    self.assertEqual(format_closed(d, insts), format_closed(d, insts, after))
                else:
                    self.assertTrue(all(i in j_after for i in j_before))
                    strict += format_closed(d, insts, after)
        self.assertGreater(strict, 0)
        insts = instances(['e', 'f'])
        m = {'e': stored('e'), 'f': stored('f')}
        d = dict(elements=['e', 'f'], meanings=m, closed={'e', 'f'}, readers=dict(m), read_set=['e', 'f'],
                 rule=lambda v: v[1])
        self.assertTrue(format_closed(d, insts, {'f'}))

    def test_c13_composed_readers_with_and_without_cascade(self):
        insts = instances(['s'])
        readers, deps = {}, {}

        def compose(name, base, h):
            readers[name] = (lambda i: h(readers[base](i))) if base else h
            deps[name] = base
        compose('e0', None, stored('s'))
        compose('e1', 'e0', lambda x: (x + 1) % 3)
        compose('e2', 'e1', lambda x: (2 * x) % 3)
        edges = {}
        for name, base in deps.items():
            if base:
                edges.setdefault(base, []).append(name)
        meanings = {n: readers[n] for n in readers}
        d = dict(elements=['s', 'e0', 'e1', 'e2'], meanings=meanings, closed={'e0', 'e1', 'e2'},
                 readers=dict(readers), read_set=['e2'], rule=lambda v: v[0])
        self.assertTrue(format_closed(d, insts))
        affected = reachable_set(edges, 'e0')
        self.assertEqual(affected, {'e0', 'e1', 'e2'})
        cascade, no_cascade = d['closed'] - affected, d['closed'] - {'e0'}
        self.assertNotIn('e2', cascade)
        self.assertIn('e2', no_cascade)  # stays authoritative, but its support e0 is withdrawn
        self.assertFalse(format_closed(d, insts, cascade))
        self.assertTrue(format_closed(d, insts, no_cascade))
        self.assertTrue(all(i in correctness_set(d, insts, cascade) for i in correctness_set(d, insts)))
        changed = dict(readers, e0=lambda i: 0)  # the dependence is real: e2's reader changes with e0's
        compose_e2 = [(2 * ((changed['e0'](i) + 1) % 3)) % 3 for i in insts]
        self.assertNotEqual(compose_e2, [readers['e2'](i) for i in insts])

    # ---- C14 ----
    def test_c14_refinement(self):
        rng = random.Random(19)
        strict = 0
        for _ in range(400):
            f = random_format(rng)
            insts = instances(f['elements'])
            closed = sorted(f['closed'])
            if not closed:
                continue
            table = {}

            def checker(i, closed=closed, table=table):
                key = tuple(f['readers'][e](i) for e in closed)
                return table.setdefault(key, rng.random() < 0.6)
            refined = [i for i in insts if checker(i)]
            if not refined:
                continue  # D8 requires a nonempty instance set
            self.assertEqual(correctness_set(f, refined), [i for i in correctness_set(f, insts) if checker(i)])
            before = format_closed(f, insts)
            after = format_closed(f, refined)
            self.assertTrue(after or not before)
            strict += after and not before
        self.assertGreater(strict, 0)
        insts, f = proxy_model()
        self.assertFalse(format_closed(f, insts))
        refined = [i for i in insts if f['readers']['x'](i) == 0]
        self.assertTrue(format_closed(f, refined))
        self.assertEqual(f['closed'], {'x'})
        # A refinement that excludes the whole scope of a decision makes it format-closed vacuously.
        self.assertTrue(format_closed(f, []))

    def test_c14_migration_conservativity(self):
        rng = random.Random(32)
        for _ in range(300):
            f = random_format(rng)
            closed = sorted(f['closed'])
            insts = instances(f['elements'])
            table = {}

            def checker(i, closed=closed, table=table):
                return table.setdefault(tuple(f['readers'][e](i) for e in closed), rng.random() < 0.6)
            refined = [i for i in insts if checker(i)]
            if not refined:
                continue
            stored_set = rng.sample(insts, 4)
            key = {id(i): tuple(f['readers'][e](i) for e in closed) for i in insts}
            exists = all(any(key[id(j)] == key[id(i)] for j in refined) for i in stored_set)
            conservative = all(checker(i) for i in stored_set)
            self.assertEqual(exists, conservative)

    def test_c14_data_migration_revalidation_conservative(self):
        insts = instances(['e', 'f'])
        m = {'e': stored('e'), 'f': stored('f')}
        decision = dict(elements=['e', 'f'], meanings=m, closed={'e', 'f'}, readers=dict(m), read_set=['e', 'f'],
                        rule=lambda v: int(v[1] > 0))
        before, after = {'e': 0, 'f': 1}, {'e': 1, 'f': 1}  # data change on e
        changed = {k for k in before if before[k] != after[k]}
        self.assertTrue(changed & set(decision['read_set']))
        self.assertIn(before, insts)
        self.assertEqual(intended(decision, before), intended(decision, after))

    def test_c14_migration_open_mechanism_not_covered(self):
        # x closed with a correct reader, b open; d reads b and the runtime mechanism reads the stored value of b.
        readers = {'x': stored('x')}
        runtime = stored('b')
        source = {'x': 0, 'b': 0}
        keeps_readers, changes_x = {'x': 0, 'b': 1}, {'x': 1, 'b': 1}
        self.assertEqual(readers['x'](keeps_readers), readers['x'](source))
        self.assertNotEqual(runtime(keeps_readers), runtime(source))
        changed = {e for e in source if source[e] != changes_x[e] and e in readers}
        self.assertFalse(changed & {'b'})
        self.assertNotEqual(runtime(changes_x), runtime(source))


def inheritance_without_correct_readers():
    """False claim (C1): the inherited mechanism is correct on every instance, even with a premature reader."""
    m = {'e0': stored('e0'), 'e1': stored('e1')}
    f = dict(elements=['e0', 'e1'], meanings=m, closed={'e0', 'e1'}, readers={'e0': m['e0'], 'e1': lambda i: 0},
             read_set=['e0', 'e1'], rule={(a, b): int(b == 2) for a in DOMAIN for b in DOMAIN})
    insts = instances(f['elements'])
    return all(f['rule'][tuple(f['readers'][e](i) for e in f['read_set'])] == intended(f, i) for i in insts)


def open_decision_has_view_mechanism():
    """False claim (C2): a decision that depends on an open element has a correct closed-view mechanism."""
    m = {'e0': stored('e0'), 'e1': stored('e1')}
    f = dict(elements=['e0', 'e1'], meanings=m, closed={'e0'}, readers={'e0': m['e0']}, read_set=['e0', 'e1'],
             rule={(a, b): int(b == 2) for a in DOMAIN for b in DOMAIN})
    return has_view_mechanism(f, instances(f['elements']))


def promotion_lowers_share():
    """False claim (C3): a format promotion that keeps readers can make a format-closed decision lose closure."""
    rng = random.Random(7)
    for _ in range(300):
        f = random_format(rng)
        insts = instances(f['elements'])
        extra = [e for e in f['elements'] if e not in f['closed']]
        if extra:
            e = extra[0]
            f['readers'][e] = random_function(rng, [e])
            if format_closed(f, insts) and not format_closed(f, insts, f['closed'] | {e}):
                return True
    return False


def format_closed_implies_covered():
    """False claim (C3): a decision that counts as format-closed on its scope has a nonempty correctness set there."""
    insts = instances(['e'])
    f = dict(elements=['e'], meanings={'e': stored('e')}, closed={'e'}, readers={'e': lambda i: (i['e'] + 1) % 3},
             read_set=['e'], rule=lambda v: v[0])
    return not format_closed(f, insts) or bool(correctness_set(f, insts))


def view_mechanism_exceeds_scoped_share():
    """False claim (C4): a site has a closed-view mechanism on S ∩ J_d but is not format-closed on S."""
    rng = random.Random(20)
    for _ in range(300):
        f = random_format(rng)
        insts = instances(f['elements'])
        scope = [i for i in insts if rng.random() < 0.6] or insts[:1]
        if has_view_mechanism(f, scope) and not format_closed(f, scope):
            return True
    return False


def acceptance_faults_equal_union():
    """False claim (C5): the acceptance fault set always equals the union of the checker fault sets."""
    rng = random.Random(21)
    pairs = instances(['x', 'y'])
    for _ in range(200):
        rules = [random_function(rng, ['x', 'y'], (0, 1)) for _ in range(2)]
        checkers = [random_function(rng, ['x', 'y'], (0, 1)) for _ in range(2)]
        e_acc = {k for k, p in enumerate(pairs) if all(c(p) for c in checkers) != all(r(p) for r in rules)}
        union = {k for k, p in enumerate(pairs) if any(c(p) != r(p) for c, r in zip(checkers, rules))}
        if e_acc != union:
            return False
    return True


def checker_correction_never_adds_faults():
    """False claim (C5): correcting one checker to agree with its rule never adds a pair to the acceptance faults."""
    for intended_values in product((0, 1), repeat=2):
        for checker_values in product((0, 1), repeat=2):
            corrected = (intended_values[0], checker_values[1])
            before = all(checker_values) != all(intended_values)
            after = all(corrected) != all(intended_values)
            if after and not before:
                return False
    return True


def typing_alone_closes_acceptance():
    """False claim (C5): every site whose output type has all rules closed has closed acceptance."""
    return all(acceptance_state(dict(type_closed=True, adopted=a, executor=x, blocked=b)) == 'closed'
               for a, x, b in product((False, True), repeat=3))


def ill_typed_program_preserves():
    """False claim (C6): input checks hold in every passing run, even when the program is not well-typed."""
    rng = random.Random(33)
    for _ in range(400):
        program = random_program(rng, bias=0.3)
        if well_typed(program):
            continue
        for _run in range(20):
            inputs = random_run(rng, program)
            if inputs is not None and not all(x in s['sat_in'] for x, s in zip(inputs, program)):
                return False
    return True


def closed_production_acceptance_no_executor():
    """False claim (C6): closed production and acceptance mean no executor call, whatever the decision axis."""
    site = dict(uses=['decision', 'production', 'acceptance'],
                state={'decision': 'open', 'production': 'closed', 'acceptance': 'closed'},
                available={'decision': True, 'production': True, 'acceptance': True})
    return execute([site], [True])[2] == 0


def acyclicity_edge_local_with_handles():
    """False claim (C7): some predicate on link views, handles included, conjoined over links decides acyclicity."""
    rv = {n: 'x' for n in 'abc'}
    cycle = [('a', 'b'), ('b', 'c'), ('c', 'a')]
    insts = [[link] for link in cycle] + [cycle]
    views = link_views(cycle, rv, 'z')
    for bits in product((False, True), repeat=len(views)):
        p = dict(zip(views, bits))
        if all(all(p[w] for w in link_views(i, rv, 'z')) == (not cyclic(i)) for i in insts):
            return True
    return False


def open_relation_reachability_closed():
    """False claim (C8): with an open relation, reachability is a function of the closed view."""
    worlds = [((), {('a', 'b')}), ((), set())]
    return not no_function_of_view_decides([w[0] for w in worlds], [reaches(sorted(w[1]), 'a', 'b') for w in worlds])


def derived_changes_with_every_base_disagreement():
    """False claim (C8): every disagreement of a base relation reader changes the derived transitive relation."""
    base = {('a', 'b'), ('b', 'c'), ('a', 'c')}
    return all(transitive(base - {link}) != transitive(base) for link in base)


def open_claim_without_proxy_decided():
    """False claim (C9): with no closed proxy, a decision returning an open claim is decided by the closed view."""
    insts = [{'note': 0, 'g': 1}, {'note': 1, 'g': 0}]
    f = dict(elements=['note', 'g'], meanings={'g': stored('g'), 'note': stored('note')}, closed=set(),
             readers={}, read_set=['g'], rule=lambda v: v[0])
    return format_closed(f, insts)


def code_reuse_keeps_meaning():
    """False claim (C10): reassigning a code used by an existing record keeps that record's meaning."""
    tables, _ = run_history([('add', 'A', 'alpha')])
    records = {'r1': ('A', 0)}
    reassigned = dict(tables[-1], A='delta')
    return all(reassigned[c] == tables[t][c] for c, t in records.values())


def defaulted_reader_safe():
    """False claim (C10): a defaulted reader is correct on a new code whatever its later ruling."""
    reader = {'B': 'beta', 'C': 'gamma'}
    return all(reader.get('D', 'other') == ruling for ruling in ('other', 'delta'))


def monitor_accepts_violation():
    """False claim (C11): the monitor accepts a trace whose only guard is violated."""
    guards = {'g1': lambda m: m != 1}
    return monitor([(0, 'a', 'F', 'g1', 1)], 0, [('a', ('F', 1))], guards)


def open_guard_has_view_monitor():
    """False claim (C11): a deterministic protocol with an open guard has a monitor over its observations."""
    transitions, specs = open_guard_protocol()
    traces = [[('a', ('F', m))] for m in (0, 1)]
    obs = [structural_observation(transitions, 0, t, specs) for t in traces]
    verdicts = [admissible(transitions, 0, t, {g: (lambda m, s=s: guard_intended(s, m)) for g, s in specs.items()})
                for t in traces]
    return not no_function_of_view_decides(obs, verdicts)

def one_run_correctness_suffices():
    """False claim (C11): correctness of the guard on one matching run suffices for the monitor to equal intent."""
    both, specs = two_transition_protocol()
    trace = [('a', ('F', 0))]
    assert guard_correct_on(specs['ok'], 0)
    declared = {g: (lambda m, s=s: guard_declared(s, m)) for g, s in specs.items()}
    intended_g = {g: (lambda m, s=s: guard_intended(s, m)) for g, s in specs.items()}
    return monitor(both, 0, trace, declared) == admissible(both, 0, trace, intended_g)

def internal_check_separates():
    """False claim (C12): some function of the internal observation separates correct from premature closure."""
    insts = instances(['e0'])
    sample = insts[:2]

    def reader(i):
        return i['e0']
    worlds = [reader, lambda i: (reader(i) + 1) % 3 if i == sample[0] else reader(i)]
    premature = [any(reader(i) != w(i) for i in insts) for w in worlds]
    obs = [(('format', 'e0'), tuple(reader(i) for i in sample)) for _w in worlds]
    return not no_function_of_view_decides(obs, premature)


def cascading_regression_keeps_dependent():
    """False claim (C13): a cascading regression of e0 leaves a reader that depends on it closed."""
    edges = {'e0': ['e1'], 'e1': ['e2']}
    after = {'e0', 'e1', 'e2', 'e3'} - reachable_set(edges, 'e0')
    return 'e2' in after


def affected_set_exact():
    """False claim (C13): every affected decision loses format closure under a cascading regression."""
    insts = instances(['e', 'f'])
    m = {'e': stored('e'), 'f': stored('f')}
    d = dict(elements=['e', 'f'], meanings=m, closed={'e', 'f'}, readers=dict(m), read_set=['e', 'f'],
             rule=lambda v: v[1])
    return not format_closed(d, insts, {'f'})


def refinement_loses_closure():
    """False claim (C14): a refinement whose checker reads closed views can make a format-closed decision open."""
    rng = random.Random(22)
    for _ in range(400):
        f = random_format(rng)
        insts = instances(f['elements'])
        closed = sorted(f['closed'])
        if not closed:
            continue
        table = {}
        refined = [i for i in insts
                   if table.setdefault(tuple(f['readers'][e](i) for e in closed), rng.random() < 0.5)]
        if refined and format_closed(f, insts) and not format_closed(f, refined):
            return True
    return False


def migration_repairs_rejected():
    """False claim (C14): a reader-preserving migration can map a rejected stored instance into the refinement."""
    insts, f = proxy_model()
    refined = [i for i in insts if f['readers']['x'](i) == 0]
    rejected = [i for i in insts if i not in refined]
    return any(f['readers']['x'](j) == f['readers']['x'](i) for i in rejected for j in refined)


CONTROLS = {
    'inheritance-without-correct-readers': inheritance_without_correct_readers,
    'open-decision-has-closed-view-mechanism': open_decision_has_view_mechanism,
    'promotion-lowers-static-share': promotion_lowers_share,
    'format-closed-decision-has-nonempty-correctness-set': format_closed_implies_covered,
    'view-mechanism-exceeds-scoped-static-share': view_mechanism_exceeds_scoped_share,
    'acceptance-faults-equal-union-of-checker-faults': acceptance_faults_equal_union,
    'typing-alone-closes-acceptance': typing_alone_closes_acceptance,
    'correcting-a-checker-never-adds-acceptance-faults': checker_correction_never_adds_faults,
    'ill-typed-program-preserves-input-checks': ill_typed_program_preserves,
    'closed-production-and-acceptance-need-no-executor': closed_production_acceptance_no_executor,
    'acyclicity-is-edge-local-with-handles': acyclicity_edge_local_with_handles,
    'open-relation-reachability-format-closed': open_relation_reachability_closed,
    'derived-relation-changes-with-every-base-disagreement': derived_changes_with_every_base_disagreement,
    'open-claim-without-proxy-decided-by-closed-view': open_claim_without_proxy_decided,
    'code-reuse-keeps-stored-meaning': code_reuse_keeps_meaning,
    'defaulted-reader-safe-on-new-code': defaulted_reader_safe,
    'monitor-accepts-guard-violation': monitor_accepts_violation,
    'open-guard-has-closed-view-monitor': open_guard_has_view_monitor,
    'one-run-correctness-suffices-for-monitor': one_run_correctness_suffices,
    'internal-check-separates-premature-closure': internal_check_separates,
    'cascading-regression-leaves-dependent-reader-closed': cascading_regression_keeps_dependent,
    'affected-set-is-exact': affected_set_exact,
    'refinement-loses-format-closure': refinement_loses_closure,
    'reader-preserving-migration-repairs-rejected-instance': migration_repairs_rejected,
}
# ---- end of finite checks ----

TEST_LABELS = {
    "test_c1_inheritance": "Proposition 9",
    "test_c2_factorization": "Theorem 10",
    "test_c3_monotone_and_strict": "Proposition 11",
    "test_c3_share_counts_vacuous_and_premature_closure": "Proposition 11",
    "test_c4_bound_scoped_weighted": "Theorem 12",
    "test_c4_closed_proxy_outside_read_set": "Theorem 12",
    "test_c4_reuse_fault_containment": "Theorem 12",
    "test_c4_scope_is_part_of_the_count": "Theorem 12",
    "test_c5_adoption_required": "Theorem 13",
    "test_c5_checker_correction_can_add_fault": "Theorem 13",
    "test_c5_fault_containment_and_site_scopes": "Theorem 13",
    "test_c5_open_rule_witness": "Theorem 13",
    "test_c6_preservation_with_assembly": "Proposition 14",
    "test_c6_progress_three_axes": "Proposition 14",
    "test_c6_substitution": "Proposition 14",
    "test_c7_conjunction_fails_even_with_handles": "Proposition 15",
    "test_c7_edge_local_update_stable": "Proposition 15",
    "test_c7_multiset_witness": "Proposition 15",
    "test_c8_closed_relation_mechanizes": "Proposition 16",
    "test_c8_derived_virtual_and_stored": "Proposition 16",
    "test_c8_open_relation_and_open_record": "Proposition 16",
    "test_c9_claim_witness_and_proxy": "Proposition 17",
    "test_c10_extension_observations": "Proposition 18",
    "test_c10_reuse_needs_an_existing_record": "Proposition 18",
    "test_c10_stability_historical_reader": "Proposition 18",
    "test_c11_composition": "Proposition 19",
    "test_c11_correctly_checked_nondeterministic": "Proposition 19",
    "test_c11_monitor_tagged": "Proposition 19",
    "test_c11_open_guard_needs_correct_prefix": "Proposition 19",
    "test_c12_internal_check_blind": "Theorem 20",
    "test_c13_cascading_regression": "Proposition 21",
    "test_c13_composed_readers_with_and_without_cascade": "Proposition 21",
    "test_c14_data_migration_revalidation_conservative": "Proposition 22",
    "test_c14_migration_conservativity": "Proposition 22",
    "test_c14_migration_open_mechanism_not_covered": "Proposition 22",
    "test_c14_refinement": "Proposition 22"
}
CONTROL_LABELS = {
    "inheritance-without-correct-readers": "Proposition 9",
    "open-decision-has-closed-view-mechanism": "Theorem 10",
    "format-closed-decision-has-nonempty-correctness-set": "Proposition 11",
    "promotion-lowers-static-share": "Proposition 11",
    "view-mechanism-exceeds-scoped-static-share": "Theorem 12",
    "acceptance-faults-equal-union-of-checker-faults": "Theorem 13",
    "correcting-a-checker-never-adds-acceptance-faults": "Theorem 13",
    "typing-alone-closes-acceptance": "Theorem 13",
    "closed-production-and-acceptance-need-no-executor": "Proposition 14",
    "ill-typed-program-preserves-input-checks": "Proposition 14",
    "acyclicity-is-edge-local-with-handles": "Proposition 15",
    "derived-relation-changes-with-every-base-disagreement": "Proposition 16",
    "open-relation-reachability-format-closed": "Proposition 16",
    "open-claim-without-proxy-decided-by-closed-view": "Proposition 17",
    "code-reuse-keeps-stored-meaning": "Proposition 18",
    "defaulted-reader-safe-on-new-code": "Proposition 18",
    "monitor-accepts-guard-violation": "Proposition 19",
    "one-run-correctness-suffices-for-monitor": "Proposition 19",
    "open-guard-has-closed-view-monitor": "Proposition 19",
    "internal-check-separates-premature-closure": "Theorem 20",
    "affected-set-is-exact": "Proposition 21",
    "cascading-regression-leaves-dependent-reader-closed": "Proposition 21",
    "reader-preserving-migration-repairs-rejected-instance": "Proposition 22",
    "refinement-loses-format-closure": "Proposition 22"
}


def main():
    import os
    parser = argparse.ArgumentParser(description="Finite checks for the paper; see --negative-control.")
    parser.add_argument('--negative-control', choices=sorted(CONTROLS), help='run one false claim')
    args = parser.parse_args()
    if args.negative_control:
        name = args.negative_control
        try:
            accepted = CONTROLS[name]()
        except Exception as error:
            print(f'ERROR {name} ({CONTROL_LABELS[name]}): {error!r}')
            return 2
        if accepted:
            print(f'ACCEPTED false {name} claim ({CONTROL_LABELS[name]})')
            return 0
        print(f'REJECTED false {name} claim ({CONTROL_LABELS[name]})')
        return 1
    passed = total = 0
    with open(os.devnull, 'w') as sink:
        for test in TEST_LABELS:
            total += 1
            ok = unittest.TextTestRunner(stream=sink).run(Checks(test)).wasSuccessful()
            passed += ok
            print(f"{'PASS' if ok else 'FAIL'} {TEST_LABELS[test]}: {test.removeprefix('test_')}")
    for name in CONTROL_LABELS:
        total += 1
        try:
            ok = not CONTROLS[name]()
        except Exception as error:
            print(f"FAIL {CONTROL_LABELS[name]}: ERROR in {name}: {error!r}")
            continue
        passed += ok
        print(f"{'PASS' if ok else 'FAIL'} {CONTROL_LABELS[name]}: REJECTED false {name} claim"
              if ok else f"FAIL {CONTROL_LABELS[name]}: ACCEPTED false {name} claim")
    print(f'{passed}/{total} claims PASS')
    return 0 if passed == total else 1


if __name__ == '__main__':
    raise SystemExit(main())
