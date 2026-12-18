#!/usr/bin/env python3
"""Recompute the examples and formulas that the errata document prints, and find every quoted text in its source.

Run:  python3 check_errata.py [path to a checkout of gated-computation-sim]
      python3 check_errata.py --control    # the checks must fail on the uncorrected statements
Standard library only. Exit 0 = every check holds. With --control, exit 0 = every uncorrected statement fails.
It checks finite examples. It does not prove a corrected statement.
"""
import math
import pathlib
import re
import sys
from fractions import Fraction as Fr

CONTROL = "--control" in sys.argv
ARGS = [a for a in sys.argv[1:] if not a.startswith("--")]
HERE = pathlib.Path(__file__).resolve().parent
# The paper sources: the given directory, this directory, or a checkout beside an enclosing directory.
PLACES = [pathlib.Path(a) for a in ARGS] or [HERE, *(p / "gated-computation-sim" for p in HERE.parents)]
SRC = next((p for p in PLACES if (p / "paper_gg.tex").exists()), None)
if SRC is None:
    sys.exit("FAIL: no paper sources found; give the path to a checkout of gated-computation-sim")


def mean_overhead(rates, s):
    """Mean attempts per segment when every retry keeps the rate of its segment: the average of exp(rate * s)."""
    return sum(math.exp(r * s) for r in rates) / len(rates)


def cost_min(G, lam, beta):
    """Numerical minimum over s of (1 + G/s) exp(lam s) / (1 - beta)."""
    s0 = math.sqrt(G / lam)
    return min((1 + G / s) * math.exp(lam * s) / (1 - beta) for s in (s0 * (0.5 + i / 2000) for i in range(2001)))


def e_i_1():
    rates, s = (0.2, 1.8), 1.0
    same_mean = math.exp(sum(rates) / 2 * s)
    got = mean_overhead(rates, s)
    print(f"  mean attempts: rates 0.2 and 1.8 give {got:.4f}; constant rate 1 gives {same_mean:.4f}")
    return abs(got - same_mean) < 1e-9 if CONTROL else got > same_mean + 0.1


def e_i_2():
    ok = True
    for x in (1e-2, 1e-4, 1e-6):  # G*lambda with lambda = 1
        m, beta = cost_min(x, 1.0, 0.25), 0.25
        claim = (1 + 2 * math.sqrt(x)) / (1 if CONTROL else 1 - beta)
        print(f"  G*lambda={x:g}: minimum {m:.5f}, formula {claim:.5f}")
        ok &= abs(m - claim) <= 5 * x
    return ok


def e_i_3():
    irr = Fr(1, 10)

    def at(rho, k):
        return irr + (1 - irr) * rho ** k

    print(f"  rho=1: k=50 gives {at(Fr(1), 50)}; rho=1/2: k=50 is within {float(at(Fr(1, 2), 50) - irr):.1e} of 1/10")
    return at(Fr(1), 50) - irr < Fr(1, 1000) if CONTROL else at(Fr(1), 50) == 1 and at(Fr(1, 2), 50) - irr < Fr(1, 1000)


def e_iii_1():
    """Entry III-1 restates the limit of I-3 in Part III: the same example decides it."""
    return e_i_3()


def stack(*blind):
    """Faults that every gate of the stack accepts. A gate is given by its blind set."""
    return frozenset.intersection(*map(frozenset, blind))


def e_ii_2():
    mu = {"a": Fr(1, 2), "b": Fr(1, 2), "z": Fr(0)}  # z is a nonempty set of mass 0

    def mass(A):
        return sum(mu[x] for x in A)

    F, N = {"a", "z"}, {"a"}
    strict = mass(F & N) < mass(F)
    print(f"  Sigma_N contains Sigma_F: {F <= N}; mass of the intersection {mass(F & N)}, lambda_F {mass(F)}")
    return strict if CONTROL else (not F <= N) and not strict and mass(F - N) == 0


def e_ii_3():
    faults = range(8)  # uniform; S = {0,1,2,3}; Sigma_F = {2,3,4,5}
    S, F = {0, 1, 2, 3}, {2, 3, 4, 5}
    claim = len(F - S)
    oracle_open = set(faults) - S         # accepts everything outside S
    oracle_strict = oracle_open - {4}     # also rejects one stealth fault outside S
    weak = F | {6}                        # an F-gate that misses one further fault
    got = [len(stack(F, oracle_open)), len(stack(F, oracle_strict)), len(stack(weak, oracle_open))]
    print(f"  mu(Sigma_F - S) = {claim}/8; residual: ideal {got[0]}/8, stricter oracle {got[1]}/8, weaker stack {got[2]}/8")
    return got == [claim] * 3 if CONTROL else got[0] == claim and got[1] < claim and got[2] > claim


def e_ii_4():
    faults, F = set(range(4)), {0}         # lambda_F = 1/4
    accept_all = faults
    only_trivial = len(stack(accept_all))
    covered = len(stack(accept_all, F))
    print(f"  lambda_F = 1/4; closure {{accept all}}: {only_trivial}/4; with a gate that rejects the rest: {covered}/4")
    return only_trivial == len(F) if CONTROL else only_trivial > len(F) and covered == len(F)


def e_ii_5():
    mu = {"a": Fr(1, 2), "b": Fr(1, 2)}
    F, N = {"a"}, {"a", "b"}  # N differs from F but contains it

    def mass(A):
        return sum(mu[x] for x in A)

    reduced = mass(F & N) < mass(F)
    print(f"  Sigma_N != Sigma_F: {N != F}; escape {mass(F & N)}, lambda_F {mass(F)}; mu(F - N) = {mass(F - N)}")
    return reduced if CONTROL else N != F and not reduced and mass(F - N) == 0


QUOTES = {  # file -> printed texts, with white space normalised
    "paper.tex": [r"leaves the \emph{mean} checkpointing overhead governed by the same $\lambda$ but inflates its \emph{variance}",
                  r"with minimal overhead $\approx 1+2\sqrt{G\lambda}$",
                  r"\lst^{(1:k)}=\lirr+(1-\lirr)\rho^{k}\;\xrightarrow[k\to\infty]{}\;\lirr"],
    "paper_gg.tex": [r"with strict reduction below $\lF$ whenever $\SigN$ does not contain $\SigF$",
                     r"leaving floor $\mu(\SigF\setminus S)$",
                     r"For any closed self-generating verification system rooted in $F$, \[ \E^\star_F \;=\; \lF . \]",
                     r"sufficient within-$F$ coverage",
                     r"$N$ must be \emph{exogenous}, $\SigN\neq\SigF$"],
    "paper_floor.tex": [r"with $k$ independent families driving the reducible part to $\rho^k\to0$",
                        r"$\lst^{(1{:}k)}=\lirr+(1-\lirr)\rho^{\,k}\to\lirr$"],
    "paper_psm.tex": [r"\pi(M)=\D\bigl(P(M)\mid S\bigr)"],
    "paper_system_organization.tex": [r"a tree with $n$ leaves and maximum depth $d$ needs $d\ge\lceil\log_k n\rceil$",
                                      r"A tree of maximum branching $k$ and depth $d$ has at most $k^d$ leaves"],
    "paper_semantic_closure.tex": [r"When a rule meaning is a function of element meanings, as Theorem~\ref{closed-type-closes-acceptance} (4) assumes, the correspondence is exact",
                                   r"Every message instance carries, as a stored value, the tag of exactly one format"],
}


# Able-to-fail control for the quote check: a corrected reading that the source does not print.
ABSENT = {"paper_gg.tex": [r"$N$ must be \emph{exogenous}, $\mu(\SigF\setminus\SigN)>0$"]}


def quotes():
    bad = []
    for f, texts in (ABSENT if CONTROL else QUOTES).items():
        src = re.sub(r"\s+", " ", (SRC / f).read_text())
        bad += [(f, t) for t in texts if src.count(t) < 1]
    for b in bad:
        print("  not found:", b)
    if CONTROL:
        print(f"  {len(bad)} of {sum(map(len, ABSENT.values()))} planted absent texts not found")
        return bool(bad)
    print(f"  {sum(map(len, QUOTES.values())) - len(bad)} of {sum(map(len, QUOTES.values()))} quoted texts found")
    return not bad


def main():
    checks = [e_i_1, e_i_2, e_i_3, e_iii_1, e_ii_2, e_ii_3, e_ii_4, e_ii_5]
    want = not CONTROL
    ok = True
    for c in checks:
        r = c()
        ok &= r == want
        print(("ok   " if r == want else "FAIL ") + c.__name__)
    r = quotes()
    ok &= r
    print(("ok   " if r else "FAIL ") + ("quotes (control: a planted absent text is not found)" if CONTROL else "quotes"))
    print("GREEN" if ok else "RED", "(control: every uncorrected statement fails)" if CONTROL and ok else "")
    return 0 if ok else 1


sys.exit(main())
