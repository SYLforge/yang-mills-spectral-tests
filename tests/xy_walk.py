"""Rational detour estimates and integer cubic-walk checks.

Default uses at most 13 million states. --long adds memory 17 and the
unweighted connective-constant test, using approximately 10 GiB.
--audit reconstructs transitions from scratch and checks short walk counts.
All outputs that control a verdict are integers or fractions.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import factorial
import os
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

SCALE = 10**8
CASES = (
    ("2/5", "107/100", 9),
    ("43/100", "101/100", 11),
    ("437/1000", "2501/2500", 15),
    ("7/16", "2001/2000", 17),
    ("walk", "10000/47267", 17),
)
B = {1: 10045, 2: 10045, 3: 10030, 4: 10015, 5: 10000}


def check(ok, tag):
    if not ok:
        raise ValueError(tag)


def bessel(n, K):
    term = (K/2)**n / factorial(n)
    acc = term
    for j in range(1, 18):
        term *= K*K/(4*j*(n+j))
        acc += term
    # A geometric bound using the ratio after j=17.
    check(K*K/(4*18*(18+n)) <= Q(1, 1001), "series tail")
    return acc, acc + term/1000


def ratios(K):
    a, b, c = (bessel(n, K) for n in range(3))
    den = 10**10
    low = Q((b[0]/a[1]*den).__floor__(), den)
    high = Q((b[1]/a[0]*den).__ceil__(), den)
    alpha = Q((c[1]*a[1]/b[0]**2*den).__ceil__(), den)
    check(0 < low <= high < Q(1,4) and K/6 < alpha*low and
          alpha < Q(51,100), "ratio range")
    return low, high, alpha


@lru_cache(None)
def diagrams(ban, nx, ny):
    """Suppress degree-two intermediate points on the corner detours.

    Vertices 0 and 1 are the endpoints. Rays have ids 2..6 and 7..11.
    The common transverse directions have indices 0..3. The axial rays
    (index 4) point away from the other endpoint.
    """
    pairs = set()
    for X in combinations([i for i in range(5) if i != ban], nx-1):
        for Y in combinations(range(5), ny):
            graph = [{} for _ in range(12)]

            def add(i, j, length):
                check(i != j and j not in graph[i], "multiple edge")
                graph[i][j] = graph[j][i] = length

            for i in range(5):
                if i != ban:
                    add(0, i+2, 1)
                add(1, i+7, 1)
                if i < 4 and (i in X or i in Y):
                    add(i+2, i+7, 1)
            for fresh, offset in ((X, 2), (Y, 7)):
                for i, j in combinations(fresh, 2):
                    if i//2 != j//2:
                        add(offset+i, offset+j, 2)
            paths, cycles = Counter(), Counter()

            def dfs(start, vertex, seen, length):
                for target, cost in graph[vertex].items():
                    if target == start and seen.bit_count() >= 3:
                        cycles[length+cost] += 1
                    if target < start or (seen >> target) & 1:
                        continue
                    if start == 0 and target == 1:
                        paths[length+cost] += 1
                    dfs(start, target, seen | (1 << target), length+cost)

            for start in range(len(graph)):
                dfs(start, start, 1 << start, 0)
            pairs.add((tuple(sorted(paths.items())), tuple(sorted(cycles.items()))))
    return pairs


def loss(alpha, t):
    m = 10**9

    def allowed(i):
        u = Q(i, m)
        return u*u <= 4*(1-u)*(1-alpha-u)*t*t

    a, b = 0, m//3
    while a+1 < b:
        c = (a+b)//2
        if allowed(c):
            a = c
        else:
            b = c
    check(allowed(a) and Q(a,m)+alpha < 1, "edge comparison")
    return Q(a, m)


def coefficients(K, tilt):
    if K == "walk":
        return [(tilt*SCALE).__ceil__()]*10
    low, high, alpha = ratios(Q(K))

    def bound(t, i, j):
        lo = Q(1)
        for paths, cycles in diagrams(t, i, j):
            numerator = sum(count * low**n for n, count in paths)
            weight = sum(count * high**n for n, count in cycles)
            check(0 <= weight < 1, "cycle contraction")
            lo = min(lo, numerator*(1-weight))
        return high*(1-loss(alpha, low*lo))

    table = []
    for i in B:
        for t in (4, 0):
            cost = max(bound(t,i,j)*B[i]/B[j] for j in B)
            out = (cost*tilt*SCALE).__ceil__()
            check(cost*tilt <= Q(out,SCALE), "upward rounding")
            table.append(out)
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--only", type=int, choices=[9, 11, 15, 17])
    args = parser.parse_args()
    cases, by_k = [], {}
    for tag, tilt, k in CASES:
        if (args.only is not None and args.only != k) or (
                args.only is None and k == 17 and not args.long):
            continue
        case = dict(K=tag, tilt=tilt, history=k, weights=coefficients(tag, Q(tilt)))
        by_k.setdefault(k, []).append(case)
        cases.append(case)

    with TemporaryDirectory(prefix="xy-walk-") as temp:
        binary = Path(temp)/("walk.exe" if os.name == "nt" else "walk")
        src = Path(__file__).with_name("xy_walk.rs")
        run(["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes",
             str(src), "-o", str(binary)], check=True)
        for k, group in by_k.items():
            data = [k, int(args.audit), len(group)]
            for case in group:
                data.extend(case["weights"])
            result = run([str(binary)], text=True, input=" ".join(map(str, data)),
                         check=True, stdout=PIPE)
            for case, verdict in zip(group, result.stdout.splitlines(), strict=True):
                code, *values = verdict.split()
                check(code == "PASS", "walk checker")
                n, steps, margin, lo, hi = map(int, values)
                check(n > 0 and margin > 0 and 0 < lo <= hi, "witness")
                case.update(states=n, iteration=steps, slack=margin, low=lo, high=hi)
    check(len(cases) > 0, "cases")
    print(json.dumps(dict(status="PASS", audit=args.audit, cases=cases), indent=2))


if __name__ == "__main__":
    main()
