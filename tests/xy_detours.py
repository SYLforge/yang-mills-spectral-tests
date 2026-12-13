"""Independent verification of detour constants on the unsuppressed lattice.

The only inputs taken from xy_walk.py are its proposed rational ceilings.
For each geometry the necessary loss is solved for directly and substituted
into the squared inequality. The Bessel enclosures use continued fractions.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path


def require(ok):
    if not ok:
        raise ArithmeticError("detour check")


def add(a,b):
    return tuple(i+j for i,j in zip(a,b))


def dist(a,b):
    return sum(abs(i-j) for i,j in zip(a,b))


def shapes():
    # Coordinates (axis, transverse, transverse).
    u = (0,0,0)
    v = (1,0,0)
    dx = {x for x in product(range(-1,2), repeat=3) if dist(x,u) == 1 and x != v}
    dy = {add(x,v) for x in product(range(-1,2), repeat=3)
          if dist(x,u) == 1 and x != (-1,0,0)}
    for turn, last in enumerate(((-1,0,0),(0,-1,0))):
        tails = dx - {last}
        for i,j in product(range(1,6),repeat=2):
            for xx in combinations(sorted(tails),i-1):
                for yy in combinations(sorted(dy),j):
                    fresh = set(xx) | set(yy)
                    edges = {(u,t) for t in tails} | {(v,t) for t in dy}
                    for t,r in product(dx,dy):
                        if dist(t,r) == 1 and (t in fresh or r in fresh):
                            edges.add((t,r))
                    for center, tips in ((u,xx),(v,yy)):
                        for a,b in combinations(tips,2):
                            corner = tuple(p+q-z for p,q,z in zip(a,b,center))
                            if corner != center:
                                edges.add((a,corner))
                                edges.add((b,corner))
                    adj = defaultdict(set)
                    for a,b in edges:
                        require(dist(a,b) == 1 and b not in adj[a])
                        require(a in fresh or b in fresh or a in (u,v) or b in (u,v))
                        adj[a].add(b)
                        adj[b].add(a)
                    paths = Counter()
                    cycles = Counter()
                    for root in sorted(adj):
                        todo = [(root, {root})]
                        while todo:
                            at, visited = todo.pop()
                            if root == u and at == v:
                                paths[len(visited)-1] += 1
                            if len(visited) >= 3 and root in adj[at]:
                                cycles[len(visited)] += 1
                            for nxt in adj[at] - visited:
                                # No restriction for paths. For cycles we count all
                                # starting points and divide by the length afterwards.
                                todo.append((nxt, visited | {nxt}))
                    for n in cycles:
                        require(n % 2 == 0 and cycles[n] % (2*n) == 0)
                        cycles[n] //= n
                    require(all(n % 2 == 1 and n >= 3 for n in paths))
                    yield turn, i, j, tuple(sorted(paths.items())), tuple(sorted(cycles.items()))


def constants(K, tilt, proposed):
    a, b = Q(0), K/24  # r_11
    for n in reversed(range(11)):
        a, b = K/(2*n+2+K*b), K/(2*n+2+K*a)
        if n == 1:
            r1_high = b
    alpha = r1_high/a
    require(K/6 <= r1_high and alpha < Q(51,100))
    scale = [0, 10045,10045,10030,10015,10000]
    powers_a = [a**n for n in range(40)]
    powers_b = [b**n for n in range(40)]
    checked = 0
    for t,i,j,paths,cycles in DATA:
        upper = Q(proposed[2*i-2+t], 100_000_000)
        loss = max(Q(0), 1-upper*scale[j]/(tilt*b*scale[i]))
        require(loss <= 1-alpha)
        detour = sum(m*powers_a[n] for n,m in paths)
        loops = sum(m*powers_b[n] for n,m in cycles)
        require(0 <= loops < 1)
        require(loss**2 <= 4*(1-loss)*(1-alpha-loss)*(a*detour*(1-loops))**2)
        checked += 1
    return checked


if __name__ == "__main__":
    raw = list(shapes())
    require(len(raw) == 992)
    DATA = sorted(set(raw))
    inputs = run_path(str(Path(__file__).with_name("xy_walk.py")))
    checked = {}
    for tag, r, k in inputs["CASES"]:
        if tag == "walk":
            require(Q(r)==Q(10000,47267))
            require(all(Q(n,10**8) >= Q(r) for n in inputs["coefficients"](tag, Q(r))))
            continue
        checked[tag] = constants(Q(tag), Q(r), inputs["coefficients"](tag, Q(r)))
    print(json.dumps(dict(status="PASS", shapes=len(raw), categories=len(DATA),
                          distinct_checked=checked), indent=2))
