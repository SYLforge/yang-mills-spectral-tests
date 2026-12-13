"""A seven-edge check of the connected terms in the gauge average, over S3.

This finite example checks algebra. It does not model a weak-coupling limit.
The direct calculation sums vertex gauges by a two-row transfer. A separate
calculation groups connected supports, counts repeated leaves and uses
character integrals for the plaquettes.
"""
from fractions import Fraction as Q
from itertools import permutations, product
import json


g = list(permutations(range(3)))
index = {q: i for i, q in enumerate(g)}
mul = [[index[tuple(a[k] for k in b)] for b in g] for a in g]
inv = [v.index(0) for v in mul]
identity = [1]*6
sign = [(-1)**sum(a[j] > a[k] for j in range(3) for k in range(j+1, 3)) for a in g]
standard = [sum(k == x for k, x in enumerate(a))-1 for a in g]
irreps = (sign, standard)
pair = list(product(range(6), repeat=2))
edges = [(0, 2), (1, 3), (2, 4), (3, 5), (0, 1), (2, 3), (4, 5)]
left = (0, 1, 4, 5)
right = (2, 3, 5, 6)
outer = (0, 1, 2, 3, 4, 6)
all_edges = tuple(range(7))
allowed = [left, right, outer, all_edges]
weights = [[3, -1, -1, 0, 0, -1], [2, 1, -1, 0, -1, -1], [2, 0, -1, -1, 1, -1],
           [4, 0, -1, -1, -1, -1], [2, -1, 0, -1, 0, 0],
           [1, -1, 0, 1, -1, 0], [2, 0, -1, 1, -1, -1]]
assert all(sum(row) == 0 for row in weights)


def direct(data, h, support=all_edges):
    # Put weight h + f_e on selected edges and one on the others.
    tables = [[[h+weights[i][mul[mul[u][x]][inv[v]]] if i in support else 1
                for v in range(6)] for u in range(6)] for i, x in enumerate(data)]
    if not support:
        return Q(1)
    front = [tables[4][x][y] for x, y in pair]
    for a, b, c in [(0, 1, 5), (2, 3, 6)]:
        front = [tables[c][z][w]*sum(v*tables[a][x][z]*tables[b][y][w]
                                   for v, (x, y) in zip(front, pair)) for z, w in pair]
    return Q(sum(front), 6**6)


def hol(values):
    x, y, z, w = values
    return mul[mul[x][y]][mul[inv[z]][inv[w]]]


def char_term(data, word):
    h = hol([data[k] for k in word])
    total = 0
    for xs in product(range(6), repeat=4):
        v = 1
        for e, x in zip(word, xs):
            v *= weights[e][x]
        if v:
            q = hol(xs)
            total += v*sum(rep[h]*rep[q] for rep in irreps)
    return Q(total, 6**4)


def supports():
    # Every nonempty subgraph of this ladder with no leaf is connected.
    actual = []
    for bits in product(range(2), repeat=7):
        support = tuple(i for i in range(7) if bits[i])
        if not support:
            continue
        d = [sum(v in edges[i] for i in support) for v in range(6)]
        if 1 not in d:
            actual.append(support)
    assert set(actual) == set(allowed)
    return actual


def check():
    results = []
    for trial in range(10):
        data = [(trial**3 + i*trial + i*i + (trial*i)//3) % 6 for i in range(7)]
        if trial == 0:
            data = [0]*7
        z = {s: direct(data, 0, s) for s in allowed}
        assert char_term(data, [0, 5, 1, 4]) == z[left]
        assert char_term(data, [2, 6, 3, 5]) == z[right]
        ex = []
        for h in (5, 8, 16, 32):
            p = direct(data, h)/h**7
            assert p == 1+sum(t/h**len(s) for s, t in z.items())
            assert p > 0
            for e in range(7):
                minus = tuple(j for j in all_edges if e != j)
                q = direct(data, h, minus)/h**6
                predicted = sum(t/h**len(s) for s, t in z.items() if e in s)
                assert q > 0 and p-q == predicted
            r = p-1-(z[left]+z[right])/h**4
            assert h**6*r == z[outer]+z[all_edges]/h
            ex.append(float(h**6*r))
        results.append([str(z[s]) for s in allowed]+[ex])
    assert any(row[2] != "0" for row in results)
    assert any(row[3] != "0" for row in results)
    return results


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    print(json.dumps({"status": "PASS", "leafless": supports(),
                      "columns": ["left", "right", "outer", "all", "h6_remainder"],
                      "rows": check(), "deletions": 280}, indent=2))
