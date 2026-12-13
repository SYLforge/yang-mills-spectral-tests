"""Search for first completions with no singly covered edge in Z^4.
Check the first admissible support and a matrix-index contraction over its faces.
The search stops at a completed set, even if the specified budget has space left.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as Q
import json


def move(x, j, a=1):
    return tuple(v+(a if k == j else 0) for k, v in enumerate(x))


@lru_cache(None)
def sides(f):
    x, a, b = f
    return ((x, a), (x, b), (move(x, a), b), (move(x, b), a))


@lru_cache(None)
def through(e):
    x, a = e
    return tuple((p, min(a, b), max(a, b))
                 for b in range(4) if b != a for p in (x, move(x, b, -1)))


def minimal(max_size):
    seen, final = set(), set()
    def dfs(state):
        if state in seen:
            return
        seen.add(state)
        count = Counter(edge for f in state for edge in sides(f))
        bad = [e for e, v in count.items() if v == 1]
        if not bad:
            final.add(state)
            return
        if len(bad) > 4*(max_size-len(state)):
            return
        for f in through(min(bad)):
            if f not in state:
                dfs(state | {f})
    dfs(frozenset([((0, 0, 0, 0), 0, 1)]))
    return len(seen), final


def cube(x, orthogonal):
    d = (0, 1, orthogonal)
    return frozenset((corner, a, b) for a, b in combinations(d, 2)
                     for corner in (x, move(x, sum(d)-a-b)))


def coefficient(s, size):
    # Pair each matrix entry on an edge with the conjugate entry of its neighbor.
    # Equal indices at both geometric endpoints are then contracted. Each
    # free index contributes "size" and each edge contributes 1/"size".
    tokens = {}
    matched = {}
    for f in s:
        for e in sides(f):
            x, i = e
            for y in (x, move(x, i)):
                label = (f, y)
                tokens.setdefault(label, len(tokens))
                if (e, y) not in matched:
                    matched[e, y] = label
                else:
                    old = matched.pop((e, y))
                    a, b = tokens[old], tokens[label]
                    for k in tokens:
                        if tokens[k] == a:
                            tokens[k] = b
    count = Counter(e for f in s for e in sides(f))
    assert set(count.values()) == {2} and not matched
    free = len(set(tokens.values()))
    assert free == 8 and len(count) == 12
    return Q(size**(free+len(s)), size**len(count))


def box_counts(m):
    # Directly count positions of oriented elementary cells in the open box.
    data = [len(list(combinations(range(4), k)))*m**k*(m+1)**(4-k) for k in range(5)]
    assert 3*data[1] <= 4*data[2] and data[3] <= data[2]
    return data


def main():
    origin = (0, 0, 0, 0)
    expected = {cube(x, j) for j in [2, 3] for x in [origin, move(origin, j, -1)]}
    info = []
    for m in [5, 6, 7, 8]:
        states, supports = minimal(m)
        assert supports == (set() if m < 6 else expected)
        for s in supports:
            for d in range(1, 17):
                assert coefficient(s, d) == d*d
        info.append([m, states, len(supports)])
    print(json.dumps({"status": "PASS", "columns": ["stop_at_faces", "visited", "completed"],
                      "rooted_first_completions": info,
                      "ranks_checked": [1, 16], "box_counts": [box_counts(k) for k in [1, 2, 8, 16]]},
                     indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    main()
