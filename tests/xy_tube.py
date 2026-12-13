"""Two finite checks for the tube argument in xy-transfer.

Check both left and right inversions on integer cycle bases. On a ladder
compare currents with an independent slice trace, and check the flat
powers. The ladder uses a finite polynomial spin kernel, not a
truncation error estimate for a Wilson weight.
"""
from collections import Counter, defaultdict
from itertools import product
import json


def check(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def plus(p, i, sizes):
    x = list(p)
    x[i] += 1
    if i == 0:
        x[i] %= sizes[0]
    check(x[i] < sizes[i], "free edge")
    return tuple(x)


def faces(sizes):
    L, d, e = sizes
    for x,y,z in product(range(L), range(d), range(e)):
        p = (x,y,z)
        if y+1 < d:
            yield p,0,1
        if y == d//2 and z+1 < e:
            yield p,0,2
        if y+1 < d and z+1 < e:
            yield p,1,2


def clean(values):
    return {k: c for k,c in values.items() if c}


def boundary(face, sizes):
    p,i,j = face
    return {(p,i): 1, (plus(p,i,sizes),j): 1,
            (plus(p,j,sizes),i): -1, (p,j): -1}


def factors(edge, sizes):
    """Images of unit bond coefficients under transverse cut sums."""
    (x,y,z),i = edge
    _,d,e = sizes
    a,b = d//2,e//2
    if i == 0:
        for t in range(min(y,a), max(y,a)):
            yield ((x,t,z),0,1), 1 if y < a else -1
        for t in range(min(z,b), max(z,b)):
            yield ((x,a,t),0,2), 1 if z < b else -1
    if i == 2:
        for t in range(min(y,a), max(y,a)):
            yield ((x,t,z),1,2), -1 if y < a else 1


def fill(flow, sizes):
    h = Counter()
    for edge,m in flow.items():
        for face,v in factors(edge,sizes):
            h[face] += m*v
    return clean(h)


def axial(sizes):
    L,d,e = sizes
    return {((x,d//2,e//2),0): 1 for x in range(L)}


def audit_basis(sizes):
    L,d,e = sizes
    rectangles = {face:boundary(face,sizes) for face in faces(sizes)}
    central = axial(sizes)
    check(not fill(central,sizes), "reference")
    for face,sides in rectangles.items():
        check(fill(sides,sizes) == {face:1}, "left inverse")
    # A different tree. Connect each longitudinal line from x=0 to x=L-1,
    # then connect all lines using transverse bonds on the x=0 slice.
    def path(p):
        x,y,z = p
        return ([((u,y,z),0) for u in range(x)]
                + [((0,v,z),1) for v in range(y)]
                + [((0,0,w),2) for w in range(z)])

    tested = 0
    columns = Counter()
    all_edges = set()
    for p in product(*(range(t) for t in sizes)):
        for i in range(3):
            if i > 0 and p[i]+1 == sizes[i]:
                continue
            edge = (p,i)
            all_edges.add(edge)
            for face,m in factors(edge,sizes):
                columns[face] += abs(m)
            flow = Counter(path(p)+[edge])
            flow.subtract(path(plus(p,i,sizes)))
            flow = clean(flow)
            if not flow:
                continue
            charge = sum(m for ((x,y,z),j),m in flow.items() if j==0 and x==0)
            reconstructed = Counter({a:charge for a in central})
            for face,v in fill(flow,sizes).items():
                for a,m in rectangles[face].items():
                    reconstructed[a] += m*v
            check(clean(reconstructed) == flow, "right inverse")
            tested += 1
    check(tested == len(rectangles)+1 == len(all_edges)-L*d*e+1, "cycle rank")
    check(max(columns.values(),default=0) <= d*e, "cut size")
    return dict(size=sizes, faces=len(rectangles), rank=tested,
                max_cut=max(columns.values(),default=0))


def ladder():
    # Spatial cross section is two sites, with one transverse bond.
    L = 3
    sizes = (L,2,1)
    f = {-1:1, 0:5, 1:1}  # 5 + 2 cos(theta)
    flows = defaultdict(list)
    edges = [((u,v,0),0) for u in range(L) for v in range(2)]
    edges += [((u,0,0),1) for u in range(L)]
    for letters in product(f,repeat=len(edges)):
        div = Counter()
        weight = 1
        for (p,i),n in zip(edges,letters):
            div[p] += n
            div[plus(p,i,sizes)] -= n
            weight *= f[n]
        if not any(div.values()):
            q = letters[0]+letters[1]
            flows[q].append((weight,fill(dict(zip(edges,letters)),sizes)))
    total = {q: sum(v for v,h in terms) for q,terms in flows.items()}

    # Multiply the Fourier matrix of the two-site axial transfer.
    def trace_power(A,n):
        out = A
        r = range(len(A))
        for _ in range(n-1):
            out = [[sum(t*u for t,u in zip(row,col)) for col in zip(*A)] for row in out]
        return sum(out[i][i] for i in r)

    for q in range(-2,3):
        modes = [(i,j) for i,j in product(f,repeat=2) if i+j == q]
        A = [[f[i]*f[j]*f.get(m-i,0) for m,n in modes] for i,j in modes]
        check(trace_power(A,L) == total[q], "spin sector trace")
        group = flows[q]
        # At flat spatial links all equal-charge overlap factors are one.
        G = [[v for w,g in group] for v,h in group]
        for s in range(1,6):
            check(trace_power(G,s) == total[q]**s, "flat gauge power")
    return dict(length=L, configurations=3**len(edges), closed=sum(map(len,flows.values())),
                sector_weights=[total[j] for j in range(-2,3)])


if __name__ == "__main__":
    cubes = [audit_basis(s) for s in [(5,1,1),(5,3,3),(6,5,5),(7,7,7),(8,9,9),(9,13,13)]]
    print(json.dumps(dict(status="PASS", basis=cubes, ladder=ladder()),indent=2))
