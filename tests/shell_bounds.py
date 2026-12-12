"""Enclose the sharp kinematic gap endpoints from the finite-samples note.

Run with python-flint 0.9.0. Each example uses the 13-field massless theory
of the energy-density note. The same measurements are attained by its gapped
partner. The solver uses no finite grid of admissible masses.
"""
from pathlib import Path
import json
import runpy
from flint import arb, arb_mat, ctx


helper = runpy.run_path(str(Path(__file__).with_name("stress_match.py")))
profile = helper["profile"]
need = helper["need"]
SPECTRUM = "0 " + helper["CASES"][2][1]

# Each triple is (increment length, initial finite masses, initial weights).
# For length one the data are t=1,...,2k+1 and the first equation is
# completed by an atom at infinity in the normalized coordinate system.
# For length two the data are t=1,...,2k with no such atom.
SEEDS = [
    (2, "2.81824", "0.20128"),
    (2, "1.16728 3.61780", "0.01799 0.25401"),
    (2, "0.667027 1.775332 4.092431", "0.0039617 0.032741 0.282531"),
    (2, "0.440554 1.102493 2.192814 4.441864",
        "0.0012964 0.0086496 0.04438745 0.30198409"),
    (2, "0.31578861 0.7652905 1.43450686 2.5162412 4.72354545",
        "0.00052786 0.00318788 0.01309829 0.05399193 0.31681417"),
    (1, "1.75729831", "0.05470388"),
    (1, "0.88848636 2.48428253", "0.00850011 0.08502966"),
    (1, "0.55226263 1.40823868 2.93964677", "0.00236713 0.01679715 0.10475745"),
    (1, "0.38132079 0.93315893 1.78227008 3.27793113",
        "0.00087469 0.00541306 0.02391648 0.11910509"),
    (1, "0.28080313 0.67156778 1.23219984 2.08056753 3.55096771",
        "0.00038315 0.00221956 0.00844957 0.03015558 0.13017927"),
]


def phi(m, t):
    """Integral of exp(-t E) (E^2 - m^2)^(5/2) from m to infinity, and d/dm."""
    need(m > 0 and t > 0, "shell inputs")
    c = 15*m**3
    x = m*t
    return c*x.bessel_k(3)/(t**3), -c*x.bessel_k(2)/(t**2)


def target():
    masses = list(map(arb, SPECTRUM.split()))
    return {t: sum(profile(m*t)[0] for m in masses) / (t**8) for t in range(1,13)}


def evaluate(x, h, data):
    k = len(x)//2
    masses, weights = x[:k], x[k:]
    vals, rows = [], []
    # Times start at 1 (h=2) or 2 (h=1).
    nodes = range(3-h, 3-h+2*k)
    kernel = {(i, t): phi(m,t) for i,m in enumerate(masses)
              for t in range(nodes.start, nodes.stop+h)}
    for t in nodes:
        step = [kernel[i,t][0] - kernel[i,t+h][0] for i in range(k)]
        dots = [kernel[i,t][1] - kernel[i,t+h][1] for i in range(k)]
        vals.append(sum(w*f for w,f in zip(weights,step))-(data[t]-data[t+h]))
        rows.extend(w*d for w,d in zip(weights,dots))
        rows.extend(step)
    return arb_mat(2*k,1,vals), arb_mat(2*k,2*k,rows)


def enclose(h, masses, weights, data, digits=30):
    k = len(masses.split())
    n = 2*k
    x = arb_mat(n,1,list(map(arb, (masses+" "+weights).split()))).mid()
    for _ in range(5):
        f,j = evaluate(x.entries(),h,data)
        x = (x - j.solve(f)).mid()
    f,j = evaluate(x.entries(),h,data)
    r = j.inv().mid()
    need(not r.det().contains(0), "preconditioner")
    identity = arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)])
    dx = arb_mat(n,1,[arb(0,"1e-"+str(digits)) for _ in range(n)])
    box = (x+dx).entries()
    need(all(a>0 for a in box) and all(box[i]<box[i+1] for i in range(k-1)),
         "positive ordered masses and positive weights")
    _, jbox = evaluate(box,h,data)
    defect = identity-r*jbox
    y = -r*f + defect*dx
    need(all(dx[i,0].contains_interior(y[i,0]) for i in range(n)),
         "fixed-point inclusion")
    norm = max(sum(abs(defect[i,j]) for j in range(n)).upper() for i in range(n))
    need(norm < 1, "contraction")
    result = dict(increment=h, differences=n+(2-h), times=n+2,
                  endpoint=box[0].str(18), nodes=[m.str(15) for m in box[:k]],
                  weights=[w.str(15) for w in box[k:]],
                  norm_bound=norm.str(6))
    if h == 1:
        y0 = data[1]-data[2]
        residue = y0-sum(w*(phi(m,1)[0]-phi(m,2)[0]) for m,w in zip(box[:k],box[k:]))
        need(residue>0,"positive mass at the normalized infinity endpoint")
        result["weight_at_infinity_after_normalization"] = (residue/y0).str(15)
    return box[0], result


def main():
    ctx.prec = 360
    data = target()
    results, endpoint = [], {}
    for seed in SEEDS:
        e, item = enclose(*seed, data)
        results.append(item)
        h, tlast = item["increment"], item["times"]
        if tlast > 4:
            need(e < endpoint[h,tlast-2], "strict improvement on these examples")
        endpoint[h,tlast] = e
    for n in range(4,13,2):
        need(endpoint[1,n]<endpoint[2,n], "loss when discarding an adjacent difference")
    r = (data[10]-data[12])/(data[9]-data[11])
    naive = -r.log()
    corrected = naive-arb(7)/2*(arb(10)/9).log()
    need(endpoint[2,12] < corrected < naive, "two-time bound comparison")
    return dict(status="PASS", spectrum=SPECTRUM.split(), finite_kinematic_bounds=results,
                last_unit_effective_rate=naive.str(14), power_corrected_rate=corrected.str(14))


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
