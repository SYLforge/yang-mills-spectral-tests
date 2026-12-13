"""Make a deterministic two-color schedule. Use --steps for a JSON plan.

Every step updates a single parity. The heatbath at step one is shared
between successive passes. The default mode checks the construction.
"""
from argparse import ArgumentParser
import json
from math import cos, isqrt, log2, pi, prod, sin


def dyadic(m):
    if m < 1 or m & (m-1):
        raise ValueError("m must be a power of two")
    return [1 << i for i in range(m.bit_length()-1)]


def gaps(n):
    """Gap list for exactly n steps after an initial heatbath."""
    if n < 0:
        raise ValueError("negative budget")
    if n & (n+1) == 0:
        return dyadic(n+1)
    m = 1 << (isqrt(n).bit_length()-1)
    b = n-(m-1)
    a = [b >> j for j in range(1, b.bit_length())]
    return a + dyadic(m) + [b.bit_count()]


def plan(steps, passes=1):
    if steps < 1 or passes < 1:
        raise ValueError("positive step count and repetitions required")
    a = gaps(steps-1)
    t = 1
    hb = [t]
    for _ in range(passes):
        for d in a:
            t += d
            hb.append(t)
    return dict(steps=t, passes=passes, gaps_per_pass=a, heatbath=hb,
                first_parity=0, alternate=True, default="reflection")


def score(a, x):
    return prod(cos(d*x) for d in a)


def need(ok):
    if not ok:
        raise ArithmeticError("budget or response invariant failed")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--steps", type=int)
    ap.add_argument("--passes", type=int, default=1)
    args = ap.parse_args()
    if args.steps is not None:
        print(json.dumps(plan(args.steps,args.passes),indent=2))
        return
    for n in range(16385):
        a = gaps(n)
        need(sum(a)==n and all(d>0 for d in a))
        need(len(a)<=2*log2(n+1)+1)
        need(plan(n+1,3)["steps"]==3*n+1)
    top = 0.
    for m in [1,2,4,8,16,32,256,1024]:
        for i in range(1,401):
            t = i*pi/800
            top = max(top,abs(score(gaps(m-1),t)-sin(m*t)/(m*sin(t))))
    need(top<4e-14)
    rows = []
    for n in [19,31,45,82,185,743,2931,9752,37241,152603,653873,2323211,9357498]:
        a = gaps(n)
        t0 = 2.5535658092510066/n
        r = [(pi/2/t0)**(i/16384)*t0 for i in range(16385)]
        vals = [abs(score(a,t)) for t in r]
        peak = max(vals)
        rows.append([n,len(a)+1,vals[0],peak,n*r[vals.index(peak)]])
    need(abs(rows[-1][2]-.217233628211)<.0005)
    print(json.dumps(dict(status="PASS",budgets=16385,
          dyadic_angle_checks=3200,max_dyadic_error=top,
          columns=["gaps_sum","heatbaths","edge_response_abs",
                   "mesh_max_only","scaled_angle_at_mesh_max"],rows=rows,
          example=plan(16,2)),indent=2,allow_nan=False))


if __name__ == "__main__":
    main()
