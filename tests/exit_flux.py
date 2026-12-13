"""Enclose the angular redistribution needed at a digital cube by Arb.
Uses the compact Bessel series and bounded tails of wilson_green.py.
"""
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import json

from flint import arb, ctx


def load_kernel():
    spec = spec_from_file_location("wilson_green", Path(__file__).with_name("wilson_green.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.green


def solid_angle(a, i, j):
    def primitive(b, c):
        return (b*c/(a*(a*a+b*b+c*c).sqrt())).atan()
    h = arb(1)/2
    return sum(u*v*primitive(i+u*h, j+v*h)
               for u in [-1, 1] for v in [-1, 1]) / (4*arb.pi())


def check(green, r):
    # Exit from |x|_infty <= r-1. The face has normal coordinate r-1/2.
    lattice, sphere = arb(0), arb(0)
    ratios = []
    for i in range(r):
        for j in range(i, r):
            crossing = green((i, j, r-1))-green((i, j, r))
            ray = solid_angle(arb(r)-arb(1)/2, i, j)
            assert crossing > 0 and ray > 0
            mult = 6*(1+int(i != j))*(1+int(i != 0))*(1+int(j != 0))
            lattice += mult*crossing
            sphere += mult*ray
            ratios.append(crossing/ray)
    assert lattice.contains(1) and sphere.contains(1)
    assert lattice.rad() < arb("1e-30") and sphere.rad() < arb("1e-100")
    d = max(abs(x-1).upper() for x in ratios)
    assert d*r*r < 3
    return {"r": r, "faces": 6*(2*r-1)**2, "inequivalent": len(ratios),
            "net_lattice": lattice.str(32), "net_sphere": sphere.str(32),
            "r_squared_max_error": (d*r*r).str(16),
            "max_relative_error": d.str(16)}


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    ctx.prec = 580
    green = load_kernel()
    print(json.dumps({"status": "PASS", "cubes": [check(green, r) for r in (1, 2, 4, 8, 16)]},
                     indent=2))
