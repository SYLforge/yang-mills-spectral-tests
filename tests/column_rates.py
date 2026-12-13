"""SU(2) two-time moments. Check the two invariant components using quaternion matrices."""
from importlib.util import spec_from_file_location, module_from_spec
from itertools import product
from pathlib import Path
import json
import numpy as np
from flint import arb, ctx


def kernel():
    spec = spec_from_file_location("wilson_green", Path(__file__).with_name("wilson_green.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.green


def check():
    i = np.eye(4, dtype=np.int64)
    d = np.eye(16, dtype=np.int64)
    scalar = np.kron(i[0], i[0])
    shared = i.reshape(-1)
    # Matrix elements of left multiplication by e_a and right by -e_a
    # on quaternions. Three time lines are ordered as left, right, root.
    ops = []
    for k in range(3):
        a, b, c = k+1, (k+1) % 3+1, (k+2) % 3+1
        x = np.outer(i[a], i[0])-np.outer(i[0], i[a])
        y = np.outer(i[c], i[b])-np.outer(i[b], i[c])
        left, root = x+y, -x+y
        assert np.array_equal(left@left, -i) and np.array_equal(root@root, -i)
        assert np.array_equal(left@root, root@left)
        ops.append((np.kron(left, i), np.kron(i, left), np.kron(root, i)+np.kron(i, root)))
    for k, l, m, n in product(range(2), repeat=4):
        # Check the coefficient of every entry, even outside the PSD cone.
        g = np.array([[k, l, m], [l, k, n], [m, n, k]], dtype=np.int64)
        two_a = sum(g[r, s]*h[r].T@h[s] for h in ops for r in range(3) for s in range(3))
        lo, hi = 6*(k-l), 6*(k-l)+8*(k+l-m-n)
        assert np.all((two_a-lo*d) @ shared == 0)
        assert np.all((two_a-hi*d) @ (4*scalar-shared) == 0)
    assert shared@shared == 4 and shared@scalar == 1
    return 16


def main():
    ctx.prec = 580
    g = kernel()
    g0, g1, g2 = (g((0, 0, i)) for i in range(3))
    a = 3*(g0-g1)
    b = 3*(g0-g2)
    c = b+4*(g0+g2-2*g1)
    assert a.contains(arb(1)/2)
    def both(t):
        return ((-b*t).exp()+3*(-c*t).exp())/4
    vals = {"half": (-a/2).exp(), "unit": (-a).exp(),
            "unit_squared": (1+3*(-8*(g0-g1)).exp())/4,
            "opposite_unit": both(1), "opposite_half_unit": both(arb(1)/2)*(-a/2).exp(),
            "width_two": (-b).exp(), "conditional_independent_dot": (-2*a).exp(),
            "two_rates_low": b, "two_rates_high": c}
    assert all(v.rad() < arb("1e-30") for v in vals.values())
    assert vals["opposite_unit"] > vals["unit"]**2
    print(json.dumps({"status": "PASS", "integer_tests": check(),
                      "moments": {k: v.str(17) for k, v in vals.items()}}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without optimization")
    main()
