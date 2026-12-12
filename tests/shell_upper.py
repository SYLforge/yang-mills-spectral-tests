"""One-sided gap certificates from interval data, without a mass grid.

Run 'python -I -B tests/shell_upper.py --help' for the JSON input format.
The result is conditional on continuum energy-density data in the stated
class. A statistical error estimate is not a deterministic enclosure.
"""
from argparse import ArgumentParser
import json
from pathlib import Path
import runpy
from flint import arb, arb_mat, ctx

source = runpy.run_path(str(Path(__file__).with_name("shell_bounds.py")))
phi = source["phi"]
need = source["need"]


def coefficients(times, lag, nodes):
    """Return c, with c[0]=1, for the even system. Times may be nonuniform."""
    n = len(times)-lag
    need(lag in (1,2) and n == 2*len(nodes) and n>=2, "require an even system")
    need(times[0]>0 and all(x<y for x,y in zip(times,times[1:])), "time order")
    need(nodes[0]>0 and all(x<y for x,y in zip(nodes,nodes[1:])), "node order")
    a,b=[],[]
    for j,m in enumerate(nodes):
        row = [phi(m,t) for t in times]
        for order in range(1 if j==0 else 2):
            vals = [row[i][order]-row[i+lag][order] for i in range(n)]
            a.extend(vals[1:])
            b.append(-vals[0])
    mat = arb_mat(n-1,n-1,a)
    c = [arb(1),*mat.solve(arb_mat(n-1,1,b)).entries()]
    need(all(z.is_finite() for z in c), "precision too low for coefficients")
    return c


def test(times,lag,nodes,values):
    need(len(times)==len(values), "data length")
    # With an odd number of increments the first vanishing condition is at
    # infinity, so the first increment receives coefficient zero.
    skip = (len(times)-lag)%2
    c = [arb(0)]*skip+coefficients(times[skip:],lag,nodes)
    coeff = [arb(0) for t in times]
    for i,z in enumerate(c):
        coeff[i] += z
        coeff[i+lag] -= z
    witness = sum(z*v for z,v in zip(coeff,values))
    sensitivity = sum(abs(z)*abs(v) for z,v in zip(coeff,values))
    status = "EXCLUDED" if witness < 0 else "INCONCLUSIVE"
    # The theorem concerns a nontrivial continuum theory. No consistency of
    # the input with a field theory is inferred from the sign of this test.
    return dict(outcome=status,
                tested_hypothesis="full gap >= first node",
                first_node=nodes[0].str(15),
                linear_form=witness.str(12),
                sensitivity=sensitivity.str(10),
                coefficients_on_K=[z.str(10) for z in coeff])


def from_json(record):
    def exact_str(s):
        need(isinstance(s,(str,int)) and not isinstance(s,bool),
             "use decimal strings or integers, not JSON floats")
        value = arb(str(s))
        need(value.is_finite(), "finite data required")
        return value
    times = [exact_str(t) for t in record["times"]]
    lag = record["lag"]
    need(isinstance(lag,int) and not isinstance(lag,bool) and lag in (1,2), "lag")
    nodes = [exact_str(m) for m in record["nodes"]]
    data = [exact_str(z) for z in record["values"]]
    return test(times,lag,nodes,data)


def examples():
    data = source["target"]()
    times = [arb(i) for i in range(1,13)]
    sample = [data[i] for i in range(1,13)]
    results = []
    for h, masses in ((2,"0.32 0.765 1.435 2.516 4.724"),
                      (1,"0.29 0.672 1.232 2.081 3.551")):
        nodes = [arb(m) for m in masses.split()]
        record = test(times,h,nodes,sample)
        need(record["outcome"] == "EXCLUDED", "strict sign on benchmark")
        margin = -arb(record["linear_form"])/arb(record["sensitivity"])
        need(margin>0, "relative margin")
        narrow = [v*(1+arb(0,"1e-6")) for v in sample]
        wide = [v*(1+arb(0,margin.upper()*2)) for v in sample]
        small = test(times,h,nodes,narrow)
        large = test(times,h,nodes,wide)
        need(small["outcome"]=="EXCLUDED" and large["outcome"]=="INCONCLUSIVE",
             "guard on uncertainty")
        # Controls with a true gap above the first node must not be excluded.
        F = source["profile"]
        massive = [F(2*t)[0]/t**8 for t in times]
        need(test(times,h,nodes,massive)["outcome"]=="INCONCLUSIVE", "massive control")
        results.append(dict(lag=h, nodes=masses, relative_margin=margin.str(7),
                            tested_relative_error="1e-6",
                            small_error=small["outcome"], large_error=large["outcome"],
                            **record))
    return {"status":"PASS", "checks":results}


def main():
    cli = ArgumentParser(description=__doc__, epilog=(
        'Optional JSON file with "times" and "values" (equal-length lists of positive '
        'Euclidean time separations and the corresponding K, in decimal strings), '
        '"lag" (1 or 2), and "nodes" (increasing positive mass strings). For example '
        'use {"times":[1,2,3],"values":["1 +/- 0.01","0.01","0.001"],"lag":1,'
        '"nodes":["4.0"]}. Supply floor((len(times)-lag)/2) nodes. The first '
        'is the threshold to test. The others specify double zeros. No file runs '
        'two examples and negative controls.'))
    cli.add_argument("data", nargs="?",type=Path)
    args = cli.parse_args()
    ctx.prec = 360
    result = from_json(json.loads(args.data.read_text(encoding="utf-8"))) if args.data else examples()
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
