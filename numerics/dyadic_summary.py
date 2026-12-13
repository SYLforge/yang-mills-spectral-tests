"""Compare reused starts, odd/even predictions and matched exterior fields."""
from argparse import ArgumentParser
import json
from pathlib import Path


def rows(path):
    raw = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    if raw["status"]!="PASS":
        raise ValueError("missing successful output")
    return raw["rows"]


def compare(data,reference=None):
    checked = 0
    out = []
    for j,x in enumerate(data):
        for i,y in enumerate(x["results"]):
            a = y["estimates"]
            if reference is not None:
                if (x["seed"],x["beta"])!=(reference[j]["seed"],reference[j]["beta"]):
                    raise ArithmeticError("unmatched outer sampler")
                for h,label in enumerate(["fixed_80","fixed_480"]):
                    paired = reference[j]["results"][2*i+h]
                    if paired["R"]!=y["R"]:
                        raise ArithmeticError("unmatched geometry")
                    for s,z in a[label]["by_start"].items():
                        for k,u in z.items():
                            other = paired["by_start"][s][k][-4:]
                            if u!=other:
                                raise ArithmeticError("different initial controls")
                            checked += len(u)
            def entry(key):
                obj = a[key]
                z = y["differences_from_480"].get(key)
                values = [obj["mean"][p] for p in (0,2)]
                deltas = [z["mean"][p]/z["se"][p] for p in (0,2)] if z else []
                return [x["beta"],y["R"],key,*values,*deltas]
            out.extend(entry(k) for k in a)
    def zmax(prefix):
        v = [abs(t) for r in out if r[2].startswith(prefix) for t in r[5:]]
        return max(v)
    two_pass = [r for r in out if (r[1],r[2]) in ((5,"dyadic_31"),(10,"dyadic_63"))]
    return dict(reused_numbers=checked,entries=out,
                largest_fixed_80=zmax("fixed_80"),largest_heat_80=zmax("heat_80"),
                largest_dyadic_80=zmax("dyadic_80"),
                largest_two_pass=max(abs(t) for r in two_pass for t in r[5:]))


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("scan","repeat","sine_scan"):
        ap.add_argument(k)
    a = ap.parse_args()
    print(json.dumps(dict(status="PASS",
        columns=["beta","radius","schedule","first","second",
                 "paired_z_first","paired_z_second"],
        primary=compare(rows(a.scan),rows(a.sine_scan)),fresh=compare(rows(a.repeat))),
        indent=2,allow_nan=False))
