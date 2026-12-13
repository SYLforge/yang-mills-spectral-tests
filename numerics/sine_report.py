"""Recreate the sensitivity table. Inputs are the three sine_layer run outputs."""
from argparse import ArgumentParser
import json
from math import sqrt
from pathlib import Path


def records(path):
    file = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    if file["status"]!="PASS":
        raise ValueError(path)
    return file["rows"]


def combine(rows):
    entries = []
    drift,gaps = [],[]
    for u in rows:
        for v in u["results"]:
            a = list(v["by_start"].values())
            if len(a)!=3:
                raise ArithmeticError("start count")
            def avg(i):
                return sum(x["mean"][i] for x in a)/3
            def se(i):
                return sqrt(sum(x["se"][i]**2 for x in a))/3
            for k,x in enumerate(a):
                drift.extend(map(abs,x["late_minus_early_z"]))
                for y in a[:k]:
                    gaps.extend(abs(x["mean"][j]-y["mean"][j])/
                        sqrt(x["se"][j]**2+y["se"][j]**2) for j in range(8))
            entries.append([u["beta"],v["R"],v["depth"],*v["reference"],avg(0),
                            avg(4),se(4),avg(6),se(6),avg(5)/avg(4)**2,
                            avg(7)/(avg(4)*avg(6))])
    return dict(rows=entries,drift_count=len(drift),drift_max=max(drift),
                drift_over_2_5=sum(t>2.5 for t in drift),start_gap_max=max(gaps))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for k in ("scan","wide","repeat"):
        p.add_argument(k)
    a = p.parse_args()
    print(json.dumps(dict(status="PASS",
        columns=["beta","radius","inner_cycles","reference1","reference2","ordered1",
                 "smoothed1","se1","smoothed2","se2","fourth_ratio","product_ratio"],
        first=combine(records(a.scan)+records(a.wide)),repeat=combine(records(a.repeat))),
        indent=2,allow_nan=False))
