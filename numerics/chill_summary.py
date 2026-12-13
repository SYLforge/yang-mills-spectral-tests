"""Summarize the two extended runs with their original repeat output."""
from argparse import ArgumentParser
from pathlib import Path
from math import isclose,isfinite
from statistics import mean,stdev
import json


def check(x):
    if not x:
        raise ArithmeticError("cooling summary comparison")


def read(path):
    d=json.loads(path.read_text("utf-8-sig"))
    check(d["status"]=="PASS")
    return d


def summarize(repeat,long):
    d=long["result"]
    ref,=[v for v in repeat["rows"] if v["beta"]==d["beta"]]
    for k in ("L","chains","seed","stride","H"):
        check(d[k]==ref[k])
    d0=d["blocks"][0]
    check(d0["start"]==ref["warm"] and d0["reps"]==ref["reps"])
    base=[r for r in ref["rows"] if r["steps"]==d["H"]]
    match=[a=={k:b[k] for k in a} for a,b in zip(d0["rows"],base)]
    check(len(match)==len(base)==4)
    def close(a,b):
        return isclose(a,b,rel_tol=1.e-11,abs_tol=1.e-12)
    out=[]
    for block in d["blocks"]:
        v=block["t4_chain_means"]
        row=block["rows"][-1]
        check(row["t"]==4 and len(v)==12)
        by=[]
        for i,name in enumerate(("identity","commuting","haar")):
            x=[w[0] for w in v[4*i:4*i+4]]
            m,se=row["by_start"][name]
            check(all(map(isfinite,x)) and close(mean(x),m[0]) and close(stdev(x)/2,se[0]))
            by.append([mean(x),stdev(x)/2])
        probes=block["probe"]
        check([p["cooling"] for p in probes]==[0,12,48,192])
        previous=[float("inf")]*12
        for entry in probes:
            check(len(entry["chains"])==12)
            for i,(a,c,q,f) in enumerate(entry["chains"]):
                check(all(map(isfinite,(a,c,q,f))) and -1e-8<=a<=previous[i]+1e-8)
                check(abs(q)<=f+1e-8 and f<=c+1e-8 and c<=a+1e-8)
                previous[i]=a
        w=probes[-1]["chains"]
        large=[j for j,s in enumerate(w) if s[0]>.25]
        out.append(dict(end=block["finish"],v_se=by,pool=row["values"],
              count_above=[sum(x[0]>t for x in w) for t in [.1,.25,.5]],
              large=[[j+1,v[j][0],w[j][0],w[j][2]] for j in large],
              max_other=max((x[0] for i,x in enumerate(w) if i not in large),default=None)))
    return dict(beta=d["beta"],first_window_identical=match,windows=out)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("repeat",type=Path)
    p.add_argument("runs",type=Path,nargs="+")
    opt=p.parse_args()
    ref=read(opt.repeat)
    rows=[summarize(ref,read(f)) for f in opt.runs]
    print(json.dumps(dict(status="PASS",rows=rows),indent=2,allow_nan=False))


if __name__=="__main__":
    main()
