"""Summaries of held-out control runs in the two-circle experiment."""
from argparse import ArgumentParser
import json
from math import hypot,sqrt
from pathlib import Path
from statistics import mean,stdev


def get(root,k):
    record=json.loads((root/(k+".json")).read_text("utf-8"))
    if record["case"]!=k or record["status"]!="exploratory":
        raise ValueError(k)
    return record


def summary(root,key,count):
    records=[get(root,f"{key}_{j}") for j in range(count)]
    seeds=[x["seed"] for x in records]
    if len(set(seeds))!=count:
        raise ValueError("repeated seed")
    r=[x["result"] for x in records]
    e=[x["log_ratio"]-x["reference"] for x in r]
    d=[x["raw_log"]-x["reference"] for x in r]
    return dict(count=count,reference=r[0]["reference"],
                mean_error=mean(e),sd=stdev(e),se=stdev(e)/sqrt(count),
                raw_mean=mean(d),raw_sd=stdev(d),raw_se=stdev(d)/sqrt(count),
                mse_ratio=sum(x*x for x in d)/sum(x*x for x in e),
                mean_se=mean(x["chain_se"] for x in r),
                max_z=max(abs(x["reference_z"]) for x in r),
                beyond_two=sum(abs(x["reference_z"])>2 for x in r))


def panels(root):
    names=("iso4_120","iso4_130a","iso4_130b","iso4_140",
           "iso6_160","iso6_180","iso6_190","iso6_200")
    rows=[get(root,k)["result"] for k in names]
    u,v=rows[1:3]
    pair=(v["log_ratio"]-u["log_ratio"])/hypot(u["chain_se"],v["chain_se"])
    return dict(combined_z=pair,
                early_late_max=max(abs(a["early_minus_late"]/a["early_late_se"]) for a in rows),
                hot_cold_max=max(abs(a["hot_minus_cold"]/a["hot_cold_se"]) for a in rows),
                estimates={k:[a[f] for f in ("raw_log","raw_se","log_ratio",
                                             "chain_se","variance_ratio")]
                           for k,a in zip(names,rows)})


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("cases",nargs="+",choices=("layer","repeat","isotropic"))
    a=p.parse_args()
    r={"status":"exploratory"}
    for key in a.cases:
        r[key]=panels(a.root) if key=="isotropic" else summary(
            a.root,key,64 if key=="layer" else 256)
    print(json.dumps(r,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
