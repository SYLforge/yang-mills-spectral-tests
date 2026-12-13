"""Read the JSON outputs of align.py and align_windows.py.

No values are loaded from outside the caller's four scan files and one
continuation file. Flag counts are descriptive, not multiple-test claims.
"""
from argparse import ArgumentParser
import json
import math
from pathlib import Path
import statistics as st

order = ("identity","commuting","haar")


def read(path):
    x = json.loads(Path(path).read_text(encoding="utf-8-sig"))
    if x["status"]!="PASS":
        raise ValueError("incomplete input")
    return x["rows"]


def summarize(rows):
    angles = []
    trend,gap = [],[]
    for u in rows:
        for x in u["results"]:
            a = [x["by_start"][s] for s in order]
            for i,p in enumerate(a):
                trend.extend(map(abs,p["late_minus_early_z"]))
                for q in a[:i]:
                    for j in range(4):
                        gap.append(abs(q["mean"][j]-p["mean"][j])/
                                   math.hypot(q["se"][j],p["se"][j]))
            z = [x["mean"][-1] for x in a]
            angles.append([u["beta"],x["width"],*z,st.mean(z)])
    return dict(angles=angles,drift_count=len(trend),
                drift_over_2_5=sum(x>2.5 for x in trend),worst_drift=max(trend),
                worst_start_gap=max(gap))


def track_rows(large,progress):
    out = []
    for first,second in zip(large,progress,strict=True):
        if not all(first[k]==second[k] for k in ("beta","seed","chains","stride")):
            raise ValueError("chain settings")
        if first["results"][-1]["by_start"]!=second["windows"][0]["by_start"]:
            raise ValueError("initial window has changed")
        for window in second["windows"]:
            n = first["chains"]//3
            for i,s in enumerate(order):
                data = window["per_chain"][i*n:(i+1)*n]
                p,t,b,d,e,q = zip(*data)
                if not all(y<x for x,y in zip(d,e)):
                    raise ValueError("action after cooling")
                out.append([first["beta"],window["end"],s,st.mean(p),st.mean(t),
                            st.mean(b),sum(abs(x)>.5 for x in q),max(map(abs,q)),
                            max(e)])
    return out


if __name__=="__main__":
    ap = ArgumentParser(description=__doc__)
    for k in ("scan","repeat","audit","large","track"):
        ap.add_argument(k)
    a = ap.parse_args()
    base = read(a.scan)
    repeat = read(a.repeat)+read(a.audit)
    large = read(a.large)
    data = dict(status="PASS",initial=summarize(base),replication=summarize(repeat),
                large=summarize(large),
                window_columns=["beta","end","start","projection","angle","scaled_loss",
                                "clover_over_half","max_abs_clover","max_cooled_action"],
                windows=track_rows(large,read(a.track)))
    print(json.dumps(data,indent=2,allow_nan=False))
