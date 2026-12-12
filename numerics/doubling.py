"""Exploratory unshifted thermal ratios. No mass-gap proof from these draws."""
from argparse import ArgumentParser
import json
from pathlib import Path
import runpy

STACK=("stack",(3,2,2,4),3.0)
SMALL=("wilson",(4,4,4,4))
MEDIUM=("wilson",(6,6,6,6))
LARGE=("wilson",(8,8,8,8))

# mode, dimensions of the long torus, beta, path, intervals per leg,
# ladders, warmup, observations, reflections per sweep, seed, exchange.
CASES={
    "layers": (*STACK,"parallel",20,128,512,2048,1,7130101,True),
    "layers_serial": (*STACK,"serial",16,128,512,2048,1,7130102,True),
    "layers_thermal": (*STACK,"thermal",32,128,512,2048,1,7130103,True),
    "null": (*SMALL,1.6,"null",32,64,256,1024,1,7130104,True),
    "pilot_12": (*SMALL,1.2,"parallel",24,64,256,1024,1,7130105,True),
    "pilot_15": (*SMALL,1.5,"parallel",24,64,256,1024,1,7130106,True),
    "pilot_18": (*SMALL,1.8,"parallel",32,64,256,1024,1,7130107,True),
    "pilot_22": (*SMALL,2.2,"parallel",48,64,512,1024,1,7130108,True),
    "w4_120": (*SMALL,1.2,"parallel",20,128,512,6144,1,7130109,True),
    "w4_130": (*SMALL,1.3,"parallel",20,128,512,6144,1,7130110,True),
    "w4_140": (*SMALL,1.4,"parallel",24,128,512,4096,1,7130111,True),
    "w4_130_serial": (*SMALL,1.3,"serial",16,128,512,4096,1,7130112,True),
    "w6_160": (*MEDIUM,1.6,"parallel",40,64,512,4096,1,7130113,True),
    "w6_180": (*MEDIUM,1.8,"parallel",48,64,512,4096,1,7130114,True),
    "w6_200": (*MEDIUM,2.0,"parallel",56,64,768,2048,1,7130115,True),
}


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("cases",choices=sorted(CASES),nargs="+")
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    if a.out:
        a.out.mkdir(parents=True,exist_ok=True)
    run=runpy.run_path(str(Path(__file__).with_name("experiment.py")))["run"]
    for name in a.cases:
        if a.out and (a.out/(name+".json")).exists():
            p.error("refusing to overwrite a previous record")
        result=run(*CASES[name],divide=True)
        result["geometry"]="divide"
        result["case"]=name
        line=json.dumps(result,sort_keys=True,allow_nan=False)
        if a.out:
            with (a.out/(name+".json")).open("x",encoding="utf-8",newline="\n") as f:
                f.write(line+"\n")
        print(line,flush=True)


if __name__=="__main__":
    main()
