"""Reproduce one or more finite-lattice checks in the translation note.

Example: python -I -B numerics/protocol.py stack_exchange
The full set is intended for a desktop GPU. Output is JSON per run.
"""
from argparse import ArgumentParser
from pathlib import Path
import runpy
import json

# mode, spatial/time lengths, beta, path, intervals per leg, batch size,
# warmup, observations, number of microcanonical sweeps, seed, replica exchange.
STACK=("stack",(3,2,2,4),6.0)
W4=("wilson",(4,4,4,4),2.6)
W6=("wilson",(6,6,6,4),2.6)
CASES={
    "stack_direct": (*STACK,"seam",16,256,512,2048,1,990301,False),
    "stack_exchange": (*STACK,"seam",16,128,256,1024,1,990302,True),
    "stack_two": (*STACK,"two",12,128,384,2048,1,990303,True),
    "stack_thermal": (*STACK,"thermal",24,128,384,2048,1,990304,True),
    "early_wilson_23": ("wilson",(4,4,4,4),2.3,"seam",24,64,160,512,1,5518100,False),
    "cold_hot_pilot": (*W4,"seam",24,64,256,640,1,5518101,False),
    "long_warmup": (*W4,"seam",24,64,2048,2048,2,5518105,False),
    "seam_4": (*W4,"seam",32,128,1536,4096,1,6719311,True),
    "two_4": (*W4,"two",20,128,1536,4096,1,6719312,True),
    "null_4": (*W4,"null",24,96,1024,2048,1,6719313,True),
    "thermal_4": (*W4,"thermal",64,64,1024,3072,1,6719314,True),
    "seam_6": (*W6,"seam",48,64,1024,3072,1,6719315,True),
}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("cases",nargs="+",choices=sorted(CASES))
    parser.add_argument("--out",type=Path,help="directory for new JSON records")
    args=parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True,exist_ok=True)
    run=runpy.run_path(str(Path(__file__).resolve().with_name("experiment.py")))["run"]
    for name in args.cases:
        if args.out and (args.out/f"{name}.json").exists():
            parser.error("refusing to overwrite a previous record")
        row=run(*CASES[name])
        line=json.dumps(dict(case=name,**row),sort_keys=True,allow_nan=False)
        if args.out:
            with (args.out/f"{name}.json").open("x",encoding="utf-8",newline="\n") as f:
                f.write(line+"\n")
        print(line,flush=True)


if __name__=="__main__":
    main()
