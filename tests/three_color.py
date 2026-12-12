"""Generate, independently verify and use one exact three-color certificate.

Run with Python 3.12 and rustc 1.95.0 on PATH. No Python packages needed.
A temporary directory holds the binary coefficient table and the executable.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
DIGEST="4909ae5189e7670aabbc74623ad012539fc49b58456064d93bbbce793f7d12db"


def run(args):
    return subprocess.run(args,stdout=subprocess.PIPE,check=True,text=True).stdout


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--threads",type=int,default=4)
    ap.add_argument("--baseline",action="store_true",help="omit target-cpu=native")
    a=ap.parse_args()
    if not 1<=a.threads<=256:
        ap.error("threads must lie in [1,256]")
    with TemporaryDirectory(prefix="three-color-") as folder:
        exe=Path(folder)/("grid.exe" if os.name=="nt" else "grid")
        coeff=Path(folder)/"moments.bin"
        flags=["--edition=2021","-O","-C","overflow-checks=yes"]
        if not a.baseline:
            flags.extend(["-C","target-cpu=native"])
        version=run(["rustc","--version"]).strip()
        run(["rustc",*flags,HERE/"su3_grid.rs","-o",exe])
        rows={}
        for name in ("su3_tables","su3_replay"):
            print("Checking",name,file=sys.stderr,flush=True)
            info=json.loads(run([sys.executable,"-I","-B",HERE/(name+".py"),coeff]))
            if info.get("status")!="PASS":
                raise ArithmeticError(name)
            rows[name]=info
        digest=sha256(coeff.read_bytes()).hexdigest()
        if digest!=DIGEST or rows["su3_replay"]["coefficients"]!=2373480:
            raise ArithmeticError("unexpected certificate table")
        answer=run([exe,coeff,str(a.threads),"3"]).strip()
        if not re.fullmatch(r"PASS Stats \{ count: \[\d+(, \d+){5}\], tested: \d+, "
                            r"cov: 13756, low: [^,]+, high: [^,]+, failures: 0 \}",answer):
            raise ArithmeticError(answer)
    print(json.dumps(dict(status="PASS",compiler=version,options=flags,threads=a.threads,
                          sha256=digest,grid=answer,**rows),indent=2))


if __name__=="__main__":
    main()
