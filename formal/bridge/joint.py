"""Replay selected extensions of the pinned Wilson existence proof.

Default: spectral tests and a uniform trace test on seven upstream modules.
--full: build the 9,997-module dependency graph and prove the conjunction
on one Wilson family. The upstream checkout is never written. This is a
Lean elaboration and optional module replay, not a comparator invocation.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from functools import lru_cache
from hashlib import sha256
import heapq
import os
from pathlib import Path
import re
import subprocess
import sys

WILSON = "c1bb5a5566b2bad9d593980d470439f815895317"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
MANIFEST = "c15ffe5e8ca808f5748170c2f3910a6000cf4a01c0757ece91bd5b5bf65e60f9"
TOP = "Comparators.Existence.Solution"
HERE = Path(__file__).resolve().parent
LOCAL = {"ThreeTimes":12,"Orbit":12,"InfiniteBand":7,"VacuumRay":5,"FiniteLoss":4,
         "Pulse":7,"Early":6,"AllEarly":9}
EXTRA = {"AllSeparated":3,"FullGrid":1,"JointGrid":1,"WilsonCriterion":3}
PREFIX = re.compile(r"(?m)^[ \t]*(?:public +)?(?:meta +)?import +([\w.]+)")


def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def origin(path):
    return subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],
                                   text=True).strip()


def digest(data):
    return sha256(data).hexdigest()


def filename(name):
    return name.replace(".","/")


def extension(text):
    # Work on a fresh in-memory copy of one proof. Retain the same witnesses.
    substitutions = [
        ("theorem YangMills.jointExistence ", "theorem YangMills.jointExistenceGrids "),
        ("run.Realizes free := by", "run.Realizes free ∧ ColdTrace.FixedGrids run.family := by"),
        ("  refine ⟨B, ⟨wilsonFamily R.family, select⟩, ?_⟩",
         "  have receipt := ColdTrace.grids (g:=g) R.family R.makes (R.again nativeSimple).1.control\n"
         "  refine ⟨B, ⟨wilsonFamily R.family, select⟩, ?_, receipt⟩"),
    ]
    for before,after in substitutions:
        require(text.count(before)==1,"upstream source mismatch")
        text = text.replace(before,after)
    proof = ("import FullGrid\n"+text+
             "\n#check YangMills.jointExistenceGrids\n#print axioms YangMills.jointExistenceGrids\n")
    require(digest(proof.encode())==
            "a8270e3b25b33b069fa63a526426c08a11c6bbd0c97ee0e3415fe3fd556a7d45",
            "generated witness proof changed")
    return proof


def inputs(path,full):
    require(origin(path)==WILSON,"Wilson revision")
    src = path/"lean"
    data = (path/"SOURCES.sha256").read_bytes()
    require(digest(data)==MANIFEST,"check LF line endings and pinned Wilson manifest")
    hashes = {line[66:]: line[:64] for line in data.decode().splitlines()}
    graph,lib,sizes = {},set(),{}

    def scan(name):
        if name in graph:
            return
        rel = filename(name)+".lean"
        raw = (src/rel).read_bytes()
        require(digest(raw)==hashes["lean/"+rel],"upstream source "+name)
        sizes[name] = len(raw)
        deps = graph[name] = set()
        for inc in PREFIX.findall(raw.decode()):
            if inc.split(".")[0]=="Mathlib":
                lib.add(inc)
            elif inc.split(".")[0]!="Lean":
                scan(inc)
                deps.add(inc)

    scan(TOP if full else "YangMills.FieldMeasurements")
    require(len(graph)==(9997 if full else 7),"module count")
    sources = {}
    for name in ({**LOCAL,**EXTRA} if full else LOCAL):
        if name=="JointGrid":
            code = extension((src/(filename(TOP)+".lean")).read_text("utf-8"))
        else:
            code = (HERE/(name+".lean")).read_text("utf-8")
        sources[name] = code
        for inc in PREFIX.findall(code):
            if inc.startswith("Mathlib."):
                lib.add(inc)
            else:
                require(inc in graph or (inc in sources and inc!=name),"dependency "+inc)
    return graph,lib,sizes,sources


def verify(args,graph,lib,sizes,sources):
    require(origin(args.mathlib)==MATHLIB,"Mathlib revision")
    version = subprocess.check_output([args.lean,"--version"],text=True)
    require("version 4.32.0," in version,"use Lean 4.32.0")
    print(version.strip(),flush=True)
    root = args.mathlib/".lake"
    imports = [root/"build"/"lib"/"lean"]
    imports += [p/".lake"/"build"/"lib"/"lean" for p in sorted((root/"packages").iterdir())
                if p.is_dir()]
    for m in sorted(lib):
        require((imports[0]/(filename(m)+".olean")).is_file(),"missing cache "+m)
    work = args.scratch.resolve()
    work.mkdir(parents=True,exist_ok=True)
    stamp = work/"source-version"
    mark = WILSON+" "+MATHLIB+" "+str(len(graph))
    if args.resume:
        require(stamp.read_text("ascii")==mark,"different build")
    else:
        require(not any(work.iterdir()),"use a fresh build directory")
        stamp.write_text(mark,encoding="ascii")
    obj,logs,local = work/"lib",work/"logs",work/"extensions"
    for folder in (obj,logs,local):
        folder.mkdir(exist_ok=True)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,*imports])),
               LEAN_NUM_THREADS="2")
    cmd = [args.lean,"-j2","-DmaxHeartbeats=0","-DmaxRecDepth=4096"]

    def compile_one(n):
        rel = filename(n)
        target = obj/(rel+".olean")
        done = logs/(n+".ok")
        target.parent.mkdir(parents=True,exist_ok=True)
        if args.resume and done.is_file() and target.is_file():
            require(done.read_text("ascii")==digest(target.read_bytes()),"corrupt output "+n)
            return
        with (logs/(n+".log")).open("wb") as f:
            proc = subprocess.run([*cmd,"-o",target,rel+".lean"],cwd=args.wilson/"lean",
                                  stdout=f,stderr=subprocess.STDOUT,env=env)
        require(proc.returncode==0 and target.is_file(),"see log for "+n)
        done.write_text(digest(target.read_bytes()),encoding="ascii")

    children = {n:set() for n in graph}
    for n,deps in graph.items():
        for m in deps:
            children[m].add(n)

    @lru_cache(None)
    def depth(n):
        return 1+max((depth(m) for m in children[n]),default=0)

    queue = []

    def push(n):
        heapq.heappush(queue,(-depth(n),-len(children[n]),-sizes[n],n))

    for n,deps in graph.items():
        if not deps:
            push(n)
    done,running = set(),{}
    with ThreadPoolExecutor(args.jobs) as pool:
        while queue or running:
            while queue and len(running)<args.jobs:
                n = heapq.heappop(queue)[-1]
                running[pool.submit(compile_one,n)] = n
            batch,_ = wait(running,return_when=FIRST_COMPLETED)
            for future in batch:
                future.result()
                n = running.pop(future)
                done.add(n)
                for m in children[n]:
                    if graph[m]<=done:
                        push(m)
            if len(done)%50==0 or len(done)==len(graph):
                print(len(done),"/",len(graph),flush=True)
    require(done==set(graph),"incomplete graph")

    for n,code in sources.items():
        path = local/(n+".lean")
        path.write_text(code,encoding="utf-8",newline="\n")
        target = obj/(n+".olean")
        report = logs/(n+".log")
        proc = subprocess.run([*cmd,"-o",target,path.name],cwd=local,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        report.write_bytes(proc.stdout)
        text = proc.stdout.decode("utf-8",errors="replace")
        print(n,digest(path.read_bytes()),flush=True)
        print(text,flush=True)
        count = {**LOCAL,**EXTRA}[n]
        lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
        require(proc.returncode==0 and len(lists)==count and target.is_file(),"see "+str(report))
        for found in lists:
            require({a.strip() for a in found.split(",")} <= {"propext","Quot.sound","Classical.choice"},
                    "unexpected axioms "+found)
        if args.kernel:
            subprocess.run([args.kernel,"-v",n],cwd=local,env=env,check=True)
    print("PASS",len(done),"upstream modules",len(sources),"extensions",
          "module replay" if args.kernel else "elaboration only")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--wilson",type=Path,required=True)
    p.add_argument("--mathlib",type=Path)
    p.add_argument("--scratch",type=Path)
    p.add_argument("--full",action="store_true",help="include the complete existence proof closure")
    p.add_argument("--roots",action="store_true",help="print direct Mathlib imports as source paths")
    p.add_argument("--lean",default="lean",help="Lean command or absolute path")
    p.add_argument("--kernel",nargs="?",const="leanchecker",help="replay local modules with leanchecker")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--resume",action="store_true",help="reuse trusted build outputs after interruption")
    args = p.parse_args()
    sys.setrecursionlimit(8000)
    args.wilson = args.wilson.resolve()
    graph,lib,sizes,sources = inputs(args.wilson,args.full)
    if args.roots:
        print("\n".join(filename(m)+".lean" for m in sorted(lib)))
        return
    require(args.scratch and args.mathlib and args.jobs>=1,"supply --mathlib, --scratch, jobs>=1")
    args.mathlib = args.mathlib.resolve()
    if sys.stdout.encoding.lower()!="utf-8":
        sys.stdout.reconfigure(encoding="utf-8")
    verify(args,graph,lib,sizes,sources)


if __name__=="__main__":
    main()
