"""Elaborate a corollary against a pinned subset of the Wilson Lean sources.

No comparator is run. This is a targeted source build with preinstalled
Mathlib oleans. Use fresh, trusted checkouts and a separate scratch directory.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys


PIN="c1bb5a5566b2bad9d593980d470439f815895317"
ML="81a5d257c8e410db227a6665ed08f64fea08e997"
HERE=Path(__file__).resolve().parent


def need(q,s):
    if not q:
        raise RuntimeError(s)


def head(directory):
    return subprocess.check_output(["git","-C",directory,"rev-parse","HEAD"],
                                   text=True).strip()


def inputs(path):
    need(head(path)==PIN,"Wilson source revision")
    src=path/"lean"
    manifest={s[66:]:s[:64] for s in (path/"SOURCES.sha256").read_text("utf-8").splitlines()}
    vertices={}
    library=set()
    def scan(name):
        if name in vertices:
            return
        f=src/(name.replace(".","/")+".lean")
        need(sha256(f.read_bytes()).hexdigest()==manifest[f.relative_to(path).as_posix()],
             "Wilson input mismatch "+name)
        text=f.read_text("utf-8")
        deps=set()
        vertices[name]=deps
        for match in re.finditer(r"(?m)^[ \t]*(?:public +)?(?:meta +)?import +([\w.]+)",text):
            t=match[1]
            if t.startswith("Mathlib."):
                library.add(t)
            elif t.startswith(("YM.","YangMills.")):
                scan(t)
                deps.add(t)
            else:
                raise ValueError(t)
    scan("YM.Extraction.Held")
    scan("YangMills.WilsonProof.WilsonBridge")
    need(len(vertices)==108 and len(library)==73,"unexpected direct imports")
    return vertices,library


def verify(args,graph,roots):
    need(head(args.mathlib)==ML,"Mathlib revision")
    version=subprocess.check_output([args.lean,"--version"],text=True)
    need("version 4.32.0," in version,"Lean version")
    print(version.strip(),flush=True)
    ml=args.mathlib/".lake"
    libs=[ml/"build"/"lib"/"lean"]+[p/".lake"/"build"/"lib"/"lean"
         for p in sorted((ml/"packages").iterdir()) if p.is_dir()]
    for name in sorted(roots):
        need((libs[0]/(name.replace(".","/")+".olean")).is_file(),
             "missing library cache "+name)
    tmp=args.scratch.resolve()
    tmp.mkdir(parents=True,exist_ok=True)
    mark=tmp/"source-version"
    if not mark.exists():
        need(not any(tmp.iterdir()),"use an empty scratch directory")
        mark.write_text(PIN+" "+ML,encoding="ascii")
    need(mark.read_text("ascii")==PIN+" "+ML,"scratch source revisions")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(f) for f in [tmp,*libs]))
    cmd=[args.lean,"-j2","-DmaxHeartbeats=0","-DmaxRecDepth=4096"]
    def build(name):
        rel=name.replace(".","/")
        target=tmp/(rel+".olean")
        target.parent.mkdir(exist_ok=True,parents=True)
        if args.resume and (tmp/(name+".ok")).is_file() and target.is_file():
            return
        report=tmp/(name+".log")
        with report.open("wb") as f:
            rc=subprocess.run([*cmd,"-o",target,rel+".lean"],cwd=args.wilson/"lean",
                              env=env,stdout=f,stderr=subprocess.STDOUT).returncode
        need(rc==0,"module failed "+name+" (see "+report.name+")")
        (tmp/(name+".ok")).write_text("built",encoding="ascii")
    done=set()
    todo=set(graph)
    running={}
    with ThreadPoolExecutor(args.jobs) as pool:
        while todo or running:
            for name in sorted(todo):
                if len(running)>=args.jobs:
                    break
                if graph[name] <= done:
                    running[pool.submit(build,name)]=name
                    todo.remove(name)
            need(running,"dependency cycle")
            completed,_=wait(running,return_when=FIRST_COMPLETED)
            for task in completed:
                task.result()
                name=running.pop(task)
                done.add(name)
                print(len(done),name,flush=True)
    p=subprocess.run([*cmd,"AllSeparated.lean"],cwd=HERE,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT)
    s=p.stdout.decode("utf-8",errors="replace")
    (tmp/"target.log").write_text(s,encoding="utf-8",newline="\n")
    print(s,flush=True)
    need(p.returncode==0 and s.count("depends on axioms")==3 and "sorryAx" not in s
         and "warning:" not in s,"check target.log")
    print("PASS",len(done),"Wilson dependencies and the stated implication")


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--wilson",type=Path,required=True)
    p.add_argument("--roots",action="store_true",help="print Mathlib source paths for cache get")
    p.add_argument("--mathlib",type=Path)
    p.add_argument("--scratch",type=Path)
    p.add_argument("--lean",default="lean")
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--resume",action="store_true",
                   help="reuse trusted outputs from this same build after interruption")
    a=p.parse_args()
    a.wilson=a.wilson.resolve()
    g,l=inputs(a.wilson)
    if a.roots:
        print("\n".join(z.replace(".","/")+".lean" for z in sorted(l)))
        return
    need(a.mathlib and a.scratch and a.jobs>=1,"set mathlib, scratch and a positive job count")
    a.mathlib=a.mathlib.resolve()
    if sys.stdout.encoding.lower()!="utf-8":
        sys.stdout.reconfigure(encoding="utf-8")
    verify(a,g,l)


if __name__=="__main__":
    main()
