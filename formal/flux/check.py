"""Build the Gaussian comparison with its pinned upstream proof.

This optional development uses a later toolchain than the algebra files.
Use a prepared mathlib checkout including its cache. No network access
or modification of either input checkout is needed by this script.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from hashlib import sha1,sha256
from pathlib import Path
import os
import re
import subprocess


UPSTREAM = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
HERE = Path(__file__).resolve().parent
MODULES = ("OAI.Analysis.Triangular.Energy.Gaussian",
           "OAI.Analysis.Triangular.GaussianMinorants")
IMPORT = re.compile(r"^(?:public )?import ([a-zA-Z0-9_.]+)",re.M)


def need(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def git(root,*args):
    return subprocess.check_output(["git","-C",root,*args],text=True).strip()


def rel(n):
    need(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*",n),"module")
    return n.replace(".","/")


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def resolve(root):
    need(git(root,"rev-parse","HEAD")==UPSTREAM,"source revision")
    lines = git(root,"ls-tree","-r",UPSTREAM,"--","lean/OAI/Analysis/Triangular")
    hashes = {l.split(None,3)[-1]:l.split(None,3)[2] for l in lines.splitlines()}
    sources,deps = {},{}

    def visit(name):
        if name in deps:
            return
        file = "lean/"+rel(name)+".lean"
        p = root/file
        need(p.is_file() and not p.is_symlink(),file)
        b = p.read_bytes()
        git_id = sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
        need(git_id==hashes[file],"source mismatch (use LF) "+name)
        deps[name] = set()
        sources[name] = b
        for m in IMPORT.findall(b.decode("utf-8")):
            if m.split(".")[0]!="Mathlib":
                visit(m)
                deps[name].add(m)

    for mod in MODULES:
        visit(mod)
    need(len(sources)==227,"joint import cone")
    return sources,deps


def main():
    a = ArgumentParser()
    a.add_argument("upstream",type=Path)
    a.add_argument("mathlib",type=Path)
    a.add_argument("scratch",type=Path,help="new directory outside both checkouts")
    a.add_argument("--jobs",type=int,default=2)
    a.add_argument("--fresh",action="store_true",help="replay the bridge and imports")
    a.add_argument("--inspect",action="store_true",help="only verify the source graph")
    args = a.parse_args()
    root,ml,work = (v.resolve() for v in (args.upstream,args.mathlib,args.scratch))
    need(git(ml,"rev-parse","HEAD")==MATHLIB,"mathlib revision")
    need(args.jobs>0,"positive job count")
    sources,deps = resolve(root)
    print("Checked",len(sources),"source blobs",flush=True)
    if args.inspect:
        return
    need("4.34.1," in subprocess.check_output(["lean","--version"],text=True),"Lean version")
    for base in (root,ml,HERE):
        need(not work.is_relative_to(base),"use a separate scratch directory")
    work.mkdir(parents=True,exist_ok=False)
    obj,data = work/"lib",work/"src"
    obj.mkdir()
    data.mkdir()
    cached = ml/".lake/build/lib/lean"
    need((cached/"Mathlib.olean").is_file(),"mathlib cache")
    paths = [obj,cached]+sorted((ml/".lake/packages").glob("*/.lake/build/lib/lean"))
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="2")

    def compile_one(n):
        src,dest = data/(rel(n)+".lean"),obj/(rel(n)+".olean")
        for p in (src,dest):
            p.parent.mkdir(exist_ok=True,parents=True)
        src.write_bytes(sources[n])
        cmd = ["lean","-j2","-DautoImplicit=false","-DmaxHeartbeats=0",
               "-DmaxRecDepth=6144","-o",str(dest),rel(n)+".lean"]
        log = work/(n+".txt")
        with log.open("wb") as f:
            out = subprocess.run(cmd,cwd=data,env=env,stdout=f,stderr=subprocess.STDOUT)
        need(out.returncode==0 and dest.is_file(),"compilation failed, see "+str(log))
        return digest(dest)

    todo,running,done = set(deps),{},{}
    counts = {n:sum(n in d for d in deps.values()) for n in todo}
    with ThreadPoolExecutor(args.jobs) as pool:
        while todo or running:
            while len(running)<args.jobs:
                ready = [n for n in todo if deps[n]<=done.keys()]
                if not ready:
                    break
                n = max(ready,key=lambda s:(counts[s],len(sources[s]),s))
                todo.remove(n)
                running[pool.submit(compile_one,n)] = n
            need(running,"dependency cycle")
            for f in wait(running,return_when=FIRST_COMPLETED).done:
                n = running.pop(f)
                done[n] = f.result()
                print(len(done),n,flush=True)
    (work/"objects.sha256").write_text(
        "".join(done[n]+"  "+n+"\n" for n in sorted(done)),encoding="utf8",newline="\n")

    local = "MagneticShell"
    sources[local] = (HERE/(local+".lean")).read_bytes()
    print(compile_one(local),local)
    out = (work/(local+".txt")).read_text(encoding="utf8")
    print(out,flush=True)
    lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",out)
    need(len(lists)==4,"axiom report")
    for row in lists:
        need({s.strip() for s in row.split(",")}=={"propext","Classical.choice","Quot.sound"},
             "axiom mismatch")
    if args.fresh:
        subprocess.run(["leanchecker","--fresh","-v",local],env=env,cwd=data,check=True)
    print("PASS",len(done),"upstream modules and",len(lists),"bridge declarations")


if __name__=="__main__":
    main()
