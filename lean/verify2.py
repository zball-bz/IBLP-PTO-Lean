#!/usr/bin/env python3
"""Compile all selected local Lean sources in a new directory, then replay.

The pinned WO-PTO-Lean source tree and completed external build are
required. No build products are written into any source tree.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
from hashlib import sha256
import argparse
import os
import re
import shutil
import subprocess
import tempfile
import sys
import time

BASE = Path(__file__).resolve().parent
PTO_REV = "b4dc2463930f30eea58652e6055ad94e9380e1be"
IBLP_REV = "d736642700645d84b608f9cf264a91f80889d543"
IBLP_SHA = "28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146"
PTO_SRC = "e613e57412903c1c6e4249cf9f5a8ff07395f6b1a58be8282e04abcfea8832b5"
MANIFEST = "f878d581cabf34cf2c9dff240d291073e173a5a07b091de6347b73ef3a10ec48"
TRACKS = tuple(sorted(p.name for p in BASE.iterdir()
                      if p.is_dir() and p.name != "dependencies" and any(p.rglob("*.lean"))))
OLDER = {"Carry": "ibLP-Carry", "Weak":"ibLP-Weak", "TR":"ibLP-TR",
         "GapBridge":"ibLP-02", "IBLPShift":"ibLP-02", "Edge":"ibLP-0301"}
IMPORTS = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([a-zA-Z0-9_.]+)",re.M)
GUARD = re.compile(r"(?m)^\s*(?:private\s+)?axiom\s|(?:^|\s)(?:admit|sorry|native_decide)(?:\s|$)")
def lean_code(s):
    """Mask line and nested block comments, keeping line boundaries."""
    depth = 0
    result = []
    for line in s.splitlines():
        i = 0
        while i < len(line):
            if line.startswith("/-",i):
                depth += 1
                i += 2
                result.append(' ')
            elif depth:
                if line.startswith("-/",i):
                    i += 2
                    depth -= 1
                else:
                    i += 1
            elif line.startswith("--",i):
                break
            elif line[i]=='"':
                i += 1
                while i<len(line) and line[i]!='"':
                    i += 2 if line[i]=='\\' else 1
                i += 1
                result.append(' "" ')
            else:
                result.append(line[i])
                i += 1
        result.append('\n')
    return ''.join(result)

def digest(f):
    return sha256(f.read_bytes()).hexdigest()

def pto_hash(root):
    h = sha256()
    names = sorted(f for d in ("TBMS","OmegaY","ZeroY","OneY","OneYTruth")
                   for f in (root/d).rglob("*.lean"))
    for f in sorted([root/"OrdinalPTO.lean",root/"Replay.lean",*names]):
        h.update(f.relative_to(root).as_posix().encode()+b"\0"+sha256(f.read_bytes()).digest())
    return h.hexdigest()

def check(h, expected, what):
    if h != expected:
        raise SystemExit(f"Unexpected {what} digest {h}, expected {expected}")
    print(what,h,flush=True)

def local_graph(tracks, endpoints=()):
    roots = {t:BASE/t for t in TRACKS}
    for name in endpoints:
        if name.split(".")[0] not in TRACKS or not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+",name):
            raise SystemExit(f"Bad local module {name!r}")
    for key,folder in OLDER.items():
        archived=BASE/"dependencies"/key
        roots[key] = archived if archived.is_dir() else BASE.parent.parent/folder/"lean"/key
    graph,files={},{}
    def add(m):
        if m in graph:
            return
        top,*parts = m.split(".")
        f = roots[top].joinpath(*parts).with_suffix(".lean")
        if not f.is_file():
            raise SystemExit(f"Missing local module {m} at {f}")
        code = lean_code(f.read_text())
        if GUARD.search(code):
            raise SystemExit(f"Unverified construct in {m}")
        graph[m]=[a for a in IMPORTS.findall(code) if a.split(".")[0] in roots]
        files[m]=f
        for k in graph[m]:
            add(k)
    for m in endpoints:
        add(m)
    for t in tracks:
        paths=sorted(roots[t].rglob("*.lean"))
        if not paths:
            raise SystemExit(f"No Lean files for {t}")
        for f in paths:
            add(".".join(f.relative_to(BASE).with_suffix("").parts))
    entry={"Bridge":"Exact Fragments Cost", "Tiers":"Bounds", "ThreeSort":"Primitive",
           "YCompare":"FirstBand", "RealGap":"Common", "Joint":"Low Anchors",
           "Refutation":"Obstruction Block", "Capacity":"Bound", "IBLPHistory":"Lower",
           "JointNext":"First Window", "GapNext":"WeakExact", "ZThree":"BaseSpectrum",
           "YNext":"TwoAnchors"}
    required={t+"."+m for t in tracks for m in entry.get(t,"").split()}
    if not required.issubset(graph):
        raise SystemExit("Missing main modules "+str(sorted(required-graph.keys())))
    return graph,files

def output(args,cwd,env=None):
    return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()

def run(args,cwd,env,strict=False):
    p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,text=True)
    if p.returncode or re.search("sorryAx|declaration uses .sorry.|error:",p.stdout) or (
            strict and "warning:" in p.stdout):
        raise SystemExit("Failed: "+str(args)+"\n"+p.stdout)
    return p.stdout

def main():
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--pto",type=Path,help="built WO-PTO-Lean checkout")
    opts.add_argument("--iblp",type=Path,help="pinned IBLP030.lean")
    opts.add_argument("--env",action="store_true",help="caller supplies Lean and LEAN_PATH")
    opts.add_argument("--with-upstream",action="store_true",help="also replay IBLP030 and imported WO-PTO-Lean modules")
    opts.add_argument("--jobs",type=int,default=2)
    opts.add_argument("--track",choices=TRACKS,action="append",help="can be repeated, default all")
    opts.add_argument("--module",action="append",default=[],help="only this endpoint and dependencies, repeatable")
    opts.add_argument("--list",action="store_true")
    args=opts.parse_args()
    graph,files=local_graph(args.track or ([] if args.module else TRACKS), args.module)
    modules=list(TopologicalSorter(graph).static_order())
    if args.list:
        for m in modules:
            print(m,files[m])
        return
    if not args.iblp or not args.pto or args.jobs < 1:
        opts.error("supply --pto, --iblp and a positive job count")
    pto=args.pto.resolve()
    iblp=args.iblp.resolve()
    print("WO-PTO-Lean",PTO_REV)
    check(pto_hash(pto),PTO_SRC,"WO-PTO-Lean sources")
    check(digest(pto/"lake-manifest.json"),MANIFEST,"lake-manifest")
    if (pto/".git").exists() and output(["git","rev-parse","HEAD"],pto)!=PTO_REV:
        raise SystemExit("Please use exactly the WO-PTO-Lean revision printed above")
    print("laver-table-results",IBLP_REV)
    check(digest(iblp),IBLP_SHA,"IBLP030")
    for m,script in (("YNext.Extended","y-next/extend.py"),
                     ("YNext.PaidWork","y-next/priced.py"),
                     ("PanelStair.Numerical","main-next/survey.py")):
        if m in modules:
            subprocess.run([sys.executable,"-B",str(BASE.parent/script),"--check",
                            str(iblp),str(files[m])],check=True)
    if "YNext.TicketRowLedger" in modules:
        subprocess.run([sys.executable,"-B",str(BASE.parent/"y-next/tickets.py"),
                        str(pto),"--check","--output",str(BASE/"YNext")],check=True)
    selected=sha256()
    for m in sorted(modules):
        selected.update(m.encode()+b"\0"+sha256(files[m].read_bytes()).digest())
    print("Local source digest",selected.hexdigest(),flush=True)
    env=os.environ.copy()
    if not args.env:
        for var in ("LEAN_PATH","PATH"):
            env[var]=output(["lake","env","printenv",var],pto)
    lean=shutil.which("lean",path=env["PATH"])
    if not lean:
        raise SystemExit("No Lean compiler on PATH")
    version=output([lean,"--version"],pto)
    if "version 4.33.1," not in version:
        raise SystemExit("Expected Lean 4.33.1, found "+version)
    print(version,flush=True)
    sysroot=Path(output([lean,"--print-prefix"],pto))
    lean=str(sysroot/"bin"/"lean")
    env["PATH"]=str(sysroot/"bin")+os.pathsep+env["PATH"]
    libs=[str((pto/d).resolve()) for d in env["LEAN_PATH"].split(os.pathsep) if d]
    t0=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="iblp-roadmap-") as temp:
        root=Path(temp)
        env["LEAN_PATH"]=os.pathsep.join([temp]+libs)
        shutil.copyfile(iblp,root/"IBLP030.lean")
        for m in modules:
            f=root.joinpath(*m.split(".")).with_suffix(".lean")
            f.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(files[m],f)
        print("Building IBLP030", flush=True)
        print(run([lean,"-j2","-M8000","-o","IBLP030.olean","IBLP030.lean"],root,env),end="",flush=True)
        def build(m):
            f=Path(*m.split(".")).with_suffix(".lean")
            log=run([lean,"-j2","-DautoImplicit=false","-o",str(f.with_suffix(".olean")),str(f)],root,env,True)
            return (m,log)
        sort=TopologicalSorter(graph)
        sort.prepare()
        done_count=0
        pending={}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while sort.is_active():
                for m in sort.get_ready():
                    pending[pool.submit(build,m)]=m
                done,_=wait(pending,return_when=FIRST_COMPLETED)
                for task in done:
                    del pending[task]
                    m,log=task.result()
                    sort.done(m)
                    done_count+=1
                    print(f"[{done_count}/{len(modules)}] {m}",flush=True)
                    if m.partition(".")[0] in TRACKS:
                        print(log,end="",flush=True)
        for m in modules:
            f=root.joinpath(*m.split(".")).with_suffix(".lean")
            if digest(f)!=digest(files[m]):
                raise SystemExit("Source changed during build: "+m)
        if set(local_graph(args.track or ([] if args.module else TRACKS), args.module)[0])!=set(modules):
            raise SystemExit("Module list changed during build")
        for track in TRACKS:
            count=sum(k.startswith(track+".") for k in modules)
            if count:
                print(track,count,flush=True)
        for options in ([[],["--local","IBLP030"]] if args.with_upstream else [[]]):
            log=run([lean,"--run",str(pto/"Replay.lean"),*options,*modules],root,env)
            print(log,end="",flush=True)
            if "joint kernel replay complete" not in log:
                raise SystemExit("Kernel replay incomplete")
    print(f"All requested checks passed in {time.monotonic()-t0:.1f} s",flush=True)

if __name__=="__main__":
    main()
