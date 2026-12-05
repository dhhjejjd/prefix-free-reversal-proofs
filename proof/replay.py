"""Source-only replay of binary prefix-free reversal theorems, Lean 4.33.1."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENTRIES = {"PrefixFreeReversal.maximum", "PrefixFreeReversal.rigidity",
           "PrefixFreeReversal.dfa_semantics", "AllParameters.exact",
           "FiniteMaximum.exact_range", "ExactUpper.exact_tail",
           "CycleTransfer.checked_enough", "GapBridge.exact_missing", "TopSixteen.spectrum"}
CHECKS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")

def run(args, env, cwd=ROOT):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"{args[-1]} failed with {p.returncode}\n{p.stdout}")
    return p.stdout

def manifest():
    listed = set()
    for line in (ROOT/"SHA256SUMS").read_text(encoding="utf8").splitlines():
        digest,name=line.split("  ",1)
        if name in listed or Path(name).name!=name or not re.fullmatch(r"[0-9a-f]{64}",digest):
            raise ValueError(f"invalid entry: {name}")
        listed.add(name)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError(f"source hash mismatch: {name}")
    if listed != {p.name for p in ROOT.iterdir() if p.is_file() and p.name!="SHA256SUMS"}:
        raise ValueError("manifest inventory mismatch")
    print("PASS source inventory and SHA-256", flush=True)

def main():
    manifest()
    env=os.environ.copy()
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SYSROOT",None)
    pin=(ROOT/"lean-toolchain").read_text().strip()
    if pin!="leanprover/lean4:v4.33.1" or "version 4.33.1," not in run(["lean","--version"],env):
        raise ValueError(f"expected {pin}")
    prefix=Path(run(["lean","--print-prefix"],env).strip().splitlines()[-1])
    suffix=".exe" if os.name=="nt" else ""
    lean=str(prefix/"bin"/("lean"+suffix))
    checker=str(prefix/"bin"/("leanchecker"+suffix))
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        cache=Path(tmp)
        regen=cache/"generated"
        regen.mkdir()
        print(run([sys.executable,str(ROOT/"build_certificates.py"),str(regen)],env).strip(),flush=True)
        generated={p.name for p in regen.glob("*.lean")}
        expected={p.name for p in ROOT.glob("CycleBook*.lean")}|{"AllParameters.lean"}
        if generated!=expected or any((regen/n).read_bytes()!=(ROOT/n).read_bytes() for n in expected):
            raise ValueError("regenerated certificate sources differ")
        print("PASS deterministic regeneration",flush=True)
        env["LEAN_PATH"]=str(cache)
        sources={p.stem:p.read_text(encoding="utf-8-sig") for p in ROOT.glob("*.lean")}
        deps={m:set(re.findall(r"^import (\w+)\s*$",s,re.M))-{"Std"} for m,s in sources.items()}
        for m,src in sources.items():
            if not deps[m]<=sources.keys():
                raise ValueError(f"missing imports for {m}")
            code=re.sub(r"/-.*?-/|--[^\n]*","",src,flags=re.S)
            if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b|skipKernelTC",code):
                raise ValueError(f"unexpected trust escape in {m}")
        def build(module):
            output=run([lean,"-o",str(cache/(module+".olean")),module+".lean"],env)
            reports={}
            for name,axioms in CHECKS.findall(output):
                used={s.strip() for s in axioms.split(",") if s.strip()}
                if used-ALLOWED:
                    raise ValueError(f"{name}: unexpected axioms {used-ALLOWED}")
                reports[name]=used
            wanted={module+"."+s for s in re.findall(r"^#print axioms (\w+)\s*$",sources[module],re.M)}
            if wanted!=reports.keys():
                raise ValueError(f"incomplete report for {module}: {wanted ^ reports.keys()}")
            return set(reports)
        done=set()
        pending=set(sources)
        running={}
        exports=set()
        workers=3
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or running:
                ready=sorted(m for m in pending if deps[m]<=done)
                for m in ready[:workers-len(running)]:
                    pending.remove(m)
                    running[pool.submit(build,m)]=m
                if not running:
                    raise ValueError("cyclic source imports")
                completed,_=wait(running,return_when=FIRST_COMPLETED)
                for job in completed:
                    m=running.pop(job)
                    exports.update(job.result())
                    done.add(m)
                    print(f"PASS {m}",flush=True)
        if not ENTRIES<=exports:
            raise ValueError(f"missing final statements: {ENTRIES-exports}")
        message=run([checker,"-v","PrefixFreeReversal","ExtremalStructure","AllParameters","GapBridge","TopSixteen"],env)
        for m in ["PrefixFreeReversal","ExtremalStructure","AllParameters","GapBridge","TopSixteen"]:
            if "replaying "+m not in message:
                raise ValueError(f"unconfirmed kernel replay: {m}")
        print(message.strip(),flush=True)
        print(f"PASS {len(done)} modules, {len(exports)} axiom reports, maximum and rigidity for every n >= 12, spectrum for n >= 19 and M <= 16")

if __name__=="__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))

