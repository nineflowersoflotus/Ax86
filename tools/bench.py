"""Linux benchmark. Run after lake build. Wall times include process startup."""
from pathlib import Path
import json
import os
import subprocess
import tempfile
import time
import ax86


def measured(cmd):
    start = time.perf_counter()
    proc = subprocess.Popen(cmd,stdout=subprocess.DEVNULL)
    _, status, r = os.wait4(proc.pid,0)
    proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise RuntimeError(cmd)
    return dict(seconds=round(time.perf_counter()-start,4),peak_kib=r.ru_maxrss)


def case(data, spec, tmp):
    start = time.perf_counter()
    image = ax86.inspect(data,4096,"raw")
    report = ax86.discover(data,image,4096,512,False)
    count = len(report["instructions"])
    code = ax86.emit(report,count,spec)
    tmp.write_text(code)
    elapsed = time.perf_counter()-start
    return dict(instructions=count,blocks=len(report["block_starts"]),
                paths=2 if spec else 1,site_certificates=count,
                functional_vcs=1 if spec else 0,source_bytes=len(code.encode()),
                generation_seconds=round(elapsed,4),lean_check=measured(["lake","env","lean",str(tmp)]))


with tempfile.TemporaryDirectory() as name:
    tmp = Path(name)/"Bench.lean"
    info = {"save":case(Path("tests/conditional/save.bin").read_bytes(),
                        Path("tests/conditional/Spec.lean.in").read_text(),tmp)}
    for n in (8,32,128):
        info[f"nop_{n}_ret"] = case(b"\x90"*n+b"\xc3",None,tmp)
    for mod in ("Fill","Conditional","CallPair"):
        info[mod+"_proof_check"] = measured(["lake","env","lean",f"Ax86/Examples/{mod}.lean"])
    print(json.dumps(info,indent=2))
