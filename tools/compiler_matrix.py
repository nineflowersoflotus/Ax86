"""Run from the Ax86 root after lake build. Requires gcc -m32 and GNU binutils.
Outputs JSON on stdout. Use --strict to exit with failure if any row is unverified.
Only run with trusted repository Lean templates.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time

def run(*args):
    return sp.check_output(args, text=True).strip()

def digest(data):
    return hashlib.sha256(data).hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--strict", action="store_true")
args = parser.parse_args()

cases = [
    ("conditional", "save", "plain", "save_if_nonzero"),
    ("fill", "fill", "loop", "fill"),
    ("pair", "pair", "inline", "plus_two"),
]
rows = []
for folder, name, mode, entry in cases:
    root = Path("tests") / folder
    for opt in ("-Os", "-O1", "-O2"):
        with tempfile.TemporaryDirectory() as tmp:
            obj, elf, raw, proof = [Path(tmp)/("Test."+s) for s in ("o","elf","bin","lean")]
            flags = ["-m32", opt, "-fno-asynchronous-unwind-tables", "-fno-pie"]
            if name == "pair":
                flags.extend(["-fomit-frame-pointer","-mpreferred-stack-boundary=2"])
            run("gcc", *flags, "-c", root/(name+".c"), "-o", obj)
            run("ld","-m","elf_i386","-Ttext","0x1000","-e",entry,"-o",elf,obj)
            run("objcopy","-O","binary","-j",".text",elf,raw)
            start = time.monotonic()
            proc = sp.run([sys.executable,"tools/ax86.py","verify",elf,"--mode",mode,
                "--spec",root/"Spec.lean.in","--output",proof],capture_output=True,text=True)
            seconds = round(time.monotonic()-start,3)
            report = json.loads(proc.stdout)
            gaps = report["unresolved"]
            status = ("verified" if proc.returncode == 0 and proof.exists()
                      else "incomplete_cfg" if gaps else "verification_failed")
            certificate = proof.read_text() if proof.exists() else ""
            rows.append(dict(name=name,flags=flags,entry=hex(report["function"]),
                certificate_bytes=len(certificate.encode()),
                encoding_sequences=certificate.count("theorem decodeLayout"),
                elf_sha256=digest(elf.read_bytes()),text_hex=raw.read_bytes().hex(),
                status=status,seconds=seconds,unresolved=gaps,
                diagnostics=proc.stderr.replace(tmp,"<build>"),report=report))
print(json.dumps(dict(gcc=run("gcc","-dumpfullversion"),ld=run("ld","--version").splitlines()[0],
    lean=run("lake","env","lean","--version"),rows=rows),indent=2))
if args.strict and any(row["status"] != "verified" for row in rows):
    sys.exit(1)
