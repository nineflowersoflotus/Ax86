"""From repository root, compare binary32 results, TOP, C1 and sticky flags."""
import random
from pathlib import Path
import subprocess
import tempfile

rng = random.Random(87)
pairs = [(0x3fc00000, 0x3f800001), (0x3f800000, 0x33800000),
         (0xbfc00000, 0x3f800001), (0, 0x80000000), (0x3f800000, 0x3f800000)]
def normal():
    return rng.randrange(2) << 31 | rng.randrange(100, 150) << 23 | rng.getrandbits(23)

pairs += [(normal(), normal()) for _ in range(32)]
rows = [f"{127 + pc*256 + rc*1024} {a} {b} {op}"
        for pc in (0, 2, 3) for rc in range(4)
        for a, b in pairs for op in (193, 201, 225, 233)]

rows += [f"{127 + pc*256 + rc*1024} {a} {b} {op}"
         for pc in (0,2,3) for rc in range(4) for a,b in pairs
         if a and b and b != 0x80000000 for op in (241,249,497,505)]
def run(cmd):
    return subprocess.check_output(cmd, text=True, input="\n".join(rows)+"\n").splitlines()

with tempfile.TemporaryDirectory() as folder:
    exe = Path(folder) / "reference"
    subprocess.run(["gcc", "-O2", "-Wall", "-Werror", "tests/x87_reference.c", "-o", exe], check=True)
    reference = run([exe])
actual = run(["lake", "env", "lean", "--run", "tests/X87.lean"])
for row, want, got in zip(rows, reference, actual, strict=True):
    if want != got:
        raise RuntimeError(f"{row}: expected {want}, got {got}")
print(f"{len(rows)} x87 cases passed")
