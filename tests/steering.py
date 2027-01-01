"""Compare exact byte-fragment execution against native x87 for finite normals."""
import random
import subprocess
import tempfile
from pathlib import Path
import struct

def bits(x):
    # Generate test inputs only; arithmetic oracle is native x87.
    return struct.unpack("<I", struct.pack("<f", x))[0]

rng = random.Random(0x613922)
vectors = [(bits(x), bits(y), bits(f))
           for x in (0.25, -0.25, 0.5, -0.5)
           for y in (0.5, -0.5) for f in (0.5, 0.875)]
vectors += [(bits(x),bits(y),bits(f)) for x in (1.0,-1.0)
            for y in (2**-30,-2**-30) for f in (0.5,1.0-2**-24)]
vectors += [(bits(rng.uniform(-1, 1)), bits(rng.uniform(-1, 1)), bits(rng.uniform(0, 0.95)))
            for _ in range(32)]
rows = [f"{127+pc*256+rc*1024} {y>>31} {x} {y} {f}"
        for pc in (0,2,3) for rc in range(4) for x,y,f in vectors]
data = "\n".join(rows)+"\n"
with tempfile.TemporaryDirectory() as d:
    exe = Path(d)/"steering_ref"
    subprocess.run(["gcc","-O2","-Wall","-Werror","tests/steering_reference.c","-o",exe],check=True)
    want = subprocess.check_output([exe],input=data,text=True).splitlines()
got = subprocess.check_output(["lake","env","lean","--run","tests/Steering.lean"],input=data,text=True).splitlines()
for row,a,b in zip(rows,want,got,strict=True):
    if a != b:
        raise AssertionError(f"{row}: native {a}, model {b}")
print(f"{len(rows)} steering x87 cases passed")
