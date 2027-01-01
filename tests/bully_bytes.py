"""Verify Lean byte fixtures against a PE32 file without running it.
Usage: python3 tests/bully_bytes.py [path/to/Bully.exe]
With no image, compare Lean definitions to the recorded extraction.
"""
import hashlib
import json
import struct
import subprocess
import sys
from pathlib import Path

velocity = "--velocity" in sys.argv
if velocity:
    sys.argv.remove("--velocity")
fixture = json.loads(Path("tests/fixtures/velocity.json" if velocity else "tests/fixtures/bully_steering.json").read_text())
rows = {r["name"]: bytes.fromhex(r["hex"]) for r in fixture["ranges"]}
out = subprocess.check_output(
    ["lake", "env", "lean", "--run", "tests/Velocity.lean" if velocity else "tests/Steering.lean", "fixture"], text=True)
actual = {}
for line in out.splitlines():
    name, *values = line.split()
    actual[name] = bytes(map(int, values))
assert actual == rows, "Lean bytes differ from fixture"
print(f"{len(rows)} Lean byte ranges match fixture ({sum(map(len, rows.values()))} bytes)")
if len(sys.argv) == 1:
    sys.exit(0)
if len(sys.argv) != 2:
    raise SystemExit(__doc__)
data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == fixture["sha256"], "unexpected executable identity"
def u16(p): return struct.unpack_from("<H", data, p)[0]
def u32(p): return struct.unpack_from("<I", data, p)[0]
assert data[:2] == b"MZ"
pe = u32(0x3c)
assert data[pe:pe+4] == b"PE\0\0" and u16(pe+4) == 0x14c
opt = pe+24
assert u16(opt) == 0x10b and u32(opt+28) == fixture["image_base"]
sections = opt + u16(pe+20)
def extract(va, size):
    rva = va - fixture["image_base"]
    for i in range(u16(pe+6)):
        p = sections+i*40
        virtual_size, start, raw_size, raw = struct.unpack_from("<IIII", data, p+8)
        if start <= rva and rva+size <= start+min(virtual_size,raw_size):
            off = raw + rva-start
            assert off+size <= len(data)
            return data[off:off+size]
    raise ValueError(f"range {va:#x} is not file-backed")
for r in fixture["ranges"]:
    assert extract(r["va"],len(rows[r["name"]])) == rows[r["name"]], r["name"]
print("SHA-256 and all instruction/constant ranges verified against PE32 image")
