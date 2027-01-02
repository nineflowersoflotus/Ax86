"""Recheck the linked .text corpus without requiring a specific host compiler."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

rows = json.loads(Path("docs/11/matrix.json").read_text())["rows"]
specs = {"fill": ("fill", "loop"), "save": ("conditional", "plain"), "pair": ("pair", "inline")}
assert {(r["name"], r["flags"][1]) for r in rows} == {
    (name, opt) for name in specs for opt in ["-O1", "-O2", "-Os"]}
verified = set()
with tempfile.TemporaryDirectory() as temp:
    raw = Path(temp) / "linked.bin"
    for row in rows:
        key = (row["name"], row["entry"], row["text_hex"])
        if key in verified:
            continue
        folder, mode = specs[row["name"]]
        raw.write_bytes(bytes.fromhex(row["text_hex"]))
        proof = Path(temp) / f"Layout{len(verified)}.lean"
        args = [sys.executable, "tools/ax86.py", "verify", raw, "--mode", mode,
                "--format", "raw", "--base", "0x1000", "--function", row["entry"],
                "--spec", f"tests/{folder}/Spec.lean.in", "--output", proof]
        proc = subprocess.run(args, text=True, capture_output=True)
        if proc.returncode or not proof.is_file() or "theorem decodeLayout0" not in proof.read_text():
            raise RuntimeError((key, proc.stdout, proc.stderr))
        verified.add(key)
assert len(verified) == 7
print(f"Lean verified all {len(verified)} distinct linked layouts from {len(rows)} GCC builds")
