#!/usr/bin/env python3
"""Untrusted IA-32 image reader and certificate proposer. Run from the repo root."""
import argparse
from countdown import natural_loops, synthesize, call_summary, encoding_proofs
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

MASK = 2**32 - 1


def require(ok, why):
    if not ok:
        raise ValueError(why)


def inspect(data, base, fmt="auto"):
    def get(layout, offset):
        return struct.unpack_from("<" + layout, data, offset)

    if fmt == "auto":
        fmt = "pe" if data[:2] == b"MZ" else "elf" if data[:4] == b"\x7fELF" else "raw"
    regions = []

    def add(va, start, size, mem, flags):
        require(0 <= va <= MASK and va + mem <= MASK + 1, "address overflow")
        require(size <= mem and start + size <= len(data), "invalid file-backed extent")
        if not mem:
            return
        for r in regions:
            require(va >= r["va"] + r["mem"] or r["va"] >= va + mem, "overlapping mappings")
        regions.append(dict(va=va, offset=start, size=size, mem=mem, flags=flags))

    if fmt == "raw":
        entry = base
        add(base, 0, len(data), len(data), "rx")
    elif fmt == "pe":
        pe, = get("I", 60)
        magic, machine, count, opt = get("4sHH12xH", pe)
        require(data[:2] == b"MZ" and magic == b"PE\0\0" and machine == 332 and
                opt >= 64 and get("H", pe+24)[0] == 267, "expected i386 PE32")
        start, base = get("I8xI", pe+40)
        entry = base + start
        for i in range(count):
            vsize, rva, raw, off, flags = get("IIII12xI", pe+24+opt+40*i+8)
            add(base+rva, off, min(raw, vsize or raw), vsize or raw,
                "".join(c for c, k in zip("rwx", (30, 31, 29)) if flags & 1 << k))
    else:
        require(data[:7] == b"\x7fELF\x01\x01\x01", "expected little-endian ELF32")
        kind, arch, version, entry, ph = get("HHIII", 16)
        stride, count = get("HH", 42)
        require(kind == 2 and arch == 3 and version == 1 and stride >= 32, "expected i386 ET_EXEC")
        for i in range(count):
            tag, off, va, _, size, mem, flags = get("7I", ph+i*stride)
            if tag == 1:
                add(va, off, size, mem, "".join(c for c, k in zip("rwx", (4, 2, 1)) if flags & k))
        base = min(r["va"] for r in regions)
    require(regions and entry <= MASK, "empty or invalid image")
    return dict(sha256=hashlib.sha256(data).hexdigest(), mode="IA-32", format=fmt,
                base=base, entry=entry, mappings=regions)


def window(data, image, pc):
    for r in image["mappings"]:
        i = pc - r["va"]
        if 0 <= i < r["size"] and "x" in r["flags"]:
            start = r["offset"] + i
            return data[start:start+min(15, r["size"]-i)]
    return b""


def discover(data, image, entry, limit, single, inline=False, stop=None):
    nodes, issues, pending = {}, [], [entry]
    with subprocess.Popen(["lake", "env", "lean", "--run", "tools/Inspect.lean"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        try:
            while pending:
                pc = pending.pop()
                if pc == stop or pc in nodes:
                    continue
                if len(nodes) >= limit:
                    issues.append(dict(pc=pc, reason="instruction limit"))
                    break
                buf = window(data, image, pc)
                if not buf:
                    issues.append(dict(pc=pc, reason="outside executable file bytes"))
                    continue
                print(*buf, file=proc.stdin, flush=True)
                p = json.loads(proc.stdout.readline())
                if "error" in p:
                    issues.append(dict(pc=pc, reason=p["error"]))
                    continue
                n = p["length"]
                require(0 < n <= len(buf), "invalid packet length")
                fall = (pc + n) & MASK
                target = (fall + p["delta"]) & MASK
                edges = dict(next=[fall], jump=[target], branch=[fall, target],
                             call=[], **{"return": []})[p["kind"]]
                if p["kind"] == "call" and inline:
                    edges = [target, fall]  # callee and return continuation
                elif p["kind"] == "call":
                    issues.append(dict(pc=pc, reason="call contract required", target=target))
                nodes[pc] = dict(pc=pc, hex=buf[:n].hex(), edges=edges, **p)
                if not single:
                    pending.extend(reversed(edges))
        finally:
            proc.stdin.close()
        require(proc.wait() == 0, "Lean decoder failed")
    starts = {entry}
    for i in nodes.values():
        if i["kind"] in ("jump", "branch", "call"):
            starts.update(i["edges"])
    report = dict(image=image, function=entry, instructions=list(nodes.values()),
                  block_starts=sorted(starts.intersection(nodes)), unresolved=issues)
    if not single:
        report["natural_loops"] = natural_loops(nodes,entry)
    if stop is not None:
        report["stop"] = stop
        require(any(stop in i["edges"] for i in nodes.values()), "stop is not a discovered successor")
    return report


def proof_text(report, fuel, spec, mode):
    require(not report["unresolved"], "incomplete CFG; inspect cfg output")
    lines = ["import Ax86.Verification.Certificate", "import Ax86.Verification.EncodingSequence"]
    if spec:
        lines += [s for s in spec.splitlines() if s.startswith("import ")]
    lines += ["namespace Ax86.Generated", "open VC",
              "-- External SHA-256: " + report["image"]["sha256"],
              "private def packetOf (bs : List Word8) : Packet :=",
              "  match decodePacket bs with",
              "  | .ok (p,_) => p",
              "  | .error _ => ⟨.ret 0,1⟩ -- unreachable in a certified site"]
    if mode != "plain":
        lines.insert(0,"import Ax86.Verification.Structured")
    names = []
    for i in report["instructions"]:
        name = "site" + str(i["pc"])
        names.append(name)
        bs = list(bytes.fromhex(i["hex"]))
        lines.append(f"def {name} : Site := ⟨{i['pc']},{bs},packetOf {bs},by ax86_decode,by decide⟩")
    lines += encoding_proofs(report["instructions"])
    lines += [f"def graph : Graph := fun pc => [{','.join(names)}].find? (fun s => s.pc == pc)",
              f"def plan := unfoldCFG graph {fuel} {report['function']}"]
    if mode != "plain":
        cut = f"(some {report['function']})" if mode == "loop" else "none"
        if mode == "block":
            cut = f"(some {report['stop']})"
        lines[-1] = f"def plan := expand graph {cut} {fuel} {report['function']}"
    if spec and "-- ax86: " in spec:
        lines += [f"def sites : List Site := [{','.join(names)}]",
                  f"def entry : Address := {report['function']}"]
        for j, name in enumerate(names):
            witness = ".head _"
            for _ in range(j):
                witness = f".tail _ ({witness})"
            lines.append(f"theorem member{name[4:]} : {name} ∈ sites := {witness}")
        lines += [s for s in spec.splitlines() if not s.startswith("import ")]
        if "-- ax86: descending" in spec and mode == "loop":
            lines += synthesize(report,fuel)
        elif "-- ax86: plus-two" in spec and mode == "inline":
            lines += call_summary(report,fuel)
        else:
            raise ValueError("unsupported proof strategy or mode")
        lines += ["theorem binary (s : State) (h : Pre s) :",
                  "    ∃ n t, runFuel n s = .ok t ∧ Post s t := (verified s h).run",
                  "#print axioms binary", "end Ax86.Generated"]
        return "\n".join(lines)+"\n"
    if spec:
        lines += [s for s in spec.splitlines() if not s.startswith("import ")]
        lines.append("theorem verified (s : State) (h : Pre s) : Total (Post s) s :=")
        if mode == "loop":
            lines.append("  (discharge s h : LoopProof plan (Post s) s).total")
        else:
            lines.append("  sound (discharge s h : generate plan (Post s) s)")
        lines += ["theorem binary (s : State) (h : Pre s) :",
                  "    ∃ n t, runFuel n s = .ok t ∧ Post s t := (verified s h).run"]
        if mode != "loop":
            lines += ["theorem trace (s : State) (h : Pre s) :",
                      "    ∃ sites t, Follows plan (fun _ => none) s sites t ∧",
                      "      Expr.eval s (summary (sites.map Site.packet)) = .ok t ∧",
                      "      runFuel sites.length s = .ok t ∧ Post s t := certified_run (discharge s h)",
                      "#print axioms trace"]
        lines.append("#print axioms binary")
    lines.append("end Ax86.Generated")
    return "\n".join(lines) + "\n"


def emit(report, fuel, spec, mode="plain"):
    proof = proof_text(report,fuel,spec,mode)
    img = report["image"]
    names = ",".join("site"+str(i["pc"]) for i in report["instructions"])
    return "import Ax86.Binary.Image\n" + proof + f"""
namespace Ax86.Generated
def fileSites : List VC.Site := [{names}]
theorem file_fetch {{b l}} {{m : Memory}} (ok : Image.accepts b l fileSites = true)
    (loaded : ∀ a w, Image.code b l a = some w → m a = some w)
    {{i : VC.Site}} (hi : i ∈ fileSites) : fetch m i.pc = .ok i.packet :=
  Image.fetch_file ok loaded hi
end Ax86.Generated

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one image path")
  Ax86.Image.checkFile file "{img['format']}" {img['base']} {img['entry']} Ax86.Generated.fileSites
"""


def check(path, image=None):
    args = ["lake","env","lean"]
    args += ["--run",str(path),str(image)] if image else [str(path)]
    p = subprocess.run(args, capture_output=True, text=True)
    print(p.stdout, file=sys.stderr)
    print(p.stderr, file=sys.stderr)
    require(p.returncode == 0 and "sorry" not in p.stdout+p.stderr, "Lean check failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["inspect", "decode", "cfg", "certify", "verify", "check"])
    parser.add_argument("file", type=Path)
    parser.add_argument("--format", choices=["auto", "raw", "elf", "pe"], default="auto")
    parser.add_argument("--base", type=lambda x: int(x, 0), default=0x1000)
    parser.add_argument("--address", "--function", type=lambda x: int(x, 0))
    parser.add_argument("--limit", type=int, default=256)
    parser.add_argument("--mode", choices=["plain","inline","loop"],default="plain",
                        help="inline direct callees, or cut back edges to the entry for a LoopProof")
    parser.add_argument("--stop-at",type=lambda x: int(x,0),
                        help="cut a direct block at this exclusive successor address")
    parser.add_argument("--fuel", type=int)
    parser.add_argument("--image",type=Path,help="replay generated file-backed site checks")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--spec", type=Path, help="trusted Lean source with Pre, Post and discharge")
    a = parser.parse_args()
    if a.command == "check":
        return check(a.file,a.image)
    data = a.file.read_bytes()
    image = inspect(data, a.base, a.format)
    if a.command == "inspect":
        print(json.dumps(image, indent=2))
        return
    entry = image["entry"] if a.address is None else a.address
    require(0 <= entry <= MASK and a.limit > 0, "bad address or limit")
    if a.stop_at is not None:
        require(a.mode == "plain" and a.command in ("cfg","verify","certify")
                and 0 <= a.stop_at <= MASK and a.stop_at != entry, "invalid stop or incompatible mode")
        a.mode = "block"
    report = discover(data, image, entry, a.limit, a.command == "decode",
                      a.mode in ("inline","loop"), a.stop_at)
    print(json.dumps(report, indent=2), flush=True)
    if a.command in ("certify", "verify"):
        require(a.output and not a.output.exists(), "supply a fresh --output path")
        require(a.command != "verify" or a.spec, "supply --spec")
        fuel = a.fuel if a.fuel is not None else len(report["instructions"])
        require(fuel > 0, "invalid fuel")
        spec = a.spec.read_text() if a.command == "verify" else None
        require(spec is None or spec.strip(), "empty specification")
        code = emit(report, fuel, spec, a.mode)
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)/"Verification.lean"
            tmp.write_text(code)
            check(tmp,a.file)
        with a.output.open("x") as out:
            out.write(code)
    elif report["unresolved"]:
        sys.exit(2)


if __name__ == "__main__":
    try:
        main()
    except (OSError, struct.error, ValueError) as exc:
        sys.exit(str(exc))
