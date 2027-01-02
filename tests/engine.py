"""Cross-check complete compiled functions, including guards and stack slots."""
import json
import random
import struct
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from unicorn import Uc, UC_ARCH_X86, UC_MODE_32, UC_HOOK_CODE
from unicorn import x86_const as xc

REGS = [getattr(xc, "UC_X86_REG_E"+r) for r in ("AX","CX","DX","BX","SP","BP","SI","DI")]
FIX = [("conditional","save",0x1000),("fill","fill",0x1000),("pair","pair",0x1004)]
rng = random.Random(919)
rows, expected = [], []


def reference(i, v, code, entry):
    cpu = Uc(UC_ARCH_X86, UC_MODE_32)
    cpu.mem_map(0x1000, 0x3000)
    cpu.mem_write(0x1000, code)
    cpu.mem_write(0x2000, b"\xa5"*4096)
    cpu.mem_write(0x2400, struct.pack("<I",0x3000))
    cpu.reg_write(xc.UC_X86_REG_ESP,0x2400)
    cpu.reg_write(xc.UC_X86_REG_ECX,v if i == 2 else 0x2100)
    cpu.reg_write(xc.UC_X86_REG_EDX,v)
    trace = []
    cpu.hook_add(UC_HOOK_CODE,lambda u,a,n,_: trace.append(a))
    cpu.emu_start(entry,0x3000,count=200)
    assert cpu.reg_read(xc.UC_X86_REG_EIP) == 0x3000
    read = lambda a: int.from_bytes(cpu.mem_read(a,4),"little")
    return ([0x3000,len(trace)]+[cpu.reg_read(r) for r in REGS]+[read(0x23fc)]+
            [read(0x20fc+4*k) for k in range(34)])


def cli(*args, ok=True):
    p = sp.run([sys.executable,"tools/ax86.py",*args],capture_output=True,text=True)
    assert (p.returncode == 0) == ok, (args,p.stderr,p.stdout)
    return json.loads(p.stdout) if p.stdout else None


def build(tmp, folder, name, entry):
    root = Path("tests")/folder
    obj, elf, raw = (tmp/(name+ext) for ext in (".o",".elf",".bin"))
    opts = ["-fomit-frame-pointer","-mpreferred-stack-boundary=2"] if name == "pair" else []
    sp.run(["gcc","-m32","-Os","-fno-asynchronous-unwind-tables","-fno-pie",*opts,
            "-c",root/(name+".c"),"-o",obj],check=True)
    sp.run(["ld","-m","elf_i386","-Ttext","0x1000","-e",hex(entry),"-o",elf,obj],check=True)
    sp.run(["objcopy","-O","binary","-j",".text",elf,raw],check=True)
    assert raw.read_bytes() == (root/(name+".bin")).read_bytes(), "compiler emitted different bytes"
    return elf,raw


with tempfile.TemporaryDirectory() as d:
    tmp = Path(d)
    for i,(folder,name,entry) in enumerate(FIX):
        elf, raw = build(tmp,folder,name,entry)
        code = raw.read_bytes()
        values = list(range(33)) if i == 1 else [0,1,2,0xffffffff,0xfffffffe,0x80000000]+[
            rng.getrandbits(32) for _ in range(64)]
        for v in values:
            rows.append(f"{i} {v}")
            expected.append(reference(i,v,code,entry))
        assert cli("inspect",elf)["entry"] == entry
        plan = cli("cfg",elf,ok=i!=2)
        if i == 2:
            assert plan["unresolved"] == [{"pc":entry,"reason":"call contract required","target":4096}]
        else:
            assert len(plan["instructions"]) == (4 if i == 0 else 6)
            assert len(plan["block_starts"]) == 3
    for name, mode, offset, changed in [("fill","loop",7,0x51),("pair","inline",2,2)]:
        args = ["--mode",mode,"--spec",f"tests/{name}/Spec.lean.in"]
        output = tmp/(name+"Proof.lean")
        report = cli("verify",tmp/(name+".elf"),*args,"--output",output)
        assert len(report["instructions"]) == (6 if name == "fill" else 5)
        cli("check",output)
        raw = bytearray((tmp/(name+".bin")).read_bytes())
        entry = "0x1000" if name == "fill" else "0x1004"
        for mutation in [False,True]:
            if mutation:
                raw[offset] = changed
            (tmp/"candidate").write_bytes(raw)
            rejected = tmp/"Rejected.lean"
            cli("verify",tmp/"candidate",*args,"--function",entry,
                "--fuel","6" if mutation else "1","--output",rejected,ok=False)
            assert not rejected.exists()
    print("Loop and inline proof replay passed. Rejected shallow plans and mutated SIB/LEA")
    # Exercise the same block proof without distributing the PE image.
    inv = tmp/"inverse.bin"
    data = bytes.fromhex("de f1 d9 5c 24 10 d9 44 24 10")
    inv.write_bytes(data)
    args = ["--base","0x46a7f1","--stop-at","0x46a7fb","--spec","tests/Inverse.lean.in"]
    block = cli("verify",inv,*args,"--output",tmp/"Inverse.lean")
    assert [r["length"] for r in block["instructions"]] == [2,4,4]
    cli("check",tmp/"Inverse.lean","--image",inv)
    cli("cfg",inv,"--base","0x46a7f1","--stop-at","0x46a7fa",ok=False)
    inv.write_bytes(data[:-1]+b"\x14")
    cli("check",tmp/"Inverse.lean","--image",inv,ok=False)
    cli("verify",inv,*args,"--output",tmp/"WrongReload.lean",ok=False)
    print("Inverse block replay passed. Rejected split instruction and altered reload")
    verify = ["--spec","tests/conditional/Spec.lean.in","--output",tmp/"Verified.lean"]
    (tmp/"empty").write_text("  ")
    cli("verify",tmp/"save.elf","--spec",tmp/"empty","--output",tmp/"Empty.lean",ok=False)
    assert not (tmp/"Empty.lean").exists()
    cli("verify",tmp/"save.elf",*verify)
    cli("check",tmp/"Verified.lean")
    cli("certify",tmp/"fill.bin","--output",tmp/"Fill.lean")
    bad = tmp/"bad"
    bad.write_bytes(bytes.fromhex("85d274028911c2"))
    assert cli("cfg",bad,ok=False)["unresolved"]
    bad.write_bytes(bytes.fromhex("85d275028911c3"))
    cli("verify",bad,*verify[:-1],tmp/"Mismatch.lean",ok=False)
    assert not (tmp/"Mismatch.lean").exists()
    bad.write_bytes(b"MZ")
    cli("inspect",bad,ok=False)
    bad.write_bytes(b"\x7fELF\x02")
    cli("inspect",bad,ok=False)
    assert cli("cfg",tmp/"fill.bin","--limit","2",ok=False)["unresolved"]
    print("Recompiled three fixtures; loader, CFG, certificate and rejection tests passed")

p = sp.run(["lake","env","lean","--run","tests/Engine.lean"],input="\n".join(rows)+"\n",
           capture_output=True,text=True,check=True)
for case,line,ref in zip(rows,p.stdout.splitlines(),expected,strict=True):
    assert list(map(int,line.split())) == ref, (case,line,ref)
print(f"{len(rows)} whole-function Unicorn cases passed")
