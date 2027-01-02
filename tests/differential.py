"""Run after lake build, from the root, with unicorn==2.1.4 installed."""
import random
import subprocess
from unicorn import Uc, UC_ARCH_X86, UC_MODE_32
from unicorn import x86_const as x

REGS = [getattr(x, "UC_X86_REG_E" + name) for name in
        ("AX", "CX", "DX", "BX", "SP", "BP", "SI", "DI")]
BITS = (0, 2, 4, 6, 7, 11)
rng = random.Random(86)
cpu = Uc(UC_ARCH_X86, UC_MODE_32)
cpu.mem_map(0, 0x4000)
rows, expected = [], []


def check(code, logical=False, eax=None, flags=None, stack=False, fuel=1):
    regs = [rng.getrandbits(32) for _ in REGS]
    words = [rng.getrandbits(32), 0x1100]
    cpu.mem_write(0x2000, b"".join(x.to_bytes(4, "little") for x in words))
    if stack:
        regs[4] = 0x2004
        regs[5] = 0x2000
    if eax is not None:
        regs[0] = eax
    if flags is None:
        flags = sum(rng.getrandbits(1) << i for i in BITS)
    for reg, value in zip(REGS, regs):
        cpu.reg_write(reg, value)
    cpu.reg_write(x.UC_X86_REG_EFLAGS, flags | 2)
    cpu.mem_write(4096, bytes(code))
    cpu.ctl_remove_cache(4096, 4112)
    cpu.emu_start(4096, 4112, count=fuel)
    f = cpu.reg_read(x.UC_X86_REG_EFLAGS)
    result = [cpu.reg_read(reg) for reg in REGS + [x.UC_X86_REG_EIP]]
    # Ax86 must mark AF undefined even if the reference selects a value.
    result.extend(2 if logical and i == 4 else (f >> i) & 1 for i in BITS)
    result.extend(int.from_bytes(cpu.mem_read(a, 4), "little") for a in (0x2000, 0x2004))
    rows.append(" ".join(map(str, regs + [flags, fuel] + words + code)))
    expected.append(result)


for group in (0, 1, 4, 5, 6, 7):
    for a in (0, 1, 15, 16, 0x7fffffff, 0x80000000, 0xffffffff):
        for b in (0, 1, 15, 127, 128, 255):
            check([0x83, 192 + 8 * group, b], group in (1, 4, 6), a)
    for modrm in range(192, 256):
        for direction in (1, 3):
            check([group * 8 + direction, modrm], group in (1, 4, 6))
for b in range(192, 256):
    for op in (0x30, 0x32):
        check([op, b], True)
    for op in (0xb6, 0xbe):
        check([15, op, b])
for r in range(8):
    for op in (0x40, 0x48):
        check([op + r])
    for ext in (2, 3):
        check([0xf7, 192 + ext * 8 + r])
    check([0xb0 + r, 0xab])
    check([0x85, 192 + r], True)
for cc in range(16):
    for mask in range(32):
        flags = sum(((mask >> j) & 1) << i for j, i in enumerate((0, 2, 6, 7, 11)))
        check([112 + cc, 0xfc], flags=flags)
for mode in range(3):
    for rm in range(8):
        for sib in (range(256) if rm == 4 else [None]):
            base = rm if sib is None else sib % 8
            disp = [252] if mode == 1 else (
                [1, 2, 3, 0x80] if mode == 2 or base == 5 else [])
            check([0x8d, mode * 64 + rm] + ([] if sib is None else [sib]) + disp)

for r in range(8):
    for op in (0x50, 0x58):
        check([op + r], stack=True)
    for op in (0x89, 0x8b):
        check([op, 0x44 + r * 8, 0x24, 0xfc], stack=True)
for code in ([0xc3], [0xc2, 12, 0], [0xc9], [0xe8, 0xfb, 0xff, 0xff, 0xff]):
    check(code, stack=True)
for value in (0, 1, 0x12345678, 0xffffffff):
    check([0x32, 0xc0, 0xc3], True, value, stack=True, fuel=2)
for cc in range(16):
    for flags in (0, 0x8c5):
        check([0x0f, 128 + cc, 0xf0, 0xff, 0xff, 0xff], flags=flags)

# CMP r/m32, sign-extended imm8 and imm32, with and without SIB.
for value in (0,1,0x7f,0x80,0xff):
    check([0x83,0x3d,0,0x20,0,0,value])
    check([0x83,0x7c,0x24,0xfc,value],stack=True)
for value in (0,1,0x7fffffff,0x80000000,0xffffffff):
    check([0x81,0x3d,0,0x20,0,0,*value.to_bytes(4,"little")])
for sib in range(256):
    check([0x2e,0x8d,0xb4,sib,0,0,0,0])
out = subprocess.run(["lake", "env", "lean", "--run", "tests/Differential.lean"],
                     input="\n".join(rows) + "\n", text=True, stdout=subprocess.PIPE, check=True)
lines = out.stdout.splitlines()
if len(lines) != len(rows):
    raise RuntimeError(f"expected {len(rows)} outputs, received {len(lines)}")
for row, want, line in zip(rows, expected, lines):
    if list(map(int, line.split())) != want:
        raise RuntimeError(f"input {row}, reference {want}, Ax86 {line}")
print(f"{len(rows)} differential cases passed")
