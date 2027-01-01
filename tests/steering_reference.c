// Reference of the two arithmetic paths using real x87 hardware.
// The raw register opcodes avoid AT&T reverse-subtraction mnemonic ambiguity.
#include <stdint.h>
#include <stdio.h>
int main(void) {
    unsigned short cw, sw;
    unsigned back;
    uint32_t x, y, f, out, tmp;
    const uint64_t forward = UINT64_C(0x3fe3333340000000);
    const uint64_t backward = UINT64_C(0x401a000000000000);
    while (scanf("%hu%u%u%u%u", &cw, &back, &x, &y, &f) == 5) {
        uint64_t k = back ? backward : forward;
        int32_t sign = x >> 31 ? -1 : 1;
        __asm__ volatile (
            "fninit; fldcw %[cw]; flds %[y]; flds %[f]; fld1;"
            ".byte 0xde,0xe1; .byte 0xde,0xc9;"
            "fmull %[k]; fstps %[tmp]; flds %[tmp]; fabs; fstps %[tmp];"
            "flds %[tmp]; fstps %[tmp]; fildl %[sgn]; fmuls %[tmp];"
            "fadds %[x]; fstps %[out]; fnstsw %[sw]; fninit"
            : [tmp] "=&m"(tmp), [out] "=m"(out), [sw] "=m"(sw)
            : [cw] "m"(cw), [y] "m"(y), [f] "m"(f), [k] "m"(k),
              [sgn] "m"(sign), [x] "m"(x) : "st","st(1)","st(2)","memory");
        // Native starts empty at TOP=0, Ax86 starts at TOP=0 with y loaded.
        // Normalize native TOP to Ax86's entry convention.
        printf("%u %u %u\n", out, sw & 255, ((sw >> 11) + 1) & 7);
    }
}
