// Native x87 oracle. No host language FP conversion or arithmetic.
#include <stdint.h>
#include <stdio.h>
#define RUN(insn) __asm__ volatile ( \
    "fninit; fldcw %3; flds %4; flds %5; " insn " %%st(1), %%st; " \
    "fnstsw %1; fstps %0; fnstsw %2; fninit" \
    : "=m"(out), "=m"(mid), "=m"(end) \
    : "m"(cw), "m"(b), "m"(a) : "st", "st(1)", "memory")
int main(void) {
    unsigned short cw, mid, end;
    uint32_t a, b, out, op;
    while (scanf("%hu%u%u%u", &cw, &a, &b, &op) == 4) {
        switch (op) {
            case 193: RUN("fadd"); break;
            case 201: RUN("fmul"); break;
            case 225: RUN("fsub"); break;
            case 233: RUN("fsubr"); break;
            default: return 1;
        }
        printf("%u %u %u\n", out, mid & 0x3aff, end & 0x3aff);
    }
    return 0;
}
