void __attribute__((fastcall)) fill(unsigned *out, unsigned n) {
    while (n) {
        --n;
        out[n] = n;
    }
}
