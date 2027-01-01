void __attribute__((fastcall)) save_if_nonzero(unsigned *out, unsigned x) {
  if (x != 0) *out = x;
}
