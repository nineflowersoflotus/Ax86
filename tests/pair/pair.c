__attribute__((noinline,fastcall)) unsigned plus_one(unsigned v) {
    return v + 1;
}
__attribute__((fastcall)) unsigned plus_two(unsigned v) {
    return plus_one(v) + 1;
}
