/* F1 rotate (probe): the classic rotate-left idiom. At n = 0 it shifts right by 32: C UB,
   and `lshr i32 x, 32` is poison in IR at -O0; InstCombine recognises the idiom as
   llvm.fshl(x, x, n), defined for every n. rotl is external and noinline. */
int printf(const char *, ...);

__attribute__((noinline)) unsigned rotl(unsigned x, unsigned n) {
  return (x << n) | (x >> (32 - n));
}

int main(void) {
  printf("%x\n", rotl(0x12345678u, 8u)); /* 34567812 */
  printf("%x\n", rotl(0x12345678u, 0u)); /* -O0: poison returned noundef; -O2: 12345678 */
  return 0;
}
