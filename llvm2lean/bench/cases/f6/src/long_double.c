/* F6 `long_double`: x86_fp80 arithmetic. 1 + 2^-60 is exact in the x87 format (64-bit significand)
   and not in double, so the result shows the extended precision was used. */
int printf(const char *, ...);

__attribute__((noinline)) long double add_ld(long double a, long double b) { return a + b; }

int main(void) {
  long double r = add_ld(1.0L, 0x1p-60L);
  double d = (double)(r - 1.0L); /* 2^-60 */
  printf("%g\n", d);
  return d > 0.0; /* 1 */
}
