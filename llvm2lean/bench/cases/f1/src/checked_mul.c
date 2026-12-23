/* F1 checked_mul: __builtin_mul_overflow on int, i.e. llvm.smul.with.overflow.i32: the flag
   says whether the product fits, and *out gets the product modulo 2^32. External, noinline. */
int printf(const char *, ...);

__attribute__((noinline)) int checked_mul(int a, int b, int *out) {
  return __builtin_mul_overflow(a, b, out);
}

int main(void) {
  int r1, r2, r3, r4;
  int o1 = checked_mul(1000, 1000, &r1);             /* 0, 1000000 */
  int o2 = checked_mul(46341, 46341, &r2);           /* 1, 2147488281 - 2^32 */
  int o3 = checked_mul(-2147483647 - 1, -1, &r3);    /* 1, INT_MIN */
  int o4 = checked_mul(-46340, 46341, &r4);          /* 0, -2147441940 */
  printf("%d %d %d %d %d %d %d %d\n", o1, r1, o2, r2, o3, r3, o4, r4);
  return o1 + 2 * o2 + 4 * o3 + 8 * o4;              /* 6 */
}
