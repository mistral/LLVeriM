/* F1 checked_mul_u (mutant of checked_mul): the check done in unsigned arithmetic
   (llvm.umul.with.overflow.i32), so the flag is wrong for negative operands. */
int printf(const char *, ...);

__attribute__((noinline)) int checked_mul(int a, int b, int *out) {
  unsigned u;
  int ov = __builtin_mul_overflow((unsigned)a, (unsigned)b, &u);
  *out = (int)u;
  return ov;
}

int main(void) {
  int r1, r2, r3, r4;
  int o1 = checked_mul(1000, 1000, &r1);
  int o2 = checked_mul(46341, 46341, &r2);
  int o3 = checked_mul(-2147483647 - 1, -1, &r3);
  int o4 = checked_mul(-46340, 46341, &r4);
  printf("%d %d %d %d %d %d %d %d\n", o1, r1, o2, r2, o3, r3, o4, r4);
  return o1 + 2 * o2 + 4 * o3 + 8 * o4;
}
