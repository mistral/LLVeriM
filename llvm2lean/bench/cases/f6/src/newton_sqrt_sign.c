/* MUTANT of newton_sqrt.c (sign): F6 `newton_sqrt`: Newton's iteration x' = (x + a/x) / 2 on double, stopped at a fixed point or
   after 64 steps. No multiply feeds an add, so -ffp-contract=on forms no llvm.fmuladd and every
   level computes the same bits. Self-contained: the campaign compiles with -nostdlibinc. */
int printf(const char *, ...);

/* The value and its bits as two 32-bit halves: exact, and printable by llubi, which rejects a
   printf precision such as %.17g. */
static void show(double x) {
  unsigned long long b;
  __builtin_memcpy(&b, &x, sizeof b);
  printf("%g %u %u\n", x, (unsigned)(b >> 32), (unsigned)b);
}

__attribute__((noinline)) double newton_sqrt(double a) {
  if (a <= 0.0) return 0.0;
  double x = a > 1.0 ? a : 1.0;
  for (int i = 0; i < 64; ++i) {
    double next = 0.5 * (x - a / x); /* MUTANT sign: - instead of + */
    if (next == x) break;
    x = next;
  }
  return x;
}

int main(void) {
  double r2 = newton_sqrt(2.0), r9 = newton_sqrt(9.0);
  double r10 = newton_sqrt(1e10), rq = newton_sqrt(0.25);
  show(r2); show(r9); show(r10); show(rq);
  return (int)(r9 + r10 / 1e5); /* 3 + 1 = 4 */
}
