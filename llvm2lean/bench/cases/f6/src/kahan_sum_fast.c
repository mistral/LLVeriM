/* VARIANT kahan_sum_fast of kahan_sum.c: the same program under other flags (card kahan_sum_fast). Run.py writes one IR per source and level, so each flag set needs its own source file. */
/* F6 `kahan_sum`: compensated (Kahan) summation against the naive loop on 1.0 followed by ten
   1e-16 terms. Each 1e-16 is below half an ulp of 1.0, so the naive sum stays 1.0; Kahan's
   compensation keeps them. No fcmp on doubles (an `fcmp fast` would be `unsupported`, docs:
   floating point, "reassoc and fast on fcmp") so that the -ffast-math card tests the arithmetic.
   The array is filled from argc so the optimiser cannot fold the sums. */
int printf(const char *, ...);

/* The value and its bits as two 32-bit halves: exact, and printable by llubi, which rejects a
   printf precision such as %.17g. */
static void show(double x) {
  unsigned long long b;
  __builtin_memcpy(&b, &x, sizeof b);
  printf("%g %u %u\n", x, (unsigned)(b >> 32), (unsigned)b);
}

__attribute__((noinline)) double kahan(const double *v, int n) {
  double sum = 0.0, c = 0.0;
  for (int i = 0; i < n; ++i) {
    double y = v[i] - c;
    double t = sum + y;
    c = (t - sum) - y;
    sum = t;
  }
  return sum;
}

__attribute__((noinline)) double naive(const double *v, int n) {
  double s = 0.0;
  for (int i = 0; i < n; ++i) s += v[i];
  return s;
}

int main(int argc, char **argv) {
  double v[11];
  v[0] = (double)argc; /* 1.0 */
  for (int i = 1; i < 11; ++i) v[i] = 1e-16;
  double k = kahan(v, 11), s = naive(v, 11);
  show(k);
  show(s);
  return 0;
}
