/* F5 collatz: port of corpus/stage2/src/collatz.c (rt.h replaced by a printf prototype). Data-dependent loop trip counts (about 3*10^5 iterations). */
int printf(const char *, ...);
static unsigned steps(unsigned long long n) { unsigned s = 0; while (n != 1) { n = (n & 1) ? 3 * n + 1 : n / 2; ++s; } return s; }
int main(void) {
  unsigned best = 0, arg = 0;
  for (unsigned n = 1; n < 3000; ++n) { unsigned s = steps(n); if (s > best) { best = s; arg = n; } }
  printf("%u %u\n", arg, best);
  return (int)(best & 0x7f);
}
