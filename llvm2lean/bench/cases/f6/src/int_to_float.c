/* F6 `int_to_float`: rounding of sitofp, uitofp and fptrunc (round to nearest, ties to even), the
   exact fpext, a float subnormal, and fptrunc overflow to infinity in the default environment.
   Each conversion is in an external noinline function, so -O2 cannot fold it. */
int printf(const char *, ...);

__attribute__((noinline)) double i2d(long long x) { return (double)x; }
__attribute__((noinline)) double u2d(unsigned long long x) { return (double)x; }
__attribute__((noinline)) float i2f(int x) { return (float)x; }
__attribute__((noinline)) float d2f(double x) { return (float)x; }
__attribute__((noinline)) double f2d(float x) { return (double)x; }

/* The value and its bits as two 32-bit halves (llubi rejects %.17g). */
static void show(double x) {
  unsigned long long b;
  __builtin_memcpy(&b, &x, sizeof b);
  printf("%g %u %u\n", x, (unsigned)(b >> 32), (unsigned)b);
}

int main(void) {
  show(i2d(9007199254740993LL));         /* 2^53 + 1: a tie, to even 2^53 */
  show(i2d(9007199254740995LL));         /* 2^53 + 3: a tie, to even 2^53 + 4 */
  show(i2d(-9007199254740995LL));        /* the same, negative */
  show(u2d(18446744073709551615ULL));    /* 2^64 - 1 -> 2^64 */
  show(f2d(i2f(16777217)));              /* 2^24 + 1 -> 2^24 in float */
  show(f2d(d2f(0.1)));                   /* 0.1 rounded to float, then exact */
  show(f2d(d2f(1e-45)));                 /* a float subnormal: 2^-149 */
  show(f2d(d2f(1e39)));                  /* above FLT_MAX: +inf */
  show(f2d(d2f(-0.0)));                  /* the sign of zero survives */
  return 0;
}
