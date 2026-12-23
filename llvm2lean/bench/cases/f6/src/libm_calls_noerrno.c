/* VARIANT libm_calls_noerrno of libm_calls.c: the same program under other flags (card libm_calls_noerrno). Run.py writes one IR per source and level, so each flag set needs its own source file. */
/* F6 `libm_calls`: sqrt, fabs and floor from <math.h> (declared here: -nostdlibinc). fabs and
   floor never set errno; sqrt may (math_errhandling), so under Clang's default -fmath-errno it may
   stay a call where -fno-math-errno (card libm_calls_noerrno) gives llvm.sqrt. */
int printf(const char *, ...);
double sqrt(double);
double fabs(double);
double floor(double);

__attribute__((noinline)) double f(double x) { return sqrt(fabs(x)) + floor(x); }

int main(void) {
  double r = f(-6.25); /* 2.5 + -7 = -4.5 */
  printf("%g\n", r);
  return (int)(r * -2.0); /* 9 */
}
