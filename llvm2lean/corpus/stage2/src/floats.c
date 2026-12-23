/* Double arithmetic, float->double, float->int conversions, infinity, NaN comparison. */
#include "rt.h"
static double horner(const double *c, int n, double x) { double r = 0; for (int i = n - 1; i >= 0; --i) r = r * x + c[i]; return r; }
static volatile double zero = 0.0;
int main(void) {
  double c[4] = { 1.0, -2.5, 0.5, 0.125 };
  double s = 0; for (int i = 0; i < 10; ++i) s += horner(c, 4, i * 0.25);
  float f = 1.0f / 3.0f; double d = (double)f;
  int tr = (int)-7.9; unsigned conv = (unsigned)3.99;
  double z = zero; double inf = 1.0 / z; int isnan_ = (z / z) != (z / z);
  printf("%f %f %d %u %d %d\n", s, d, tr, conv, inf > 1e308, isnan_);
  return ((int)s) & 0x7f;
}
