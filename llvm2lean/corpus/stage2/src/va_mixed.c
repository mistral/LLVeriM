#include <stdarg.h>
/* Alternating int, double, long, pointer: both register classes and the overflow area. */
static long mix(int n, ...) {
  va_list ap; va_start(ap, n); long s = 0;
  for (int i = 0; i < n; ++i) {
    s += va_arg(ap, int);
    s += (long)(va_arg(ap, double) * 2);
    s += va_arg(ap, long);
    s += *va_arg(ap, int *);
  }
  va_end(ap); return s;
}
int main(void) { int a = 5, b = 7, c = 11; return (int)(mix(3, 1, 0.5, 2L, &a, 3, 1.5, 4L, &b, 6, 2.5, 8L, &c) % 251); }
