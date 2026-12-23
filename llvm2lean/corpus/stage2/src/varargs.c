/* User-defined variadic functions (x86-64 va_list lowering). */
#include "rt.h"
#include <stdarg.h>
static long sum(int n, ...) { va_list ap; va_start(ap, n); long s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, int); va_end(ap); return s; }
static double avg(int n, ...) { va_list ap; va_start(ap, n); double s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, double); va_end(ap); return s / n; }
int main(void) { long s = sum(5, 1, 2, 3, 4, 5); double a = avg(3, 1.0, 2.0, 4.5); printf("%ld %f\n", s, a); return (int)s; }
