#include <stdarg.h>
static double sumd(int n, ...) { va_list ap; va_start(ap, n); double s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, double); va_end(ap); return s; }
int main(void) { return (int)sumd(10, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0, 10.5); }
