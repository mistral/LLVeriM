#include <stdarg.h>
static int ld(int n, ...) { va_list ap; va_start(ap, n); long double x = va_arg(ap, long double); va_end(ap); return (int)x; }
int main(void) { return ld(1, 3.0L); }
