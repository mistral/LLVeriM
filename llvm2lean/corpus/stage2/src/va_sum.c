#include <stdarg.h>
static int sum(int n, ...) { va_list ap; va_start(ap, n); int s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, int); va_end(ap); return s; }
int main(void) { return sum(7, 1, 2, 3, 4, 5, 6, 7) + sum(0) + sum(2, 10, 20); }
