#include <stdarg.h>
static int noend(int n, ...) { va_list ap; va_start(ap, n); int x = va_arg(ap, int); return x + n; }
int main(void) { return noend(1, 41); }
