#include <stdarg.h>
static int vsum(int n, va_list ap) { int s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, int); return s; }
static int twice(int n, ...) {
  va_list ap, aq; va_start(ap, n); va_copy(aq, ap);
  int s = 0; for (int i = 0; i < n; ++i) s += va_arg(ap, int);
  for (int i = 0; i < n; ++i) s += va_arg(aq, int);
  va_end(aq);
  va_end(ap);
  va_start(ap, n); s += vsum(n, ap); va_end(ap);
  return s;
}
int main(void) { return twice(8, 1, 2, 3, 4, 5, 6, 7, 8); }
