#include <stdarg.h>
static int vla(int n, ...) {
  va_list ap; int r;
  { int buf[n]; buf[0] = 1; va_start(ap, n); r = buf[0]; }
  r += va_arg(ap, int);
  va_end(ap); return r;
}
int main(void) { return vla(2, 76); }
