#include <stdarg.h>
static long w(int n, ...) {
  va_list ap; va_start(ap, n); long s = 0;
  for (int i = 0; i < n; ++i) { __int128 x = va_arg(ap, __int128); s += (long)(x >> 64) + (long)x; s += va_arg(ap, int); }
  va_end(ap); return s;
}
int main(void) { __int128 big = ((__int128)3 << 64) | 4; return (int)w(3, big, 1, big, 2, big, 3); }
