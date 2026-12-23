#include <stdarg.h>
/* Four ints after n take five general-purpose registers; the __int128 then needs two, so it goes
   to the overflow area and leaves the sixth register to the int after it (psABI 3.2.3). */
static long f(int n, ...) {
  va_list ap; va_start(ap, n);
  long a = va_arg(ap, int), b = va_arg(ap, int), c = va_arg(ap, int), d = va_arg(ap, int);
  __int128 x = va_arg(ap, __int128);
  long e = va_arg(ap, int);
  va_end(ap);
  return a + b + c + d + (long)x + (long)(x >> 64) + e;
}
int main(void) { return (int)f(6, 1, 2, 3, 4, (__int128)10 | ((__int128)20 << 64), 5); }
