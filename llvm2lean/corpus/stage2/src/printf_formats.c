/* printf conversions llubi implements: width, '-', '0', '#', length modifiers, %c %s %x %o %f %e %g. */
#include "rt.h"
int main(void) {
  printf("[%5d] [%-5d] [%05d] [%d]\n", 42, 42, 42, -42);
  printf("[%x] [%X] [%#x] [%o]\n", 255, 255, 255, 8);
  printf("[%ld] [%lld] [%lu] [%hd]\n", -1L, -1234567890123LL, 4000000000UL, (short)-2);
  printf("[%s] [%10s] [%-6s]\n", "hello", "right", "left");
  printf("[%c%c] [%%] [%u]\n", 'o', 'k', 7u);
  printf("[%f] [%e] [%g]\n", 3.14159, 1e-5, 0.5);
  puts("done");
  return 0;
}
