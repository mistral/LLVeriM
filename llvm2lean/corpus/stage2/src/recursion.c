/* Recursion: fib, Ackermann, mutual recursion (depth 100). */
#include "rt.h"
static int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
static unsigned ack(unsigned m, unsigned n) { if (m == 0) return n + 1; if (n == 0) return ack(m - 1, 1); return ack(m - 1, ack(m, n - 1)); }
static int is_odd(int n);
static int is_even(int n) { return n == 0 ? 1 : is_odd(n - 1); }
static int is_odd(int n) { return n == 0 ? 0 : is_even(n - 1); }
int main(void) {
  int f = fib(18); unsigned a = ack(2, 3);
  printf("%d %u %d %d\n", f, a, is_even(100), is_odd(77));
  return f & 0x7f;
}
