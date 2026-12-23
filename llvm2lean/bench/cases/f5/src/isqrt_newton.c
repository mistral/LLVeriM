/* F5 isqrt_newton: integer Newton iteration for floor(sqrt(n)); the measure is x, which
   strictly decreases while y < x (a non-linear argument). Mutant isqrt_newton_osc (-DOSC): the loop
   runs while y != x, which oscillates between 1 and 2 for n = 3: a silent C11 loop that owes
   progress, UB. */
int printf(const char *, ...);
__attribute__((noinline)) unsigned isqrt(unsigned n) {
  if (n < 2)
    return n;
  unsigned x = n, y = n / 2 + (n & 1u);
#ifdef OSC
  while (y != x) {
#else
  while (y < x) {
#endif
    x = y;
    y = (x + n / x) / 2;
  }
  return x;
}
int main(int argc, char **argv) {
  (void)argv;
  unsigned u = (unsigned)argc;
  unsigned c = isqrt(u + 2u);        /* isqrt(3) = 1 */
  unsigned a = isqrt(u + 99u);       /* isqrt(100) = 10 */
  unsigned b = isqrt(u * 999999u);   /* isqrt(999999) = 999 */
  printf("%u %u %u\n", c, a, b);
  return (int)((a + b + c) & 0xffu);
}
