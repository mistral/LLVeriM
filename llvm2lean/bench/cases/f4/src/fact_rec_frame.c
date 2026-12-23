/* F4 mutant of fact_rec: each activation keeps a 64-byte local buffer alive across the
   recursive call (passed to the external noinline `touch`), so a frame costs 64 more bytes of
   stack. The value is unchanged; a stack bound proved for fact_rec's frames must fail. */
__attribute__((noinline)) unsigned touch(unsigned char *buf, unsigned n) {
  buf[0] = (unsigned char)n;
  buf[63] = 1;
  return buf[63];
}

__attribute__((noinline)) unsigned fact(unsigned n) {
  unsigned char buf[64];
  if (n <= 1)
    return touch(buf, n);
  unsigned r = n * fact(n - 1);
  return r * touch(buf, n); /* touch returns 1 */
}

int main(void) {
  return (int)(fact(5u) + (fact(12u) == 479001600u) + fact(0u)); /* 122 */
}
