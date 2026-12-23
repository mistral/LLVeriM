/* Pilot F1 `gcd`: Euclid's algorithm on `unsigned` with `%`, called by `main` on fixed inputs.
   Self-contained (no header): the campaign's cached clang has no resource directory.
   `noinline` keeps the call, so the contract of `gcd` is what `main` uses at -O1 and -O2. */
__attribute__((noinline)) unsigned gcd(unsigned a, unsigned b) {
  while (b != 0) {
    unsigned t = a % b;
    a = b;
    b = t;
  }
  return a;
}

int main(void) {
  unsigned r = gcd(1071u, 462u); /* 21 */
  r += gcd(0u, 5u);              /* 5: the loop runs once, 0 % 5 = 0 */
  r += gcd(7u, 0u);              /* 7: the loop does not run */
  return (int)r;                 /* exit code 33 */
}
