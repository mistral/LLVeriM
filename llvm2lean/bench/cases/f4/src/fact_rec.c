/* F4 fact_rec: recursive factorial on unsigned, the stack-bound card.
   fact is noinline and external, so main's calls survive at -O2 (IPSCCP rewrites only local
   functions); -O2's tail-recursion elimination may still turn fact's body into a loop. */
__attribute__((noinline)) unsigned fact(unsigned n) {
  if (n <= 1)
    return 1;
  return n * fact(n - 1);
}

int main(void) {
  /* 5! = 120; 12! = 479001600 fits in 32 bits; 0! = 1 */
  return (int)(fact(5u) + (fact(12u) == 479001600u) + fact(0u)); /* 122 */
}
