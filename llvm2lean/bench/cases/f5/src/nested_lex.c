/* F5 nested_lex: two nested loops whose termination needs the lexicographic measure
   (a, b): the inner loop counts b down, the outer one counts a down and resets b. Mutant
   nested_lex_noa (-DNOA): the outer loop forgets to decrement a, so it never ends; it is silent
   (steps only grows) and owes progress (C11), UB. */
__attribute__((noinline)) unsigned nested(unsigned a, unsigned b0) {
  unsigned steps = 0;
  while (a != 0) {
    unsigned b = b0;
    while (b != 0) {
      b--;
      steps++;
    }
#ifndef NOA
    a--;
#endif
    steps++;
  }
  return steps;
}
int main(int argc, char **argv) {
  (void)argv;
  unsigned u = (unsigned)argc;
  return (int)nested(u + 2u, u + 3u); /* 3 * (4 + 1) = 15 */
}
