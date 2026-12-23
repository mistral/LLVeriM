/* F5 count_down: the simplest measure, n. Mutant count_down_stuck (STEP_ZERO): the
   decrement is gone, so the C11 loop (non-constant condition: llvm.loop.mustprogress) spins
   silently, UB. */
#ifdef STEP_ZERO
#define STEP 0u
#endif
#ifndef STEP
#define STEP 1u
#endif
__attribute__((noinline)) unsigned count_down(unsigned n) {
  unsigned steps = 0;
  while (n != 0) {
    n -= STEP;
    steps += 2;
  }
  return steps;
}
int main(int argc, char **argv) {
  (void)argv;
  return (int)count_down((unsigned)argc + 9u);
}
