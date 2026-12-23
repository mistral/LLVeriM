/* F1 uninit_branch (probe): a branch on an uninitialised local. pick(0) reads x, never
   written. Port of corpus/stage2/src/ub_uninit_branch.c's idea without volatile. */
__attribute__((noinline)) int pick(int c) {
  int x;
  if (c) x = 7;
  if (x > 3) return 1; /* c == 0: branch on an uninitialised value */
  return 2;
}

int main(void) { return pick(1) + pick(0); }
