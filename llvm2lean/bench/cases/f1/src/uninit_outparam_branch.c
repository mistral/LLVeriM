/* F1 uninit_outparam_branch (control of uninit_outparam): the same unwritten out-parameter,
   branched on. A branch on undef is UB in LangRef as on poison in LLVM2Lean, so the deviation
   (docs: readings of LangRef, "Uninitialised memory reads as poison") does not change this
   verdict. */
int printf(const char *, ...);

__attribute__((noinline)) void maybe_set(int *p, int c) {
  if (c) *p = 7;
}

__attribute__((noinline)) int pick(int c) {
  int x;
  maybe_set(&x, c);
  if (x > 3) return 1; /* c == 0: branch on an undefined value */
  return 2;
}

int main(void) {
  printf("%d\n", pick(1) + pick(0));
  return 0;
}
