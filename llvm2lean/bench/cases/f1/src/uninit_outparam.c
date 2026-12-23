/* F1 uninit_outparam (probe, docs: readings of LangRef, "Uninitialised memory reads as poison"): an
   out-parameter that the callee may leave unwritten, then masked by zero and printed. x's
   address escapes, so mem2reg cannot promote it and every level loads it from memory: LangRef
   gives an undefined value, so x & 0 is 0; LLVM2Lean reads poison, and poison & 0 reaches
   printf's noundef argument. */
int printf(const char *, ...);

__attribute__((noinline)) void maybe_set(int *p, int c) {
  if (c) *p = 7;
}

__attribute__((noinline)) int masked(int c) {
  int x;
  maybe_set(&x, c);
  return x & c; /* c == 0: x never written */
}

int main(void) {
  printf("%d\n", masked(1) + masked(0)); /* 1 + 0 */
  return 0;
}
