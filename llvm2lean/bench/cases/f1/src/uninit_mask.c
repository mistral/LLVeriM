/* F1 uninit_mask (probe, docs: readings of LangRef, "undef read as poison"): an uninitialised local
   masked by zero. In LangRef `and undef, 0` is 0; LLVM2Lean reads undef as poison, and
   `and poison, 0` is poison, which then reaches masked's noundef return. */
__attribute__((noinline)) int masked(int c) {
  int x;
  if (c) x = 7;
  return x & c; /* c == 0: x is uninitialised, the result is 0 under undef */
}

int main(void) { return masked(1) + masked(0); } /* 1 + 0 */
