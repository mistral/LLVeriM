/* F2 int_ptr_roundtrip (probe): a pointer cast to an integer and back, then used to store and
   load. In the IR the inttoptr result is based on &x, so the accesses are defined; LLVM2Lean
   gives an inttoptr result no provenance unless it resolves the cast, and an access through an
   unresolved one is `unsupported` (docs: readings of LangRef, "No provenance from integers"). */
typedef unsigned long uintptr_t;
__attribute__((noinline)) int deref(const int *p) { return *p; }

int main(int argc, char **argv) {
  (void)argv;
  int x = 40 + argc;            /* 41 */
  uintptr_t u = (uintptr_t)&x;  /* ptrtoint */
  int *p = (int *)u;            /* inttoptr */
  *p += 1;                      /* 42, a load and a store through p */
  return deref(p);              /* 42 */
}
