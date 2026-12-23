/* F5 unbounded_rec: infinite recursion where every activation allocates stack (the
   address of `local` escapes into the callee). LangRef makes an alloca with insufficient stack
   UB; LLVM2Lean without a stack budget never runs out (docs: termination and progress, "The stack
   never runs out"). */
__attribute__((noinline)) unsigned depth(unsigned n, unsigned *p) {
  unsigned local = n;
  return depth(n + 1u, &local) + *p;
}
int main(int argc, char **argv) {
  (void)argv;
  unsigned z = (unsigned)argc;
  return (int)depth(0u, &z);
}
