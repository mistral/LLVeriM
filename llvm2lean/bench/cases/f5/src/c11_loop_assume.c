/* F5 c11_loop_assume (probe, docs: termination and progress, "Loops that owe progress"): one C11
   loop with a non-constant condition (Clang gives it `llvm.loop.mustprogress`; it prints and
   terminates) and a `while (1)` wait with a constant condition (no metadata: a silent divergence C
   allows). The function is not `mustprogress`: only the first loop owes progress, so the wait owes
   nothing. */
int putchar(int);
__attribute__((noinline)) int serve(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    putchar('a' + i);
    s += i;
  }
  while (1)
    ;
  return s;
}
int main(int argc, char **argv) {
  (void)argv;
  return serve(argc + 2);
}
