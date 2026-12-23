/* F5 spin_c: `while (1);` in C. The controlling expression is a constant, so C11 does
   not let the implementation assume the loop terminates (C17 6.8.5p6) and Clang marks neither the
   function `mustprogress` nor the loop `llvm.loop.mustprogress`: a silent divergence, no UB.
   Mutant spin_c_cond (-DCOND): the condition reads the argument, so it is not constant and Clang
   adds `llvm.loop.mustprogress`: the same silent loop is then UB. */
int putchar(int);
__attribute__((noinline)) void spin(int n) {
  putchar('0' + n);
#ifdef COND
  while (n)
    ;
#else
  while (1)
    ;
#endif
}
int main(int argc, char **argv) {
  (void)argv;
  spin(argc);
  return 0;
}
