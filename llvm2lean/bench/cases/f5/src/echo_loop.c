/* F5 echo_loop: echo the environment's answers until it answers 0, then return the
   count. input() is declared, not defined: llvm2lean-run's environment answers it (--env-list). */
int input(void);
int putchar(int);
int main(void) {
  int c, n = 0;
  while ((c = input()) != 0) {
    putchar(c);
    n++;
  }
  return n;
}
