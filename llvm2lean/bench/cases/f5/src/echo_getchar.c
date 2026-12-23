/* F5 echo_getchar: the same echo through getchar() until EOF (-1). getchar is not one of
   llvm2lean-run's built-ins (only putchar is): the card finds out whether it is an environment call
   or unsupported. */
int getchar(void);
int putchar(int);
int main(void) {
  int c, n = 0;
  while ((c = getchar()) != -1) {
    putchar(c);
    n++;
  }
  return n;
}
