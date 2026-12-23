/* F1 sdiv_min: INT_MIN / -1 through an external noinline function (C17 6.5.5p6: not
   representable, UB; LangRef: sdiv overflow is immediate UB). quot(7, -2) runs first. */
int printf(const char *, ...);

__attribute__((noinline)) int quot(int a, int b) { return a / b; }

int main(void) {
  printf("%d\n", quot(7, -2));
  printf("%d\n", quot(-2147483647 - 1, -1));
  return 0;
}
