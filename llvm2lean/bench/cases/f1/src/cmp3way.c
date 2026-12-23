/* F1 cmp3way: the three-way comparison idiom (a > b) - (a < b), which -O2 turns into
   llvm.scmp / llvm.ucmp. External and noinline. */
int printf(const char *, ...);

__attribute__((noinline)) int cmp3(int a, int b) { return (a > b) - (a < b); }
__attribute__((noinline)) int ucmp3(unsigned a, unsigned b) { return (a > b) - (a < b); }

int main(void) {
  int s = cmp3(-2147483647 - 1, 2147483647) + 3 * cmp3(5, 5) + 9 * cmp3(2147483647, -2147483647 - 1); /* -1 + 0 + 9 = 8 */
  int u = ucmp3(0x80000000u, 0x7fffffffu) + 3 * ucmp3(0u, 1u) + 9 * ucmp3(7u, 7u);                  /* 1 - 3 + 0 = -2 */
  printf("%d %d\n", s, u);
  return s - u; /* 10 */
}
