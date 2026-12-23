int printf(const char *, ...);
static int sum(const int *a, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
__attribute__((noinline)) int total(const int *a, int n) { return sum(a, n); }
__attribute__((noinline)) void fill(int *a, int n) { for (int i = 0; i < n; i++) a[i] = i * 3; }
__attribute__((noinline)) void init2(int *p) { p[0] = 7; p[1] = 9; }
__attribute__((noinline)) int dot(const int *a, const int *b, int n) { int s = 0; for (int i = 0; i < n; i++) s += a[i] * b[i]; return s; }
int main(void) {
  int a[8], b[2];
  fill(a, 8);
  init2(b);
  printf("%d %d %d\n", total(a, 8), dot(a, a, 8), b[0] + b[1]);
  return 0;
}
