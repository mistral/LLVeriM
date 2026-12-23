int printf(const char *, ...);
char *strchr(const char *, int);
unsigned long strlen(const char *);
void *memcpy(void *, const void *, unsigned long);
void *memset(void *, int, unsigned long);
struct node { int v; struct node *next; };
__attribute__((noinline)) int count(const char *s, int c) {
  int n = 0;
  for (; *s; s++) n += *s == c;
  return n;
}
__attribute__((noinline)) int listsum(const struct node *l) { int s = 0; for (; l; l = l->next) s += l->v; return s; }
__attribute__((noinline)) void copy(int *restrict d, const int *restrict s, int n) { for (int i = 0; i < n; i++) d[i] = s[i] + 1; }
__attribute__((noinline)) void clear(char *buf) { memset(buf, 0, 16); }
__attribute__((noinline)) void cat2(char *d, const char *a, const char *b) {
  unsigned long la = strlen(a), lb = strlen(b);
  memcpy(d, a, la); memcpy(d + la, b, lb + 1);
}
__attribute__((noinline)) static int apply(int (*f)(int), int x) { return f(x) + f(x + 1); }
static int sq(int x) { return x * x; }
int main(void) {
  struct node n3 = {3, 0}, n2 = {2, &n3}, n1 = {1, &n2};
  int a[4] = {1, 2, 3, 4}, b[4];
  char buf[16], out[32];
  copy(b, a, 4);
  clear(buf);
  cat2(out, "abc", "defa");
  printf("%d %d %d %d %d %s %d\n", count("banana", 'a'), listsum(&n1), b[3], buf[5], apply(sq, 3), out, (int)strlen(out));
  return 0;
}
