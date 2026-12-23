/* The result of a thread through pthread_join; the child reads main's stack. */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/retval.c */
struct pair { int a, b; };
static void *make(void *p) {
  int base = *(int *)p;
  struct pair *r = malloc(sizeof *r);
  r->a = base;
  r->b = base * 2;
  return r;
}
int main(void) {
  pthread_t t;
  int base = 21;
  void *ret;
  create_thread(&t, make, &base);
  pthread_join(t, &ret);
  struct pair *r = ret;
  printf("%d %d\n", r->a, r->b);
  int s = r->a + r->b;
  free(r);
  return s;
}
