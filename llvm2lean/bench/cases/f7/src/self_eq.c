/* pthread_self in the child is the id pthread_create stored; main's own is another. */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/self_eq.c */
pthread_t seen;
static void *who(void *p) {
  (void)p;
  seen = pthread_self();
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, who, 0);
  pthread_join(t, 0);
  printf("child: %s\n", seen == t ? "same" : "different");
  printf("main: %s\n", pthread_self() == t ? "same" : "different");
  return 0;
}
