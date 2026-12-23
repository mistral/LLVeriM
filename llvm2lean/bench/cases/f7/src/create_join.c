/* The smallest program: one thread writes a global, main joins and returns it. */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/create_join.c */
int g;
static void *worker(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, worker, 0);
  pthread_join(t, 0);
  printf("g = %d\n", g);
  return g;
}
