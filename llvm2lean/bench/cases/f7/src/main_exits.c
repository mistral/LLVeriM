/* main returns while its child spins: the process ends, the child with it. */
#include "threads.h" /* port of LLVM2Lean/Tests/IR/Concurrency/threads/src/main_exits.c */
static void *spin(void *p) {
  (void)p;
  for (;;) {
  }
}
int main(void) {
  pthread_t t;
  create_thread(&t, spin, 0);
  printf("bye\n");
  return 3;
}
