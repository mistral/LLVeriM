/* F9 race_counter (port of LLVM2Lean/Tests/IR/Concurrency/threads/src/race_counter.c, unchanged but for the
   header path): two unsynchronised increments of a plain global; main prints and returns it. */
#include "threads.h"
int counter;
static void *inc(void *p) {
  (void)p;
  counter = counter + 1;
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, inc, 0);
  counter = counter + 1;
  pthread_join(t, 0);
  printf("%d\n", counter);
  return counter;
}
