/* The smallest program: one thread writes a global, main joins and returns it. */
#include "../threads.h"
int g;
static void *worker(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, worker, 0);
  pthread_join(t, 0);
  printf("g = %d\n", g);
  return g;
}
