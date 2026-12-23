/* Mutant of create_join: main reads g without joining the worker (a race on g). */
#include "threads.h"
int g;
static void *worker(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, worker, 0);
  printf("g = %d\n", g);
  return g;
}
