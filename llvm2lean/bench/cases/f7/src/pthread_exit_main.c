/* main ends with pthread_exit while a worker still runs: the process goes on until the worker
   ends, then exits with status 0. */
#include "threads.h"
int input = 5;
static void *worker(void *p) {
  (void)p;
  printf("worker %d\n", input);
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, worker, 0);
  pthread_exit(0);
}
