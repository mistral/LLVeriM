/* A worker returns a pointer to its own local; main reads through it after the join, when the
   worker's frame (and thread) is gone. */
#include "threads.h"
static void *worker(void *p) {
  int local = (int)(long)p * 2;
  int *q = &local;
  return q;
}
int main(void) {
  pthread_t t;
  void *r;
  create_thread(&t, worker, (void *)21L);
  pthread_join(t, &r);
  int v = *(int *)r;
  printf("%d\n", v);
  return v;
}
