/* A thread creates and joins its own child; results pass through the chain as integers. */
#include "../threads.h"
static void *leaf(void *p) { return (void *)((long)p * 3); }
static void *mid(void *p) {
  pthread_t t;
  void *r;
  pthread_create(&t, 0, leaf, p);
  pthread_join(t, &r);
  return (void *)((long)r + 1);
}
int main(void) {
  pthread_t t;
  void *r;
  pthread_create(&t, 0, mid, (void *)5L);
  pthread_join(t, &r);
  printf("%ld\n", (long)r);
  return (int)(long)r;
}
