/* A data race (store buffering): under SC, r1 = r2 = 0 is impossible, the three other results
   are not. */
#include "../threads.h"
int x, y, r1, r2;
static void *t1(void *p) {
  (void)p;
  x = 1;
  r1 = y;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, t1, 0);
  y = 1;
  r2 = x;
  pthread_join(t, 0);
  printf("r1=%d r2=%d\n", r1, r2);
  return 0;
}
