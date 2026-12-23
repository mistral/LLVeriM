/* A race that exists only under -DRACY (the card's cflags): main and the worker both write x,
   unordered. Without the macro the program has no shared access. An oracle that drops the card's
   cflags sees the race-free variant. */
#include "../threads.h"
int x;
static void *work(void *p) {
  (void)p;
#ifdef RACY
  x = 1;
#endif
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, work, 0);
#ifdef RACY
  x = 2;
#endif
  pthread_join(t, 0);
  printf("done\n");
  return 0;
}
