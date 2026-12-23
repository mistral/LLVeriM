/* F9 write_only_race: two plain stores to x race (write/write) and nobody reads x. With -DREAD
   (card write_only_race_read) main reads x after the join and prints it. x is external so that
   the stores stay at -O2. */
#include "threads.h"
int x;
static void *w(void *p) {
  (void)p;
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, w, 0);
  x = 2;
  pthread_join(t, 0);
#ifdef READ
  printf("%d\n", x);
#else
  printf("done\n");
#endif
  return 0;
}
