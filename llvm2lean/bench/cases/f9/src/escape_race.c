/* F9 escape_race: a pointer to main's local escapes to a thread (through pthread_create's
   argument); the thread writes through it while main reads the local before the join. */
#include "threads.h"
static void *t(void *p) {
  int *q = p;
  *q = 7;
  return 0;
}
int main(void) {
  pthread_t th;
  int local = 1;
  create_thread(&th, t, &local);
  int v = local;
  pthread_join(th, 0);
  printf("%d %d\n", v, local);
  return 0;
}
