/* F9 free_race: main frees a heap int that a thread reads, without waiting for the thread. With
   -DFIXED (card free_after_join) main joins before the free. */
#include "threads.h"
int seen;
static void *rd(void *a) {
  int *q = a;
  seen = *q;
  return 0;
}
int main(void) {
  pthread_t t;
  int *q = malloc(sizeof *q);
  if (!q)
    return 1;
  *q = 42;
  create_thread(&t, rd, q);
#ifdef FIXED
  pthread_join(t, 0);
  free(q);
#else
  free(q);
  pthread_join(t, 0);
#endif
  printf("%d\n", seen);
  return 0;
}
