/* treiber_free (mutant of treiber_stack): both threads pop one node and free it. A thread that
   loaded top = A, then lost the race to the other, which popped and freed A, reads A->next:
   a use after free on some schedules. Otherwise main returns 1 + 2 = 3. */
#include "treiber.h"
int s0, s1;
void *t0(void *a) { (void)a; struct node *n = pop(); s0 = n->v; free(n); return 0; }
void *t1(void *a) { (void)a; struct node *n = pop(); s1 = n->v; free(n); return 0; }
int main(void) {
  push(mk(1));
  push(mk(2));
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return s0 + s1;
}
