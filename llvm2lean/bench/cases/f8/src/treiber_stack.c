/* treiber_stack: t0 pops one node and pushes a new node 3; t1 pops one node; main pops the rest.
   Nothing is freed. Every node is popped exactly once: main returns 1 + 2 + 3 = 6. */
#include "treiber.h"
int s0, s1;
void *t0(void *a) { (void)a; struct node *n = pop(); s0 = n ? n->v : 0; push(mk(3)); return 0; }
void *t1(void *a) { (void)a; struct node *n = pop(); s1 = n ? n->v : 0; return 0; }
int main(void) {
  push(mk(1));
  push(mk(2));
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  int sum = s0 + s1;
  struct node *n;
  while ((n = pop()))
    sum += n->v;
  CHECK(sum == 6);
  return sum;
}
