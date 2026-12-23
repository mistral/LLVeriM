/* F8 `treiber_stack`: push and pop by weak cmpxchg loops (a weak cmpxchg may fail spuriously;
   the loops retry). main pushes 1 and 2; FREE_AFTER selects the variant. */
#include "f8.h"
struct node {
  int v;
  struct node *next;
};
struct node *top;
static void push(struct node *n) {
  struct node *old = __atomic_load_n(&top, RLX);
  do {
    n->next = old;
  } while (!__atomic_compare_exchange_n(&top, &old, n, 1, REL, RLX));
}
static struct node *pop(void) {
  struct node *old = __atomic_load_n(&top, ACQ);
  while (old && !__atomic_compare_exchange_n(&top, &old, old->next, 1, ACQ, ACQ)) {
  }
  return old;
}
static struct node *mk(int v) {
  struct node *n = malloc(sizeof *n);
  n->v = v;
  n->next = 0;
  return n;
}
