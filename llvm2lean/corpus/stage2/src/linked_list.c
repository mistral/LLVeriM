/* malloc / calloc / free: build, reverse and free a linked list. */
#include "rt.h"
struct Node { int v; struct Node *next; };
static struct Node *push(struct Node *h, int v) { struct Node *n = malloc(sizeof *n); if (!n) abort(); n->v = v; n->next = h; return n; }
static struct Node *reverse(struct Node *h) { struct Node *r = 0; while (h) { struct Node *n = h->next; h->next = r; r = h; h = n; } return r; }
int main(void) {
  struct Node *h = 0;
  for (int i = 1; i <= 20; ++i) h = push(h, i * 3);
  h = reverse(h);
  int sum = 0, first = h->v;
  while (h) { struct Node *n = h->next; sum += h->v; free(h); h = n; }
  int *arr = calloc(16, sizeof(int)); if (!arr) abort();
  for (int i = 0; i < 16; i += 3) arr[i] = i;
  int s2 = 0; for (int i = 0; i < 16; ++i) s2 += arr[i];
  free(arr);
  printf("%d %d %d\n", first, sum, s2);
  return sum & 0x7f;
}
