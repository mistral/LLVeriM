/* Length of a singly linked list. */
struct node { int val; struct node *next; };
int list_len(const struct node *p) {
  int n = 0;
  while (p) { n++; p = p->next; }
  return n;
}
