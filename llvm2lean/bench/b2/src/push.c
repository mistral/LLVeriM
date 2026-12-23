/* Push a node onto a singly linked list (list_len.c's node); ListLen.lean's check links with it. */
struct node { int val; struct node *next; };
void push(struct node **h, struct node *n) { n->next = *h; *h = n; }
