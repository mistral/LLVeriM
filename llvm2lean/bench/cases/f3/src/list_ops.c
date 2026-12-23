/* F3 list_ops: push, reverse, length, sum and free-all on a singly linked list, plus a calloc
   block. Port and extension of corpus/stage2/src/linked_list.c (same list 3..60, same calloc part,
   same exit code 118). Each operation is an external noinline function, so -O2 keeps every
   allocation, link update and free. Mutants (cards list_ops_uaf, list_ops_rev): -DMUTANT_UAF reads
   a node after freeing it; -DMUTANT_REV stops reverse one node early (a leak, no UB). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

struct Node { int v; struct Node *next; };

__attribute__((noinline)) struct Node *push(struct Node *h, int v) {
  struct Node *n = malloc(sizeof *n);
  if (!n) abort();
  n->v = v;
  n->next = h;
  return n;
}

__attribute__((noinline)) struct Node *build(int n) {
  struct Node *h = 0;
  for (int i = 1; i <= n; ++i) h = push(h, i * 3);
  return h;
}

__attribute__((noinline)) struct Node *reverse(struct Node *h) {
  struct Node *r = 0;
#ifdef MUTANT_REV
  while (h && h->next) {
#else
  while (h) {
#endif
    struct Node *n = h->next;
    h->next = r;
    r = h;
    h = n;
  }
  return r;
}

__attribute__((noinline)) int length(const struct Node *h) {
  int k = 0;
  for (; h; h = h->next) ++k;
  return k;
}

__attribute__((noinline)) int sum(const struct Node *h) {
  int s = 0;
  for (; h; h = h->next) s += h->v;
  return s;
}

__attribute__((noinline)) void free_all(struct Node *h) {
  while (h) {
#ifdef MUTANT_UAF
    free(h);
    h = h->next;
#else
    struct Node *n = h->next;
    free(h);
    h = n;
#endif
  }
}

__attribute__((noinline)) int calloc_sum(int n) {
  int *arr = calloc((size_t)n, sizeof(int));
  if (!arr) abort();
  for (int i = 0; i < n; i += 3) arr[i] = i;
  int s = 0;
  for (int i = 0; i < n; ++i) s += arr[i];
  free(arr);
  return s;
}

int main(void) {
  struct Node *h = build(20); /* 60, 57, ..., 3 */
  h = reverse(h);             /* 3, 6, ..., 60 */
  int first = h->v, len = length(h), s = sum(h);
  free_all(h);
  int s2 = calloc_sum(16);    /* 0+3+6+9+12+15 = 45 */
  printf("%d %d %d %d\n", first, len, s, s2);
  return s & 0x7f;            /* 630 & 127 = 118 */
}
