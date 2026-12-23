/* F3 bst: an unbalanced binary search tree: recursive insert (duplicates ignored), iterative
   lookup, recursive in-order walk, depth and destroy. -DMUTANT_NULL drops the null check of the
   lookup, so a lookup of an absent key dereferences a null child (card bst_absent_null). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

struct T { int key; struct T *l, *r; };

__attribute__((noinline)) struct T *insert(struct T *t, int k) {
  if (!t) {
    struct T *n = malloc(sizeof *n);
    if (!n) abort();
    n->key = k;
    n->l = 0;
    n->r = 0;
    return n;
  }
  if (k < t->key) t->l = insert(t->l, k);
  else if (k > t->key) t->r = insert(t->r, k);
  return t;
}

__attribute__((noinline)) int contains(const struct T *t, int k) {
#ifdef MUTANT_NULL
  while (t->key != k) t = k < t->key ? t->l : t->r;
  return 1;
#else
  while (t) {
    if (k == t->key) return 1;
    t = k < t->key ? t->l : t->r;
  }
  return 0;
#endif
}

__attribute__((noinline)) int inorder(const struct T *t, int *out, int i) {
  if (!t) return i;
  i = inorder(t->l, out, i);
  out[i++] = t->key;
  return inorder(t->r, out, i);
}

__attribute__((noinline)) int depth(const struct T *t) {
  if (!t) return 0;
  int a = depth(t->l), b = depth(t->r);
  return 1 + (a > b ? a : b);
}

__attribute__((noinline)) void destroy(struct T *t) {
  if (!t) return;
  destroy(t->l);
  destroy(t->r);
  free(t);
}

static const int keys[9] = {50, 30, 70, 20, 40, 60, 80, 30, 65}; /* 30 twice */

int main(void) {
  struct T *t = 0;
  for (int i = 0; i < 9; ++i) t = insert(t, keys[i]);
  int out[16];
  int n = inorder(t, out, 0);                  /* 8 distinct keys */
  int ok = 1;
  for (int i = 1; i < n; ++i) if (out[i - 1] >= out[i]) ok = 0;
  int found = contains(t, 65);                 /* 1 */
  found += contains(t, 20);                    /* 1 */
  found += contains(t, 55);                    /* 0: 50 -> 70 -> 60 -> null */
  int d = depth(t);                            /* 4: 50 -> 70 -> 60 -> 65 */
  destroy(t);
  printf("n=%d sorted=%d found=%d depth=%d\n", n, ok, found, d);
  return (ok ? 100 : 0) + 10 * d + found;      /* 142 */
}
