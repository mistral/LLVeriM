/* F3 hash_chain: a map from int to int, 4 buckets with separate chaining (push at the head):
   put (insert or update), get with a default, delete, clear. -DMUTANT_UAF makes delete read the
   next link of the node it just freed (card hash_chain_del_uaf). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

#define NB 4
struct E { int key, val; struct E *next; };
struct Map { struct E *b[NB]; int size; };

static unsigned slot(int k) { return (unsigned)k % NB; }

__attribute__((noinline)) int map_put(struct Map *m, int k, int v) {
  struct E **pp = &m->b[slot(k)];
  for (struct E *e = *pp; e; e = e->next)
    if (e->key == k) { e->val = v; return 0; }
  struct E *e = malloc(sizeof *e);
  if (!e) abort();
  e->key = k;
  e->val = v;
  e->next = *pp;
  *pp = e;
  m->size++;
  return 1;
}

__attribute__((noinline)) int map_get(const struct Map *m, int k, int dflt) {
  for (const struct E *e = m->b[slot(k)]; e; e = e->next)
    if (e->key == k) return e->val;
  return dflt;
}

__attribute__((noinline)) int map_del(struct Map *m, int k) {
  struct E **pp = &m->b[slot(k)];
  for (struct E *e = *pp; e; pp = &e->next, e = e->next) {
    if (e->key == k) {
#ifdef MUTANT_UAF
      free(e);
      *pp = e->next;
#else
      *pp = e->next;
      free(e);
#endif
      m->size--;
      return 1;
    }
  }
  return 0;
}

__attribute__((noinline)) void map_clear(struct Map *m) {
  for (int i = 0; i < NB; ++i) {
    struct E *e = m->b[i];
    while (e) { struct E *n = e->next; free(e); e = n; }
    m->b[i] = 0;
  }
  m->size = 0;
}

int main(void) {
  struct Map m = {{0, 0, 0, 0}, 0};
  for (int k = 0; k < 12; ++k) map_put(&m, k, k * 10); /* bucket 0 holds 8 -> 4 -> 0 */
  int u = map_put(&m, 5, 555);  /* 0: update */
  int d1 = map_del(&m, 4);      /* 1: middle of its chain */
  int d2 = map_del(&m, 4);      /* 0: gone */
  int d3 = map_del(&m, 8);      /* 1: head of its chain */
  int a = map_get(&m, 5, -1);   /* 555 */
  int b = map_get(&m, 4, -1);   /* -1 */
  int c = map_get(&m, 0, -1);   /* 0: the tail of bucket 0 survives both deletes */
  int e = map_get(&m, 11, -1);  /* 110 */
  int size = m.size;            /* 10 */
  map_clear(&m);
  printf("%d %d %d %d %d %d %d %d %d\n", u, d1, d2, d3, a, b, c, e, size);
  return size + d1 + d3;        /* 12 */
}
