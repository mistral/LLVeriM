/* malloc/calloc/realloc/free, linked lists, string handling. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct L { int v; struct L *next; };
struct L *push(struct L *h, int v) { struct L *n = malloc(sizeof *n); if (!n) abort(); n->v = v; n->next = h; return n; }
int length(struct L *h) { int k = 0; for (; h; h = h->next) k++; return k; }
void free_list(struct L *h) { while (h) { struct L *n = h->next; free(h); h = n; } }
char *dup_cat(const char *a, const char *b) { size_t la = strlen(a), lb = strlen(b); char *r = malloc(la + lb + 1); memcpy(r, a, la); memcpy(r + la, b, lb + 1); return r; }
int *grow(int *p, int n) { p = realloc(p, n * sizeof *p); for (int i = 0; i < n; i++) p[i] = i * i; return p; }
int main(void) {
  struct L *h = 0; for (int i = 0; i < 10; i++) h = push(h, i);
  int *z = calloc(4, sizeof(int)); z = grow(z, 8);
  char *s = dup_cat("foo", "bar");
  printf("%d %d %s\n", length(h), z[7], s);
  free(s); free(z); free_list(h);
  return 0;
}
