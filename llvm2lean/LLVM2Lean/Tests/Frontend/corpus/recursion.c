/* Recursion: direct, mutual, tail recursion, recursion over a tree. */
#include <stdio.h>
#include <stdlib.h>
long fact(int n) { return n <= 1 ? 1 : n * fact(n - 1); }
int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int is_odd(unsigned n);
int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }
unsigned gcd(unsigned a, unsigned b) { return b == 0 ? a : gcd(b, a % b); }
struct Node { int v; struct Node *l, *r; };
struct Node *insert(struct Node *t, int v) { if (!t) { t = malloc(sizeof *t); t->v = v; t->l = t->r = 0; return t; } if (v < t->v) t->l = insert(t->l, v); else t->r = insert(t->r, v); return t; }
int depth(struct Node *t) { if (!t) return 0; int a = depth(t->l), b = depth(t->r); return 1 + (a > b ? a : b); }
void destroy(struct Node *t) { if (t) { destroy(t->l); destroy(t->r); free(t); } }
int main(void) { struct Node *t = 0; for (int i = 0; i < 20; i++) t = insert(t, (i * 7) % 13); printf("%ld %d %d %u %d\n", fact(10), fib(15), is_even(10), gcd(84, 36), depth(t)); destroy(t); return 0; }
