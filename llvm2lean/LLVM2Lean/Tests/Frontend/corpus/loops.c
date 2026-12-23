/* Loops: for, while, do-while, nested, break/continue, early return. */
#include <stdio.h>
int sum_to(int n) { int s = 0; for (int i = 0; i < n; i++) s += i; return s; }
unsigned collatz(unsigned n) { unsigned k = 0; while (n != 1) { n = (n & 1) ? 3 * n + 1 : n / 2; k++; } return k; }
int find(const int *a, int n, int x) { for (int i = 0; i < n; i++) { if (a[i] == x) return i; } return -1; }
int nested(int n) { int c = 0; for (int i = 0; i < n; i++) for (int j = i; j < n; j++) { if ((i + j) % 3 == 0) continue; if (j > 50) break; c += i * j; } return c; }
long dowhile(long x) { long r = 1; do { r *= 3; x--; } while (x > 0); return r; }
int main(void) { int a[5] = {4, 8, 15, 16, 23}; printf("%d %u %d %d %ld\n", sum_to(10), collatz(27), find(a, 5, 16), nested(20), dowhile(5)); return 0; }
