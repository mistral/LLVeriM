/* Insertion sort and binary search on a stack array filled by an LCG. */
#include "rt.h"
static void isort(int *a, int n) { for (int i = 1; i < n; ++i) { int x = a[i], j = i - 1; while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; --j; } a[j + 1] = x; } }
static int bsearch_i(const int *a, int n, int key) { int lo = 0, hi = n; while (lo < hi) { int mid = lo + (hi - lo) / 2; if (a[mid] < key) lo = mid + 1; else hi = mid; } return lo < n && a[lo] == key ? lo : -1; }
int main(void) {
  int a[32]; unsigned seed = 12345;
  for (int i = 0; i < 32; ++i) { seed = seed * 1103515245u + 12345u; a[i] = (int)((seed >> 16) % 1000); }
  isort(a, 32);
  for (int i = 0; i < 32; i += 8) printf("%d ", a[i]);
  printf("\n%d %d\n", bsearch_i(a, 32, a[17]), bsearch_i(a, 32, 1001));
  return a[31] & 0x7f;
}
