/* Pointer walking to one-past-the-end, pointer difference, char* reinterpretation. */
#include "rt.h"
int main(void) {
  int a[10]; for (int i = 0; i < 10; ++i) a[i] = i * i;
  int *p = a, *end = a + 10; int sum = 0;
  while (p != end) sum += *p++;
  long d = end - a;
  int *q = &a[7]; int *r = q - 4;
  char *cp = (char *)a; int *ip = (int *)(cp + 2 * sizeof(int));
  struct { int x; int y[3]; } st = { 1, {2, 3, 4} };
  int *yp = &st.y[0];
  printf("%d %ld %d %d %ld %d\n", sum, d, *r, *ip, (long)(q - r), yp[2]);
  return (sum + *r) & 0x7f;
}
