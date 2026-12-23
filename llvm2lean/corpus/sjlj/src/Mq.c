/* main of P3 and N9: f on a malloc'd int (compiled at -O0). */
#include <stdio.h>
#include <stdlib.h>
int f(int *restrict q);
int main(void) { int *m = malloc(4); printf("%d\n", f(m)); return 0; }
