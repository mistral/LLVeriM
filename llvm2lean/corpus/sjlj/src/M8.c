/* main of P8: f takes a restrict pointer to a malloc'd int and a bound (compiled at -O0). */
#include <stdio.h>
#include <stdlib.h>
int f(int *restrict q, int n);
int main(int argc, char **argv) { (void)argv; int *m = malloc(4); printf("%d\n", f(m, argc + 9)); return 0; }
