/* main of P4: f takes a struct by value (compiled at -O0). */
#include <stdio.h>
struct S { long a[8]; };
int f(struct S s);
int main(void) { struct S s = {{0}}; printf("%d\n", f(s)); return 0; }
