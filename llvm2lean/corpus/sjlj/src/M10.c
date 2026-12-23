/* main of P10: prints the caller's object after f (compiled at -O0). */
#include <stdio.h>
void f(int *restrict q);
int main(void) { int x = 5; f(&x); printf("%d\n", x); return 0; }
