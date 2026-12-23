/* main of P5: f(argc + 9) (compiled at -O0). */
#include <stdio.h>
int f(int n);
int main(int argc, char **argv) { (void)argv; printf("%d\n", f(argc + 9)); return 0; }
