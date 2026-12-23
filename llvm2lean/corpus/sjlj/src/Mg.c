/* main of P7 and P7b: start = argc + 10, glim = start + 5 (compiled at -O0). */
#include <stdio.h>
int glim;
int f(int start);
int main(int argc, char **argv) { (void)argv; int s = argc + 10; glim = s + 5; printf("%d\n", f(s)); return 0; }
