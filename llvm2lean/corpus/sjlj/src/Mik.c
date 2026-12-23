/* main of the array shapes: f(argc - 1, argc - 1) (compiled at -O0). */
#include <stdio.h>
int f(int i, int k);
int main(int argc, char **argv) { (void)argv; printf("%d\n", f(argc - 1, argc - 1)); return 0; }
