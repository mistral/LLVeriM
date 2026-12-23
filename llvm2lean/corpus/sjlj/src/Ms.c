/* main of the sret shapes: prints the returned struct's a[0] (compiled at -O0). */
#include <stdio.h>
struct S { int a[16]; };
struct S f(void);
int main(void) { struct S r = f(); printf("%d\n", r.a[0]); return 0; }
