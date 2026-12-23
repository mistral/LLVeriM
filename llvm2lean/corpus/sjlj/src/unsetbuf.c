/* Negative: longjmp on a buffer no setjmp filled. */
#include <setjmp.h>
#include <stdio.h>
static jmp_buf b;
int main(void) { printf("before\n"); longjmp(b, 1); }
