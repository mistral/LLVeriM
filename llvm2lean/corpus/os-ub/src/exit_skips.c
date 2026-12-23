#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <stdio.h>
extern int __cxa_atexit(void (*)(void *), void *, void *);
static void h(void *a) { (void)a; puts("handler"); }
int main(void) {
  __cxa_atexit(h, 0, 0);
  _exit(3);
}
