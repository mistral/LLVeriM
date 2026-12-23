#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static char *g;
static void f(void) {
  char b[8];
  g = b;
}
int main(void) {
  f();
  return read(0, g, 8) < 0;
}
