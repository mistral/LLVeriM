#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static char *g;
static void f(void) {
  char b[4];
  memcpy(b, "abc\n", 4);
  g = b;
}
int main(void) {
  f();
  return write(1, g, 4) != 4;
}
