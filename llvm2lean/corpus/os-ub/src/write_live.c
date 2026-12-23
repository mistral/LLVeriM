#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(32);
  memcpy(p + 16, "abc\n", 4);
  long r = write(1, p + 16, 4);
  free(p);
  return r != 4;
}
