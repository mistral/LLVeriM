#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(4);
  memcpy(p, "ab\n\n", 4);
  long r = write(1, p + 2, 4);
  free(p);
  return r != 4;
}
