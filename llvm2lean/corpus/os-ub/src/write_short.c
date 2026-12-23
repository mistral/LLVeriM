#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(3);
  memcpy(p, "ab\n", 3);
  long r = write(1, p, 4);
  free(p);
  return r != 4;
}
