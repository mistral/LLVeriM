#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(8);
  free(p);
  return read(0, p, 8) < 0;
}
