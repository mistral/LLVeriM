#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(8);
  long r = read(0, p + 4, 8);
  free(p);
  return r < 0;
}
