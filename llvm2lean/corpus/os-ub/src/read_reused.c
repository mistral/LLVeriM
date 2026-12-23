#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char *p = malloc(16);
  free(p);
  char *q = malloc(16);
  long r = read(0, p, 16); /* p is dead even where q took its address */
  free(q);
  return r < 0;
}
