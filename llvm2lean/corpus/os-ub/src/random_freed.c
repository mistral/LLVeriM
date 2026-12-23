#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/random.h>
int main(void) {
  char *p = malloc(32);
  free(p);
  return getrandom(p + 16, 16, 0) != 16;
}
