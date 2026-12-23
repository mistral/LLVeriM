#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/random.h>
int main(void) {
  char *p = malloc(8);
  long r = getrandom(p, 16, 0);
  return r != 16;
}
