#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/random.h>
int main(void) {
  char buf[16];
  return getrandom(buf, 16, 0) != 16;
}
