#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char buf[7];
  return read(0, buf, 8) < 0; /* standard input holds 4 bytes */
}
