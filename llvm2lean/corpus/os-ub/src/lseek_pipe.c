#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  long r = lseek(1, 0, SEEK_CUR);
  return r == -1 && errno == ESPIPE ? 5 : 6;
}
