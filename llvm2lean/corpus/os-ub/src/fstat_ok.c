#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>
int main(void) {
  struct stat st;
  return fstat(1, &st) != 0;
}
