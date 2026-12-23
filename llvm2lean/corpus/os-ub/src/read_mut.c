#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
static char buf[8] = "abcdefg";
int main(void) { return read(0, buf, 8) < 0; }
