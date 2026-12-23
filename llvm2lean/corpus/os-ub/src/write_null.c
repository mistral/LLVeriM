#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) { return write(1, NULL, 4) < 0 ? 0 : 1; }
