#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) { return read(0, NULL, 0) != 0; }
