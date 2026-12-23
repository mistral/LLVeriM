/* Row L13: glibc's ctype at the edges of its table, [-128, 255], and past it: the macros and the
   out-of-line functions. Outside unsigned char and EOF the calls are UB by C17 7.4p1; the run
   shows what glibc does there. One run per line of p04-ctype.args, MODE VALUE. */
// CFLAGS: -O2 -std=gnu17
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int (*volatile fisalpha)(int) = isalpha;   /* the out-of-line function */
int (*volatile ftolower)(int) = tolower;
int main(int argc, char **argv) {
  const char *mode = argv[1];
  int c = atoi(argv[2]);
  if (!strcmp(mode, "macro")) printf("isalpha-macro(%d)=%d\n", c, isalpha(c));
  else if (!strcmp(mode, "func")) printf("isalpha-func(%d)=%d\n", c, fisalpha(c));
  else if (!strcmp(mode, "tolower")) printf("tolower-macro(%d)=%d\n", c, tolower(c));
  else if (!strcmp(mode, "tolowerf")) printf("tolower-func(%d)=%d\n", c, ftolower(c));
  else if (!strcmp(mode, "upper")) printf("isupper-macro(%d)=%d\n", c, isupper(c));
  return 0;
}
