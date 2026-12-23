/* F4 atexit_order: three handlers registered with C's atexit run in reverse order after main
   returns. */
int printf(const char *, ...);
int atexit(void (*)(void));
static void h1(void) { printf("h1\n"); }
static void h2(void) { printf("h2\n"); }
static void h3(void) { printf("h3\n"); }

int main(void) {
  atexit(h1);
  atexit(h2);
  atexit(h3);
  printf("main\n");
  return 5;
}
