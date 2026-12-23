/* Globals (initialised, zero, constant, static, string tables, aggregates with pointers),
   goto, computed goto (blockaddress / indirectbr), alloca of VLAs, setjmp-free control flow,
   volatile accesses, unions, enums, float to int conversions. */
#include <stdio.h>
int counter;
static int hidden = 42;
const char *names[] = { "zero", "one", "two" };
struct Pt { int x, y; } origin = { 0, 0 }, pts[2] = { { 1, 2 }, { 3, 4 } };
struct Pt *pp = &pts[1];
int *ip = &pts[0].y;
union U { int i; float f; unsigned char b[4]; };
enum Color { RED, GREEN = 5, BLUE };
volatile int vol;
int vla(int n) { int a[n]; for (int i = 0; i < n; i++) a[i] = i; int s = 0; for (int i = 0; i < n; i++) s += a[i]; return s; }
int interp(const unsigned char *code) {
  static void *labels[] = { &&op_inc, &&op_dbl, &&op_end };
  int acc = 0;
  goto *labels[*code++];
op_inc: acc++; goto *labels[*code++];
op_dbl: acc *= 2; goto *labels[*code++];
op_end: return acc;
}
int f2i(double d) { return (int)d + (int)(float)d; }
int bits_of(float f) { union U u; u.f = f; return u.i; }
int main(void) {
  unsigned char prog[] = { 0, 0, 1, 0, 1, 2 };
  vol = 3; counter += vol;
  printf("%d %d %s %d %d %d %d %d %d\n", counter, hidden, names[2], pp->y, *ip, vla(10), interp(prog), f2i(2.7), bits_of(1.0f) + BLUE);
  return 0;
}
