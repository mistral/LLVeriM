// F4 cpp_virtual: ported from corpus/stage2/src/cxx_classes.cpp (virtual dispatch through an
// abstract base, constructors, destructors, new/delete); rt.h replaced by a printf declaration.
extern "C" int printf(const char *, ...);
struct Shape { virtual ~Shape() {} virtual int area() const = 0; virtual const char *name() const { return "shape"; } };
struct Rect : Shape { int w, h; Rect(int w, int h) : w(w), h(h) {} int area() const override { return w * h; } const char *name() const override { return "rect"; } };
struct Square : Rect { explicit Square(int s) : Rect(s, s) {} const char *name() const override { return "square"; } };
static int live = 0;
struct Tracked { int v; explicit Tracked(int v) : v(v) { ++live; } ~Tracked() { --live; } };
int main() {
  Shape *shapes[3] = { new Rect(2, 3), new Square(4), new Rect(5, 1) };
  int total = 0;
  for (Shape *s : shapes) { total += s->area(); printf("%s %d\n", s->name(), s->area()); }
  for (Shape *s : shapes) delete s;
  { Tracked a(1), b(2); Tracked *c = new Tracked(3); printf("live %d\n", live); delete c; }
  printf("live %d total %d\n", live, total);
  return total;
}
