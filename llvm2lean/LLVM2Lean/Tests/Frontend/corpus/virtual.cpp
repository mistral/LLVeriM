// Virtual calls, abstract classes, virtual destructors, multiple inheritance, dynamic_cast.
#include <cstdio>
struct Shape { virtual ~Shape() {} virtual double area() const = 0; virtual const char *name() const { return "shape"; } };
struct Rect : Shape { double w, h; Rect(double w, double h) : w(w), h(h) {} double area() const override { return w * h; } const char *name() const override { return "rect"; } };
struct Circle : Shape { double r; Circle(double r) : r(r) {} double area() const override { return 3.14159 * r * r; } };
struct Named { virtual ~Named() {} virtual int tag() const { return 1; } };
struct Both : Rect, Named { Both() : Rect(1, 2) {} int tag() const override { return 2; } };
double total(Shape *const *s, int n) { double t = 0; for (int i = 0; i < n; i++) t += s[i]->area(); return t; }
int tag_of(Shape *s) { if (auto *n = dynamic_cast<Named *>(s)) return n->tag(); return 0; }
int main() {
  Shape *s[3] = { new Rect(2, 3), new Circle(1), new Both() };
  std::printf("%f %s %d %d\n", total(s, 3), s[1]->name(), tag_of(s[2]), tag_of(s[0]));
  for (Shape *p : s) delete p;
  return 0;
}
