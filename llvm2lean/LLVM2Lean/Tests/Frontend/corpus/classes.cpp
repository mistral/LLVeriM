// C++ classes: constructors/destructors, returning objects by value (sret), copy/move,
// operator overloading, static members, references.
#include <cstdio>
struct Vec3 {
  double x, y, z;
  Vec3(double x, double y, double z) : x(x), y(y), z(z) {}
  Vec3 operator+(const Vec3 &o) const { return Vec3(x + o.x, y + o.y, z + o.z); }
  double dot(const Vec3 &o) const { return x * o.x + y * o.y + z * o.z; }
};
struct Tracker {
  static int live;
  int id; long payload[4];
  explicit Tracker(int id) : id(id), payload{1, 2, 3, 4} { ++live; }
  Tracker(const Tracker &o) : id(o.id + 100), payload{o.payload[0], 0, 0, 0} { ++live; }
  Tracker(Tracker &&o) noexcept : id(o.id), payload{} { o.id = -1; ++live; }
  ~Tracker() { --live; std::printf("~Tracker %d\n", id); }
};
int Tracker::live = 0;
Tracker make(int i) { return Tracker(i); }
Tracker pass_through(Tracker t) { return t; }
int sum_ids(const Tracker &a, Tracker b) { return a.id + b.id; }
int main() {
  Vec3 a(1, 2, 3), b(4, 5, 6);
  Tracker t = make(7);
  Tracker u = pass_through(make(8));
  std::printf("%f %d %d\n", (a + b).dot(a), sum_ids(t, u), Tracker::live);
  return 0;
}
