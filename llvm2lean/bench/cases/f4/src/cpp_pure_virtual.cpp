// F4 cpp_pure_virtual: Base's constructor calls the pure virtual id() through a noinline member;
// during Base's construction the object's vtable is Base's, whose id slot is __cxa_pure_virtual.
extern "C" int printf(const char *, ...);
struct Base {
  Base() { init(); }
  __attribute__((noinline)) void init() { printf("init %d\n", id()); }
  virtual int id() const = 0;
  virtual ~Base() {}
};
struct Derived : Base { int id() const override { return 7; } };
int main() { Derived d; return d.id(); }
