; P3d F5 mutation: a double result chosen through a pointer kept in memory: ptr is a memory type only from F6 (memTyOk)
define i32 @main() {
entry:
  %d = alloca double, align 8
  %q = alloca ptr, align 8
  store double 2.5, ptr %d, align 8
  store ptr %d, ptr %q, align 8
  %p = load ptr, ptr %q, align 8
  %x = load double, ptr %p, align 8
  %r = fptosi double %x to i32
  ret i32 %r
}
