; P3d F3: instrF3: load of an uninitialised alloca, then freeze (F3fr only)
define i32 @main() {
  %p = alloca i32, align 8
  %x = load i32, ptr %p, align 4
  %f = freeze i32 %x
  %r = and i32 %f, 0
  ret i32 %r
}
