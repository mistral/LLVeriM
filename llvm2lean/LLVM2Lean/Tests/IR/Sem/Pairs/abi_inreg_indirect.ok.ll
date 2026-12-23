; inreg on both sides of an indirect call.
define i32 @f(i32 inreg %x) {
  ret i32 %x
}
define i32 @main() {
  %slot = alloca ptr, align 8
  store ptr @f, ptr %slot, align 8
  %fp = load ptr, ptr %slot, align 8
  %r = call i32 %fp(i32 inreg 7)
  ret i32 %r
}
