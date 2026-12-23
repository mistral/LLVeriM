; inreg at the call site only, on a call through a function pointer (LangRef c46feed:1323-1325): the
; rule holds of indirect calls as of direct ones.
define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() {
  %slot = alloca ptr, align 8
  store ptr @f, ptr %slot, align 8
  %fp = load ptr, ptr %slot, align 8
  %r = call i32 %fp(i32 inreg 7)
  ret i32 %r
}
