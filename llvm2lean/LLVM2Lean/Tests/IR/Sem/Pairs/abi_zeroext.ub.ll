; zeroext (LangRef c46feed:1323-1325): an ABI attribute of the callee's parameter that the call site
; omits, so the callee may rely on an extension of %x the caller did not make.
define i32 @f(i8 zeroext %x) {
  %w = zext i8 %x to i32
  ret i32 %w
}
define i32 @main() {
  %r = call i32 @f(i8 7)
  ret i32 %r
}
