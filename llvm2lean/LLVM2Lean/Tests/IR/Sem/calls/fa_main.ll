; LLVM's FunctionAttrs infers `memory(none)` for @f, whose callee
; never reads its `byval` copy. LangRef's copy is a read of @g, which @f's memory(none) forbids if the
; copy is @f's: unsupported here (LangRef does not say whose rights judge the copy).
@g = global i64 5
define i64 @take(ptr byval(i64) align 8 %c) memory(none) {
  ret i64 3
}
define i64 @f() memory(none) {
  %r = call i64 @take(ptr byval(i64) align 8 @g)
  ret i64 %r
}
define i32 @main() {
  %r = call i64 @f()
  %t = trunc i64 %r to i32
  ret i32 %t
}
