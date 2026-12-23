; Control of calls/fa_main.ll (a known incompleteness): the copying caller is memory(read).
; LLVM's FunctionAttrs infers `memory(none)` for @f, whose callee
; never reads its `byval` copy. LangRef's copy is a read of @g: UB here (known incompleteness).
@g = global i64 5
define i64 @take(ptr byval(i64) align 8 %c) memory(none) {
  ret i64 3
}
define i64 @f() memory(read) {
  %r = call i64 @take(ptr byval(i64) align 8 @g)
  ret i64 %r
}
define i32 @main() {
  %r = call i64 @f()
  %t = trunc i64 %r to i32
  ret i32 %t
}
