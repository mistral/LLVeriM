; As `c40`, the call `tail` and passing another `alloca` as a `byval` argument: BasicAA's
; rule leaves out a call with a `byval` argument, for every `alloca` of the caller.
; CLANG: yes
; LangRef c46feed:14196-14199: an `alloca` may be passed on as a `byval` argument. Ours: unsupported.
; PASSES: dse
@gp = global ptr null
define i32 @g(ptr byval(i32) align 4 %x) noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @f() noinline {
  %a = alloca i32
  %b = alloca i32
  store i32 7, ptr %b
  store ptr %a, ptr @gp
  store i32 42, ptr %a
  %r = tail call i32 @g(ptr byval(i32) align 4 %b)
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
