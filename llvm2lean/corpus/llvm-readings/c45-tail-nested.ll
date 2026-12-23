; As `c40` with `tail`: the callee does not read the `alloca` itself; a function it calls does.
; CLANG: yes
; LangRef c46feed:14193. Ours: UB (`Mem.tailAllocaMsg`).
; PASSES: dse
@gp = global ptr null
define i32 @h() noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @g() noinline {
  %v = call i32 @h()
  ret i32 %v
}
define i32 @f() noinline {
  %a = alloca i32
  store ptr %a, ptr @gp
  store i32 42, ptr %a
  %r = tail call i32 @g()
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
