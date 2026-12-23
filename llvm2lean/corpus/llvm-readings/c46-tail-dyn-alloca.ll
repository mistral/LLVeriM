; As `c40` with `tail` and a dynamic `alloca` (a count the caller receives).
; CLANG: yes
; LangRef c46feed:14193. Ours: UB (`Mem.tailAllocaMsg`).
; PASSES: dse
@gp = global ptr null
define i32 @g() noinline {
  %p = load ptr, ptr @gp
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @f(i32 %n) noinline {
  %a = alloca i32, i32 %n
  store ptr %a, ptr @gp
  store i32 42, ptr %a
  %r = tail call i32 @g()
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f(i32 2)
  ret i32 %r
}
