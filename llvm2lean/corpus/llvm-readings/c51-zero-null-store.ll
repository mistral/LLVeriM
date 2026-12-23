; A zero-size store (`{}`) to a constant null: SimplifyCFG turns a store to null into
; `unreachable` at any size (`markAliveBlocks`), and `f` keeps only the other path.
; CLANG: no
; LangRef c46feed:4874-4876, 3838-3840, 3849-3850. Ours: UB.
; PASSES: simplifycfg
define i32 @f(i1 %c) noinline {
entry:
  br i1 %c, label %bad, label %ok
bad:
  store {} zeroinitializer, ptr null
  ret i32 1
ok:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}
