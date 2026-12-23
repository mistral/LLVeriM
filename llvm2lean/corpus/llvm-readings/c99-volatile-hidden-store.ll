; A `tail` callee's volatile store into its caller's `alloca`, one entry function each (`main`
; returns 0). `plain`: the call passes no `byval` argument; BasicAA answers `NoModRef` for the
; `alloca` and the call (`BasicAliasAnalysis.cpp:943-947`), and `-O2` folds the caller's reload to
; its own store, 1 (`c99-volatile-hidden-store.O2.ll`). `byval`: the call also passes a `byval`
; argument, BasicAA's rule leaves it out, and `-O2` keeps the reload. llubi ignores the `tail`
; marker: each entry exits 2 on the input.
; ENTRIES: plain byval
; CLANG: no
; LangRef c46feed:14193-14195: a `tail` callee accesses nothing of the caller's frame. Ours: UB from
; `plain`, the volatile store judged as a plain one (R27); `unsupported` from `byval`
; (`StG.volatileReaches` accepts a hidden block only when `noModRef`; R28).
define void @g(ptr %p) noinline {
  store volatile i32 2, ptr %p
  ret void
}
define void @gb(ptr %p, ptr byval(i32) %b) noinline {
  store volatile i32 2, ptr %p
  ret void
}
define i32 @plain() {
  %a = alloca i32
  store i32 1, ptr %a
  tail call void @g(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @byval() {
  %a = alloca i32
  %b = alloca i32
  store i32 0, ptr %b
  store i32 1, ptr %a
  tail call void @gb(ptr %a, ptr byval(i32) %b)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}
