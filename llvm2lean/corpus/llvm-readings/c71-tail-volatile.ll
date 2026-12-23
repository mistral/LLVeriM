; As `c01`, the callee's load from the caller's `alloca` volatile: BasicAA answers `NoModRef` for
; the `tail` call whatever the callee's access, and DSE deletes the caller's store
; (`c71-tail-volatile.dse.ll`).
; CLANG: yes
; LangRef c46feed:14193: "Both markers imply that the callee does not access any value derived
; from the caller's stack frame". Ours (0.2.0): `unsupported` (`volatileReaches`); the reading
; this case supports: UB, as `c01`.
; PASSES: dse
define i32 @g(ptr %p) noinline {
  %v = load volatile i32, ptr %p
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}
