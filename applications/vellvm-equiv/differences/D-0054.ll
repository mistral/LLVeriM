; A zero-byte load and store (`{}`) of a global by a function whose memory(...) is none: no byte is
; read or written. LLVM2Lean v0.3.1 judges the access as a sized one, so the right none forbids it
; (UB); its manual names this a known gap that adds UB (Readings.lean:619-622, Limits.lean:356-359;
; Pairs/KnownGaps.lean `zeroMemNone`; ledger row R55). Vellvm and llubi (c70 @nomodref): ret 3.
@g = global i32 0
define void @nm() noinline memory(none) {
  %v = load {}, ptr @g
  store {} zeroinitializer, ptr @g
  ret void
}
define i32 @main() {
  call void @nm()
  ret i32 3
}
