; D-0037, pointer instance: `freeze ptr poison` is Vellvm's null (the draw handler's default) and
; LLVM2Lean's provenance-free `noprov c`, c the oracle's choice (0 at Orc.zero). ptrtoint exposes
; the address: i32 0 in Vellvm; c truncated to i32 in LLVM2Lean
; (Equiv/Differences/D0037Ptr.lean, Equiv/Sim/FreezePtrFr.lean).

define i32 @main() {
entry:
  %p = freeze ptr poison
  %a = ptrtoint ptr %p to i64
  %r = trunc i64 %a to i32
  ret i32 %r
}
