; rule-6 mutation of UBFreeL (D-0008, i32 main() form of differences/D-0008-align.ll).
; LLVM2Lean: UB "store to read-only memory" at Orc.zero (a LibOk oracle), so UBFreeL fails.
@c = constant i32 5
define i32 @main() {
  store i32 0, ptr @c, align 4
  %v = load i32, ptr @c, align 4
  ret i32 %v
}
