; Over-approximation (docs: readings of LangRef, "undef read as poison"): undef is poison.
; `or i32 undef, -1` is -1 for every choice of the undef in LLVM, poison here, so the branch is UB
; here only.
define i32 @main() {
  %x = or i32 undef, -1
  %c = icmp eq i32 %x, -1
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}
