; UB: llvm.sshl.sat.i32(1, -1): the shift amount is read unsigned, 2^32 - 1 >= 32, so the result is poison (LangRef c46feed:19592-19594), and the branch on it is UB.
define i32 @main() {
  %r = call i32 @llvm.sshl.sat.i32(i32 1, i32 -1)
  %c = icmp eq i32 %r, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 0
}
declare i32 @llvm.sshl.sat.i32(i32, i32)
