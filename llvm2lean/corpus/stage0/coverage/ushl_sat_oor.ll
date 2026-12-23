; UB: llvm.ushl.sat on <2 x i8> with shift amounts <1, 8>: lane 0 is 2, lane 1 is poison (a shift amount >= the width, LangRef c46feed:19638-19640), and the branch on it is UB.
define i32 @main() {
entry:
  %v = call <2 x i8> @llvm.ushl.sat.v2i8(<2 x i8> <i8 1, i8 1>, <2 x i8> <i8 1, i8 8>)
  %v0 = extractelement <2 x i8> %v, i64 0
  %c0 = icmp eq i8 %v0, 2
  br i1 %c0, label %lane1, label %bad
lane1:
  %v1 = extractelement <2 x i8> %v, i64 1
  %c1 = icmp eq i8 %v1, 0
  br i1 %c1, label %bad, label %ok
ok:
  ret i32 0
bad:
  ret i32 1
}
declare <2 x i8> @llvm.ushl.sat.v2i8(<2 x i8>, <2 x i8>)
