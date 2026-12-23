; UB: llvm.bitreverse of <i8 1, i8 poison>: lane 0 is -128, lane 1 stays poison, and the branch on it is UB.
define i32 @main() {
entry:
  %v = call <2 x i8> @llvm.bitreverse.v2i8(<2 x i8> <i8 1, i8 poison>)
  %v0 = extractelement <2 x i8> %v, i64 0
  %c0 = icmp eq i8 %v0, -128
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
declare <2 x i8> @llvm.bitreverse.v2i8(<2 x i8>)
