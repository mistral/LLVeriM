; ret 1: llvm.{u,s}{add,sub}.sat at both bounds and llvm.expect (IBinIntr.satU/satS, Intrinsic.exec).
define i32 @main() {
  %e = call i32 @llvm.expect.i32(i32 3, i32 3)
  %s1 = call i8 @llvm.uadd.sat.i8(i8 200, i8 100)
  %s2 = call i8 @llvm.usub.sat.i8(i8 10, i8 20)
  %s3 = call i8 @llvm.sadd.sat.i8(i8 100, i8 100)
  %s4 = call i8 @llvm.ssub.sat.i8(i8 -100, i8 100)
  %a = zext i8 %s1 to i32
  %b = zext i8 %s2 to i32
  %c = sext i8 %s3 to i32
  %d = sext i8 %s4 to i32
  %t1 = add i32 %a, %b
  %t2 = add i32 %c, %d
  %t3 = add i32 %t1, %t2
  %t4 = add i32 %t3, %e
  ret i32 %t4
}
declare i32 @llvm.expect.i32(i32, i32)
declare i8 @llvm.uadd.sat.i8(i8, i8)
declare i8 @llvm.usub.sat.i8(i8, i8)
declare i8 @llvm.sadd.sat.i8(i8, i8)
declare i8 @llvm.ssub.sat.i8(i8, i8)
