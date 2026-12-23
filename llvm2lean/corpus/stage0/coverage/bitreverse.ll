; ret 255: llvm.bitreverse (bit M moves to bit N-M-1, LangRef c46feed:18726-18729), one bit per check: i8 (the LangRef example 0b10110110), i16, i32, i1, i24 (a width not a multiple of 8), i64, and a <2 x i8> vector lane by lane.
define i32 @main() {
  %a = call i8 @llvm.bitreverse.i8(i8 1)
  %ca = icmp eq i8 %a, -128
  %b = call i8 @llvm.bitreverse.i8(i8 -74)
  %cb = icmp eq i8 %b, 109
  %c = call i16 @llvm.bitreverse.i16(i16 255)
  %cc = icmp eq i16 %c, -256
  %d = call i32 @llvm.bitreverse.i32(i32 42)
  %cd = icmp eq i32 %d, 1409286144
  %e = call i1 @llvm.bitreverse.i1(i1 true)
  %f = call i24 @llvm.bitreverse.i24(i24 1)
  %cf = icmp eq i24 %f, -8388608
  %g = call i64 @llvm.bitreverse.i64(i64 1)
  %cg = icmp eq i64 %g, -9223372036854775808
  %v = call <2 x i8> @llvm.bitreverse.v2i8(<2 x i8> <i8 1, i8 3>)
  %v0 = extractelement <2 x i8> %v, i64 0
  %v1 = extractelement <2 x i8> %v, i64 1
  %cv0 = icmp eq i8 %v0, -128
  %cv1 = icmp eq i8 %v1, -64
  %cv = and i1 %cv0, %cv1
  %m0 = zext i1 %ca to i32
  %b1 = zext i1 %cb to i32
  %m1 = shl i32 %b1, 1
  %b2 = zext i1 %cc to i32
  %m2 = shl i32 %b2, 2
  %b3 = zext i1 %cd to i32
  %m3 = shl i32 %b3, 3
  %b4 = zext i1 %e to i32
  %m4 = shl i32 %b4, 4
  %b5 = zext i1 %cf to i32
  %m5 = shl i32 %b5, 5
  %b6 = zext i1 %cg to i32
  %m6 = shl i32 %b6, 6
  %b7 = zext i1 %cv to i32
  %m7 = shl i32 %b7, 7
  %r1 = or i32 %m0, %m1
  %r2 = or i32 %r1, %m2
  %r3 = or i32 %r2, %m3
  %r4 = or i32 %r3, %m4
  %r5 = or i32 %r4, %m5
  %r6 = or i32 %r5, %m6
  %r7 = or i32 %r6, %m7
  ret i32 %r7
}
declare i8 @llvm.bitreverse.i8(i8)
declare i16 @llvm.bitreverse.i16(i16)
declare i32 @llvm.bitreverse.i32(i32)
declare i1 @llvm.bitreverse.i1(i1)
declare i24 @llvm.bitreverse.i24(i24)
declare i64 @llvm.bitreverse.i64(i64)
declare <2 x i8> @llvm.bitreverse.v2i8(<2 x i8>)
