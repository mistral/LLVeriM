; ret 255: llvm.ushl.sat/llvm.sshl.sat, the exact shift clamped to the type's range (LangRef c46feed:19569-19652), one bit per group: exact and saturating unsigned shifts, the largest shift amount (w - 1), signed saturation up and down, the LangRef i4 examples, i1, and <2 x i8> vectors lane by lane.
define i32 @main() {
  %u1 = call i8 @llvm.ushl.sat.i8(i8 1, i8 3)
  %c1 = icmp eq i8 %u1, 8
  %u2 = call i8 @llvm.ushl.sat.i8(i8 -56, i8 1)
  %c2 = icmp eq i8 %u2, -1
  %u3 = call i8 @llvm.ushl.sat.i8(i8 1, i8 7)
  %c3a = icmp eq i8 %u3, -128
  %u4 = call i8 @llvm.ushl.sat.i8(i8 3, i8 7)
  %c3b = icmp eq i8 %u4, -1
  %c3 = and i1 %c3a, %c3b
  %s1 = call i8 @llvm.sshl.sat.i8(i8 1, i8 6)
  %c4a = icmp eq i8 %s1, 64
  %s2 = call i8 @llvm.sshl.sat.i8(i8 1, i8 7)
  %c4b = icmp eq i8 %s2, 127
  %c4 = and i1 %c4a, %c4b
  %s3 = call i8 @llvm.sshl.sat.i8(i8 -1, i8 7)
  %c5a = icmp eq i8 %s3, -128
  %s4 = call i8 @llvm.sshl.sat.i8(i8 -2, i8 7)
  %c5b = icmp eq i8 %s4, -128
  %s5 = call i8 @llvm.sshl.sat.i8(i8 -64, i8 1)
  %c5c = icmp eq i8 %s5, -128
  %c5ab = and i1 %c5a, %c5b
  %c5 = and i1 %c5ab, %c5c
  %x1 = call i4 @llvm.sshl.sat.i4(i4 2, i4 2)
  %c6a = icmp eq i4 %x1, 7
  %x2 = call i4 @llvm.sshl.sat.i4(i4 -5, i4 1)
  %c6b = icmp eq i4 %x2, -8
  %x3 = call i4 @llvm.ushl.sat.i4(i4 3, i4 3)
  %c6c = icmp eq i4 %x3, -1
  %c6ab = and i1 %c6a, %c6b
  %c6 = and i1 %c6ab, %c6c
  %y1 = call i1 @llvm.ushl.sat.i1(i1 true, i1 false)
  %y2 = call i1 @llvm.sshl.sat.i1(i1 true, i1 false)
  %c7 = and i1 %y1, %y2
  %vu = call <2 x i8> @llvm.ushl.sat.v2i8(<2 x i8> <i8 3, i8 100>, <2 x i8> <i8 2, i8 2>)
  %vs = call <2 x i8> @llvm.sshl.sat.v2i8(<2 x i8> <i8 -3, i8 50>, <2 x i8> <i8 1, i8 2>)
  %vu0 = extractelement <2 x i8> %vu, i64 0
  %vu1 = extractelement <2 x i8> %vu, i64 1
  %vs0 = extractelement <2 x i8> %vs, i64 0
  %vs1 = extractelement <2 x i8> %vs, i64 1
  %c8a = icmp eq i8 %vu0, 12
  %c8b = icmp eq i8 %vu1, -1
  %c8c = icmp eq i8 %vs0, -6
  %c8d = icmp eq i8 %vs1, 127
  %c8ab = and i1 %c8a, %c8b
  %c8cd = and i1 %c8c, %c8d
  %c8 = and i1 %c8ab, %c8cd
  %m0 = zext i1 %c1 to i32
  %b1 = zext i1 %c2 to i32
  %m1 = shl i32 %b1, 1
  %b2 = zext i1 %c3 to i32
  %m2 = shl i32 %b2, 2
  %b3 = zext i1 %c4 to i32
  %m3 = shl i32 %b3, 3
  %b4 = zext i1 %c5 to i32
  %m4 = shl i32 %b4, 4
  %b5 = zext i1 %c6 to i32
  %m5 = shl i32 %b5, 5
  %b6 = zext i1 %c7 to i32
  %m6 = shl i32 %b6, 6
  %b7 = zext i1 %c8 to i32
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
declare i8 @llvm.ushl.sat.i8(i8, i8)
declare i8 @llvm.sshl.sat.i8(i8, i8)
declare i4 @llvm.ushl.sat.i4(i4, i4)
declare i4 @llvm.sshl.sat.i4(i4, i4)
declare i1 @llvm.ushl.sat.i1(i1, i1)
declare i1 @llvm.sshl.sat.i1(i1, i1)
declare <2 x i8> @llvm.ushl.sat.v2i8(<2 x i8>, <2 x i8>)
declare <2 x i8> @llvm.sshl.sat.v2i8(<2 x i8>, <2 x i8>)
