; llvm.minnum / llvm.maxnum of +0.0 and -0.0, in both orders: -0.0 < +0.0 (LangRef
; c46feed:18001-18002), which x86-64 follows (docs: readings of LangRef,
; "Signed zeros in llvm.minnum and llvm.maxnum"). The exit code's bits are the signs of
; minnum(+0,-0), minnum(-0,+0), maxnum(+0,-0), maxnum(-0,+0): 3.
declare float @llvm.minnum.f32(float, float)
declare float @llvm.maxnum.f32(float, float)
define i32 @sign(float %x) noinline {
  %b = bitcast float %x to i32
  %s = lshr i32 %b, 31
  ret i32 %s
}
define i32 @main() {
  %pz = alloca float
  %nz = alloca float
  store float 0.0, ptr %pz
  store float -0.0, ptr %nz
  %p = load float, ptr %pz
  %n = load float, ptr %nz
  %m1 = call float @llvm.minnum.f32(float %p, float %n)
  %m2 = call float @llvm.minnum.f32(float %n, float %p)
  %x1 = call float @llvm.maxnum.f32(float %p, float %n)
  %x2 = call float @llvm.maxnum.f32(float %n, float %p)
  %s1 = call i32 @sign(float %m1)
  %s2 = call i32 @sign(float %m2)
  %s3 = call i32 @sign(float %x1)
  %s4 = call i32 @sign(float %x2)
  %t2 = shl i32 %s2, 1
  %t3 = shl i32 %s3, 2
  %t4 = shl i32 %s4, 3
  %u1 = or i32 %s1, %t2
  %u2 = or i32 %u1, %t3
  %u3 = or i32 %u2, %t4
  ret i32 %u3
}
