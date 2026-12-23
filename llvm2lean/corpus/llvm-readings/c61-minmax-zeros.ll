; `llvm.minnum` and `llvm.maxnum` of +0.0 and -0.0, in both orders, on constants (which
; InstSimplify folds) and on values loaded at run time. The exit code's bits are the signs of
; minnum(+0,-0), minnum(-0,+0), maxnum(+0,-0), maxnum(-0,+0), folded (bits 0-3) and run (4-7):
; 51 when both give -0.0 < +0.0.
; CLANG: yes
; LangRef c46feed:18001-18002: -0.0 is less than +0.0. Ours: -0.0 < +0.0 (`FMinMax.rule`).
; PASSES: instsimplify
declare float @llvm.minnum.f32(float, float)
declare float @llvm.maxnum.f32(float, float)
define i32 @sign(float %x) noinline {
  %b = bitcast float %x to i32
  %s = lshr i32 %b, 31
  ret i32 %s
}
define i32 @code(float %m1, float %m2, float %x1, float %x2) noinline {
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
define i32 @main() {
  %c1 = call float @llvm.minnum.f32(float 0.0, float -0.0)
  %c2 = call float @llvm.minnum.f32(float -0.0, float 0.0)
  %c3 = call float @llvm.maxnum.f32(float 0.0, float -0.0)
  %c4 = call float @llvm.maxnum.f32(float -0.0, float 0.0)
  %k = call i32 @code(float %c1, float %c2, float %c3, float %c4)
  %pz = alloca float
  %nz = alloca float
  store volatile float 0.0, ptr %pz
  store volatile float -0.0, ptr %nz
  %p = load volatile float, ptr %pz
  %n = load volatile float, ptr %nz
  %m1 = call float @llvm.minnum.f32(float %p, float %n)
  %m2 = call float @llvm.minnum.f32(float %n, float %p)
  %x1 = call float @llvm.maxnum.f32(float %p, float %n)
  %x2 = call float @llvm.maxnum.f32(float %n, float %p)
  %r = call i32 @code(float %m1, float %m2, float %x1, float %x2)
  %r4 = shl i32 %r, 4
  %out = or i32 %k, %r4
  ret i32 %out
}
