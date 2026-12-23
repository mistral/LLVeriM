; ModuleID = 'c61-minmax-zeros.ll'
source_filename = "c61-minmax-zeros.ll"

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.minnum.f32(float, float) #0

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.maxnum.f32(float, float) #0

; Function Attrs: noinline
define i32 @sign(float %x) #1 {
  %b = bitcast float %x to i32
  %s = lshr i32 %b, 31
  ret i32 %s
}

; Function Attrs: noinline
define i32 @code(float %m1, float %m2, float %x1, float %x2) #1 {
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
  %k = call i32 @code(float -0.000000e+00, float -0.000000e+00, float 0.000000e+00, float 0.000000e+00)
  %pz = alloca float, align 4
  %nz = alloca float, align 4
  store volatile float 0.000000e+00, ptr %pz, align 4
  store volatile float -0.000000e+00, ptr %nz, align 4
  %p = load volatile float, ptr %pz, align 4
  %n = load volatile float, ptr %nz, align 4
  %m1 = call float @llvm.minnum.f32(float %p, float %n)
  %m2 = call float @llvm.minnum.f32(float %n, float %p)
  %x1 = call float @llvm.maxnum.f32(float %p, float %n)
  %x2 = call float @llvm.maxnum.f32(float %n, float %p)
  %r = call i32 @code(float %m1, float %m2, float %x1, float %x2)
  %r4 = shl i32 %r, 4
  %out = or i32 %k, %r4
  ret i32 %out
}

attributes #0 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #1 = { noinline }
