; ModuleID = 'c61-minmax-zeros.ll'
source_filename = "c61-minmax-zeros.ll"

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.minnum.f32(float, float) #0

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare float @llvm.maxnum.f32(float, float) #0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define range(i32 0, 2) i32 @sign(float %x) local_unnamed_addr #1 {
  %b = bitcast float %x to i32
  %s = lshr i32 %b, 31
  ret i32 %s
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define range(i32 0, 16) i32 @code(float %m1, float %m2, float %x1, float %x2) local_unnamed_addr #1 {
  %s2 = tail call i32 @sign(float %m2)
  %s3 = tail call i32 @sign(float %x1)
  %s4 = tail call i32 @sign(float %x2)
  %s1 = tail call i32 @sign(float %m1)
  %1 = insertelement <4 x i32> poison, i32 %s1, i64 0
  %2 = insertelement <4 x i32> %1, i32 %s2, i64 1
  %3 = insertelement <4 x i32> %2, i32 %s3, i64 2
  %4 = insertelement <4 x i32> %3, i32 %s4, i64 3
  %5 = shl nuw nsw <4 x i32> %4, <i32 0, i32 1, i32 2, i32 3>
  %6 = tail call i32 @llvm.vector.reduce.or.v4i32(<4 x i32> %5)
  ret i32 %6
}

; Function Attrs: nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite)
define range(i32 0, 256) i32 @main() local_unnamed_addr #2 {
  %k = tail call i32 @code(float -0.000000e+00, float -0.000000e+00, float 0.000000e+00, float 0.000000e+00)
  %pz = alloca float, align 4
  %nz = alloca float, align 4
  store volatile float 0.000000e+00, ptr %pz, align 4
  store volatile float -0.000000e+00, ptr %nz, align 4
  %pz.0.pz.0.pz.0.pz.0.p = load volatile float, ptr %pz, align 4
  %nz.0.nz.0.nz.0.nz.0.n = load volatile float, ptr %nz, align 4
  %m1 = tail call float @llvm.minnum.f32(float %pz.0.pz.0.pz.0.pz.0.p, float %nz.0.nz.0.nz.0.nz.0.n)
  %x1 = tail call float @llvm.maxnum.f32(float %pz.0.pz.0.pz.0.pz.0.p, float %nz.0.nz.0.nz.0.nz.0.n)
  %r = tail call i32 @code(float %m1, float %m1, float %x1, float %x1)
  %r4 = shl nuw nsw i32 %r, 4
  %out = or disjoint i32 %r4, %k
  ret i32 %out
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.vector.reduce.or.v4i32(<4 x i32>) #3

attributes #0 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #2 = { nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite) }
attributes #3 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
