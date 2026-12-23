; ModuleID = 'c111-volatile-unaligned.ll'
source_filename = "c111-volatile-unaligned.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define i32 @ld32(ptr nofree captures(address) %p) local_unnamed_addr #0 {
  %v = load volatile i32, ptr %p, align 1
  ret i32 %v
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @st64(ptr nofree captures(address) %p, i64 %x) local_unnamed_addr #0 {
  store volatile i64 %x, ptr %p, align 4
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @stf(ptr nofree captures(address) %p, double %x) local_unnamed_addr #0 {
  store volatile double %x, ptr %p, align 1
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @stfc(ptr nofree captures(address) %p) local_unnamed_addr #0 {
  store volatile double 1.000000e+00, ptr %p, align 1
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define i32 @pk(ptr nofree captures(address) %p) local_unnamed_addr #0 {
  %f = getelementptr inbounds nuw i8, ptr %p, i64 1
  %v = load volatile i32, ptr %f, align 1
  ret i32 %v
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @pks(ptr nofree captures(address) %p, i32 %x) local_unnamed_addr #0 {
  %f = getelementptr inbounds nuw i8, ptr %p, i64 1
  store volatile i32 %x, ptr %f, align 1
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite)
define i32 @main() local_unnamed_addr #1 {
  %a.sroa.0 = alloca i32, align 4
  store volatile i32 7, ptr %a.sroa.0, align 4
  %a.sroa.0.0.a.sroa.0.0.a.sroa.0.0.a.sroa.0.0.a.sroa.0.1.v = load volatile i32, ptr %a.sroa.0, align 4
  ret i32 %a.sroa.0.0.a.sroa.0.0.a.sroa.0.0.a.sroa.0.0.a.sroa.0.1.v
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #1 = { nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite) }
