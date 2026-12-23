; ModuleID = 'c95-int-provenance-late-exposure.ll'
source_filename = "c95-int-provenance-late-exposure.ll"

@sink = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @late() local_unnamed_addr #0 {
  %a = alloca i32, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %q, align 4
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @early() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  ret i32 2
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define noundef i32 @loop() local_unnamed_addr #1 {
entry:
  %a = alloca i32, align 4
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  ret i32 2
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #2 {
  ret i32 0
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
