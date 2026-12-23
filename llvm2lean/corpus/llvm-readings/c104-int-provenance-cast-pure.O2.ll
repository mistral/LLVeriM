; ModuleID = 'c104-int-provenance-cast-pure.ll'
source_filename = "c104-int-provenance-cast-pure.ll"

@sink = local_unnamed_addr global i64 0
@sinkp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @two_casts() local_unnamed_addr #0 {
  %a = alloca i32, align 4
  %ai = ptrtoaddr ptr %a to i64
  %p1 = inttoptr i64 %ai to ptr
  store ptr %p1, ptr @sinkp, align 8
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %p1, align 4
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @loop_cast() local_unnamed_addr #0 {
body.1:
  %a = alloca i32, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %q, align 4
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #1 {
  ret i32 0
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
