; ModuleID = 'c91-int-provenance-addr.ll'
source_filename = "c91-int-provenance-addr.ll"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @main() local_unnamed_addr #0 {
  %a = alloca i32, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  ret i32 1
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
