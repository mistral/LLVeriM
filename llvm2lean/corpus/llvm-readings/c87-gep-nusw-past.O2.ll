; ModuleID = 'c87-gep-nusw-past.ll'
source_filename = "c87-gep-nusw-past.ll"

@g = local_unnamed_addr global [4 x i32] [i32 1, i32 2, i32 3, i32 4]
@off = local_unnamed_addr global i64 64

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #0 {
  %v = load i32, ptr getelementptr inbounds nuw (i8, ptr @g, i64 4), align 4
  %w = load i32, ptr getelementptr inbounds nuw (i8, ptr @g, i64 8), align 4
  %v10 = mul i32 %v, 10
  %r = add i32 %v10, %w
  ret i32 %r
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
