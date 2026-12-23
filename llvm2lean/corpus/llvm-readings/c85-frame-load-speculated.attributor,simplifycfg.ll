; ModuleID = 'c85-frame-load-speculated.ll'
source_filename = "c85-frame-load-speculated.ll"

@flag = global i32 0
@cnt = global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn
define noundef nonnull align 4 dereferenceable(4) ptr @leak() #0 {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %k = load i32, ptr @cnt, align 4
  %k1 = add i32 %k, 1
  store i32 %k1, ptr @cnt, align 4
  ret ptr %a
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn
define i32 @main() #1 {
entry:
  %p = call align 4 ptr @leak() #2
  %c0 = load i32, ptr @flag, align 4
  %c = icmp ne i32 %c0, 0
  %v = load i32, ptr %p, align 4
  %spec.select = select i1 %c, i32 %v, i32 5
  %n = load i32, ptr @cnt, align 4
  %s = add i32 %spec.select, %n
  ret i32 %s
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn }
attributes #2 = { nofree nosync nounwind willreturn }
