; ModuleID = 'c100-initializes-caller-readonly.ll'
source_filename = "c100-initializes-caller-readonly.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @f(ptr nofree readnone captures(none) initializes((0, 4)) %p) #0 {
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read)
define noundef i32 @g(ptr nofree readonly captures(none) %p) #1 {
  call void @f(ptr %p)
  %v = load i32, ptr %p, align 4
  ret i32 0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() #2 {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
