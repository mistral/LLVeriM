; ModuleID = 'll/ptr_cmp_objects.O0raw.ll'
source_filename = "src/ptr_cmp_objects.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @before(ptr noundef %p, ptr noundef %q) #0 {
entry:
  %cmp = icmp ult ptr %p, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @adjacent(ptr noundef %p, ptr noundef %q) #0 {
entry:
  %add.ptr = getelementptr inbounds i32, ptr %p, i64 1
  %cmp = icmp eq ptr %add.ptr, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  store i32 2, ptr %b, align 4
  %call = call i32 @before(ptr noundef %a, ptr noundef %b)
  %call1 = call i32 @adjacent(ptr noundef %a, ptr noundef %b)
  %mul = mul nsw i32 2, %call1
  %add = add nsw i32 %call, %mul
  ret i32 %add
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
