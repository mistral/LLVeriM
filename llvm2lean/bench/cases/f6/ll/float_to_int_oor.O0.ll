; ModuleID = 'll/float_to_int_oor.O0raw.ll'
source_filename = "src/float_to_int_oor.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@.str = private unnamed_addr constant [19 x i8] c"%d %d %d %u %u %d\0A\00", align 1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @to_i32(double noundef %x) #0 {
entry:
  %conv = fptosi double %x to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @to_u32(double noundef %x) #0 {
entry:
  %conv = fptoui double %x to i32
  ret i32 %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local signext i8 @to_i8(float noundef %x) #0 {
entry:
  %conv = fptosi float %x to i8
  ret i8 %conv
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @to_i32(double noundef -1.239000e+02)
  %call1 = call i32 @to_i32(double noundef f0x41E0000000000000)
  %call2 = call i32 @to_i32(double noundef f0xC1E00000001CCCCD)
  %call3 = call i32 @to_u32(double noundef f0x41EFFFFFFFF00000)
  %call4 = call i32 @to_u32(double noundef -7.500000e-01)
  %call5 = call signext i8 @to_i8(float noundef -1.289000e+02)
  %conv = sext i8 %call5 to i32
  %call6 = call i32 (ptr, ...) @printf(ptr noundef @.str, i32 noundef %call, i32 noundef %call1, i32 noundef %call2, i32 noundef %call3, i32 noundef %call4, i32 noundef %conv)
  %add = add nsw i32 %call, 200
  %and = and i32 %add, 255
  ret i32 %and
}

declare i32 @printf(ptr noundef, ...) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
