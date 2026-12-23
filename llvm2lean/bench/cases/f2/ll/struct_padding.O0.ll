; ModuleID = 'll/struct_padding.O0raw.ll'
source_filename = "src/struct_padding.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.S = type { i8, i32 }

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @same(ptr noundef %x, ptr noundef %y) #0 {
entry:
  %call = call i32 @memcmp(ptr noundef %x, ptr noundef %y, i64 noundef 8)
  %cmp = icmp eq i32 %call, 0
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}

declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %z1 = alloca %struct.S, align 4
  %z2 = alloca %struct.S, align 4
  %u1 = alloca %struct.S, align 4
  %u2 = alloca %struct.S, align 4
  call void @llvm.memset.p0.i64(ptr align 4 %z1, i8 0, i64 8, i1 false)
  call void @llvm.memset.p0.i64(ptr align 4 %z2, i8 0, i64 8, i1 false)
  %c = getelementptr inbounds nuw %struct.S, ptr %z1, i32 0, i32 0
  store i8 7, ptr %c, align 4
  %i = getelementptr inbounds nuw %struct.S, ptr %z1, i32 0, i32 1
  store i32 9, ptr %i, align 4
  %c1 = getelementptr inbounds nuw %struct.S, ptr %z2, i32 0, i32 0
  store i8 7, ptr %c1, align 4
  %i2 = getelementptr inbounds nuw %struct.S, ptr %z2, i32 0, i32 1
  store i32 9, ptr %i2, align 4
  %c3 = getelementptr inbounds nuw %struct.S, ptr %u1, i32 0, i32 0
  store i8 7, ptr %c3, align 4
  %i4 = getelementptr inbounds nuw %struct.S, ptr %u1, i32 0, i32 1
  store i32 9, ptr %i4, align 4
  %c5 = getelementptr inbounds nuw %struct.S, ptr %u2, i32 0, i32 0
  store i8 7, ptr %c5, align 4
  %i6 = getelementptr inbounds nuw %struct.S, ptr %u2, i32 0, i32 1
  store i32 9, ptr %i6, align 4
  %call = call i32 @same(ptr noundef %z1, ptr noundef %z2)
  %call7 = call i32 @same(ptr noundef %u1, ptr noundef %u2)
  %mul = mul nsw i32 2, %call7
  %add = add nsw i32 %call, %mul
  ret i32 %add
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{i32 7, !"frame-pointer", i32 2}
!4 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
