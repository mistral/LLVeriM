; ModuleID = 'src/matmul_2d_past.c'
source_filename = "src/matmul_2d_past.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@__const.main.a = private unnamed_addr constant [2 x [3 x i32]] [[3 x i32] [i32 1, i32 2, i32 3], [3 x i32] [i32 4, i32 5, i32 6]], align 16
@__const.main.b = private unnamed_addr constant [3 x [2 x i32]] [[2 x i32] [i32 1, i32 0], [2 x i32] [i32 0, i32 1], [2 x i32] [i32 1, i32 1]], align 16

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @matmul(ptr nofree noundef writeonly captures(none) initializes((0, 16)) %c, ptr nofree noundef readonly captures(none) %a, ptr nofree noundef readonly captures(none) %b) local_unnamed_addr #0 {
entry:
  %0 = load i32, ptr %a, align 4, !tbaa !9
  %1 = load i32, ptr %b, align 4, !tbaa !9
  %mul = mul nsw i32 %1, %0
  %arrayidx10.1 = getelementptr inbounds nuw i8, ptr %a, i64 4
  %2 = load i32, ptr %arrayidx10.1, align 4, !tbaa !9
  %gep.1 = getelementptr inbounds nuw i8, ptr %b, i64 8
  %3 = load i32, ptr %gep.1, align 4, !tbaa !9
  %mul.1 = mul nsw i32 %3, %2
  %add.1 = add nsw i32 %mul.1, %mul
  %arrayidx10.2 = getelementptr inbounds nuw i8, ptr %a, i64 8
  %4 = load i32, ptr %arrayidx10.2, align 4, !tbaa !9
  %gep.2 = getelementptr inbounds nuw i8, ptr %b, i64 16
  %5 = load i32, ptr %gep.2, align 4, !tbaa !9
  %mul.2 = mul nsw i32 %5, %4
  %add.2 = add nsw i32 %mul.2, %add.1
  store i32 %add.2, ptr %c, align 4, !tbaa !9
  %invariant.gep.1 = getelementptr inbounds nuw i8, ptr %b, i64 4
  %6 = load i32, ptr %a, align 4, !tbaa !9
  %7 = load i32, ptr %invariant.gep.1, align 4, !tbaa !9
  %mul.141 = mul nsw i32 %7, %6
  %8 = load i32, ptr %arrayidx10.1, align 4, !tbaa !9
  %gep.1.1 = getelementptr inbounds nuw i8, ptr %b, i64 12
  %9 = load i32, ptr %gep.1.1, align 4, !tbaa !9
  %mul.1.1 = mul nsw i32 %9, %8
  %add.1.1 = add nsw i32 %mul.1.1, %mul.141
  %10 = load i32, ptr %arrayidx10.2, align 4, !tbaa !9
  %gep.2.1 = getelementptr inbounds nuw i8, ptr %b, i64 20
  %11 = load i32, ptr %gep.2.1, align 4, !tbaa !9
  %mul.2.1 = mul nsw i32 %11, %10
  %add.2.1 = add nsw i32 %mul.2.1, %add.1.1
  %arrayidx18.1 = getelementptr inbounds nuw i8, ptr %c, i64 4
  store i32 %add.2.1, ptr %arrayidx18.1, align 4, !tbaa !9
  %arrayidx.1 = getelementptr inbounds nuw i8, ptr %a, i64 12
  %arrayidx16.1 = getelementptr inbounds nuw i8, ptr %c, i64 8
  %12 = load i32, ptr %arrayidx.1, align 4, !tbaa !9
  %13 = load i32, ptr %b, align 4, !tbaa !9
  %mul.143 = mul nsw i32 %13, %12
  %arrayidx10.1.144 = getelementptr inbounds nuw i8, ptr %a, i64 16
  %14 = load i32, ptr %arrayidx10.1.144, align 4, !tbaa !9
  %15 = load i32, ptr %gep.1, align 4, !tbaa !9
  %mul.1.146 = mul nsw i32 %15, %14
  %add.1.147 = add nsw i32 %mul.1.146, %mul.143
  %arrayidx10.2.148 = getelementptr inbounds nuw i8, ptr %a, i64 20
  %16 = load i32, ptr %arrayidx10.2.148, align 4, !tbaa !9
  %17 = load i32, ptr %gep.2, align 4, !tbaa !9
  %mul.2.150 = mul nsw i32 %17, %16
  %add.2.151 = add nsw i32 %mul.2.150, %add.1.147
  store i32 %add.2.151, ptr %arrayidx16.1, align 4, !tbaa !9
  %18 = load i32, ptr %arrayidx.1, align 4, !tbaa !9
  %19 = load i32, ptr %invariant.gep.1, align 4, !tbaa !9
  %mul.141.1 = mul nsw i32 %19, %18
  %20 = load i32, ptr %arrayidx10.1.144, align 4, !tbaa !9
  %21 = load i32, ptr %gep.1.1, align 4, !tbaa !9
  %mul.1.1.1 = mul nsw i32 %21, %20
  %add.1.1.1 = add nsw i32 %mul.1.1.1, %mul.141.1
  %22 = load i32, ptr %arrayidx10.2.148, align 4, !tbaa !9
  %23 = load i32, ptr %gep.2.1, align 4, !tbaa !9
  %mul.2.1.1 = mul nsw i32 %23, %22
  %add.2.1.1 = add nsw i32 %mul.2.1.1, %add.1.1.1
  %arrayidx18.1.1 = getelementptr inbounds nuw i8, ptr %c, i64 12
  store i32 %add.2.1.1, ptr %arrayidx18.1.1, align 4, !tbaa !9
  ret void
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @at(ptr nofree noundef readonly captures(none) %a, i32 noundef %i, i32 noundef %j) local_unnamed_addr #2 {
entry:
  %idxprom = sext i32 %i to i64
  %arrayidx = getelementptr inbounds [12 x i8], ptr %a, i64 %idxprom
  %idxprom1 = sext i32 %j to i64
  %arrayidx2 = getelementptr inbounds [4 x i8], ptr %arrayidx, i64 %idxprom1
  %0 = load i32, ptr %arrayidx2, align 4, !tbaa !9
  ret i32 %0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #3 {
entry:
  %c = alloca [2 x [2 x i32]], align 16
  call void @llvm.lifetime.start.p0(ptr nonnull %c) #4
  call void @matmul(ptr noundef nonnull %c, ptr noundef nonnull @__const.main.a, ptr noundef nonnull @__const.main.b)
  %0 = load i32, ptr %c, align 16, !tbaa !9
  %arrayidx5 = getelementptr inbounds nuw i8, ptr %c, i64 4
  %1 = load i32, ptr %arrayidx5, align 4, !tbaa !9
  %mul = shl nsw i32 %1, 1
  %add = add nsw i32 %mul, %0
  %arrayidx6 = getelementptr inbounds nuw i8, ptr %c, i64 8
  %2 = load i32, ptr %arrayidx6, align 8, !tbaa !9
  %mul8 = mul nsw i32 %2, 3
  %add9 = add nsw i32 %add, %mul8
  %arrayidx11 = getelementptr inbounds nuw i8, ptr %c, i64 12
  %3 = load i32, ptr %arrayidx11, align 4, !tbaa !9
  %mul12 = shl nsw i32 %3, 2
  %add13 = add nsw i32 %add9, %mul12
  %call = tail call i32 @at(ptr noundef nonnull @__const.main.a, i32 noundef 1, i32 noundef 3)
  %mul15 = mul nsw i32 %call, 10
  %add16 = add nsw i32 %add13, %mul15
  call void @llvm.lifetime.end.p0(ptr nonnull %c) #4
  ret i32 %add16
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 7, !"PIE Level", i32 2}
!2 = !{i32 7, !"uwtable", i32 2}
!3 = !{!"clang version 23.1.6 (https://github.com/llvm/llvm-project 5b10d2d74929eae78912771222c9855af97496f4)"}
!4 = !{!5, !6, i64 0}
!5 = !{!"__libc_errno", !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{!6, !6, i64 0}
