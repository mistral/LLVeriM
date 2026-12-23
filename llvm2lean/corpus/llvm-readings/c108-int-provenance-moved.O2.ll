; ModuleID = 'c108-int-provenance-moved.ll'
source_filename = "c108-int-provenance-moved.ll"

@sink = global i64 0
@sinkp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #0

; Function Attrs: noinline optnone
define i64 @id(i64 %x) local_unnamed_addr #1 {
  ret i64 %x
}

define range(i32 2, 8) i32 @eqprop() local_unnamed_addr {
entry:
  %a = alloca i32, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %c = icmp eq i64 %z, %x
  %spec.select = select i1 %c, i32 2, i32 7
  ret i32 %spec.select
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @licmsink() local_unnamed_addr #2 {
entry:
  %a = alloca i32, align 4
  %k = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %k to ptr
  %e = ptrtoint ptr %a to i64
  store i32 2, ptr %q, align 4
  store i64 %e, ptr @sink, align 8
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef i32 @deadexp() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  ret i32 1
}

define noundef i32 @xfn_callee_assume() local_unnamed_addr {
  %a = alloca i32, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %c.i = icmp eq i64 %z, %x
  call void @llvm.assume(i1 %c.i)
  ret i32 2
}

define range(i32 1, 8) i32 @xfn_caller_eq2() local_unnamed_addr {
entry:
  %a = alloca [2 x i32], align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %w = add i64 %z, 4
  %p1 = inttoptr i64 %w to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x0 = ptrtoint ptr %a to i64
  %c = icmp eq i64 %z, %x0
  br i1 %c, label %yes, label %no

common.ret:                                       ; preds = %no, %yes
  %common.ret.op = phi i32 [ 1, %yes ], [ 7, %no ]
  ret i32 %common.ret.op

yes:                                              ; preds = %entry
  store i64 %z, ptr @sink, align 8
  store i32 2, ptr %p1, align 4
  br label %common.ret

no:                                               ; preds = %entry
  store volatile i64 7, ptr @sink, align 8
  br label %common.ret
}

; Function Attrs: noinline optnone
define internal fastcc void @store2(i64 %r) unnamed_addr #1 {
  %p = inttoptr i64 %r to ptr
  store i32 2, ptr %p, align 4
  ret void
}

define noundef i32 @xfn_optnone() local_unnamed_addr {
  %a = alloca i32, align 4
  %t.i = ptrtoaddr ptr %a to i64
  call fastcc void @store2(i64 %t.i)
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #3 {
  ret i32 0
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #1 = { noinline optnone }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
