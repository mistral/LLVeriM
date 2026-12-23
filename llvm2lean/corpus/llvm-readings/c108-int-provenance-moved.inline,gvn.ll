; ModuleID = 'c108-int-provenance-moved.ll'
source_filename = "c108-int-provenance-moved.ll"

@sink = global i64 0
@sinkp = global ptr null

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #0

; Function Attrs: noinline optnone
define i64 @id(i64 %x) #1 {
  ret i64 %x
}

define i32 @eqprop() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %c = icmp eq i64 %x, %z
  br i1 %c, label %yes, label %no

yes:                                              ; preds = %entry
  store i32 2, ptr %p1, align 4
  ret i32 1

no:                                               ; preds = %entry
  ret i32 7
}

define i32 @licmsink() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  br label %head

head:                                             ; preds = %latch, %entry
  %v1 = phi i32 [ 1, %entry ], [ %v, %latch ]
  %i = phi i32 [ 0, %entry ], [ 1, %latch ]
  %e = ptrtoint ptr %a to i64
  %second = icmp eq i32 %i, 1
  br i1 %second, label %use, label %latch

use:                                              ; preds = %head
  store i32 2, ptr %a, align 4
  br label %latch

latch:                                            ; preds = %use, %head
  %v = phi i32 [ 2, %use ], [ %v1, %head ]
  br i1 %second, label %exit, label %head

exit:                                             ; preds = %latch
  store i64 %e, ptr @sink, align 8
  ret i32 %v
}

define i32 @deadexp() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %e = ptrtoint ptr %a to i64
  store i32 2, ptr %a, align 4
  ret i32 2
}

define i32 @xfn_callee_assume() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %p1 = inttoptr i64 %z to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x = ptrtoint ptr %a to i64
  store i64 %x, ptr @sink, align 8
  %c.i = icmp eq i64 %x, %z
  call void @llvm.assume(i1 %c.i)
  store i32 2, ptr %p1, align 4
  ret i32 1
}

define i32 @xfn_caller_eq2() {
entry:
  %a = alloca [2 x i32], align 4
  %g = getelementptr i8, ptr %a, i64 4
  store i32 1, ptr %g, align 4
  %t = ptrtoaddr ptr %a to i64
  %z = call i64 @id(i64 %t)
  %w = add i64 %z, 4
  %p1 = inttoptr i64 %w to ptr
  store ptr %p1, ptr @sinkp, align 8
  %x0 = ptrtoint ptr %a to i64
  %c = icmp eq i64 %x0, %z
  br i1 %c, label %yes, label %no

yes:                                              ; preds = %entry
  store i64 %z, ptr @sink, align 8
  store i32 2, ptr %p1, align 4
  %v.i = load i32, ptr %g, align 4
  ret i32 %v.i

no:                                               ; preds = %entry
  store volatile i64 7, ptr @sink, align 8
  ret i32 7
}

; Function Attrs: noinline optnone
define internal void @store2(i64 %r) #1 {
  %p = inttoptr i64 %r to ptr
  store i32 2, ptr %p, align 4
  ret void
}

define i32 @xfn_optnone() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %x.i = ptrtoint ptr %a to i64
  call void @store2(i64 %x.i)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @main() {
  ret i32 0
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #1 = { noinline optnone }
