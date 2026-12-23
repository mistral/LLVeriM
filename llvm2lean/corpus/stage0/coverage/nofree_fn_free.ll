; A `nofree` function that frees a block older than its call: UB, LLVM's reading (docs: readings
; of LangRef, "Frees only a function's nofree forbids"): LangRef gives the claim no consequence
; (c46feed:2435-2441), but LLVM 23.1.6 reads an argument of a `nofree` function as never freed
; (Value::canBeFreed): SimplifyCFG hoists the load of `use` above the free, and llubi reports
; the hoisted load UB (llubi returns 0 on this file).
declare ptr @malloc(i64)
declare void @free(ptr)
define void @killer(ptr %p) noinline nofree {
  call void @free(ptr %p)
  ret void
}
define i32 @use(ptr dereferenceable(4) align 4 %p, i1 %c) noinline nofree nosync {
entry:
  call void @killer(ptr %p)
  br i1 %c, label %t, label %m
t:
  %v = load i32, ptr %p, align 4
  br label %m
m:
  %r = phi i32 [ %v, %t ], [ 0, %entry ]
  ret i32 %r
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 5, ptr %m, align 4
  %r = call i32 @use(ptr %m, i1 false)
  ret i32 %r
}
