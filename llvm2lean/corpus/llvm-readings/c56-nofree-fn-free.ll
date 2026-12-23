; A `nofree` function whose callee frees a block older than the call: LLVM reads an argument of a
; `nofree` function as never freed (`Value::canBeFreed`), so SimplifyCFG hoists the conditional
; load of the `dereferenceable` argument above the call's free; the run never takes the load.
; CLANG: no
; LangRef c46feed:2435-2441: a `nofree` function does not free memory that existed when it was
; called; no consequence is stated. Ours: UB (`StG.fnNofreeOnly`).
; PASSES: simplifycfg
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
