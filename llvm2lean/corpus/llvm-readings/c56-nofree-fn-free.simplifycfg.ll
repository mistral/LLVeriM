; ModuleID = 'c56-nofree-fn-free.ll'
source_filename = "c56-nofree-fn-free.ll"

declare ptr @malloc(i64)

declare void @free(ptr)

; Function Attrs: nofree noinline
define void @killer(ptr %p) #0 {
  call void @free(ptr %p)
  ret void
}

; Function Attrs: nofree noinline nosync
define i32 @use(ptr align 4 dereferenceable(4) %p, i1 %c) #1 {
entry:
  call void @killer(ptr %p)
  %v = load i32, ptr %p, align 4
  %spec.select = select i1 %c, i32 %v, i32 0
  ret i32 %spec.select
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 5, ptr %m, align 4
  %r = call i32 @use(ptr %m, i1 false)
  ret i32 %r
}

attributes #0 = { nofree noinline }
attributes #1 = { nofree noinline nosync }
