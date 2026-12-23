; rule 6, NoDanglingObs mutation (reuse): dangle_load.ll, but a new malloc of
; the same size runs between the free and the load, so the dangling address may be live again.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %s = alloca ptr, align 8
  %p = call ptr @malloc(i64 4)
  store i32 1, ptr %p, align 4
  store ptr %p, ptr %s, align 8
  call void @free(ptr %p)
  %n = call ptr @malloc(i64 4)
  store i32 42, ptr %n, align 4
  %q = load ptr, ptr %s, align 8
  %v = load i32, ptr %q, align 4
  call void @free(ptr %n)
  ret i32 %v
}
