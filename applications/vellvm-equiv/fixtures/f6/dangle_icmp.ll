; rule 6, NoDanglingObs instance (accesses only): icmp of a freed pointer with null,
; with no access through it.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 42, ptr %p, align 4
  call void @free(ptr %p)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
