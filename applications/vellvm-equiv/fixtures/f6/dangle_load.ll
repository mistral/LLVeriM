; rule 6, NoDanglingObs mutation (heap, F6 only): the malloc result goes through a ptr slot
; (a pointer in memory, so not F4), the block is freed, and the pointer read back from the slot is
; loaded through.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %s = alloca ptr, align 8
  %p = call ptr @malloc(i64 4)
  store i32 42, ptr %p, align 4
  store ptr %p, ptr %s, align 8
  call void @free(ptr %p)
  %q = load ptr, ptr %s, align 8
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
