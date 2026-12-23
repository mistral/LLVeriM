; realloc to size 0 of a non-null block: glibc frees the block and returns null (the named target
; fact realloc-zero-frees; C17 7.22.3p1 leaves it implementation-defined): the load of the old
; block after it is a use after free.
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 5, ptr %p, align 4
  %q = call ptr @realloc(ptr %p, i64 0)
  %x = load i32, ptr %p, align 4
  ret i32 %x
}
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
