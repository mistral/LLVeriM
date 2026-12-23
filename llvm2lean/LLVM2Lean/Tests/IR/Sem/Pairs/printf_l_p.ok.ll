; %p of a pointer without provenance: ret 0, prints its address (0x1000).
@.fmt = private unnamed_addr constant [4 x i8] c"%p\0A\00"
define i32 @main() {
  %q = inttoptr i64 4096 to ptr
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, ptr %q)
  ret i32 0
}
declare i32 @printf(ptr, ...)
