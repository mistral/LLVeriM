; free of a zero-address pointer with a malloc block's provenance.
; %z = gep i8, %m, -ptrtoint(%m): Vellvm (0, some [aid of %m]). %m stays allocated and is read after.
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
entry:
  %m = call ptr @malloc(i64 8)
  store i64 7, ptr %m, align 8
  %mi = ptrtoint ptr %m to i64
  %n = sub i64 0, %mi
  %z = getelementptr i8, ptr %m, i64 %n
  call void @free(ptr %z)
  %v = load i64, ptr %m, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
