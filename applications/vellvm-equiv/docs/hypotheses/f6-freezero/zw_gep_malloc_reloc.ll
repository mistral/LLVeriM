; %s = alloca align 16 puts Vellvm's next 8-aligned key at 8 mod 16, so %r = malloc(8) is relocated
; (in relocR) and never observed; %m = malloc(8) lands at 0 mod 16 and is the zw block:
; %z = gep i8, %m, -ptrtoint(%m) is (0, some [aid of %m]), and free(%z) is a zero-address free.
; No store/load and nothing after the free but `ret`, so the run clauses need no slot facts.
;
declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
entry:
  %s = alloca i64, align 16
  %r = call ptr @malloc(i64 8)
  %m = call ptr @malloc(i64 8)
  %mi = ptrtoint ptr %m to i64
  %n = sub i64 0, %mi
  %z = getelementptr i8, ptr %m, i64 %n
  call void @free(ptr %z)
  ret i32 0
}
