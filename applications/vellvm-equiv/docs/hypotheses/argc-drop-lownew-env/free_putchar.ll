; rule 6 for .sim.low.new.env: env steps other than an acting malloc keep the block count.
declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @putchar(i32)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 16)
  call void @free(ptr %p)
  %c = call i32 @putchar(i32 65)
  ret i32 0
}
