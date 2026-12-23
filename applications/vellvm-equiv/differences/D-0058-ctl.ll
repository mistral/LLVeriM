; D-0058 control: D-0058.ll with internal linkage on the global (one change)
@__libc_single_threaded = internal global i32 5

define i32 @main() {
  %x = load i32, ptr @__libc_single_threaded, align 4
  %y = mul i32 %x, 3
  store i32 %y, ptr @__libc_single_threaded, align 4
  %z = load i32, ptr @__libc_single_threaded, align 4
  ret i32 %z
}
