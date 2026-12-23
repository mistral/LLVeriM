; StartLinkRefusal witness (D-0058): global_rw.ll with @g renamed @__libc_single_threaded
@__libc_single_threaded = global i32 5

define i32 @main() {
  %x = load i32, ptr @__libc_single_threaded, align 4
  %y = mul i32 %x, 3
  store i32 %y, ptr @__libc_single_threaded, align 4
  %z = load i32, ptr @__libc_single_threaded, align 4
  ret i32 %z
}
