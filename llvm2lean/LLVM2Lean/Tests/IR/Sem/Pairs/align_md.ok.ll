; !align on a load: the loaded pointer, 8 bytes into a 16-aligned global, is 8-aligned.
@x = global [4 x i32] zeroinitializer, align 16
@slot = global ptr getelementptr (i8, ptr @x, i64 8)
define i32 @main() {
  %p = load ptr, ptr @slot, !align !0
  %c = icmp eq ptr %p, null
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{i64 8}
