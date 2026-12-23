; !nonnull on a load: the loaded pointer is @x.
@x = global i32 0
@slot = global ptr @x
define i32 @main() {
  %p = load ptr, ptr @slot, !nonnull !0
  %c = icmp eq ptr %p, null
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
!0 = !{}
