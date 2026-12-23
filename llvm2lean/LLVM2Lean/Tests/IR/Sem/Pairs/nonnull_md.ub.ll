; !nonnull on a load (LangRef "nonnull Metadata"): the loaded pointer is null, so poison; main
; branches on a comparison with it.
@slot = global ptr null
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
