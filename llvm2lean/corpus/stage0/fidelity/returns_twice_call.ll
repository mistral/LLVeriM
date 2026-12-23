; A call to a returns_twice declaration: the semantics has no non-local jump, so the call is
; unsupported.
declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
entry:
  %b = alloca [64 x i8], align 16
  %r = call i32 @save_ctx(ptr %b) returns_twice
  ret i32 %r
}
