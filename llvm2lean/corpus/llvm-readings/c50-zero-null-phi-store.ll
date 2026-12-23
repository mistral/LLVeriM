; As `c49`, a zero-size store (`[0 x i32]`) through the null that the phi brings.
; CLANG: no
; LangRef c46feed:4874-4876, 3838-3840, 3849-3850. Ours: UB.
; PASSES: simplifycfg
define i32 @f(i1 %c, ptr %q) noinline {
entry:
  br i1 %c, label %a, label %b
a:
  br label %m
b:
  br label %m
m:
  %p = phi ptr [ null, %a ], [ %q, %b ]
  %r = phi i32 [ 1, %a ], [ 0, %b ]
  store [0 x i32] zeroinitializer, ptr %p
  ret i32 %r
}
define i32 @main() {
  %x = alloca i32
  %r = call i32 @f(i1 true, ptr %x)
  ret i32 %r
}
