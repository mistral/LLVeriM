; A zero-size load (`{}`) through a null that reaches it through a phi: SimplifyCFG reads the load
; as UB and drops the edge that brings the null (`f` keeps only the other path).
; CLANG: no
; LangRef c46feed:4874-4876, 3838-3840, 3849-3850: an access through a pointer associated with no
; address is UB. Ours: UB.
; PASSES: simplifycfg
define void @use({} %v) noinline optnone {
  ret void
}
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
  %v = load {}, ptr %p
  call void @use({} %v)
  ret i32 %r
}
define i32 @main() {
  %x = alloca i32
  %r = call i32 @f(i1 true, ptr %x)
  ret i32 %r
}
