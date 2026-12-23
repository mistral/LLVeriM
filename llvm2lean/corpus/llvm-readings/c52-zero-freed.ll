; A zero-size load (`{}`) and store (`[0 x i32]`) through a freed pointer: InstCombine deletes both
; (it unpacks an access of an empty aggregate into no access), SimplifyCFG keeps them, and no pass
; folds their path away; llubi reports UB on the input.
; CLANG: no
; LangRef c46feed:3820-3822: an access to an object that is not alive is UB; LangRef does not say
; whether an access of no bytes is one. Ours: unsupported.
; PASSES: instcombine simplifycfg
declare ptr @malloc(i64)
declare void @free(ptr)
define void @use({} %v) noinline optnone {
  ret void
}
define i32 @f(i1 %c) noinline {
entry:
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  br i1 %c, label %bad, label %ok
bad:
  %v = load {}, ptr %p
  call void @use({} %v)
  store [0 x i32] zeroinitializer, ptr %p
  ret i32 1
ok:
  ret i32 0
}
define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}
