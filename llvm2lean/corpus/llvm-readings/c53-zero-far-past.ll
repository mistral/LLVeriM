; As `c52`, the pointer 4096 bytes past the end of a 4-byte global.
; CLANG: no
; LangRef c46feed:3838-3840: an access through a pointer not associated with its address range is
; UB; LangRef does not say whether an access of no bytes has one. Ours: unsupported.
; PASSES: instcombine simplifycfg
@g = global i32 0
define void @use({} %v) noinline optnone {
  ret void
}
define i32 @f(i1 %c) noinline {
entry:
  %p = getelementptr i8, ptr @g, i64 4096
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
