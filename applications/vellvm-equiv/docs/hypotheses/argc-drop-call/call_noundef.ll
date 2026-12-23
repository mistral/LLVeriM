; Mutation fixture: @main calls the defined @f with a
; return attribute (noundef), which F6's call sites do not have (callSite_F6: c.retAttrs = {}). The
; call (BeginCallG) and the return into @main are reached; the suspended frame then
; fails FrameF4 (fr.site.retAttrs ≠ {}).
define i32 @f() {
  ret i32 0
}

define i32 @main(i32 %argc, ptr %argv) {
  %r = call noundef i32 @f()
  ret i32 %r
}
