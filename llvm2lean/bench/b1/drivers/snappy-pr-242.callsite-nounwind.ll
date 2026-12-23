; ---- snappy-pr-242, coverage probe: a call-site `nounwind` attribute group ----
; Clang emitted `#2 = { nounwind }` on the fixed version's calls; the fixed IR here leaves it out.
; This probe puts the same group on the driver's call (the bug input SIZE_MAX), to see whether
; the semantics accepts it.
define i32 @main() {
  %r = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 -1) #90
  %c = call i32 @chk64(i32 1, i64 %r, i64 -1)
  ret i32 %c
}

attributes #90 = { nounwind }
