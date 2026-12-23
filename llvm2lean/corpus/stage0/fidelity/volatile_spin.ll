; A mustprogress loop that polls a volatile object: each volatile load is an interaction with the
; environment (LangRef `mustprogress`), so the loop is not a silent cycle: the run times out.
define i32 @main() mustprogress {
entry:
  %f = alloca i32, align 4
  store i32 0, ptr %f, align 4
  br label %spin
spin:
  %v = load volatile i32, ptr %f, align 4
  %z = icmp eq i32 %v, 0
  br i1 %z, label %spin, label %done
done:
  ret i32 0
}
