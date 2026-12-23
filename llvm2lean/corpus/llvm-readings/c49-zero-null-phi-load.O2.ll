; ModuleID = 'c49-zero-null-phi-load.ll'
source_filename = "c49-zero-null-phi-load.ll"

; Function Attrs: noinline optnone
define void @use({} %v) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: noinline
define noundef i32 @f(i1 %c, ptr nofree readnone captures(none) %q) local_unnamed_addr #1 {
entry:
  tail call void @use({} poison)
  ret i32 0
}

define noundef i32 @main() local_unnamed_addr {
  %r = tail call i32 @f(i1 true, ptr nonnull poison)
  ret i32 0
}

attributes #0 = { noinline optnone }
attributes #1 = { noinline }
