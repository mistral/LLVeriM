; ModuleID = 'c53-zero-far-past.ll'
source_filename = "c53-zero-far-past.ll"

@g = local_unnamed_addr global i32 0

; Function Attrs: noinline optnone
define void @use({} %v) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: noinline
define range(i32 0, 2) i32 @f(i1 %c) local_unnamed_addr #1 {
entry:
  br i1 %c, label %bad, label %common.ret

common.ret:                                       ; preds = %entry, %bad
  %common.ret.op = phi i32 [ 1, %bad ], [ 0, %entry ]
  ret i32 %common.ret.op

bad:                                              ; preds = %entry
  tail call void @use({} poison)
  br label %common.ret
}

define range(i32 0, 2) i32 @main() local_unnamed_addr {
  %r = tail call i32 @f(i1 true)
  ret i32 %r
}

attributes #0 = { noinline optnone }
attributes #1 = { noinline }
