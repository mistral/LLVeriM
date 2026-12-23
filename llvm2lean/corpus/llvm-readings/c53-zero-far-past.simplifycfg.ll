; ModuleID = 'c53-zero-far-past.ll'
source_filename = "c53-zero-far-past.ll"

@g = global i32 0

; Function Attrs: noinline optnone
define void @use({} %v) #0 {
  ret void
}

; Function Attrs: noinline
define i32 @f(i1 %c) #1 {
entry:
  %p = getelementptr i8, ptr @g, i64 4096
  br i1 %c, label %bad, label %common.ret

common.ret:                                       ; preds = %entry, %bad
  %common.ret.op = phi i32 [ 1, %bad ], [ 0, %entry ]
  ret i32 %common.ret.op

bad:                                              ; preds = %entry
  %v = load {}, ptr %p, align 1
  call void @use({} %v)
  store [0 x i32] zeroinitializer, ptr %p, align 4
  br label %common.ret
}

define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}

attributes #0 = { noinline optnone }
attributes #1 = { noinline }
