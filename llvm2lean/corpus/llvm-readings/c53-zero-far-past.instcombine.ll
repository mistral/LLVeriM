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
  br i1 %c, label %bad, label %ok

bad:                                              ; preds = %entry
  call void @use({} poison)
  ret i32 1

ok:                                               ; preds = %entry
  ret i32 0
}

define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}

attributes #0 = { noinline optnone }
attributes #1 = { noinline }
