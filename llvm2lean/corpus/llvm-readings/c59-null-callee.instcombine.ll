; ModuleID = 'c59-null-callee.ll'
source_filename = "c59-null-callee.ll"

; Function Attrs: noinline
define i32 @f(i1 %c) #0 {
entry:
  br i1 %c, label %bad, label %ok

bad:                                              ; preds = %entry
  store i1 true, ptr poison, align 1
  ret i32 1

ok:                                               ; preds = %entry
  ret i32 0
}

define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}

attributes #0 = { noinline }
