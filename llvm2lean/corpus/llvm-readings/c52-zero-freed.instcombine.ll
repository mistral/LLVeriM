; ModuleID = 'c52-zero-freed.ll'
source_filename = "c52-zero-freed.ll"

declare ptr @malloc(i64)

declare void @free(ptr)

; Function Attrs: noinline optnone
define void @use({} %v) #0 {
  ret void
}

; Function Attrs: noinline
define i32 @f(i1 %c) #1 {
entry:
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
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
