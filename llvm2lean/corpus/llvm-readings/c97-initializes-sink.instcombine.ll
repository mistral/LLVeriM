; ModuleID = 'c97-initializes-sink.ll'
source_filename = "c97-initializes-sink.ll"

; Function Attrs: noinline memory(none)
define void @f(ptr initializes((0, 4)) %p) #0 {
  ret void
}

; Function Attrs: noinline
define i32 @g(ptr %p, i1 %c) #1 {
entry:
  call void @f(ptr %p)
  br i1 %c, label %t, label %e

t:                                                ; preds = %entry
  %v = load i32, ptr %p, align 4
  ret i32 %v

e:                                                ; preds = %entry
  ret i32 0
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr nonnull %a, i1 true)
  ret i32 %r
}

attributes #0 = { noinline memory(none) }
attributes #1 = { noinline }
