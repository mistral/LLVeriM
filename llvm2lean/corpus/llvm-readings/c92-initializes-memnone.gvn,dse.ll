; ModuleID = 'c92-initializes-memnone.ll'
source_filename = "c92-initializes-memnone.ll"

; Function Attrs: memory(none)
declare void @h(ptr initializes((0, 4))) #0

declare void @h2(ptr noalias, ptr initializes((0, 4)))

define i32 @f(ptr %p) {
  store i32 5, ptr %p, align 4
  call void @h(ptr %p)
  ret i32 5
}

define i32 @g(ptr %p) {
  store i32 5, ptr %p, align 4
  call void @h2(ptr %p, ptr %p)
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

attributes #0 = { memory(none) }
