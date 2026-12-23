; ModuleID = 'c101-env-keep-unread.ll'
source_filename = "c101-env-keep-unread.ll"

@G = global ptr null

; Function Attrs: nounwind memory(inaccessiblemem: readwrite)
declare void @k() #0

; Function Attrs: nounwind memory(read, inaccessiblemem: readwrite)
declare void @kr() #1

declare void @ext()

define void @f(ptr readonly %p) {
  call void @k()
  store ptr null, ptr @G, align 8
  call void @ext()
  ret void
}

define void @fr(ptr readonly %p) {
  store ptr %p, ptr @G, align 8
  call void @kr()
  store ptr null, ptr @G, align 8
  call void @ext()
  ret void
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @ctl() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @fr(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

attributes #0 = { nounwind memory(inaccessiblemem: readwrite) }
attributes #1 = { nounwind memory(read, inaccessiblemem: readwrite) }
