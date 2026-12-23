; ModuleID = 'c103-env-unread-slot.ll'
source_filename = "c103-env-unread-slot.ll"

; Function Attrs: memory(write, argmem: readwrite)
declare void @ext1(ptr writeonly) #0

; Function Attrs: memory(write, argmem: readwrite)
declare void @ext1c(ptr) #0

declare void @ext2(ptr readnone)

declare void @ext2c(ptr)

; Function Attrs: memory(readwrite, argmem: none)
declare void @ext3(ptr) #1

define void @f1(ptr readonly %p) {
  %slot = alloca ptr, align 8
  call void @ext1(ptr %slot)
  ret void
}

define void @f1c(ptr readonly %p) {
  %slot = alloca ptr, align 8
  store ptr %p, ptr %slot, align 8
  call void @ext1c(ptr %slot)
  ret void
}

define void @f2(ptr readonly %p) {
  %slot = alloca ptr, align 8
  call void @ext2(ptr %slot)
  ret void
}

define void @f2c(ptr readonly %p) {
  %slot = alloca ptr, align 8
  store ptr %p, ptr %slot, align 8
  call void @ext2c(ptr %slot)
  ret void
}

define void @f3(ptr readonly %p) {
  %slot = alloca ptr, align 8
  call void @ext3(ptr %slot)
  ret void
}

define i32 @w1() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f1(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @w1c() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f1c(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @w2() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f2(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @w2c() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f2c(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @w3() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f3(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @main() {
  ret i32 0
}

attributes #0 = { memory(write, argmem: readwrite) }
attributes #1 = { memory(readwrite, argmem: none) }
