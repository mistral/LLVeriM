; ModuleID = 'c95-int-provenance-late-exposure.ll'
source_filename = "c95-int-provenance-late-exposure.ll"

@sink = global i64 0

define i32 @late() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %q, align 4
  ret i32 1
}

define i32 @early() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %a, align 4
  ret i32 2
}

define i32 @loop() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  br label %head

head:                                             ; preds = %expose, %entry
  %i = phi i32 [ 0, %entry ], [ 1, %expose ]
  %q = inttoptr i64 %ai to ptr
  %first = icmp eq i32 %i, 0
  br i1 %first, label %expose, label %use

expose:                                           ; preds = %head
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  br label %head

use:                                              ; preds = %head
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @main() {
  ret i32 0
}
