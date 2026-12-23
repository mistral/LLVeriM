; ModuleID = 'c104-int-provenance-cast-pure.ll'
source_filename = "c104-int-provenance-cast-pure.ll"

@sink = global i64 0
@sinkp = global ptr null

define i32 @two_casts() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %p1 = inttoptr i64 %ai to ptr
  store ptr %p1, ptr @sinkp, align 8
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  %p2 = inttoptr i64 %ai to ptr
  store i32 2, ptr %p2, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @loop_cast() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  %e = ptrtoint ptr %a to i64
  br label %head

head:                                             ; preds = %body, %entry
  %i = phi i32 [ 0, %entry ], [ 1, %body ]
  %first = icmp eq i32 %i, 0
  br i1 %first, label %expose, label %body2

expose:                                           ; preds = %head
  store i64 %e, ptr @sink, align 8
  br label %body

body2:                                            ; preds = %head
  store i32 2, ptr %q, align 4
  br label %body

body:                                             ; preds = %body2, %expose
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %head

exit:                                             ; preds = %body
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @main() {
  ret i32 0
}
