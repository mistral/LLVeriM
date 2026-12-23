; A phi with two predecessors, one an inttoptr pointer and one the alloca's
; own pointer; the merged pointer is passed to a defined function and returned. Expected ret 7.
define ptr @id(ptr %p) {
entry:
  ret ptr %p
}

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  %c0 = icmp ne i64 %x, 0
  br i1 %c0, label %wild, label %prov
wild:
  %p = inttoptr i64 %x to ptr
  br label %join
prov:
  br label %join
join:
  %q = phi ptr [ %p, %wild ], [ %a, %prov ]
  %r = call ptr @id(ptr %q)
  %y = ptrtoint ptr %r to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes:
  ret i32 7
no:
  ret i32 9
}
