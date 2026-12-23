; ModuleID = 'c94-zero-code-store.ll'
source_filename = "c94-zero-code-store.ll"

define void @f() {
  ret void
}

define i32 @target(i1 %c) {
entry:
  %spec.select = select i1 %c, i32 1, i32 2
  br label %common.ret

common.ret:                                       ; preds = %entry
  ret i32 %spec.select
}

define i32 @fn_store() {
  store {} zeroinitializer, ptr @f, align 1
  ret i32 3
}

define i32 @fn_arr() {
  store [0 x i32] zeroinitializer, ptr @f, align 1
  ret i32 3
}

define i32 @lbl_store() {
  store {} zeroinitializer, ptr blockaddress(@target, %common.ret), align 1
  ret i32 3
}

define i32 @lbl_arr() {
  store [0 x i32] zeroinitializer, ptr blockaddress(@target, %common.ret), align 1
  ret i32 3
}

define i32 @main() {
  ret i32 0
}
