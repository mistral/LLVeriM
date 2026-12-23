; Expanded by scripts/difftest/expand_lit.py from attribute_dereferenceable_ub_oob2.ll, RUN line 1.
; RUN: not llubi --verbose < %s 2>&1 | FileCheck %s
; RUN: sed 's/dereferenceable_or_null/dereferenceable_or_null_or_null/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @callee(ptr dereferenceable_or_null(2) %x) {
  ret void
}

define void @main() {
  %alloc = alloca i32
  %gep = getelementptr i8, ptr %alloc, i32 -1
  call void @callee(ptr %gep)
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT:   %alloc = alloca i32, align 4 => ptr 0x8 [alloc]
; CHECK-NEXT:   %gep = getelementptr i8, ptr %alloc, i32 -1 => ptr 0x7 [alloc + -1]
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0   call void @callee(ptr %gep) at @main <stdin>:11
; CHECK-NEXT: Immediate UB detected: The value ptr 0x7 [alloc + -1] violates dereferenceable_or_null{{(_or_null)?}}(2) attribute.
; CHECK-NEXT: error: Execution of function 'main' failed.
