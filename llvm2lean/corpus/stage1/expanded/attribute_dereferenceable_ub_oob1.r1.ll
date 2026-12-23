; Expanded by scripts/difftest/expand_lit.py from attribute_dereferenceable_ub_oob1.ll, RUN line 1.
; RUN: not llubi --verbose < %s 2>&1 | FileCheck %s
; RUN: sed 's/dereferenceable_or_null/dereferenceable_or_null_or_null/g' %s | not llubi --verbose 2>&1 | FileCheck %s

define void @callee(ptr dereferenceable_or_null(8) %x) {
  ret void
}

define void @main() {
  %alloc = alloca i32
  call void @callee(ptr %alloc)
  ret void
}
; CHECK: Entering function: main
; CHECK-NEXT:   %alloc = alloca i32, align 4 => ptr 0x8 [alloc]
; CHECK-NEXT: Stacktrace:
; CHECK-NEXT: #0   call void @callee(ptr %alloc) at @main <stdin>:10
; CHECK-NEXT: Immediate UB detected: The value ptr 0x8 [alloc] violates dereferenceable_or_null{{(_or_null)?}}(8) attribute.
; CHECK-NEXT: error: Execution of function 'main' failed.
