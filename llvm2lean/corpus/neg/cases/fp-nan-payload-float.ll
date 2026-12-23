; Hand-written negative case (scripts/neg): a `double` NaN pattern for a `float` constant whose
; payload is lost when narrowed (its set fraction bits are all below `float`'s).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant invalid for type

@g = global float 0x7FF0000000000001

define i32 @main() {
  %v = load float, ptr @g
  %b = bitcast float %v to i32
  %inf = icmp eq i32 %b, 2139095040
  %r = zext i1 %inf to i32
  ret i32 %r
}
