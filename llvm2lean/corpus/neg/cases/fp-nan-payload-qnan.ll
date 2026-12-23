; Hand-written negative case (scripts/neg): a quiet `double` NaN pattern for a `float` constant
; whose payload has a bit below `float`'s fraction.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant invalid for type

@g = global float 0x7FF8000000000001

define i32 @main() {
  %v = load float, ptr @g
  %b = bitcast float %v to i32
  %q = icmp eq i32 %b, 2143289344
  %r = zext i1 %q to i32
  ret i32 %r
}
