; Hand-written negative case (scripts/neg): a `0x` double pattern for an `fp128` constant; LLParser
; keeps it a `double`, which is not of type `fp128`.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant does not have type 'fp128'

@g = global fp128 0x3FF0000000000000

define i32 @main() {
  %v = load fp128, ptr @g
  %b = bitcast fp128 %v to i128
  %one = icmp eq i128 %b, 85065399433376081038215121361612832768
  %r = zext i1 %one to i32
  ret i32 %r
}
