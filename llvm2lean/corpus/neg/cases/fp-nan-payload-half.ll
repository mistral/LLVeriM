; Hand-written negative case (scripts/neg): a `double` NaN pattern for a `half` constant whose
; payload is lost when narrowed (its set fraction bits are all below `half`'s).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant invalid for type

@g = global half 0x7FF0020000000000

define i32 @main() {
  %v = load half, ptr @g
  %b = bitcast half %v to i16
  %inf = icmp eq i16 %b, 31744
  %r = zext i1 %inf to i32
  ret i32 %r
}
