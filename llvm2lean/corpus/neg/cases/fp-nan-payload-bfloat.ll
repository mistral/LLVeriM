; Hand-written negative case (scripts/neg): a `double` NaN pattern for a `bfloat` constant whose
; payload is lost when narrowed (its set fraction bits are all below `bfloat`'s).
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: floating point constant invalid for type

@g = global bfloat 0x7FF0100000000000

define i32 @main() {
  %v = load bfloat, ptr @g
  %b = bitcast bfloat %v to i16
  %inf = icmp eq i16 %b, 32640
  %r = zext i1 %inf to i32
  ret i32 %r
}
