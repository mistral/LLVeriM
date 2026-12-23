; FP-TO-INT: intrinsic return type (overload type 0) expected any fp or fp vector, but got i32

declare i32 @llvm.convert.from.arbitrary.fp.i32.i8(i8, metadata)

define i32 @bad_fp_to_int(i8 %v) {
  %r = call i32 @llvm.convert.from.arbitrary.fp.i32.i8(
      i8 %v, metadata !"Float8E4M3")
  ret i32 %r
}

