; FP-TO-PTR: intrinsic return type (overload type 0) expected any fp or fp vector, but got ptr

declare ptr @llvm.convert.from.arbitrary.fp.ptr.i8(i8, metadata)

define ptr @bad_fp_to_ptr(i8 %v) {
  %r = call ptr @llvm.convert.from.arbitrary.fp.ptr.i8(
      i8 %v, metadata !"Float8E4M3")
  ret ptr %r
}

