; WIDTH-FROM-MISMATCH: integer type bit width must equal the arbitrary FP format width

declare float @llvm.convert.from.arbitrary.fp.f32.i8(i8, metadata)

define float @bad_width_from(i8 %v) {
  %r = call float @llvm.convert.from.arbitrary.fp.f32.i8(
      i8 %v, metadata !"Float4E2M1FN")
  ret float %r
}

