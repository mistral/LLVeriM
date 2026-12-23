; WIDTH-VEC-MISMATCH: integer type bit width must equal the arbitrary FP format width

declare <4 x i8> @llvm.convert.to.arbitrary.fp.v4i8.v4f16(<4 x half>, metadata, metadata, i1)

define <4 x i8> @bad_width_vec(<4 x half> %v) {
  %r = call <4 x i8> @llvm.convert.to.arbitrary.fp.v4i8.v4f16(
      <4 x half> %v, metadata !"Float4E2M1FN", metadata !"round.tonearest", i1 false)
  ret <4 x i8> %r
}
