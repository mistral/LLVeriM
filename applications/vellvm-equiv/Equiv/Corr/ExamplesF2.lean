import Equiv.Corr.Examples

/-!
# `Corr` on F2 corpus programs: vectors and aggregates

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `shufflevector.ll` (Vellvm's tests: `shufflevector` with vector-literal masks, `poison`
    operands, narrowing and widening),
  - `struct.ll` (LLVM's `llubi` tests: `insertvalue`/`extractvalue` with nested paths, `poison` and
    `zeroinitializer` aggregates),
  - `select_vec.ll` (vector literals, `select` on a vector condition, `extractelement`),
  - `vector-ops.ll` (a loop-carried vector φ, `insertelement`, `extractelement`),
  - `int_arith.ll` (LLVM's `llubi` tests: vector arithmetic with flags, `splat`, `poison` lanes).
* **Mutations** (one token of the LLVM2Lean text, against the unchanged Vellvm program; refuted
  through `Corr.entryCode`): a mask lane of `shufflevector`, an `extractvalue` index, an
  `insertvalue` index, a lane of a vector literal, the index operand of `extractelement`, and the
  lane of a `splat` (`mutSplat`).
-/

namespace Equiv.Corr.ExamplesF2

open Equiv.Corr

/-! ## Non-vacuity -/

def shuffleV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/i32/shufflevector.ll.v.ast"
def shuffleM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/llvm-arith/i32/shufflevector.ll"

theorem corr_shuffle : Corr shuffleV shuffleM := corr?_sound' (by decide +kernel)

def structV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/struct.ll.v.ast"
def structM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage1/upstream/struct.ll"

theorem corr_struct : Corr structV structM := corr?_sound' (by decide +kernel)

def selectVecV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
def selectVecM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll"

theorem corr_select_vec : Corr selectVecV selectVecM := corr?_sound' (by decide +kernel)

def vectorOpsV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/perf/vector-ops.ll.v.ast"
def vectorOpsM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/perf/vector-ops.ll"

theorem corr_vector_ops : Corr vectorOpsV vectorOpsM := corr?_sound' (by decide +kernel)

def intArithV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/int_arith.ll.v.ast"
def intArithM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage1/upstream/int_arith.ll"

theorem corr_int_arith : Corr intArithV intArithM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- A `shufflevector` mask lane: `i32 4` becomes `i32 5` in `@interleave`. -/
def mutMask : LLVM2Lean.IR.Module := ll_text% "define <4 x i32> @interleave(<4 x i32> %v1, <4 x i32> %v2) {
  %r = shufflevector <4 x i32> %v1, <4 x i32> %v2,
                      <4 x i32> <i32 0, i32 5, i32 1, i32 5>
  ret <4 x i32> %r
}

define <4 x i32> @identity(<4 x i32> %v1) {
  %r = shufflevector <4 x i32> %v1, <4 x i32> poison,
                      <4 x i32> <i32 0, i32 1, i32 2, i32 3>
  ret <4 x i32> %r
}

define <4 x i32> @narrow(<8 x i32> %v1) {
  %r = shufflevector <8 x i32> %v1, <8 x i32> poison,
                      <4 x i32> <i32 0, i32 1, i32 2, i32 3>
  ret <4 x i32> %r
}

define <8 x i32> @widen(<4 x i32> %v1, <4 x i32> %v2) {
  %r = shufflevector <4 x i32> %v1, <4 x i32> %v2,
                      <8 x i32> <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7>
  ret <8 x i32> %r
}"

theorem not_corr_mutMask : ¬ Corr shuffleV mutMask :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The unmutated text of `struct.ll`, as a control for the two mutants below. -/
def structText : LLVM2Lean.IR.Module := ll_text% "define void @main() {
  %insert = insertvalue { i32, i32 } poison, i32 42, 0
  %extract = extractvalue { i32, i32 } %insert, 0
  %insert_update = insertvalue { i32, i32 } zeroinitializer, i32 1, 1

  %insert_nested = insertvalue { i32, {{ i32, i32 }} } poison, { i32, i32 } zeroinitializer, 1, 0
  %extract_nested = extractvalue { i32, {{ i32, i32 }} } %insert_nested, 1, 0, 1
  ret void
}"

theorem corr_structText : Corr structV structText := corr?_sound' (by decide +kernel)

/-- An `extractvalue` index: the path `1, 0, 1` becomes `1, 0, 0`. -/
def mutExtractIdx : LLVM2Lean.IR.Module := ll_text% "define void @main() {
  %insert = insertvalue { i32, i32 } poison, i32 42, 0
  %extract = extractvalue { i32, i32 } %insert, 0
  %insert_update = insertvalue { i32, i32 } zeroinitializer, i32 1, 1

  %insert_nested = insertvalue { i32, {{ i32, i32 }} } poison, { i32, i32 } zeroinitializer, 1, 0
  %extract_nested = extractvalue { i32, {{ i32, i32 }} } %insert_nested, 1, 0, 0
  ret void
}"

theorem not_corr_mutExtractIdx : ¬ Corr structV mutExtractIdx :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- An `insertvalue` index: `i32 42, 0` becomes `i32 42, 1`. -/
def mutInsertIdx : LLVM2Lean.IR.Module := ll_text% "define void @main() {
  %insert = insertvalue { i32, i32 } poison, i32 42, 1
  %extract = extractvalue { i32, i32 } %insert, 0
  %insert_update = insertvalue { i32, i32 } zeroinitializer, i32 1, 1

  %insert_nested = insertvalue { i32, {{ i32, i32 }} } poison, { i32, i32 } zeroinitializer, 1, 0
  %extract_nested = extractvalue { i32, {{ i32, i32 }} } %insert_nested, 1, 0, 1
  ret void
}"

theorem not_corr_mutInsertIdx : ¬ Corr structV mutInsertIdx :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A lane of a vector literal: `<i32 1, i32 2>` becomes `<i32 1, i32 7>`. -/
def mutLane : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %s = select <2 x i1> <i1 true, i1 false>, <2 x i32> <i32 1, i32 7>, <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %s, i32 0
  %b = extractelement <2 x i32> %s, i32 1
  %r = add i32 %a, %b
  ret i32 %r
}"

theorem not_corr_mutLane : ¬ Corr selectVecV mutLane :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The index of an `extractelement`: `i32 1` becomes `i32 0`. -/
def mutElemIdx : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %s = select <2 x i1> <i1 true, i1 false>, <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>
  %a = extractelement <2 x i32> %s, i32 0
  %b = extractelement <2 x i32> %s, i32 0
  %r = add i32 %a, %b
  ret i32 %r
}"

theorem not_corr_mutElemIdx : ¬ Corr selectVecV mutElemIdx :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A `splat` lane: `splat(i32 1)` becomes `splat(i32 2)` in
`int_arith.ll`'s `%add_splat`; the rest of the file is unchanged. -/
def mutSplat : LLVM2Lean.IR.Module := ll_text% "define void @main() {
  %add = add i32 1, 2
  %add_nuw_poison = add nuw i32 2147483648, 2147483648
  %add_nsw_poison1 = add nsw i8 -1, -128
  %add_nsw_poison2 = add nsw i8 127, 127
  %add_use1 = add i32 %add, 3
  %add_use2 = add i32 %add_nuw_poison, 2
  %add_vec = add nuw nsw <4 x i32> <i32 2147483648, i32 -1, i32 poison, i32 0>, <i32 2147483648, i32 2147483648, i32 0, i32 poison>
  %add_splat = add <4 x i32> splat(i32 2), zeroinitializer
  %add_i1 = add <4 x i1> <i1 true, i1 true, i1 false, i1 false>, <i1 true, i1 false, i1 true, i1 false>

  %sub = sub i32 1, 2
  %sub_nuw_poison = sub nuw i32 0, 1
  %sub_nsw_poison1 = sub nsw i32 -2147483648, 1
  %sub_nsw_poison2 = sub nsw i32 0, -2147483648

  %mul = mul i32 2, -3
  %mul_nsw_poison = mul nsw i8 -16, 9
  %mul_nuw_poison = mul nuw i8 16, 16

  %sdiv = sdiv i32 90, 15
  %sdiv_poison = sdiv i32 poison, %sdiv
  %sdiv_exact = sdiv i32 4, 2
  %sdiv_exact_poison = sdiv exact i32 3, 2
  %srem = srem i32 90, 16
  %srem_poison = srem i32 poison, 1

  %udiv = udiv i32 90, 15
  %udiv_poison = udiv i32 poison, %udiv
  %udiv_exact = udiv i32 4, 2
  %udiv_exact_poison = udiv exact i32 3, 2
  %urem = urem i32 90, 16
  %urem_poison = urem i32 poison, 1

  %trunc = trunc i32 65533 to i8
  %trunc_poison = trunc i32 poison to i8
  %trunc_nsw = trunc nsw i32 -1 to i8
  %trunc_nsw_poison = trunc nsw i32 511 to i8
  %trunc_nuw = trunc nuw i32 255 to i8
  %trunc_nuw_poison = trunc nuw i32 511 to i8

  %zext = zext i8 -1 to i32
  %zext_poison = zext i8 poison to i32
  %zext_nneg = zext nneg i8 1 to i32
  %zext_nneg_poison = zext nneg i8 -1 to i32

  %sext = sext i8 -1 to i32
  %sext_poison = sext i8 poison to i32

  %and = and i8 15, 10
  %xor = xor i8 13, 10
  %or = or i8 15, 10
  %or_disjoint = or disjoint i8 12, 3
  %or_disjoint_poison = or disjoint i8 15, 10

  %shl = shl i8 127, 3
  %shl_oob = shl i8 127, 8
  %shl_nsw = shl nsw i8 32, 1
  %shl_nsw_poison = shl nsw i8 32, 2
  %shl_nuw = shl nuw i8 10, 4
  %shl_nuw_poison = shl nuw i8 10, 5

  %lshr = lshr i8 127, 3
  %lshr_exact = lshr exact i8 126, 1
  %lshr_exact_poison = lshr exact i8 1, 1
  %lshr_exact_poison_zero = lshr exact i8 0, 8

  %ashr = ashr i8 127, 3
  %ashr_exact = ashr exact i8 126, 1
  %ashr_exact_poison = ashr exact i8 1, 1
  %ashr_exact_poison_zero = ashr exact i8 0, 8

  %select = select i1 true, i1 false, i1 poison
  %select_vec1 = select <3 x i1> <i1 true, i1 false, i1 poison>, <3 x i32> splat(i32 10), <3 x i32> splat(i32 20)
  %select_vec2 = select i1 false, <2 x i32> splat(i32 10), <2 x i32> splat(i32 20)
  %select_struct = select i1 false, {i32, [2 x i1], { <2 x i16> }} zeroinitializer, {i32, [2 x i1], { <2 x i16> }} {i32 0, [2 x i1] [i1 true, i1 poison],{ <2 x i16> } { <2 x i16> <i16 1, i16 2> }}

  %icmp = icmp eq i32 1, 2
  %icmp_poison = icmp eq i32 poison, 0
  %icmp_samgsign = icmp samesign ult i32 1, 0
  %icmp_samesign_poison = icmp samesign ult i32 1, -1

  ret void
}"

theorem not_corr_mutSplat : ¬ Corr intArithV mutSplat :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

end Equiv.Corr.ExamplesF2
