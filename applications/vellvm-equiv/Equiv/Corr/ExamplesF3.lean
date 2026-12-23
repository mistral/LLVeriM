import Equiv.Corr.Examples

/-!
# `Corr` on F3 corpus programs: local memory

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `alloca1.ll` (Vellvm's tests: `alloca` without count or alignment, `store`, `load`),
  - `gepinb.ll` (`getelementptr inbounds` with a negative index),
  - `loadstore_misaligned.r0.ll` (explicit `align` on `alloca` and `store`, a two-index `gep`),
  - `getelementptr.ll` (Vellvm's tests: an aggregate `store`, a `gep` with an `i32` variable index),
  - `alloca_poison_count.ll` (an `alloca` with an explicit element count).
* **Mutations** (one token of the LLVM2Lean text, against the unchanged Vellvm program; refuted
  through `Corr.entryCode`): the stored constant, the `inbounds` flag, a `gep` index, an explicit
  alignment, the loaded type, an alignment written where Vellvm has none, the `alloca` count, and
  an `alloca` alignment against Vellvm's default. On the Vellvm side: a `!tbaa` attachment
  (`noAliasMd`, D-0018), against the unchanged module.
-/

namespace Equiv.Corr.ExamplesF3

open Equiv.Corr

/-! ## Non-vacuity -/

def alloca1V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/alloca1.ll.v.ast"
def alloca1M : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/alloca1.ll"

theorem corr_alloca1 : Corr alloca1V alloca1M := corr?_sound' (by decide +kernel)

def gepinbV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/gepinb.ll.v.ast"
def gepinbM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/gepinb.ll"

theorem corr_gepinb : Corr gepinbV gepinbM := corr?_sound' (by decide +kernel)

def misalignedV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/loadstore_misaligned.r0.ll.v.ast"
def misalignedM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage1/expanded/loadstore_misaligned.r0.ll"

theorem corr_misaligned : Corr misalignedV misalignedM := corr?_sound' (by decide +kernel)

def getelementptrV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/memory/getelementptr.ll.v.ast"
def getelementptrM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/memory/getelementptr.ll"

theorem corr_getelementptr : Corr getelementptrV getelementptrM := corr?_sound' (by decide +kernel)

def poisonCountV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/alloca_poison_count.ll.v.ast"
def poisonCountM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage1/upstream/alloca_poison_count.ll"

theorem corr_poison_count : Corr poisonCountV poisonCountM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `alloca1.ll`, as a control for the mutants below. -/
def alloca1Text : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64
  store i64 17, i64* %1
  %2 = load i64, i64* %1
  ret i64 %2
}"

theorem corr_alloca1Text : Corr alloca1V alloca1Text := corr?_sound' (by decide +kernel)

/-- The stored constant: `17` becomes `18`. -/
def mutStoreVal : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64
  store i64 18, i64* %1
  %2 = load i64, i64* %1
  ret i64 %2
}"

theorem not_corr_mutStoreVal : ¬ Corr alloca1V mutStoreVal :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- An explicit alignment against the default: `load i64` gets `align 2`. Vellvm's program has no
`align`, so `AlignRel` admits only the defaults, 8 (x86-64) or 4 (LangRef's default layout). -/
def mutLoadAlign : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64
  store i64 17, i64* %1
  %2 = load i64, i64* %1, align 2
  ret i64 %2
}"

theorem not_corr_mutLoadAlign : ¬ Corr alloca1V mutLoadAlign :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The `alloca` count: none becomes `i32 2`. -/
def mutCount : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64, i32 2
  store i64 17, i64* %1
  %2 = load i64, i64* %1
  ret i64 %2
}"

theorem not_corr_mutCount : ¬ Corr alloca1V mutCount :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The loaded type: `i64` becomes `i32`. -/
def mutLoadTy : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64
  store i64 17, i64* %1
  %2 = load i32, i64* %1
  %3 = zext i32 %2 to i64
  ret i64 %3
}"

theorem not_corr_mutLoadTy : ¬ Corr alloca1V mutLoadTy :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A `gep` flag: `inbounds` dropped from the first `getelementptr` of `gepinb.ll`. -/
def mutInbounds : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %p = alloca [2 x i32]
  %q = getelementptr i32, ptr %p, i64 5
  %r = getelementptr inbounds i32, ptr %q, i64 -5
  store i32 3, ptr %r
  %v = load i32, ptr %r
  ret i32 %v
}"

theorem not_corr_mutInbounds : ¬ Corr gepinbV mutInbounds :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A `gep` index: `i64 -5` becomes `i64 -4`. -/
def mutGepIdx : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
  %p = alloca [2 x i32]
  %q = getelementptr inbounds i32, ptr %p, i64 5
  %r = getelementptr inbounds i32, ptr %q, i64 -4
  store i32 3, ptr %r
  %v = load i32, ptr %r
  ret i32 %v
}"

theorem not_corr_mutGepIdx : ¬ Corr gepinbV mutGepIdx :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- An explicit alignment: the `store`'s `align 8` becomes `align 4`. -/
def mutStoreAlign : LLVM2Lean.IR.Module := ll_text% "define void @main() {
  %alloc = alloca [2 x i32], align 8
  %gep = getelementptr inbounds [2 x i32], ptr %alloc, i64 0, i64 1
  store i32 0, ptr %gep, align 4
  ret void
}"

theorem not_corr_mutStoreAlign : ¬ Corr misalignedV mutStoreAlign :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The `alloca`'s alignment against Vellvm's default: `alloca i64` gets `align 4`; Vellvm's
program has none, so `AlignRel` admits only `i64`'s preferred alignment, 8. -/
def mutAllocaAlign : LLVM2Lean.IR.Module := ll_text% "define i64 @main(i64 %argc, i8** %arcv) {
  %1 = alloca i64, align 4
  store i64 17, i64* %1
  %2 = load i64, i64* %1
  ret i64 %2
}"

theorem not_corr_mutAllocaAlign : ¬ Corr alloca1V mutAllocaAlign :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A `!tbaa` attachment on every instruction of the Vellvm program (Vellvm keeps it as a
`METADATA_Pair`, and ignores it, D-0018); the module is unchanged. -/
def withTbaa (p : VProg) : VProg :=
  { p with m_definitions := p.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun (i, md) =>
              (i, md ++ [.METADATA_Pair (.METADATA_Id (.Name (string% "tbaa"))) .METADATA_Null]) } } } }

theorem not_corr_tbaa : ¬ Corr (withTbaa alloca1V) alloca1Text :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

end Equiv.Corr.ExamplesF3
