import Equiv.FragmentXMono
import Equiv.Corr.Literal

/-!
# F2 … F6 on corpus programs

One corpus program per fragment, each the smallest recorded dump in F`k` but not F`(k-1)`
(as the differential runs recorded it), so each instance exercises its fragment's own clause; and one
program in F2fr but not F2. Each is the dump of Vellvm's OCaml parser (`vellvm_ast%`), and each
membership and non-membership is decided by the kernel (`decide +kernel`): the deciders are
non-vacuous, and the inclusions of `Equiv/FragmentXMono.lean` are strict at every step.
-/

namespace Equiv.FragmentXExamples

open Equiv.Fragment

/-- `select_vec.ll`: `select` on `<4 x i32>` (F2: vectors). -/
def selectVecP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/select_vec.ll.v.ast"
theorem inF2_selectVec : InF2 selectVecP := by decide +kernel
theorem not_inF1_selectVec : ¬ InF1 selectVecP := by decide +kernel

/-- `flags23.ll`: `alloca`, `load`, `store`, `getelementptr` (F3: stack memory). -/
def flags23P : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll.v.ast"
theorem inF3_flags23 : InF3 flags23P := by decide +kernel
theorem not_inF2_flags23 : ¬ InF2 flags23P := by decide +kernel

/-- `putscall.ll`: a libc declaration and a `puts` of a module global (F4). -/
def putsCallP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
theorem inF4_putsCall : InF4 putsCallP := by decide +kernel
theorem not_inF3_putsCall : ¬ InF3 putsCallP := by decide +kernel

/-- Vellvm's `subnormal_float.ll`: `float` arithmetic (F5). -/
def subnormalFloatP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/vellvm/tests/llvm-arith/float/subnormal_float.ll.v.ast"
theorem inF5_subnormalFloat : InF5 subnormalFloatP := by decide +kernel
theorem not_inF4_subnormalFloat : ¬ InF4 subnormalFloatP := by decide +kernel

/-- `fnan.ll`: a scalar `bitcast double → i64` (F5's `bcPairTy`). -/
def fnanP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
theorem inF5_fnan : InF5 fnanP := by decide +kernel
theorem not_inF4_fnan : ¬ InF4 fnanP := by decide +kernel

/-- `ptraddr.ll`: `ptrtoint` (F6: addresses). -/
def ptrAddrP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
theorem inF6_ptrAddr : InF6 ptrAddrP := by decide +kernel
theorem not_inF5_ptrAddr : ¬ InF5 ptrAddrP := by decide +kernel

/-- `freezepoison.ll`: `freeze` (F2fr, not F2). -/
def freezePoisonP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/freezepoison.ll.v.ast"
theorem inF2fr_freezePoison : InF2fr freezePoisonP := by decide +kernel
theorem not_inF2_freezePoison : ¬ InF2 freezePoisonP := by decide +kernel

/-- The inclusions on the instances: each program is in every later fragment. -/
example : InF6fr selectVecP := (inF2_selectVec.inF3 (by decide +kernel)).inF4.inF5.inF6.inF6fr
example : InF6fr freezePoisonP := (inF2fr_freezePoison.inF3fr (by decide +kernel)).inF4fr.inF5fr.inF6fr


/-! ## `argvUnused` (F3+; D-0020) -/

/-- Instance: `mainargs.ll`, `i32 @main(i32 %argc, ptr %argv)` returning `%argc`, with `argv` not
used. It is in F3 and so, through the chain, in F6fr. -/
def mainArgsP : Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"
theorem inF3_mainArgs : InF3 mainArgsP := by decide +kernel
theorem argvUnused_mainArgs : FragX.argvUnusedP mainArgsP = true := by decide +kernel

/-- Mutation: `data/argv-unused/argv_load.ll` does `load i64, ptr %argv` in `@main`, reading
the harness's pointer array at a non-pointer type. `argvUnused` rejects it, so it is in none of
F3 … F6fr. -/
def argvLoadP : Prog := vellvm_ast% "data/argv-unused/argv_load.ll.v.ast"
theorem not_argvUnused_argvLoad : FragX.argvUnusedP argvLoadP = false := by decide +kernel
theorem not_inF3_argvLoad : ¬ InF3 argvLoadP := by decide +kernel
theorem not_inF3fr_argvLoad : ¬ InF3fr argvLoadP := by decide +kernel
theorem not_inF6fr_argvLoad : ¬ InF6fr argvLoadP := by decide +kernel

/-! ## `ptrConstOk` (F3+)

No operand is an aggregate constant with a pointer leaf (`null` or `@g` inside a constant `{…}`,
`[…]`, `<…>`): a `ptr` operand, a local, or a constant at a pointer-free type with no pointer leaf.
Mutation: passes `{ptr} {ptr null}` to `@f`. Control:
`agg_int_call.ll`, the same text at `{i32} {i32 0}`, is in F3, so `ptrConstOk` alone excludes the
mutation. -/

def aggPtrCallP : Prog := vellvm_ast% "data/ptr-const/agg_ptr_call.ll.v.ast"
def aggIntCallP : Prog := vellvm_ast% "data/ptr-const/agg_int_call.ll.v.ast"
theorem not_ptrConstOk_aggPtrCall : (defs aggPtrCallP).all FragX.ptrConstOk = false := by
  decide +kernel
theorem ptrConstOk_aggIntCall : (defs aggIntCallP).all FragX.ptrConstOk = true := by decide +kernel
theorem not_inF3_aggPtrCall : ¬ InF3 aggPtrCallP := by decide +kernel
theorem not_inF6fr_aggPtrCall : ¬ InF6fr aggPtrCallP := by decide +kernel
theorem inF3_aggIntCall : InF3 aggIntCallP := by decide +kernel
/-- The F3 instance `mainargs.ll` passes the clause. -/
theorem ptrConstOk_mainArgs : (defs mainArgsP).all FragX.ptrConstOk = true := by decide +kernel

/-! ## `gepSizeOk` (F3+)

Every `getelementptr` source type has store size `< 2^63`, so every field offset and step is
`< 2^64`. Mutation:, a `gep nuw` through field 1 of
`{[2^64 x i8], i8}` (Vellvm wraps the offset mod 2^64, LLVM2Lean poisons; the type is beyond
LLVM's DataLayout). Control: `gep_small.ll`, the same text at `[16 x i8]`, is in F3, so
`gepSizeOk` alone excludes the mutation. Instance: `gep_2p62.ll`, at `[2^62 x i8]`. -/

def gepBigP : Prog := vellvm_ast% "data/gep-size/gep_big.ll.v.ast"
def gepSmallP : Prog := vellvm_ast% "data/gep-size/gep_small.ll.v.ast"
def gep2p62P : Prog := vellvm_ast% "data/gep-size/gep_2p62.ll.v.ast"
theorem not_inF3_gepBig : ¬ InF3 gepBigP := by decide +kernel
theorem not_inF6fr_gepBig : ¬ InF6fr gepBigP := by decide +kernel
theorem inF3_gepSmall : InF3 gepSmallP := by decide +kernel
theorem inF3_gep2p62 : InF3 gep2p62P := by decide +kernel

/-! `alloca` alignment: F3..F6 admit an explicit
`align a` on an `alloca` only for a power of two `1 ≤ a ≤ 2^32` (`FragX.allocaAlignOk`). The three
programs differ only in that `align`. -/
def allocaAlign4P : Prog := vellvm_ast% "data/alloca-align/alloca_align4.ll.v.ast"
def allocaAlign0P : Prog := vellvm_ast% "data/alloca-align/alloca_align0.ll.v.ast"
def allocaAlign3P : Prog := vellvm_ast% "data/alloca-align/alloca_align3.ll.v.ast"
theorem inF3_allocaAlign4 : InF3 allocaAlign4P := by decide +kernel
theorem not_inF3_allocaAlign0 : ¬ InF3 allocaAlign0P := by decide +kernel
theorem not_inF3_allocaAlign3 : ¬ InF3 allocaAlign3P := by decide +kernel
theorem not_inF6fr_allocaAlign0 : ¬ InF6fr allocaAlign0P := by decide +kernel
theorem not_inF6fr_allocaAlign3 : ¬ InF6fr allocaAlign3P := by decide +kernel

end Equiv.FragmentXExamples
