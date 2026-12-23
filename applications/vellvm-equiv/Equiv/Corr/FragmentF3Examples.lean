import Equiv.Corr.FragmentF3
import Equiv.Corr.Literal

/-!
# D-0021 and `f3frD?`'s `tail` clause

D-0021 (`differences/D-0021.ll`): a callee called with `tail` loads
from its caller's `alloca`. LangRef says the callee may not access the caller's stack, so LLVM2Lean
makes it UB (`Mem.tailAllocaMsg`), while Vellvm ignores `tail`. F3 keeps the difference out with a
decidable clause of `f3frD?`, as `FragmentX.callX` does: a `tail` call is
admitted only in a function without `alloca` (`callOkD3`'s `ANN_tail Tail => !ha`, `ha` being
`hasAllocaD` of the caller).

* `not_inF3D_d0021`: Vellvm's program of `D-0021.ll` is not in F3.
* `d0021a` is that program with `align 4` on its load and store (F3 asks for an explicit alignment,
  `accessAnnOkD`), and `d0021n` is `d0021a` with the call's `tail` marker dropped. The two differ
  only in the `tail` marker: `d0021n` is in F3 and `d0021a` is not, so the `tail` clause alone
  excludes D-0021.

All three facts are decided by the kernel.
-/

namespace Equiv.Corr.FragmentF3Examples

open Equiv.Corr Vellvm.Syntax.LLVMAst
open Vellvm.Syntax.DynamicTypes (dtyp)

/-- Vellvm's program of `differences/D-0021.ll` (linked, `convert_types`). -/
def d0021 : VProg := vellvm_prog% "differences/D-0021.v.ast"

/-- `align 4`. -/
def align4 : annotation dtyp :=
  ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))

/-- `align 8`. -/
def align8 : annotation dtyp :=
  ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))

/-- Gives loads and stores `align 4`; drops the call annotations if `keepTail = false`. -/
def editI (keepTail : Bool) : instr_id × instr dtyp → instr_id × instr dtyp
  | (id, INSTR_Load t p _) => (id, INSTR_Load t p [align4])
  | (id, INSTR_Store v p _) => (id, INSTR_Store v p [align4])
  | (id, INSTR_Call f a anns o) => (id, INSTR_Call f a (if keepTail then anns else []) o)
  | x => x

def edit (keepTail : Bool) (q : VProg) : VProg :=
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun (i, md) => (editI keepTail i, md) } } } }

/-- D-0021 with `align 4`, `tail` kept. -/
def d0021a : VProg := edit true d0021
/-- D-0021 with `align 4`, `tail` dropped. -/
def d0021n : VProg := edit false d0021

theorem not_inF3D_d0021 : ¬ InF3D d0021 := by decide +kernel

/-- The `tail` call of `@main`, whose `alloca` is passed to `@g`, is what excludes D-0021. -/
theorem not_inF3D_d0021a : ¬ InF3D d0021a := by decide +kernel

/-- Control: without the `tail` marker the same program is in F3 (and in F3 with `freeze`). -/
theorem inF3D_d0021n : InF3D d0021n := by decide +kernel
theorem inF3frD_d0021n : InF3frD d0021n := by decide +kernel

/-- The call does carry `tail` in `d0021a` and `@main` has an `alloca`. -/
example : (d0021a.m_definitions.map fun d => hasAllocaD d) = [false, true] := by decide +kernel


/-! ## G1: a `getelementptr` with no index (`opOkD3`'s `!idxs.isEmpty`)

`fixtures/gep-no-indices/`: on `gep_noidx.ll` (`getelementptr i32, ptr %p`, no index)
Vellvm fails with "gep_steps: no indices" (Vellvm/Semantics/Operations/Gep.lean:133), while
LLVM2Lean returns the base pointer (`ret 7`). `gep_oneidx.ll` is the same program with `, i64 0`,
and there both sides return 7. The two programs differ only in the index list, so the clause alone
excludes `gep_noidx.ll`. -/

/-- Vellvm's program of `gep_noidx.ll`. -/
def gepNoIdx : VProg := vellvm_prog% "fixtures/gep-no-indices/gep_noidx.v.ast"

/-- Vellvm's program of `gep_oneidx.ll` (control). -/
def gepOneIdx : VProg := vellvm_prog% "fixtures/gep-no-indices/gep_oneidx.v.ast"

/-- Mutation: the program with an index-free `getelementptr` is not in F3 or F3fr. -/
theorem not_inF3D_gepNoIdx : ¬ InF3D gepNoIdx := by decide +kernel
theorem not_inF3frD_gepNoIdx : ¬ InF3frD gepNoIdx := by decide +kernel

/-- Instance: with one index, the same program is in F3 and F3fr. -/
theorem inF3D_gepOneIdx : InF3D gepOneIdx := by decide +kernel
theorem inF3frD_gepOneIdx : InF3frD gepOneIdx := by decide +kernel

/-! ## D-0044: no zero-size memory type in F3

D-0044 (`differences/D-0044-c.ll`): a `load`/`store` of a zero-size type (`{}`, `[0 x i32]`)
touches no byte, so Vellvm checks nothing while LLVM2Lean still checks the address. F3 keeps it out
by `memTyD`/`memTyL`'s non-empty conditions.

* `d0044c` is the program with `align 4` on its accesses; `d0044i` is the same with every
  zero-size access type replaced by `i32` (the stored values stay `zeroinitializer`). The two
  differ only in the access types: `d0044i` is in F3 and `d0044c` is not, so the zero-size clause
  alone excludes D-0044. `not_inF3D_d0044d` is the null-pointer variant. -/

/-- Vellvm's program of `differences/D-0044-c.ll`. -/
def d0044c0 : VProg := vellvm_prog% "differences/D-0044-c.v.ast"
/-- Vellvm's program of `differences/D-0044-d.ll`. -/
def d0044d : VProg := vellvm_prog% "differences/D-0044-d.v.ast"

/-- `i32`. -/
def i32D : dtyp := .DTYPE_Base (.DTYPE_I 32)

/-- Replaces the access type of loads and stores by `i32`. -/
def toI32 : instr_id × instr dtyp → instr_id × instr dtyp
  | (id, INSTR_Load _ p a) => (id, INSTR_Load i32D p a)
  | (id, INSTR_Store (_, v) p a) => (id, INSTR_Store (i32D, v) p a)
  | x => x

def editTy (q : VProg) : VProg :=
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun (i, md) => (toI32 i, md) } } } }

/-- D-0044-c with `align 4`. -/
def d0044c : VProg := edit true d0044c0
/-- D-0044-c with `align 4` and `i32` accesses. -/
def d0044i : VProg := editTy d0044c

/-- The zero-size accesses exclude D-0044 … -/
theorem not_inF3D_d0044c : ¬ InF3D d0044c := by decide +kernel
theorem not_inF3D_d0044d : ¬ InF3D d0044d := by decide +kernel
/-- … and nothing else: with `i32` accesses the same program is in F3. -/
theorem inF3D_d0044i : InF3D d0044i := by decide +kernel

/-! ## `argvUnusedD` (`f3frD?`'s `argv` clause, D-0020)

`argvUnusedD` is `FragmentX.argvUnused` on `mcfg dtyp` (`LowerF3.argvUnusedD_lower`). Instance:
`mainargs.ll` (`i32 @main(i32 %argc, ptr %argv)` returning `%argc`). Mutations: each puts one
instruction mentioning `%argv` at the head of `@main`'s entry block (load, store, `getelementptr`,
`icmp`, `insertvalue`, `freeze`). Every one makes `argvUnusedD` false. For load, store,
`getelementptr` and `freeze` the control with `null` in place of `%argv` is in F3 (F3 with
`freeze`), so there the `argv` clause alone excludes the program. -/

/-- Vellvm's program of `mainargs.ll`. -/
def mainArgs : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll.v.ast"

theorem inF3D_mainArgs : InF3D mainArgs := by decide +kernel
theorem inF3frD_mainArgs : InF3frD mainArgs := by decide +kernel

/-- `argvOf` picks `%argv` in `mainargs.ll`'s `@main`, so `load_notArgv` and its siblings are not
vacuous there (`argvOf d = some y` holds). -/
example : argvOf mainArgs.m_definitions.head! = some (mainArgs.m_definitions.head!).df_args.getLast! := by
  decide +kernel

/-- `@main`'s two parameters, `%argc` and `%argv`. -/
def argcL : local_id := (mainArgs.m_definitions.head!).df_args.head!
def argvL : local_id := (mainArgs.m_definitions.head!).df_args.getLast!

def i64D : dtyp := .DTYPE_Base (.DTYPE_I 64)
def ptrDT : dtyp := .DTYPE_Base .DTYPE_Pointer
def one64 : exp dtyp :=
  EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 Decimal.uint.Nil)))
def rg (n : String) : raw_id := Name (string.ofString n)
def loc (x : local_id) : exp dtyp := EXP_Ident (ID_Local x)

/-- `mainArgs` with `i` at the head of `@main`'s entry block. -/
def withHead (i : instr_id × instr dtyp) : VProg :=
  { mainArgs with m_definitions := mainArgs.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := (i, []) :: b.blk_code } } } }

/-- `%x = load i64, ptr %argv, align 8`: reads `argv[0]`'s pointer bytes at an integer type. -/
def mLoad : VProg := withHead (IId (rg "x"), INSTR_Load i64D (ptrDT, loc argvL) [align8])
/-- `store i32 %argc, ptr %argv, align 4`. -/
def mStore : VProg :=
  withHead (IVoid 7, INSTR_Store (i32D, loc argcL) (ptrDT, loc argvL) [align4])
/-- `%x = getelementptr i32, ptr %argv, i64 1`. -/
def mGep : VProg :=
  withHead (IId (rg "x"), INSTR_Op (OP_GetElementPtr ⟨false, false, false⟩ i32D (ptrDT, loc argvL)
    [(i64D, one64)]))
/-- `%x = icmp eq ptr %argv, null`. -/
def mIcmp : VProg :=
  withHead (IId (rg "x"), INSTR_Op (OP_ICmp false icmp.Eq ptrDT (loc argvL) EXP_Null))
/-- `%x = insertvalue {ptr} zeroinitializer, ptr %argv, 0`. -/
def mInsv : VProg :=
  withHead (IId (rg "x"), INSTR_Op (OP_InsertValue (.DTYPE_Struct false [ptrDT], EXP_Zero_initializer)
    (ptrDT, loc argvL) [Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))]))

/-- Controls: the same instructions on `null` (`%argc` for the stored value) are in F3. -/
def cLoad : VProg := withHead (IId (rg "x"), INSTR_Load i64D (ptrDT, EXP_Null) [align8])
def cStore : VProg :=
  withHead (IVoid 7, INSTR_Store (i32D, loc argcL) (ptrDT, EXP_Null) [align4])
def cGep : VProg :=
  withHead (IId (rg "x"), INSTR_Op (OP_GetElementPtr ⟨false, false, false⟩ i32D (ptrDT, EXP_Null)
    [(i64D, one64)]))

theorem inF3D_cLoad : InF3D cLoad := by decide +kernel
theorem inF3D_cStore : InF3D cStore := by decide +kernel
theorem inF3D_cGep : InF3D cGep := by decide +kernel

theorem not_inF3D_mLoad : ¬ InF3D mLoad := by decide +kernel
theorem not_inF3D_mStore : ¬ InF3D mStore := by decide +kernel
theorem not_inF3D_mGep : ¬ InF3D mGep := by decide +kernel
theorem not_inF3D_mIcmp : ¬ InF3D mIcmp := by decide +kernel
theorem not_inF3D_mInsv : ¬ InF3D mInsv := by decide +kernel

/-- The mutations fail only on the `argv` clause: `argvUnusedD` is false on `@main`. -/
example : ([mLoad, mStore, mGep, mIcmp, mInsv].map
    fun q => q.m_definitions.all argvUnusedD) = [false, false, false, false, false] := by
  decide +kernel

/-! ### `freeze` in F3fr: pointer-free types only

F3fr's `freeze` takes a type with no pointer part (`tyD2`; `FragX.frzNoPtr` on the AST,
`tyL2` on LLVM2Lean's side): LLVM2Lean freezes a `poison` pointer to the provenance-free
`PPtr.noprov 0`, which F3's relation does not keep in a local (SCOPE `freeze-ptr`). Instance:
`freeze i32 %argc`. Mutations: `freeze ptr poison` and `freeze {i32, ptr} poison`, which only the
type clause excludes: the same instruction at `i32` (`frzI32Poison`) is in F3fr. -/

def frzI32 : VProg := withHead (IId (rg "x"), INSTR_Op (OP_Freeze (i32D, loc argcL)))
def frzI32Poison : VProg := withHead (IId (rg "x"), INSTR_Op (OP_Freeze (i32D, EXP_Poison)))
def frzPtrPoison : VProg := withHead (IId (rg "x"), INSTR_Op (OP_Freeze (ptrDT, EXP_Poison)))
def frzPtrNull : VProg := withHead (IId (rg "x"), INSTR_Op (OP_Freeze (ptrDT, EXP_Null)))
def frzStructPtr : VProg := withHead (IId (rg "x"),
  INSTR_Op (OP_Freeze (.DTYPE_Struct false [i32D, ptrDT], EXP_Poison)))

theorem inF3frD_frzI32 : InF3frD frzI32 := by decide +kernel
theorem inF3frD_frzI32Poison : InF3frD frzI32Poison := by decide +kernel
theorem not_inF3frD_frzPtrPoison : ¬ InF3frD frzPtrPoison := by decide +kernel
theorem not_inF3frD_frzPtrNull : ¬ InF3frD frzPtrNull := by decide +kernel
theorem not_inF3frD_frzStructPtr : ¬ InF3frD frzStructPtr := by decide +kernel

/-- LLVM2Lean's twin (`instL3`'s `freeze` clause, `tyL2`): `freeze i32 poison` is an F3fr instruction,
`freeze ptr poison` and `freeze {i32, ptr} poison` are not, and only the type differs. At `fr = false`
no `freeze` is in F3. -/
theorem instL3_frzI32Poison :
    instL3 true false (.freeze (.int 32) (.const (.poison (.int 32)))) = true := by decide +kernel
theorem not_instL3_frzPtrPoison :
    instL3 true false (.freeze (.ptr 0) (.const (.poison (.ptr 0)))) = false := by decide +kernel
theorem not_instL3_frzStructPtr :
    instL3 true false (.freeze (.struct false [.int 32, .ptr 0])
      (.const (.poison (.struct false [.int 32, .ptr 0])))) = false := by decide +kernel
theorem not_instL3_frzI32_nofr :
    instL3 false false (.freeze (.int 32) (.const (.poison (.int 32)))) = false := by decide +kernel

/-! ### LLVM2Lean side: `argvUnusedL` (`funcL3`'s `argv` clause)

`argvUnusedL` is decided on LLVM2Lean's `IR.Module`, and `argvUnusedL_of_corr` transfers
`argvUnusedD` to it through `Corr`. Instance: `mainargs.ll` is in `InF3L`. Mutation:
`data/argv-unused/argv_load.ll` (`load i64, ptr %argv`) is not, and only the `argv` clause fails: its
control `argvLoadCtlL`, the same text with `null` in place of `%argv`, is in `InF3L`. -/

def mainArgsL : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/mainargs.ll"
def argvLoadL : LLVM2Lean.IR.Module := ll_file% "data/argv-unused/argv_load.ll"
def argvLoadCtlL : LLVM2Lean.IR.Module := ll_text% "define i32 @main(i32 %argc, ptr %argv) {
  %x = load i64, ptr null, align 8
  %r = trunc i64 %x to i32
  ret i32 %r
}"

theorem inF3L_mainArgs : InF3L mainArgsL := by decide +kernel
theorem argvUnusedL_mainArgs : mainArgsL.funcs.all argvUnusedL = true := by decide +kernel
theorem not_inF3L_argvLoad : ¬ InF3L argvLoadL := by decide +kernel
theorem not_argvUnusedL_argvLoad : argvLoadL.funcs.all argvUnusedL = false := by decide +kernel
theorem inF3L_argvLoadCtl : InF3L argvLoadCtlL := by decide +kernel

/-- Call-argument mutation: `%argv` passed to a defined `@f(ptr)` is not in `InF3L`,
while the same call on `null` is, so only the `argv` clause excludes it. On Vellvm's side,
`call void @f(ptr %argv)` at the head of `mainArgs`'s `@main` makes `argvUnusedD` false (`mCall`). -/
def argvCallL : LLVM2Lean.IR.Module := ll_text% "define void @f(ptr %p) {
  ret void
}
define i32 @main(i32 %argc, ptr %argv) {
  call void @f(ptr %argv)
  ret i32 %argc
}"
def argvCallCtlL : LLVM2Lean.IR.Module := ll_text% "define void @f(ptr %p) {
  ret void
}
define i32 @main(i32 %argc, ptr %argv) {
  call void @f(ptr null)
  ret i32 %argc
}"

theorem not_inF3L_argvCall : ¬ InF3L argvCallL := by decide +kernel
theorem inF3L_argvCallCtl : InF3L argvCallCtlL := by decide +kernel

def mCall : VProg :=
  withHead (IVoid 7, INSTR_Call (.DTYPE_Base .DTYPE_Void, EXP_Ident (ID_Global (rg "f"))) [((ptrDT, loc argvL), [])] [] [])

/-- `mCall`'s `argv` clause fails. (`@f` is not defined in `mainArgs`, so `InF3D` fails for that
reason too; the clause-only call mutation is the LLVM2Lean pair above.) -/
example : mCall.m_definitions.all argvUnusedD = false := by decide +kernel

/-- `icmp` mutation (a pointer compare would observe `argv`'s address, D-0020):
`icmp eq ptr %argv, null` in `@main` is not in `InF3L`. F3 admits no `icmp` on pointers (`instL3`:
`intOrVecL`; F6 does, `FragmentX.opF6`), so the same compare on an `alloca`'s pointer is outside F3
as well. The `argv` clause, which applies from F3 on (`3 ≤ k`), is what separates the two:
`argvUnusedL` is false on the mutation and true on the control. The Vellvm twin is
`not_inF3D_mIcmp`. -/
def argvIcmpL : LLVM2Lean.IR.Module := ll_text% "define i32 @main(i32 %argc, ptr %argv) {
  %c = icmp eq ptr %argv, null
  ret i32 %argc
}"
def argvIcmpCtlL : LLVM2Lean.IR.Module := ll_text% "define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  %c = icmp eq ptr %p, null
  ret i32 %argc
}"

theorem not_inF3L_argvIcmp : ¬ InF3L argvIcmpL := by decide +kernel
theorem not_argvUnusedL_argvIcmp : argvIcmpL.funcs.all argvUnusedL = false := by decide +kernel
theorem argvUnusedL_argvIcmpCtl : argvIcmpCtlL.funcs.all argvUnusedL = true := by decide +kernel

/-! ## `ptrConstOkD` (`f3frD?`'s pointer-leaf constants clause)

`ptrConstOkD` is `FragmentX.ptrConstOk` on `mcfg dtyp` (`LowerF3.ptrConstOkD_lower`). Mutation:
`data/ptr-const/agg_ptr_call.ll` passes `{ptr} {ptr null}` to `@f`; it is not in `InF3D`, and
only `ptrConstOkD` fails: the control `agg_int_call.ll` (`{i32} {i32 0}`) is in `InF3D`. On it,
`argsOk3_of_f3frD` gives the call argument as an F2 atom. There is no LLVM2Lean twin (no `InF3L`
clause): the consumers (`argsOk3`, `op_sim3`) read Vellvm's operands. -/

def aggPtrCall : VProg := vellvm_prog% "data/ptr-const/agg_ptr_call.ll.v.ast"
def aggIntCall : VProg := vellvm_prog% "data/ptr-const/agg_int_call.ll.v.ast"

theorem not_inF3D_aggPtrCall : ¬ InF3D aggPtrCall := by decide +kernel
theorem not_inF3frD_aggPtrCall : ¬ InF3frD aggPtrCall := by decide +kernel
theorem not_ptrConstOkD_aggPtrCall : aggPtrCall.m_definitions.all ptrConstOkD = false := by
  decide +kernel
theorem inF3D_aggIntCall : InF3D aggIntCall := by decide +kernel
theorem ptrConstOkD_mainArgs : mainArgs.m_definitions.all ptrConstOkD = true := by decide +kernel

/-! ## `gepSizeD` (`opOkD3`'s gep source-type size clause)

`gepSizeD` is `FragmentX.gepSizeOk` on `dtyp` (`LowerF3.gepSize_ft`).
`data/gep-size/gep_big.ll` (`gep nuw` through field 1 of `{[2^64 x i8], i8}`) is not in `InF3D`;
the control `gep_small.ll` (`[16 x i8]`) and the instance `gep_2p62.ll` (`[2^62 x i8]`) are.
`GepSizeF3.gepStepBound_of_opOkD3` turns the clause into the step bound. There is no
LLVM2Lean twin: the consumer (`gep_sim3'`) reads Vellvm's `gep_steps`. -/

def gepBig : VProg := vellvm_prog% "data/gep-size/gep_big.ll.v.ast"
def gepSmall : VProg := vellvm_prog% "data/gep-size/gep_small.ll.v.ast"
def gep2p62 : VProg := vellvm_prog% "data/gep-size/gep_2p62.ll.v.ast"

theorem not_inF3D_gepBig : ¬ InF3D gepBig := by decide +kernel
theorem not_inF3frD_gepBig : ¬ InF3frD gepBig := by decide +kernel
theorem inF3D_gepSmall : InF3D gepSmall := by decide +kernel
theorem inF3D_gep2p62 : InF3D gep2p62 := by decide +kernel

/-! `alloca` alignment: `allocaAnnD`, the Vellvm-side twin of
`FragX.allocaAlignOk`, on the linked programs. -/
def allocaAlign4 : VProg := vellvm_prog% "data/alloca-align/alloca_align4.ll.v.ast"
def allocaAlign0 : VProg := vellvm_prog% "data/alloca-align/alloca_align0.ll.v.ast"
def allocaAlign3 : VProg := vellvm_prog% "data/alloca-align/alloca_align3.ll.v.ast"
theorem inF3D_allocaAlign4 : InF3D allocaAlign4 := by decide +kernel
theorem not_inF3D_allocaAlign0 : ¬ InF3D allocaAlign0 := by decide +kernel
theorem not_inF3D_allocaAlign3 : ¬ InF3D allocaAlign3 := by decide +kernel
theorem not_inF3frD_allocaAlign0 : ¬ InF3frD allocaAlign0 := by decide +kernel

/-! #### `argvFree_of_argvUnused`

Instance: on `mainargs.ll`, the whole code of every block of `@main` is free of `argv` (the form of
`InstrF3.ArgvFree (argvOf d) pre`), by `argvFree_of_f3frD` from `InF3D` and nothing else, with
`argvOf d = some %argv` (so not vacuously). Mutation: in `mLoad` the entry block's code mentions
`%argv`, so the conclusion fails there, and `mLoad` is not in F3. -/

theorem argvFree_mainArgs {b : block dtyp} (hb : b ∈ mainArgs.m_definitions.head!.df_instrs.blks) :
    ∀ y, argvOf mainArgs.m_definitions.head! = some y →
      b.blk_code.all (fun p => !instrMentionsD y p.1.2) = true :=
  argvFree_of_f3frD inF3D_mainArgs hmem hb fun _ h => h
where
  hmem : mainArgs.m_definitions.head! ∈ mainArgs.m_definitions := by
    have hne : mainArgs.m_definitions ≠ [] := by decide +kernel
    generalize mainArgs.m_definitions = ds at hne ⊢
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds => exact List.mem_cons_self

/-- `head!` of a non-empty list is a member (for the examples below). -/
theorem head!_mem' {α : Type} [Inhabited α] {l : List α} (h : l ≠ []) : l.head! ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- Instance on real code: `cLoad`'s entry block has a one-instruction
code (`load i64, ptr null`), `argvOf = some %argv`, and the conclusion of `argvFree_of_f3frD` holds
on that code, from `inF3D_cLoad`. -/
theorem argvFree_cLoad :
    (cLoad.m_definitions.head!.df_instrs.blks.head!.blk_code).length = 1 ∧
    argvOf cLoad.m_definitions.head! = some argvL ∧
    ∀ y, argvOf cLoad.m_definitions.head! = some y →
      cLoad.m_definitions.head!.df_instrs.blks.head!.blk_code.all
        (fun p => !instrMentionsD y p.1.2) = true :=
  ⟨by decide +kernel, by decide +kernel,
    argvFree_of_f3frD inF3D_cLoad (head!_mem' (by decide +kernel))
      (head!_mem' (by decide +kernel)) fun _ h => h⟩

/-- The conclusion is not trivial: the entry block of `mLoad` mentions `argv`. -/
theorem not_argvFree_mLoad :
    (mLoad.m_definitions.head!.df_instrs.blks.head!.blk_code.all
      (fun p => !instrMentionsD argvL p.1.2)) = false ∧
    argvOf mLoad.m_definitions.head! = some argvL := by decide +kernel

/-! #### `phisArgvFree_of_argvUnused` (φ operands)

Mutation: `mPhi` puts `%p = phi ptr [%argv, %b]` at the head of `@main`'s entry block; `argv` is a
φ operand, so `phisArgvFree`'s conclusion fails there and `mPhi` is not in F3. Control: `cPhi`, the
same φ on `null`, satisfies the conclusion (`blockMentionsD` is false on it). Instance: on
`mainArgs`, `phisArgvFree_of_f3frD` from `InF3D`, with `argvOf = some %argv`. -/

/-- `mainArgs` with the φ `%p = phi ptr [e, %lbl]` at the head of every block. -/
def withPhi (e : exp dtyp) : VProg :=
  { mainArgs with m_definitions := mainArgs.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_phis := ((rg "p", Phi [] ptrDT [(b.blk_id, e)]), []) :: b.blk_phis } } } }

def mPhi : VProg := withPhi (loc argvL)
def cPhi : VProg := withPhi EXP_Null

theorem not_inF3D_mPhi : ¬ InF3D mPhi := by decide +kernel
theorem not_argvUnusedD_mPhi : argvUnusedD mPhi.m_definitions.head! = false := by decide +kernel
theorem argvUnusedD_cPhi : argvUnusedD cPhi.m_definitions.head! = true := by decide +kernel

/-- The mutation's φ operand mentions `argv`, the control's does not. -/
theorem phi_mentions_pair :
    (mPhi.m_definitions.head!.df_instrs.blks.head!.blk_phis.any
      (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentionsD argvL e))) = true ∧
    (cPhi.m_definitions.head!.df_instrs.blks.head!.blk_phis.any
      (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => mentionsD argvL e))) = false ∧
    argvOf mPhi.m_definitions.head! = some argvL := by decide +kernel

theorem phisArgvFree_mainArgs {b : block dtyp}
    (hb : b ∈ mainArgs.m_definitions.head!.df_instrs.blks) :
    ∀ y, argvOf mainArgs.m_definitions.head! = some y → ∀ x fm t args md,
      ((x, Phi fm t args), md) ∈ b.blk_phis → ∀ bid e, (bid, e) ∈ args → mentionsD y e = false :=
  phisArgvFree_of_f3frD inF3D_mainArgs argvFree_mainArgs.hmem hb

/-- The φ lemma at the control, whose φ operand is real (`null`), from `argvUnusedD`. This is the
instance that carries weight: `phisArgvFree_mainArgs` is vacuous (`mainargs.ll`'s only block has no
φ), and no corpus program with a φ takes `argv` (the corpus's φ programs, e.g. `loop.ll`, `gcd.ll`,
`phi2.ll`, have `@main` without parameters, so `argvOf = none` there). `cPhi` is a mutation of the
corpus program `mainargs.ll`, not a corpus program itself. -/
theorem phisArgvFree_cPhi :
    ∀ y, argvOf cPhi.m_definitions.head! = some y → ∀ x fm t args md,
      ((x, Phi fm t args), md) ∈ cPhi.m_definitions.head!.df_instrs.blks.head!.blk_phis →
      ∀ bid e, (bid, e) ∈ args → mentionsD y e = false :=
  phisArgvFree_of_argvUnused argvUnusedD_cPhi (head!_mem' (by decide +kernel))

/-! #### `termArgvFree_of_argvUnused` (terminator operands)

Instance: `mainargs.ll`'s `ret i32 %argc` mentions a local (`%argc`), just not `argv`, so the lemma
is not vacuous there. Mutation: `mRet`, the same `@main` ending in `ret ptr %argv`, fails
`argvUnusedD` and its terminator mentions `argv`. -/

/-- The terminator lemma on `mainArgs`'s only block. -/
theorem termArgvFree_mainArgs :
    ∀ y, argvOf mainArgs.m_definitions.head! = some y →
      termMentionsD y mainArgs.m_definitions.head!.df_instrs.blks.head!.blk_term.1.2 = false :=
  termArgvFree_of_argvUnused (by decide +kernel) (head!_mem' (by decide +kernel))

/-- `mainArgs`'s terminator mentions `%argc` (the instance's conclusion is about a real operand). -/
theorem term_mentions_argc :
    termMentionsD argcL mainArgs.m_definitions.head!.df_instrs.blks.head!.blk_term.1.2 = true := by
  decide +kernel

/-- `mainArgs` with every block ending in `ret ptr %argv`. -/
def mRet : VProg :=
  { mainArgs with m_definitions := mainArgs.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_term := ((b.blk_term.1.1, TERM_Ret (ptrDT, loc argvL)), b.blk_term.2) } } } }

theorem not_inF3D_mRet : ¬ InF3D mRet := by decide +kernel
theorem not_argvUnusedD_mRet : argvUnusedD mRet.m_definitions.head! = false := by decide +kernel

/-- The mutation's terminator mentions `argv`, so `termArgvFree`'s conclusion fails there. -/
theorem term_mentions_mRet :
    termMentionsD argvL mRet.m_definitions.head!.df_instrs.blks.head!.blk_term.1.2 = true ∧
    argvOf mRet.m_definitions.head! = some argvL := by decide +kernel

end Equiv.Corr.FragmentF3Examples
