import Equiv.Whole.F6TypingProof
import Equiv.Whole.F6TypingCorr
import Equiv.Whole.UBFreeF4VecPadOnlyRet

/-!
# `frmTyped_reach6` and `localsFit_reach6`

Every frame of a `Reach6` position of a typed F4/F5 program with `CorrP` is typed (`FrmTyped`):
it belongs to a live definition `d`, its current block is reachable in `d`, and its locals fit
`tyEnv q d`. One induction over the run carries, for every frame, the definition `d`.

* **Operations** (`opResult_fits_stmt`). The value an F5 operation computes from operands that fit
  their types fits `opTy`.
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret vrun_lread_ret
  vrun_gread_ret)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## Operations -/

/-- **The element-type facts of an operation** that `opTyOk` does not check but `CorrP` gives
(`ExpInstRel.insertValue`: LLVM2Lean's `t.path? is == some et`; `ExpInstRel.insertElement`:
`TyRel dt (.vec k et)`, `TyRel dte et`; `ExpInstRel.shuffleVector`: both vectors at one `dt`):
`insertvalue`'s element is at the type of its path, `insertelement`'s at the vector's element type,
and `shufflevector`'s second vector at the first's type (without it, false: the
`<2 x i32>` / `[2 x {i32}]` counterexample). -/
def opEltOk : exp dtyp → Prop
  | OP_InsertValue (dt, _) (det, _) idxs => pathTy dt idxs = some det
  | OP_InsertElement (dt, _) (dte, _) _ => vecElt dt = some dte
  | OP_ShuffleVector (dt, _) (dt', _) _ => dt' = dt
  | _ => True

/-- **The value of an F5 operation fits its type**: in a state whose locals fit `env` and whose
globals are pointers, an F5 operation (`opOkD5 false`) whose operands `opTyOk` accepts, whose
`select` arms have one type and whose inserted element is at its place's type (`opEltOk`)
evaluates to a value that fits `opTy op`. -/
def opResult_fits_stmt : Prop :=
  ∀ (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos), GlobPtrs q x →
    ∀ (env : List (raw_id × dtyp)), EnvFits env (Equiv.Sim.VInstr.locals x.st) →
    ∀ (op : exp dtyp) (t : dtyp) (s1 : FusedS) (v : dvalue),
      Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD q) op = true →
      (∀ o ∈ opOperands op, opTyOk env o = true) →
      selectOk (INSTR_Op op) = true →
      opEltOk op →
      opTy op = some t →
      TauTo (VRun ctx (denote_exp' none op) x.st) (Ret (s1, v)) →
      fitsD t v = true

/-! ## The leaves

The induction (`frmTyped_reach6`, `localsFit_reach6`) takes four facts about single steps and one
static fact (`RetVoidLeaf`) as named premises. Each step leaf is stated at a `Reach6` position `x` of a typed F4/F5 program with `CorrP`, whose top
frame is typed (`FrmTyped`, the induction's hypothesis), and says what a step writes to the top
frame's locals. -/

/-- **A load's value fits its type**: a `load` at `t` from a `Reach6` position writes
to its local a value that fits `t`, and changes no other local. -/
def LoadFitsLeaf : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos) (id : raw_id)
    (t pt : dtyp) (pe : exp dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
    (c : code dtyp) (s' : FusedS), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st) →
    x.top.code = ((IId id, INSTR_Load t (pt, pe) anns), md) :: c →
    Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((IId id, INSTR_Load t (pt, pe) anns), md) x.top.va)
      x.st () s' →
    ∃ v, fitsD t v = true ∧
      Equiv.Sim.VInstr.locals s' = Maps.add id v (Equiv.Sim.VInstr.locals x.st)

/-- **An F5 `ret` returns its operand**: a terminator that `termOkD5` accepts and that
returns `v` is `ret dt e` with `e` evaluating to `v` at `dt`, or `ret void` with `v = NONE`
(`UBFreeF4VecPadOnlyRet.term_inr`'s case analysis at `termOkD5`; no `Reach6` premise is needed). The
`ret void` disjunct names the terminator, so that the `ret` case of the induction reaches
`RetVoidLeaf`. -/
def RetEvalLeaf : Prop :=
  ∀ (F : FTab) (iid : instr_id) (t : terminator dtyp) (md : List (metadata dtyp)) (s s' : FusedS)
    (v : dvalue) (gl : List global_id), Equiv.Corr.termOkD5 gl t = true →
    Equiv.Whole.RunHypF3.RunsTo F (denote_terminator ((iid, t), md)) s (.inr v) s' →
    (∃ dt e s1, t = TERM_Ret (dt, e) ∧
      TauTo (VRun (mcfg_ctx F) (denote_exp' (some dt) e) s) (Ret (s1, v))) ∨
      (t = TERM_Ret_void ∧ v = Vellvm.Semantics.Denotation.NONE)

/-- **A jump's `φ`s write the values of their entries**: at a `Reach6` position whose
top frame jumps (`VStep.jump`: terminator to `.inl tgt`, then the target's `φ`s from `fr.cur`), the
`φ`s add to the locals of `x.st` a list `vs` of values; each `(y, w) ∈ vs` is the value of a `φ`
`y` of the target at type `dt`, whose entry from `fr.cur` evaluates to `w` at `dt` in `x.st`. -/
def PhiRunLeaf : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos) (tgt : block_id)
    (b : block dtyp) (s' s'' : FusedS), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st) →
    x.top.code = [] →
    Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' →
    RM.find tgt x.top.bmap = some b →
    Equiv.Whole.RunHypF3.RunsTo F (denote_phis x.top.cur b.blk_phis) s' () s'' →
    ∃ vs : List (local_id × dvalue),
      Equiv.Sim.VInstr.locals s'' = Equiv.Sim.VInstr.addAll (Equiv.Sim.VInstr.locals x.st) vs ∧
      ∀ y w, (y, w) ∈ vs → ∃ fm dt args mdp e s1,
        ((y, Phi fm dt args), mdp) ∈ b.blk_phis ∧
        Vellvm.Utils.Assoc.assoc x.top.cur args = some e ∧
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some dt) e) x.st) (Ret (s1, w))

/-- **A library call's result fits the call's type**: a `LibCallStep` (an intrinsic,
`malloc`/`free`/`llvm.mem*`, or `puts`/`putchar`) from a `Reach6` position over the call
`((id, call dt fe args), md)` changes the top frame's locals only by `callWrite id v`, with `v` fitting
`dt`. -/
def LibResultLeaf : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x y : VPos) (id : instr_id)
    (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
    (c : code dtyp), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st) →
    x.top.code = ((id, INSTR_Call (dt, fe) args anns obs), md) :: c →
    VStep6 (Equiv.Corr.lower p) F x y → Equiv.Whole.GlueF4.LibCallStep F x y →
    ∃ v, fitsD dt v = true ∧ Equiv.Sim.VInstr.locals y.st =
      Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite id v x.st)

/-- **A callee that returns `void` is called at `void`** (a static fact of `CorrP`): if
a reachable block of a definition `d` ends in `ret void`, every call site of `d`'s name is at
`void`. `callTyOk` checks only the `ret dt e` arms, and `ret void` returns `NONE`, which does not fit
`ptr` or an aggregate type; `Corr` gives it (`TermRel.retVoid`: the function's return type is
`void`, and a direct call's type is its callee's). -/
def RetVoidLeaf : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) →
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions, ∀ b ∈ reachB (df_instrs d),
      b.blk_term.1.2 = TERM_Ret_void →
      ∀ (g : function_id) (t : dtyp) (ts : List dtyp), (g, t, ts) ∈ callSites (Equiv.Corr.lower p) →
        dc_name (df_prototype d) = g → t = DTYPE_Base DTYPE_Void

/-- **Stage 1's target**: the two run statements from the five leaves (`LoadFitsLeaf`,
`RetEvalLeaf`, `PhiRunLeaf`, `LibResultLeaf`, `RetVoidLeaf`). -/
def localsFit_of_leaves_stmt : Prop :=
  LoadFitsLeaf → RetEvalLeaf → PhiRunLeaf → LibResultLeaf → RetVoidLeaf →
    frmTyped_reach6_stmt ∧ localsFit_reach6_stmt

end Equiv.Whole.F6Typing
