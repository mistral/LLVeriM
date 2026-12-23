import Equiv.Whole.UBFreeF4ConverseExact
import Equiv.Whole.UBFreeF4ConverseAllocSize
import Equiv.Whole.RelF4Lock

/-!
# `blk_walk4` carrying the converse's invariant

For the composition, `converse4_stmt` reads `MidBlockF4` at the
5-conjunct invariant `InvX` (`InvF4 ∧ LogExact ∧ ConstExact ∧ HeapAlivePos ∧ IntrUnbound`). The
lock's `blk_walk4` (`RelF4Lock`) carries only `InvF4`. This file gives the same induction over a
stretch of code without user calls at `InvX`, from a one-step lemma at `InvX`
(`walkStep4X_stmt`, `walk_step4`'s statement with `InvF4` replaced by `InvX` in the premise and
in the first alternative). The step lemma is the dispatch over `walk_ok4_exact` (instruction steps)
and `walk_step4_lib_exact` (library calls). It is stated here as a
`Prop`, so the induction does not wait for them.

`AllocSzOk q` (every `alloca` of `q` allocates Vellvm's store size in LLVM2Lean) is a premise of
the step lemma and of the walk. Without it the step lemma is false: on `allocend_v3i8.ll`'s
`alloca <3 x i8>`, `LogExact` after the step would need 4 = 3 (D-0026). It is a property of the
program alone, and
`allocSzOk_lower` discharges it for `lower p` from `f4? p` and `Kept`'s `AllocEndVec` (through
`hsz_lower`). `prefixLock_stmt` and `converse4_stmt` do not change.
-/

namespace Equiv.Whole.UBFreeF4Converse4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4 isUCall nUCalls)
open LLVM2Lean.IR (Module Mem St)
open Equiv.Whole.Glue

set_option autoImplicit false

/-- **Every `alloca` of `q` allocates Vellvm's store size in LLVM2Lean** (count 1): LLVM2Lean's
`T.allocSize` of a related, sized type is `Store_size_dtyp t`. -/
def AllocSzOk (q : mcfg dtyp) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ blk ∈ (df_instrs d).blks, ∀ (iid : instr_id) (t : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)),
    ((iid, INSTR_Alloca t anns), md) ∈ blk.blk_code →
    ∀ T : LLVM2Lean.IR.Ty, Equiv.Bridge.TyRel t T → T.sized = true →
      T.allocSize = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat

/-- **`AllocSzOk` of the lowering of an F4 program with `AllocEndVec`** (`Kept`'s conjunct):
`hsz_lower` at count 1. -/
theorem allocSzOk_lower {p : Equiv.Fragment.Prog} (hp : Equiv.FragX.f4? p = true)
    (hv : UBFreeF4.allocEndVec p = true) : AllocSzOk (Equiv.Corr.lower p) := by
  intro d hd blk hb iid t anns md hi T ht hs
  have h := UBFreeF4ConverseAllocSize.hsz_lower hp hv hd hb hi ht hs 1
  simpa using h

/-- **`converse4_stmt`'s `MidBlockF4` invariant**, verbatim. -/
abbrev InvX (q : mcfg dtyp) (genv : rmap dvalue) (μ : MemMap) (d : VDef) (x : VPos) (cl : SegL) :
    LLVM2Lean.IR.Env → Mem → Prop :=
  fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
    ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv

/-- **One step at `InvX`** (statement): `RelF4Lock.walk_step4` with `InvF4` replaced by `InvX` in
the premise and in the first alternative, plus the program premise `AllocSzOk q`. Everything else
is unchanged. -/
def walkStep4X_stmt : Prop :=
  ∀ (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc),
    CorrWith ws q m → InF4D q → InF4L m →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem →
    LibTable q F genv → AllocSzOk q →
    MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.GlueF4.ExcusedV4 q F x cv

/-- **`blk_walk4` at `InvX`**, from the one-step lemma: the proof of `RelF4Lock.blk_walk4`. -/
theorem blk_walk4X (hW : walkStep4X_stmt) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hAS : AllocSzOk q)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ d x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0)
    (hLO : ∀ n, o.int n ≠ 1) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      MidBlockF4 q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvX q genv μ' d x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.GlueF4.ExcusedV4 q F x cv := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : isUCall i = false := by
      cases h : isUCall i with
      | false => rfl
      | true => simp [nUCalls, h] at hnc
    have hpre : nUCalls pre = 0 := by
      simpa [nUCalls, List.filter_cons, hi] using hnc
    rcases hW q ws m F genv o hC hD hL hH hS hG hGLog hLib hAS hM i (pre ++ rest) (by simpa using hcode)
        hi hLO with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 (Equiv.Whole.RelF4.globalsInv_mono hμ1 hG)
        (Equiv.Whole.GlueF4.globalsLogInv_mono hμ1 hGLog) hM1 hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

end Equiv.Whole.UBFreeF4Converse4
