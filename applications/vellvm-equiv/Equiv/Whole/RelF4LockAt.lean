import Equiv.Whole.RelF4Lock
import Equiv.Whole.RelF4EnvAt

/-!
# The F4 walk and lock, parametric in their per-call leaves

`RelF4Lock.blk_walk4_a`, `blockLockF4_of_sim_a` and `lock_main*_F4_a` take `LibOk`'s pointwise
`hLO : ∀ n, o.int n ≠ 1`, and `blockLockF4_of_sim_a`'s call branch (`RelF4.call_step4_a`) uses the
pointwise environment half through `GlueF4.ExcusedL4`. Under `LibOk'` (`Whole/LibOkExact.lean`)
these facts hold only at the calls the run reaches, so these variants take the three leaves of
the block step as named premises at the segment, instead of the pointwise oracle facts:

* `WalkLib4`: the walk's library-intrinsic step (`malloc`/`free`/`llvm.mem*`, the statement of
  `WalkLibF4.walk_step4_lib_a'`) at every `MidBlockF4` position of the segment.
  `walkLib4_of_int` gives it from `hLO`.
* `CallAt4 R`: the user-call step (`StepF4` into `R`) at every `MidBlockF4` position of the segment
  that is at a call. `callAt4_a` gives it at `R_F4` from `RelF4.call_step4_a`, and
  `callAt4_env` from `RelF4EnvAt.call_step4_env_a` (the per-position environment answers).
* `TermAt4 R`: the terminator step at the segment. `termAt4_a` gives it at `R_F4`
  (`RelF4.atTerm_step4_a`; no oracle fact).

`walk_step4_P`/`blk_walk4_P` are `RelF4Lock.walk_step4_a`/`blk_walk4_a` with `WalkLib4` for
`hLO`, and `blockLockF4_P` is `blockLockF4_of_sim_a` with the three leaves as premises.
`blockLockF4_of_sim_a'` gives back `blockLockF4_of_sim_a`'s statement
from these premises.

**The lock over an invariant beside `R_F4`.** The per-call premises come from `LibOk'` through an
invariant `I` (the reached-cursor conjunct). `I` is a parameter here:
`R_F4I I` is `R_F4 ∧ I`. `lockF4_I` closes `R_F4I I` under `StepF4` from

* the leaves at every `R_F4I I` pair (`hLeaves`), and
* `hSucc`: a `StepF4` into `R_F4` from an `R_F4I I` pair is one into `R_F4I I`, i.e. `I` holds at
  the successor pairs. This is the segment-to-`ReachL` bridge.

`lock_main0_F4_I`/`lock_main_argc_F4_I` are `lock_main0_F4_a`/`lock_main_argc_F4_a` with
`(∀ n, o.int n ≠ 1)` replaced by `I` at the entry pair, `hSucc` and `hLeaves`.
-/

namespace Equiv.Whole.RelF4LockAt

open Equiv.Whole.RelF4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The three leaves, at a segment

The leaves read and produce `R_F4`'s block forms
with LLVM2Lean's OS state unstarted (`RelF4.MidBlockF4Os`); `TermAt4` reads `AtTermF4`, which carries
it as its last conjunct. -/

/-- The conclusion of one walk step of `RelF4Lock.walk_step4_a` from `x` to the code `c`: the next
position, UB on both sides, or excused. -/
def WalkOut4 (q : mcfg dtyp) (m : Module) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (w : FnWit) (d : VDef) (cv : SegV)
    (cl : SegL) (c : code dtyp) : Prop :=
  (∃ μ' x', μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    GlueF4.ExcusedV4 q F x cv

/-- **The walk's library-intrinsic leaf at the segment** (`malloc`/`free`/`llvm.mem*`):
`WalkLibF4.walk_step4_lib_a'`'s statement at every `MidBlockF4` position `x` of `cv`/`cl`. -/
def WalkLib4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c → isUCall i = false →
    ∀ n : string, GlueF4.libIntr? i = some n → WalkOut4 q m F genv o μ x w d cv cl c

/-- **The user-call leaf at the segment**: `StepF4` into `R` at every `MidBlockF4` position `x` of
`cv`/`cl` whose next instruction is a call of a non-intrinsic (`RelF4.call_step4_a`'s statement at
`R`). -/
def CallAt4 (R : MemMap → VPos → SegV → SegL → Prop) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) →
    ∀ (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none →
      StepF4 F m o q R μ x cv cl

/-- **The terminator leaf at the segment**: `StepF4` into `R` at every `AtTermF4` position of
`cv`/`cl` (`RelF4.atTerm_step4_a`'s statement at `R`). -/
def TermAt4 (R : MemMap → VPos → SegV → SegL → Prop) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    AtTermF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl → StepF4 F m o q R μ x cv cl

/-- The three leaves together. -/
def Leaves4 (R : MemMap → VPos → SegV → SegL → Prop) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  WalkLib4 q ws m F genv o w d cv cl ∧ CallAt4 R q ws m F genv o w d cv cl ∧
    TermAt4 R q ws m F genv o w d cv cl

/-! ## The leaves' instances -/

/-- `WalkLib4` from `LibOk`'s pointwise `hLO` (`WalkLibF4.walk_step4_lib_a'`). -/
theorem walkLib4_of_int (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    (hLO : ∀ n, o.int n ≠ 1) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    WalkLib4 q ws m F genv o w d cv cl :=
  fun _ _ hH hS hG hGLog hLib hM i c hcode hnc n hli =>
    walk_step4_lib_a' q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i c hcode hnc n hli hLO

/-- `CallAt4` at `R_F4` from `RelF4.call_step4_a` (`ExcusedL4` on the pointwise environment). -/
theorem callAt4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    CallAt4 (R_F4 q ws m F genv o) q ws m F genv o w d cv cl :=
  fun _ _ hH hS hG hGLog hLib hM id dt fe args anns obs md rest' hcode hni =>
    call_step4_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt fe args anns obs md rest' hcode hni

/-- `CallAt4` at `R_F4` from `RelF4EnvAt.call_step4_env_a`: the environment answers of the
segment's output calls are good (`RelF4EnvAt.EnvOkL4`). -/
theorem callAt4_env (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) (hEnv : Equiv.Whole.RelF4EnvAt.EnvOkL4 m o cl) :
    CallAt4 (R_F4 q ws m F genv o) q ws m F genv o w d cv cl :=
  fun _ _ hH hS hG hGLog hLib hM id dt fe args anns obs md rest' hcode hni =>
    Equiv.Whole.RelF4EnvAt.call_step4_env_a q ws m F genv o hC hD hL hH hS hG hGLog hLib hM id dt fe
      args anns obs md rest' hcode hni hEnv

/-- `TermAt4` at `R_F4` (`RelF4.atTerm_step4_a`; no oracle fact). -/
theorem termAt4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    TermAt4 (R_F4 q ws m F genv o) q ws m F genv o w d cv cl :=
  fun _ _ hH hG hGLog hLib hA => atTerm_step4_a q ws m F genv o hC hD hL hH hG hGLog hLib hA

/-! ## The walk -/

/-- **One code step, F4, at the walk leaf**: `RelF4Lock.walk_step4_a` with `WalkLib4` for
`hLO`. -/
theorem walk_step4_P (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false) (hW : WalkLib4 q ws m F genv o w d cv cl) :
    WalkOut4 q m F genv o μ x w d cv cl c := by
  cases hli : GlueF4.libIntr? i with
  | none =>
    exact walk_step4_instr_gen_a q ws m F genv o hC (fr := false) hD hL hH hS hG hGLog hLib hM i c hcode hnc
      hli (nofrz_walk4 hD hH hM.toMid hcode)
  | some n => exact hW μ x hH hS hG hGLog hLib hM i c hcode hnc n hli

/-- **A stretch of code without user calls, F4, at the walk leaf**: `RelF4Lock.blk_walk4_a` with
`WalkLib4` for `hLO`; the same induction. -/
theorem blk_walk4_P (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0)
    (hW : WalkLib4 q ws m F genv o w d cv cl) :
    WalkOut4 q m F genv o μ x w d cv cl rest := by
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
    rcases walk_step4_P q ws m F genv o hC hD hL hH hS hG hGLog hLib hM i (pre ++ rest) (by simpa using hcode)
        hi hW with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 (globalsInv_mono hμ1 hG) (GlueF4.globalsLogInv_mono hμ1 hGLog) hM1 hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-! ## The block step -/

/-- **`R_F4`'s block step at the three leaves** (`RelF4Lock.blockLockF4_of_sim_a` with the call
branch, the terminator branch and the walk's library steps as premises; the same proof). The
successor relation `R` is the leaves'. -/
theorem blockLockF4_P (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (R : MemMap → VPos → SegV → SegL → Prop) {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4 q ws m F genv o μ x cv cl)
    (hP : ∀ w d, HeadF1 q ws m F genv w d cv cl → Leaves4 R q ws m F genv o w d cv cl) :
    StepF4 F m o q R μ x cv cl := by
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩ := hR
  obtain ⟨hW, hCall, hTerm⟩ := hP w d hH
  have hM : MidBlockF4Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with hA | hM
    · exact atBlock_mid4 q ws m F genv o hH hA
    · exact hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none ∧ nUCalls pre = 0
  · obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hni, hnc⟩ := hc
    rcases blk_walk4_P q ws m F genv o hC hD hL hH hS hG hGLog hLib hM pre _ hcode hnc hW with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact stepF4_pre hxx hcx hlx hμ
        (hCall μ' x' hH hS' (globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib hM' id dt fe
          args anns obs md rest' hcode' hni)
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)
  · rcases blk_walk4_P q ws m F genv o hC hD hL hH hS hG hGLog hLib hM x.top.code [] (by simp)
        (nUCalls_eq_zero_of_noCall _ hc) hW with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact stepF4_pre hxx hcx hlx hμ
        (hTerm μ' x' hH (globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib
          (mid_term4 hC hH hS' hM' hcode'))
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)

/-- **Check: `blockLockF4_of_sim_a`'s statement from the leaves' `LibOk` instances**
(`walkLib4_of_int`, `callAt4_a`, `termAt4_a`). -/
theorem blockLockF4_of_sim_a' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m) (hLO : ∀ n, o.int n ≠ 1) :
    ∀ μ x cv cl, R_F4 q ws m F genv o μ x cv cl → StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  fun _ _ cv cl hR => blockLockF4_P q ws m F genv o hC hD hL _ hR fun w d _ =>
    ⟨walkLib4_of_int q ws m F genv o hC (fr := false) hD hL hLO w d cv cl,
      callAt4_a q ws m F genv o hC (fr := false) hD hL w d cv cl,
      termAt4_a q ws m F genv o hC hD hL w d cv cl⟩

/-- **`R_F4`'s block step at per-position environment answers**: the walk leaf and
`RelF4EnvAt.EnvOkL4` at the segment, into `R_F4`. -/
theorem blockLockF4_env (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (hR : R_F4 q ws m F genv o μ x cv cl)
    (hW : ∀ w d, HeadF1 q ws m F genv w d cv cl → WalkLib4 q ws m F genv o w d cv cl)
    (hEnv : Equiv.Whole.RelF4EnvAt.EnvOkL4 m o cl) :
    StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl :=
  blockLockF4_P q ws m F genv o hC hD hL _ hR fun w d hH =>
    ⟨hW w d hH, callAt4_env q ws m F genv o hC (fr := false) hD hL w d cv cl hEnv,
      termAt4_a q ws m F genv o hC hD hL w d cv cl⟩

/-! ## The lock over an invariant beside `R_F4` -/

/-- `R_F4` with an invariant `I` beside it. -/
def R_F4I (I : MemMap → VPos → SegV → SegL → Prop) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  R_F4 q ws m F genv o μ x cv cl ∧ I μ x cv cl

/-- **`R_F4I I` is closed under `StepF4`**, from the leaves into `R_F4` at its pairs (`hLeaves`)
and the transfer of `I` to the successors (`hSucc`, the segment-to-`ReachL` bridge). -/
theorem lockF4_I (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (I : MemMap → VPos → SegV → SegL → Prop)
    (hLeaves : ∀ μ x cv cl, R_F4 q ws m F genv o μ x cv cl → I μ x cv cl →
      ∀ w d, HeadF1 q ws m F genv w d cv cl → Leaves4 (R_F4 q ws m F genv o) q ws m F genv o w d cv cl)
    (hSucc : ∀ μ x cv cl, R_F4 q ws m F genv o μ x cv cl → I μ x cv cl →
      StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl →
      StepF4 F m o q (R_F4I I q ws m F genv o) μ x cv cl) :
    ∀ μ x cv cl, R_F4I I q ws m F genv o μ x cv cl → StepF4 F m o q (R_F4I I q ws m F genv o) μ x cv cl :=
  fun μ x cv cl ⟨hR, hI⟩ =>
    hSucc μ x cv cl hR hI (blockLockF4_P q ws m F genv o hC hD hL _ hR (hLeaves μ x cv cl hR hI))

/-- **The lock for `i32 main()` in F4, at an invariant `I`**: `RelF4Lock.lock_main0_F4_a` with
`(∀ n, o.int n ≠ 1)` replaced by `I` at the entry pair, `hLeaves` and `hSucc` (`lockF4_I`). -/
theorem lock_main0_F4_I (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap) (I : MemMap → VPos → SegV → SegL → Prop),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      (∀ n, I μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) →
      (∀ μ x cv cl, R_F4 q ws m F s0.2.2 o μ x cv cl → I μ x cv cl →
        ∀ w d, HeadF1 q ws m F s0.2.2 w d cv cl → Leaves4 (R_F4 q ws m F s0.2.2 o) q ws m F s0.2.2 o w d cv cl) →
      (∀ μ x cv cl, R_F4 q ws m F s0.2.2 o μ x cv cl → I μ x cv cl →
        StepF4 F m o q (R_F4 q ws m F s0.2.2 o) μ x cv cl →
        StepF4 F m o q (R_F4I I q ws m F s0.2.2 o) μ x cv cl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl := by
  intro o F s0 σ2 va f' s1 μ0 I hT _ _ _ hact hacts hos hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK
    hPd hI0 hLeaves hSucc
  obtain ⟨n, hn⟩ := R_F4_main_entry0_a q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT
    hact hσ hMF (inF4L_attrs_a hL hf) hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hacts hos
  exact ⟨R_F4I I q ws m F s0.2.2 o, ⟨n, hn, hI0 n⟩,
    lockF4_I q ws m F s0.2.2 o hC hD hL I hLeaves hSucc⟩

/-- **The lock for `i32 main(i32, ptr)` in F4, at an invariant `I`**:
`RelF4Lock.lock_main_argc_F4_a` with `(∀ n, o.int n ≠ 1)` replaced by `I` at the entry pair,
`hLeaves` and `hSucc` (`lockF4_I`). -/
theorem lock_main_argc_F4_I (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap) (I : MemMap → VPos → SegV → SegL → Prop),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      (∀ n, I μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) →
      (∀ μ x cv cl, R_F4 q ws m F s0.2.2 o μ x cv cl → I μ x cv cl →
        ∀ w d, HeadF1 q ws m F s0.2.2 w d cv cl → Leaves4 (R_F4 q ws m F s0.2.2 o) q ws m F s0.2.2 o w d cv cl) →
      (∀ μ x cv cl, R_F4 q ws m F s0.2.2 o μ x cv cl → I μ x cv cl →
        StepF4 F m o q (R_F4 q ws m F s0.2.2 o) μ x cv cl →
        StepF4 F m o q (R_F4I I q ws m F s0.2.2 o) μ x cv cl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl := by
  intro o F s0 pv pl s1 μ0 I hT h1 h2 h3 hact hacts hos hmeta hkind hlive hpv htg hM hAF hNS hNH hPG hpad hpr
    hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hI0 hLeaves hSucc
  obtain ⟨n, hn⟩ := R_F4_entry_argc_a q ws m hC hD hL df b0 f fn hdf hf hb0 hlen hty hn o F s0 pv pl s1 μ0 hT
    h1 h2 h3 hact hacts hos hmeta hkind hlive hpv htg hM hAF hNS hNH hPG hpad hpr hLib hG hGL hGLog hMLG hCG hNFG
    hBK hPd
  exact ⟨R_F4I I q ws m F s0.2.2 o, ⟨n, hn, hI0 n⟩,
    lockF4_I q ws m F s0.2.2 o hC hD hL I hLeaves hSucc⟩

/-- At `I := True`, `R_F4I I` is `R_F4`, so `lockF4_I`'s `hSucc` is the identity. -/
theorem stepF4_and_true {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : StepF4 F m o q (R_F4 q ws m F genv o) μ x cv cl) :
    StepF4 F m o q (R_F4I (fun _ _ _ _ => True) q ws m F genv o) μ x cv cl := by
  have e : R_F4I (fun _ _ _ _ => True) q ws m F genv o = R_F4 q ws m F genv o := by
    funext μ x cv cl; simp [R_F4I]
  rw [e]; exact h

/-- **Check: `lock_main0_F4_a`'s statement from `lock_main0_F4_I`** at `I := True`, with the leaves
from `LibOk`'s `hLO` (`blockLockF4_of_sim_a'`'s instances). So every instance of the original lock
is one of the copy. -/
theorem lock_main0_F4_a' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl := by
  intro o F s0 σ2 va f' s1 μ0 hT h1 h2 h3 hact hacts hos hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG
    hBK hPd hLO
  exact lock_main0_F4_I q ws m hC hD hL df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0
    (fun _ _ _ _ => True) hT h1 h2 h3 hact hacts hos hσ hMF hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK
    hPd (fun _ => trivial)
    (fun _ _ cv cl _ _ w d _ =>
      ⟨walkLib4_of_int q ws m F s0.2.2 o hC (fr := false) hD hL hLO w d cv cl,
        callAt4_a q ws m F s0.2.2 o hC (fr := false) hD hL w d cv cl,
        termAt4_a q ws m F s0.2.2 o hC hD hL w d cv cl⟩)
    (fun _ _ _ _ _ _ h => stepF4_and_true h)

end Equiv.Whole.RelF4LockAt
