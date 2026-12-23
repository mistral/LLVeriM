import Equiv.Whole.GlueF6Step

/-!
# F6's block lock, the walk skeleton

The pieces of F6's block lock that do not depend on the code step lemmas:
`RelF4Lock`'s `atBlock_mid4` and `mid_term4` at F6 (`AtBlockF6`/`MidBlockF6`/`AtTermF6`, any counter
predicate `Tr`). The walk (`blk_walk6`), the call step and the terminator step follow with the code
step lemmas.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (InvF4)
open Equiv.Whole.RelF6 (MemF6 InvF6 AtBlockF6 MidBlockF6)
open Equiv.Whole.GlueF6Step (AtTermF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF6Lock

/-- **A block entry is the middle of the block, F6** (`RelF4.atBlock_mid4` with F5's φs). -/
theorem atBlock_mid6 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hA : AtBlockF6 q μ m o genv w d dead cv cl Tr inv (some x) wild Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv (some x) wild Ad := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hGL, hAd, hPd, hinv,
    hrun, hfuel, hpos, hRt, hAc, hLG, hCG, hT⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, b, vb, sc0', [], vb.blk_code, [], b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    ρ, s, hb, hvb, hcur, hsc, rfl, rfl, by simpa [Equiv.Corr.codeSlots] using hcode,
    by simpa [Equiv.Corr.codeSlots] using hE, fun r _ k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hinv, fun X => ?_, hfuel,
    hpos, by simpa [Equiv.Corr.codeSlots] using hRt, hAc, hLG, hCG, hT⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.TermF5.VRun_phis5 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-- **A block entry is the middle of the block, F6, with the OS state kept** (`atBlock_mid6` at the
same block state `s`). -/
theorem atBlock_mid6Os (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hA : RelF6.AtBlockF6Os q μ m o genv w d dead cv cl Tr inv (some x) wild Ad) :
    RelF6.MidBlockF6Os q μ F m o genv w d dead cv cl Tr inv (some x) wild Ad := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, ρ, s, ⟨b, vb, sc0, vs, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hGL, hAd, hPd, hinv,
    hrun, hfuel, hpos, hRt, hAc, hLG, hCG, hT⟩, hos⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, [], ρ, s, ⟨b, vb, sc0', [], vb.blk_code, b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    hb, hvb, hcur, hsc, rfl, rfl, by simpa [Equiv.Corr.codeSlots] using hcode,
    by simpa [Equiv.Corr.codeSlots] using hE, fun r _ k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hinv, fun X => ?_, hfuel,
    hpos, by simpa [Equiv.Corr.codeSlots] using hRt, hAc, hLG, hCG, hT⟩, hos⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.TermF5.VRun_phis5 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-- **The end of a block's code, F6** (`RelF4.mid_term4` with `MemF6`/`InvF6` and the counter
predicate carried), at any `wild`. -/
theorem mid_term6 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {Tr : Nat → Prop}
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hC : CorrWith ws q m) (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : RelF6.MidBlockF6Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad)
    (hx : x.top.code = []) :
    AtTermF6 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl Tr wild Ad := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, -, -, -, -⟩ := hH
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hLL, hrun, -, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
    exact hW
  refine ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, ?_, fun r hr k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hLL,
    fun X => ?_, hS, fun y hy => ?_, by rw [hcode]; simpa using hRt, hAc, (hLG x rfl).1, (hLG x rfl).2, hCG, hUO x rfl, hos, hT⟩
  · have hctx : cl.fn.endCtx lb = cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [Equiv.Corr.codeSlots] using hE
  · refine (hV r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; rfl
  · cases hy
    exact ⟨hpc, hx, hpt, hpst⟩

/-! ## The reduction of the lock to three step lemmas

`blockLockF6_of_steps` is `RelF4Lock.blockLockF4_of_sim`'s proof at F6, with the three step lemmas
named as hypotheses: one code step (`WalkStep6`, the instruction cases), the call step
(`CallStep6`) and the terminator step (`TermStep6`). Each is stated at a `Reach6` position, so that
`RunHypF6` applies there (`GlueF6Step.runHypF6_not_bad6`). -/

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R ExcusedV6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)

/-- F6's block position at `x`: `MidBlockF6 … wild` (memory lock `MemF6 … wild`) at
the oracle invariant from `x` and `InvF6 … wild`.
At the default `wild := false` it is F6a's (`wild := true` is full F6's, with
`inttoptr` results in the locals; `Mid6.weaken`). `Rq` and `Ad` as in `RelF6.R_F6` (defaults `Rq6`,
`AddrAgreeNoArgv`). -/
abbrev Mid6 (μ : MemMap) (x : VPos) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL)
    (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  RelF6.MidBlockF6Os (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
    (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
    (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad

/-- **An F6a position is an F6 one** (`MidBlockF6.weaken` for the memory lock, `InvF6.weaken` in the
block invariant). -/
theorem Mid6.weaken {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (h : Mid6 p m F genv o μ x w d cv cl false Rq Ad) : Mid6 p m F genv o μ x w d cv cl true Rq Ad :=
  RelF6.MidBlockF6Os.mono (fun _ h => h) (fun _ _ h => RelF6.InvF6.weaken h) (RelF6.MidBlockF6Os.weaken h)

/-- **One code step, F6** (`RelF4Lock.walk_step4` at F6): a head that is not a user call steps to the
next instruction at some `μ' ≥ μ` in F6's machine, or is UB, or is excused (`ExcusedV6`). Both
positions are `Mid6 … wild`; the default `wild := false` is F6a's. -/
def WalkStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
      Equiv.Whole.RelF4.isUCall i = false →
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad)) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (Equiv.Corr.lower p) F x cv Bx

/-- **The call step, F6** (`RelF4.call_step4` at F6): from `Mid6 … wild` to `R_F6R … wild`
(the default `wild := false` is F6a's). -/
def CallStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    ∀ (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none →
      StepF6 F m o (Equiv.Corr.lower p) (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild Rq Ad) μ x cv cl
      wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **The terminator step, F6** (`RelF4.atTerm_step4` at F6): from `AtTermF6 … wild` to
`R_F6R … wild` (the default `wild := false` is F6a's). -/
def TermStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x →
    AtTermF6 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) x cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x) wild Ad →
    StepF6 F m o (Equiv.Corr.lower p) (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild Rq Ad) μ x cv cl
      wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **A stretch of code without user calls, F6** (`RelF4Lock.blk_walk4`), by `WalkStep6`, at any
`wild`. -/
theorem blk_walk6 {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (hW : WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    (hM : Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : Equiv.Whole.RelF4.nUCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad)) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (Equiv.Corr.lower p) F x cv Bx := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : Equiv.Whole.RelF4.isUCall i = false := by
      cases h : Equiv.Whole.RelF4.isUCall i with
      | false => rfl
      | true => simp [Equiv.Whole.RelF4.nUCalls, h] at hnc
    have hpre : Equiv.Whole.RelF4.nUCalls pre = 0 := by
      simpa [Equiv.Whole.RelF4.nUCalls, List.filter_cons, hi] using hnc
    rcases hW hH hS hG hGLog hLib hR hM i (pre ++ rest) (by simpa using hcode) hi with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 (Equiv.Whole.RelF4.globalsInv_mono hμ1 hG) (GlueF4.globalsLogInv_mono hμ1 hGLog)
          (Equiv.Whole.F6Mutations.Reach6.steps hR hx1) hM1 hcode1 hpre with
        ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', Equiv.Whole.F6Mutations.vsteps6_trans hx1 hx', hc'.trans hc1,
          hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, Equiv.Whole.F6Mutations.vsteps6_trans hx1 hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- **`R_F6R` is closed under `StepF6`, given the three step lemmas** (`RelF4Lock.blockLockF4_of_sim`'s
proof at F6): the block entry is its middle (`atBlock_mid6`), the call-free stretch is walked
(`blk_walk6`), then the first user call (`CallStep6`) or the terminator (`mid_term6`, `TermStep6`).
The glue takes the three as the named premise `GlueF6.StepParts6` (`GlueF6.blockLockF6_of_parts`).
At any `wild`: the three steps and `R_F6R` at the same `wild`; likewise at any request map `Rq`,
address agreement `Ad` and excuse predicate `Bx`. -/
theorem blockLockF6_of_steps {wild : Bool} {Rq : VPos → List Req6}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hW : WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hCall : CallStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hT : TermStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    ∀ μ x cv cl, R_F6R p ws m F genv o μ x cv cl wild Rq Ad →
      StepF6 F m o (Equiv.Corr.lower p) (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild Rq Ad)
        μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  rintro μ x cv cl ⟨⟨hS, d, w, hH, hG, hGLog, hLib, hA⟩, hR⟩
  have hM : Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) := by
    rcases hA with hA | hM
    · exact atBlock_mid6Os _ ws m F genv o hH hA
    · exact hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none ∧ Equiv.Whole.RelF4.nUCalls pre = 0
  · obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hni, hnc⟩ := hc
    rcases blk_walk6 p ws m F genv o hW hH hS hG hGLog hLib hR hM pre _ hcode hnc with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact Equiv.Whole.GlueF6Step.stepF6_pre hxx hcx hlx hμ
        (hCall hH hS' (Equiv.Whole.RelF4.globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib
          (Equiv.Whole.F6Mutations.Reach6.steps hR hxx) hM' id dt fe args anns obs md rest' hcode' hni)
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)
  · rcases blk_walk6 p ws m F genv o hW hH hS hG hGLog hLib hR hM x.top.code [] (by simp)
        (Equiv.Whole.RelF4.nUCalls_eq_zero_of_noCall _ hc) with
      ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
    · exact Equiv.Whole.GlueF6Step.stepF6_pre hxx hcx hlx hμ
        (hT hH (Equiv.Whole.RelF4.globalsInv_mono hμ hG) (GlueF4.globalsLogInv_mono hμ hGLog) hLib
          (Equiv.Whole.F6Mutations.Reach6.steps hR hxx) (mid_term6 hC hH hS' hM' hcode'))
    · exact .inl (.inr (.inl hub))
    · exact .inr (.inl hex)

end Steps

end Equiv.Whole.RelF6Lock
