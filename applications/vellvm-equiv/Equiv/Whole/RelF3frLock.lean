import Equiv.Whole.RelF3
import Equiv.Whole.RelF3Lock
import Equiv.Whole.GlueF3fr
import Equiv.Sim.CodeCallFr
import Equiv.Sim.FreezeF2
import Equiv.Corr.FragmentAggSig

/-!
# The block lock `blockLockF3fr_of_sim`

`RelF3fr.blockLockF3fr_of_sim` closes `RelF3.R_F3` (at `Orc.zero`) under `GlueF3fr.StepF3Fr`. This
file is its case split, as `RelF3Lock` does for `blockLockF3_of_sim`:
(a) a block entry is its middle (`atBlock_mid3_fr`), (b) a call-free stretch of code to the
terminator (`blk_prefix3_fr`, by the walk `blk_walk3_fr`), (c)+(d) a stretch ending in a call
(`blk_call3_fr`), (e) the terminator (`atTerm_step3_fr`).

**What changes from F3.** The relation is unchanged: `R_F3` holds only at block entries and at a
resume after a call, where the segment starts afresh (`jumpV`, `entryV`, the caller's `kV`), so no
`freeze` lies between the segment's start and the relation's position, and `R_F3`'s `SegAt` and
`MidBlockF3` keep their runners with call handler `mcfg_ctx F`. Inside a block, the walk crosses
`freeze`s, after which Vellvm's segment reaches the current state only under runners with the draw
law (`InstrFr.DrawLaw`; under any other runner the `Draw` may be answered otherwise). So the walk's
intermediate states are `MidBlockF3Fr`/`AtTermF3Fr` (`MidBlockF3`/`AtTermF3` with `F1fr.Good`
runners and `SegAtFr`), and its positions move by `VStepsFr` (`RunHypF3fr`). `midBlock_fr` and
`segAt_fr` enter the walk from `R_F3`.

**The new case** is `freeze` in `walk_step3_fr`: the operand by `InstrF2.opd_sim2`, the pair by
`FreezeF2.frz_rel`/`freezeVal_zero` (LLVM2Lean at `Orc.zero`) and Vellvm's run by `FreezeF2.VRun_freeze2` (draw
law `hr.2`); the value is pointer-free (`ptrFree_of_tyD2`); one `VStepFr.instr`
(`RunsToFr`, the log unchanged: `logAfter`'s non-`alloca` case). The other instructions are F3's
(`InstrF3.instr_sim3`), read for `Good` runners (a `Good` runner has call handler `mcfg_ctx F`).

**Status.** `atTerm_step3_fr` is proved: `atTerm_step3_fr'` and `atTerm_ret3_fr` copy
`RelF3Lock.atTerm_step3`/`atTerm_ret3` with `Good` runners, `defOkD3 true` and `VStepFr.jump` (the
terminator is F3's). `blk_call3_fr` is proved: `call_step3_fr` copies
`RelF3Lock.call_step3` with `Good` runners, `InF3frD`/`InF3frL` and `VStepFr` (no intrinsic premise
on `VStepFr.call`), and needs `StepF3FrG`'s `AlignInv` at the resume.
`walk_step3_fr` is proved, its `freeze` case included, using
`RelF3.framesF3_step3`. The walk's induction `blk_walk3_fr`, `mid_term3_fr`,
`blk_prefix3_fr`, `stepF3Fr_pre`, `atBlock_mid3_fr` and the assembly `blockLockF3fr_of_sim'` are
proved from them.
-/

namespace Equiv.Whole.RelF3frLock

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock codeSlots CodeRel InF3frD InF3frL)
open Equiv.Ops (MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF3fr (StepF3Fr StepF3FrG)
open Equiv.Whole.RunHypF3 (VPos SegAt LogExt)
open Equiv.Whole.RunHypF3fr (VStepFr VStepsFr VStepsFrN SegAtFr ExcusedVGFr segAt_fr)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Whole.RelF1 (HeadF1 FramesV nCalls)
open Equiv.Whole.RelF3 (R_F3 AtBlockF3 MidBlockF3 InvF3 LiveF3 FramesF3 PosAt logMatch_popFrame
  stackLogged_popFrame vpop_memAfter liveF3_jump)
open Equiv.Sim.AtomF3 (phiVals3)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The walk's states, over `Good` runners -/

/-- **In a block, F3fr**: `RelF3.MidBlockF3` with Vellvm's segment fact for `F1fr.Good` runners
(the walk's state after a `freeze`, module docstring). -/
def MidBlockF3Fr (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL)
    (inv : Env → Mem → Prop) (x? : Option VPos) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    CodeRel m (sc0 ++ codeSlots pre) rest isr ∧
    EnvRel μ.ι (sc0 ++ codeSlots pre)
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    FramesV genv cv.s0 st ∧ FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m X cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    nCalls rest ≤ cl.fuel ∧ PosAt x? vb.blk_id rest vb.blk_term st

theorem midBlock_fr {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {x? : Option VPos}
    (h : MidBlockF3 μ F m o genv w d cv cl inv x?) : MidBlockF3Fr μ F m o genv w d cv cl inv x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, hV, h9⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8,
    fun r hr k => hV r hr.1 k, h9⟩

/-- **At the terminator, F3fr**: rel-prefix's `RelF3.AtTermF3` with `F1fr.Good` runners and
`SegAtFr`. -/
def AtTermF3Fr (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel μ.ι (sc0 ++ codeSlots vb.blk_code) (cl.fn.endCtx lb) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    FramesV genv cv.s0 st ∧ FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ InvF3 μ (Equiv.Corr.argvOf d) x cl ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ b.term)).run o s) ∧
    SegAtFr F cv x ∧ PosAt (some x) vb.blk_id [] vb.blk_term st

/-- The walk's UB outcome, F3fr: UB on both sides, Vellvm's for `Good` runners (`StepF3FrG`'s
alternative 2). -/
def UbFr (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))

/-! ## Moving a step back along the walk -/

/-- **A step from a later position of the same frame is a step from `x`**, F3fr (rel-prefix's
`stepF3_pre` over `VStepsFr`). -/
theorem stepF3Fr_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap} {x x' : VPos} {cv : SegV}
    {cl : SegL} (hxx : Equiv.Whole.RunHypF3fr.VStepsFrN q F x x') (hc : x'.callers = x.callers)
    (hlx : LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF3Fr q F m o R μ' x' cv cl) : StepF3Fr q F m o R μ x cv cl := by
  rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF, y, hy, hyc,
      hcode, hruns, hly, hLM, hSLy, hAIy, hLK⟩ |
    hub |
    ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
    ⟨y, hy, hs, hb⟩
  · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF, y,
      hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSLy, hAIy, hLK⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
      hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
  · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
      hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
      fun μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
          obtain ⟨x2, hx2, hcx2, hr⟩ := hres μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
            h13 h14 h15 h16 h17 h18 h19 h20
          exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))

/-! ## (a) A block entry -/

/-- **(a) A block entry is the middle of the block with nothing before, F3fr** (rel-prefix's
`RelF3.atBlock_mid3`, read for `Good` runners by `midBlock_fr`). -/
theorem atBlock_mid3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtBlockF3 μ m o genv w d cv cl inv (some x)) :
    MidBlockF3 μ F m o genv w d cv cl inv (some x) := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hinv,
    hrun, hfuel, hpos⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, b, vb, sc0', [], vb.blk_code, [], b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    ρ, s, hb, hvb, hcur, hsc, rfl, rfl, by simpa [codeSlots] using hcode, by simpa [codeSlots] using hE,
    fun r _ k => ?_, ?_, hFL, hMF, hinv, fun X => ?_, hfuel, hpos⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.AtomF3.VRun_phis3 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-! ## (b) The walk over call-free code -/

/-! ### The walk's side conditions at `fr = true` (`WalkSideF3`'s W1/W4/W6 over `InF3frD`) -/

theorem instrOk_walk3_fr {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3frD q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall ((id, ins), md) = false) :
    ∃ ha, Equiv.Corr.instrOkD3 true [] ha (id, ins) = true := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hok := Equiv.Corr.defOkD3_of_f3frD hD hdm
  simp only [Equiv.Corr.defOkD3, Bool.and_eq_true, List.all_eq_true] at hok
  have hbk := hok.2 vb hbm
  simp only [Equiv.Corr.blockOkD3, Bool.and_eq_true, List.all_eq_true] at hbk
  have hin := (hbk.1.2 _ him).1
  have hc : Equiv.Whole.RelF1.isCallD ins = false := by
    cases ins <;> simp_all [Equiv.Whole.RelF1.isCallD, Equiv.Whole.RunHypF3.isCall]
  exact ⟨_, (Equiv.Whole.WalkSideF3.instrOkD3_defs hc).symm.trans hin⟩

theorem argvFree_walk3_fr {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3frD q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.instrMentionsD y ins = false := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  intro y hy
  exact Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy hbm him

theorem opdPtrOk_walk3_fr {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3frD q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hp := Equiv.Corr.ptrConstOkD_of_f3frD hD hdm
  simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
  exact fun y hy => (hp vb hbm).1.2 _ him y hy

/-- F3fr's operations are F3's or a `freeze` (`FreezeF2.opOkD2_fr` for `opOkD3`). -/
theorem opOkD3_fr {e : exp dtyp} (h : Equiv.Corr.opOkD3 true e = true) :
    Equiv.Corr.opOkD3 false e = true ∨ ∃ dt a, e = OP_Freeze (dt, a) := by
  rcases Bool.or_eq_true_iff.1 h with h1 | h1
  · rcases Equiv.Sim.InstrFr.opOkD_fr h1 with h2 | h2
    · exact .inl (by simp [Equiv.Corr.opOkD3, h2])
    · exact .inr h2
  · by_cases hf : ∃ dt a, e = OP_Freeze (dt, a)
    · exact .inr hf
    · left; unfold Equiv.Corr.opOkD3; rw [Bool.or_eq_true_iff]; right
      revert h1; split <;> simp_all
      all_goals first | exact absurd rfl (hf _ _) | exact fun _ _ _ _ h _ => h

/-- F3fr's non-call instructions are F3's or `%y = freeze dt a`. -/
theorem instrOkD3_fr {ha : Bool} {id : instr_id} {ins : instr dtyp}
    (h : Equiv.Corr.instrOkD3 true [] ha (id, ins) = true) :
    Equiv.Corr.instrOkD3 false [] ha (id, ins) = true ∨
      ∃ y dt a, id = IId y ∧ ins = INSTR_Op (OP_Freeze (dt, a)) := by
  cases id with
  | IId y =>
    cases ins with
    | INSTR_Op e =>
      rcases opOkD3_fr (by simpa [Equiv.Corr.instrOkD3] using h) with h' | ⟨dt, a, rfl⟩
      · exact .inl (by simpa [Equiv.Corr.instrOkD3] using h')
      · exact .inr ⟨y, dt, a, rfl, rfl⟩
    | _ => exact .inl (by simp_all [Equiv.Corr.instrOkD3])
  | IVoid n =>
    left; cases ins <;> simp_all [Equiv.Corr.instrOkD3]

/-- A segment at `x` is at the position after `x`'s head instruction, under `Good` runners
(`RelF3.prefix_pos3`'s second part over `SegAtFr`). -/
theorem segAtFr_next {F : Equiv.Whole.RunHypF3.FTab} {cv : SegV} {x : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {st' : FusedS}
    {log' : N → Option Equiv.Whole.RunHypF3.LogE}
    (hc : x.top.code = i :: c)
    (hrun : Equiv.Whole.RunHypF3fr.RunsToFr F (denote_instr i x.top.va) x.st () st')
    (hS : SegAtFr F cv x) : SegAtFr F cv (Equiv.Whole.RelF3.nextPos x c st' log') := by
  obtain ⟨hb, hva, hseg⟩ := hS
  refine ⟨hb, hva, ?_⟩
  intro T O r hr k
  have h1 := hseg r hr k
  rw [hc, denote_code_cons] at h1
  simp only [bind_bind] at h1
  have h2 := hrun r hr (fun _ => ITree.bind (ITree.bind (denote_code c x.top.va)
    (fun _ => denote_terminator x.top.term)) k)
  exact TauTo.trans h1 (by simpa [Equiv.Whole.RelF3.nextPos, bind_bind] using h2)

mutual
/-- An F2 type (`tyD2`, `freeze`'s operand type in F3fr) is pointer-free. -/
theorem ptrFree_of_tyD2 : (t : dtyp) → Equiv.Corr.tyD2 t = true → Equiv.Corr.ptrFreeD t = true
  | .DTYPE_Base (.DTYPE_I _), _ => rfl
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false _ t, h => by
    simp only [Equiv.Corr.tyD2, Equiv.Corr.ptrFreeD] at h ⊢; exact ptrFree_of_tyD2 t h
  | .DTYPE_Struct false ts, h => by
    simp only [Equiv.Corr.tyD2, Equiv.Corr.ptrFreeD] at h ⊢; exact ptrFreeL_of_tyD2L ts h
  | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP _), h | .DTYPE_Base .DTYPE_Label, h | .DTYPE_Base .DTYPE_Token, h
  | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Base (.DTYPE_B _), h
  | .DTYPE_Struct true _, h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h
  | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by simp [Equiv.Corr.tyD2] at h
theorem ptrFreeL_of_tyD2L : (ts : List dtyp) → Equiv.Corr.tyD2L ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Corr.tyD2L, Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at h ⊢
    exact ⟨ptrFree_of_tyD2 t h.1, ptrFreeL_of_tyD2L ts h.2⟩
end

open Equiv.Whole.RelF3 in
/-- **One non-call instruction of the walk, F3fr** (rel-prefix's `RelF3Lock.walk_step3` over
`VStepFr`/`Good` runners). Two cases:
* `freeze` (new): `InstrF2.opd_sim2`, `FreezeF2.frz_rel`/`freezeVal_zero` at `Orc.zero`
  (LLVM2Lean's state `bump s .int`, which `FramesF3`/`MemF3` do not read) and `FreezeF2.VRun_freeze2` (draw
  law `hr.2`); the frozen value is pointer-free (`ptrFree_of_tyD2`, `noPtr_of_valRel`), so
  `LocalsLive`/`ArgvOnly` hold; one `VStepFr.instr`, the log unchanged;
* every other instruction: F3's code step (`InstrF3.instr_sim3`), whose Vellvm side holds for
  runners with call handler `mcfg_ctx F` and so for `Good` runners. -/
theorem walk_step3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF3Fr μ' F m Orc.zero genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hinv, hrunL, hfuel, hpos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  -- the premises of `InstrF3.instr_sim3` at the head instruction
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK⟩ := hinv
  have hLL3 : Equiv.Sim.InstrF3.LocalsLive μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.LiveBridgeF3.instrLive_of_relLive hLive; rwa [hst] at this
  -- (W1) `instrOkD3` at the head instruction, from `InF3D q` (the definition `d` of `hH`)
  obtain ⟨ha, hFfr⟩ := instrOk_walk3_fr hD hH hvb hcodeV hnc
  rcases instrOkD3_fr hFfr with hF | ⟨y0, dt0, a0, rfl, rfl⟩
  rotate_left
  · -- `%y0 = freeze dt0 a0` (new in F3fr): LLVM2Lean's `freezeVal` at `Orc.zero` (only the ticks
    -- move), Vellvm's `VRun_freeze2` under the draw law; memory and log unchanged (`μ' = μ`)
    have hN : (((sc0 ++ codeSlots pre) ++ [Equiv.Corr.slotOf (IId y0)]).filterMap _root_.id).Nodup :=
      Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hx : y0 ∉ (sc0 ++ codeSlots pre).filterMap _root_.id := by
      rw [List.filterMap_append] at hN
      exact fun hm => (List.nodup_append.1 hN).2.2 y0 hm y0 (by simp [Equiv.Corr.slotOf]) rfl
    have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hP := opdPtrOk_walk3_fr hD hH hvb hcodeV
    have hF2 : Equiv.Corr.tyD2 dt0 = true ∧ Equiv.Corr.atomD2 a0 = true := by
      simp only [Equiv.Corr.instrOkD3, Equiv.Corr.opOkD3, Equiv.Corr.opOkD, Equiv.Corr.intAtomD,
        Bool.true_and, Bool.and_eq_true, Bool.or_eq_true] at hFfr
      rcases hFfr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Equiv.Corr.tyD2_of_intTyD h1, Equiv.Corr.atomD2_of_atomD h2⟩
      · exact ⟨h1, Equiv.Sim.InstrF3.atomD2_of_opd3 h2
          (hP _ (by simp [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD])) (ptrFree_of_tyD2 _ h1)⟩
    obtain ⟨hty, ha2⟩ := hF2
    cases hI with
    | @op _ e _ _ hER =>
    cases hER with
    | @freeze _ _ ty a' ht ho =>
    obtain ⟨hops, -⟩ := Inst.wf_ok hw
    have hc := hops (a', ty) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨dv, w0, hv, he, hr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE ho ha2 hty ht hc
    obtain ⟨rv, hz, hrel⟩ := Equiv.Sim.FreezeF2.frz_rel hr hty
    obtain ⟨tk0, hrunL0⟩ := Equiv.Sim.FreezeF2.freezeVal_zero w0 s
    have hstepL : ∀ X, (blockStep (instsB {} m X cl.f cl.fn lb b.term ρ (.freeze ty a' :: isr'))).run
        Orc.zero s = (blockStep (instsB {} m X cl.f cl.fn lb b.term
          (ρ.push (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1) isr')).run Orc.zero (s.setTicks tk0) := by
      intro X
      obtain ⟨sl, hst'⟩ := stepI_op (cfg := {}) (call := X) (f := cl.f) (fn := cl.fn)
        (Equiv.Corr.ExpInstRel.freeze (m := m) (sc := sc0 ++ codeSlots pre) ht ho) lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr')
      have hex : (Inst.exec ρ (.freeze ty a') [] ({} : SemCfg).fp sl m.target : M Val) =
          LLVM2Lean.IR.freezeVal w0 := by
        simp only [LLVM2Lean.IR.Inst.exec, he, pure_bind]
      simp only [instsB, hst', LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [hex, FVM.SemM.run_bind_ok hrunL0]
      simp
    let i : Equiv.Whole.RunHypF3.VInstrT := ((IId y0, INSTR_Op (OP_Freeze (dt0, a0))), md)
    let st' : FusedS := withLocals st (Maps.add y0 rv (locals st))
    have hrun : Equiv.Whole.RunHypF3fr.RunsToFr F (denote_instr i x.top.va) x.st () st' := by
      intro T O r hr k
      rw [hst]
      exact Equiv.Sim.FreezeF2.VRun_freeze2 r hr.2 y0 dt0 a0 md x.top.va k st hv hz
    have hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log x.log := rfl
    have hVS : Equiv.Whole.RunHypF3fr.VStepsFrN q F x (nextPos x c st' x.log) :=
      .step ⟨VStepFr.instr x.top i c x.callers x.st st' x.log x.log hcode rfl hrun hlog,
        Equiv.Whole.RunHypF3.callPin_of_not_call fun i' c' hc' => by
          rw [hcode] at hc'; cases hc'; rfl⟩ (.refl _)
    have hnp := Equiv.Sim.InstrF3.noPtr_of_valRel (hrel 0) ht
      (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht (ptrFree_of_tyD2 _ hty))
    have hLx : x.top.va = cv.va := hS.2.1.symm
    obtain ⟨hpc, -, hpt, -⟩ := hpos x rfl
    refine Or.inl ⟨μ, nextPos x c st' x.log, Equiv.Bridge.MemMap.Le.refl μ, hVS, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, rfl, segAtFr_next hcode hrun hS, ?_⟩
    refine ⟨lb, b, vb, sc0, pre ++ [i], c, isp ++ [.freeze ty a'], isr', st',
      ρ.push (w0.freezeWith Equiv.Sim.FreezeF2.zc 0).1, s.setTicks tk0, hb, hvb, hcur, hsc,
      by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, hFV, hFL, hMF, ?_, ?_, ?_, ?_⟩
    · simpa [codeSlots, List.append_assoc] using hCR'
    · have hE' := EnvRel.push hE hx ht (hrel 0)
      simpa [codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st',
        Equiv.Corr.slotOf, Inst.resultTy] using hE'
    · intro T O r hr k
      have h := (segAtFr_next (log' := x.log) hcode hrun hS).2.2 r hr k
      simpa [nextPos, hLx, hpt] using h
    · obtain ⟨⟨h0, h4, h1, hLM⟩, hSL, hAO, hPG, hAI⟩ := hLive
      have hl : ∀ j v, Maps.lookup j (locals st') = some v →
          (j = y0 ∧ v = rv) ∨ (j ≠ y0 ∧ Maps.lookup j (locals x.st) = some v) := by
        intro j v hv'
        simp only [st', locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hv'
        by_cases hj : y0 = j
        · subst hj; simp at hv'; exact .inl ⟨rfl, hv'.symm⟩
        · simp only [hj, ite_false] at hv'; rw [hst]; exact .inr ⟨Ne.symm hj, hv'⟩
      have hnoA : ∀ aid, aid ∉ Equiv.Whole.RelF3.dvAids rv := fun aid ha' => by
        obtain ⟨a, hpa⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha'
        exact hnp.1 _ hpa
      refine ⟨⟨⟨fun j v hv' p hp => ?_, fun u hu => ?_, fun j v hv' aid ha' => ?_, hLM⟩,
        hSL, fun j v hv' hej aid ha' => ?_, hPG, hAI⟩, hSK, hFK⟩
      · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
        · exact (hnp.1 _ (Equiv.Whole.RelF3.ptrIn_of_mem_dvPtrs hp)).elim
        · exact h0 j v hv'' p hp
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact h4 u hu
        · exact hnp.2
      · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
        · exact (hnoA aid ha').elim
        · exact h1 j v hv'' aid ha'
      · rcases hl j v hv' with ⟨-, rfl⟩ | ⟨-, hv''⟩
        · exact (hnoA aid ha').elim
        · exact hAO j v hv'' hej aid ha'
    · intro X; rw [hrunL X]; exact hstepL X
    · refine Nat.le_trans ?_ hfuel
      simp only [nCalls, List.filter_cons]
      split <;> simp
    · intro y hy; cases hy
      exact ⟨hpc, rfl, hpt, rfl⟩
  -- (W2) the scope's slots are distinct after `id` (SSA, `FuncRel`'s scope witness)
  have hN : (((sc0 ++ codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  -- (W3) LLVM2Lean's well-formedness of the head instruction (`Func.wf`'s block clause)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  -- (W4) the instruction does not mention `argv` (`ArgvOnly`'s fragment clause)
  have hxa : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.instrMentionsD y ins = false :=
    argvFree_walk3_fr hD hH hvb hcodeV
  -- (W5) LLVM2Lean's `accessFree`, Vellvm's frame stack is a `Snoc`, LLVM2Lean's frames nonempty
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  -- (W6) the operands' pointer types are F3's
  have hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true :=
    opdPtrOk_walk3_fr hD hH hvb hcodeV
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hsim := Equiv.Sim.InstrF3.instr_sim3 (cfg := {}) cl.f cl.fn lb Orc.zero ha rfl hE hI hF hN hw hLL3
    hxa hMF3 hA hVf hfr hP
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · -- ok: one `VStep.instr` (`prefix_pos3`), then `MidBlockF3` at `pre ++ [i]`
    obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL'⟩ := hok
    let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
    let st' : FusedS := withLocals (σ', st.2) l'
    have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
      intro T O r _ k
      have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst])
      rw [hst] at h ⊢
      simpa [denote_code_cons, bind_bind, i, st'] using h
    have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
        Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
      intro y t anns h
      simp only [i, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
        anns.all Equiv.Corr.allocaAnnD = true := by
      intro y t anns h
      simp only [i, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      exact hF.2
    obtain ⟨log', hlog⟩ := logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
    obtain ⟨hVS, hSeg, hPos⟩ := prefix_pos3 q F x i c st' log' hcode hnc hrun hlog
    have hMFx : Equiv.Ops.MemF3 μ x.st.1 s.mem := by rw [hst]; exact hMF
    have hmeta : MetaKept s.mem s'.mem := MetaKept.of_codeKeep hK hLF.1
    -- (W7a) the step keeps `argv` (a parameter, so not `id`: SSA)
    have hex : ∀ y, Equiv.Corr.argvOf d = some y →
        Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
      intro y hy
      obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
      obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
      rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
      have hargs : ∃ a0, d.df_args = [a0, y] := by
        unfold Equiv.Corr.argvOf at hy
        split at hy
        · split at hy
          · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
          · cases hy
        · cases hy
      obtain ⟨a0, hargs⟩ := hargs
      obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
      rw [hvb] at hvb'; cases hvb'
      obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
        (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
      rw [hsc] at hsc'
      have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
      subst hsc0
      have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
      have hy' : some y ∉ codeSlots [i] := by
        intro hm
        rw [hcodeV] at hNd
        simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
        have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
          simp only [List.map_cons, List.filterMap_cons]
          simp only [List.map_nil, List.mem_singleton] at hm
          rw [← hm]; simp
        have hy0 : y ∈ sc0'.filterMap _root_.id :=
          List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
        have := (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
        exact this
      rw [hst]; exact hK.1 y hy'
    obtain ⟨hLM', hLL'', hSL'⟩ := logMatch_step3 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
      (Equiv.Corr.argvOf d) hle hnc hrun hlog hMFx hLive.2.1 hcnt hex hLive.1 hLL' hnew hmeta
    have hAI' := alignInv_step3 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew hmeta
      hLive.2.2.2.2
    have hLx : x.top.va = cv.va := hS.2.1.symm
    obtain ⟨hpc, -, hpt, -⟩ := hpos x rfl
    refine Or.inl ⟨μ', nextPos x c st' log', hle, Equiv.Whole.RunHypF3fr.vstepsN_fr hVS, rfl,
      logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog, rfl,
      segAtFr_next hcode (Equiv.Whole.RunHypF3fr.runsTo_fr hrun) hS, ?_⟩
    refine ⟨lb, b, vb, sc0, pre ++ [i], c, isp ++ [iL], isr', st', ρ', s', hb, hvb, hcur, hsc,
      by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
      ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
        hMF'.padG⟩, ?_, ?_, ?_, ?_⟩
    · simpa [codeSlots, List.append_assoc] using hCR'
    · simpa [codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st'] using hE'
    · intro T O r hr k
      have h := (segAtFr_next (log' := log') hcode (Equiv.Whole.RunHypF3fr.runsTo_fr hrun) hS).2.2 r hr k
      simpa [nextPos, hLx, hpt] using h
    · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
      obtain ⟨f', hf'⟩ := hVF _ _ hf0
      exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
        by simpa [st', withLocals, globals] using h2, h3⟩
    · -- `RelF3.framesF3_step3`, as in F3's `walk_step3`
      have hcI : ∀ c, iL ≠ .call c := by
        intro c hc'; subst hc'
        cases hI with
        | call => simp [Equiv.Whole.RunHypF3.isCall] at hnc
        | op hx => cases hx
      exact RelF3.framesF3_step3 hFL hLF hH.1 hb (by rw [hins]; simp) hcI hrunL'
    · refine ⟨⟨hLL'', hSL', ?_, hMF'.padG, hAI'⟩, (keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).1,
        (keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).2⟩
      intro j v hv hej aid ha ⟨b', r, k', hb', hk', hg⟩
      obtain ⟨b0, base, k, hb0, hk, hs, -⟩ :=
        Equiv.Whole.LiveBridgeF3.live_of_aid hLL' (by simpa [nextPos, st'] using hv) hej ha
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; cases hg
    · intro X; rw [hrunL X]; exact hrunL' X b.term isr'
    · -- `i` is not a call
      refine Nat.le_trans ?_ hfuel
      simp only [nCalls, List.filter_cons]
      split <;> simp
    · intro y hy; cases hy
      have := hPos _ rfl
      rwa [hpc, hpt] at this
  · -- UB on both sides: compose the segment's `TauTo` with the instruction's (W8)
    refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub X b.term isr'
  · -- excused: `pre1 = []` (one instruction), so `vi` is the head; `excusedI3_excusedV`
    have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    -- (W9) an excuse at the head is read at the input state (`CodeSim3`'s pin), then
    -- `RelF3Excused.excusedI3_excusedV` at `x`
    obtain ⟨hpex, hpin⟩ := hex
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hpin rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hLL3 hpex
    obtain ⟨hLLx, -, -, -, hkpos, hlpos, hLA⟩ := hLive
    exact ⟨x, .refl x, hS, Equiv.Whole.RelF3Excused.excusedI3_bad hcx hF hMF3 hLLx hLL3 hxa hkpos hlpos
      hLA hpex⟩

/-- `walk_step3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem walk_step3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAtFr F cv x' ∧
      MidBlockF3Fr μ' F m Orc.zero genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv :=
  walk_step3_fr_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hS hM i c hcode hnc

/-- **The walk over a call-free stretch, F3fr** (rel-prefix's `blk_walk3`): by induction on `pre`
with `walk_step3_fr`. -/
theorem blk_walk3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAtFr F cv x' ∧
      MidBlockF3Fr μ' F m Orc.zero genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : Equiv.Whole.RunHypF3.isCall i = false := by
      obtain ⟨⟨id, ins⟩, md⟩ := i
      cases ins <;> simp_all [nCalls, Equiv.Whole.RelF1.isCallD, Equiv.Whole.RunHypF3.isCall]
    have hpre : nCalls pre = 0 := by
      have := ((List.sublist_cons_self i pre).filter (fun p => Equiv.Whole.RelF1.isCallD p.1.2)).length_le
      unfold nCalls at hnc ⊢; omega
    rcases walk_step3_fr_a q ws m F genv hC hD hL hH hS hM i (pre ++ rest) (by simpa using hcode) hi with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 hM1 hcode1 hpre with ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- `blk_walk3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem blk_walk3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAtFr F cv x' ∧
      MidBlockF3Fr μ' F m Orc.zero genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv :=
  blk_walk3_fr_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hS hM pre rest hcode hnc

/-- A code with no first call has no call (rel-prefix's `RelF3Lock.nCalls_eq_zero_of_noCall`). -/
theorem nCalls_eq_zero_of_noCall (c : code dtyp)
    (h : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    nCalls c = 0 := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨⟨id, ins⟩, md⟩ := p
    cases ins with
    | INSTR_Call fn args anns obs =>
      obtain ⟨dt, fe⟩ := fn
      exact absurd ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl⟩ h
    | _ =>
      have ih' := ih (fun ⟨pre, rest', id', dt, fe, args, anns, obs, md', hc, hn⟩ =>
        h ⟨((id, _), md) :: pre, rest', id', dt, fe, args, anns, obs, md', by rw [hc]; rfl,
          by simpa [nCalls, Equiv.Whole.RelF1.isCallD] using hn⟩)
      simpa [nCalls, Equiv.Whole.RelF1.isCallD] using ih'

/-- **The end of a block's code, F3fr** (rel-prefix's `mid_term3`). -/
theorem mid_term3_fr {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (_hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hx : x.top.code = []) :
    AtTermF3Fr μ F m o genv w d x cv cl := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hMF, hLL, hrun, -, hpos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  refine ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, ?_, fun r hr k => ?_, ?_, hFL, hMF, hLL,
    fun X => ?_, hS, fun y hy => ?_⟩
  · have hctx : cl.fn.endCtx lb = cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [codeSlots] using hE
  · refine (hV r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; rfl
  · cases hy
    exact ⟨hpc, hx, hpt, hpst⟩

/-- **(b) A call-free stretch of code, F3fr** (rel-prefix's `blk_prefix3`): to the terminator at a
later position of the same frame, or UB, or an excused instruction on the way. -/
theorem blk_prefix3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hnc : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ AtTermF3Fr μ' F m Orc.zero genv w d x' cv cl) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv := by
  rcases blk_walk3_fr_a q ws m F genv hC hD hL hH hS hM x.top.code [] (by simp)
      (nCalls_eq_zero_of_noCall _ hnc) with
    ⟨μ', x', hμ, hxx, hcx, hlx, hcode, hS', hM'⟩ | hub | hex
  · exact .inl ⟨μ', x', hμ, hxx, hcx, hlx, mid_term3_fr hH hS' hM' hcode⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr hex)

/-- `blk_prefix3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem blk_prefix3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hnc : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ VStepsFrN q F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ AtTermF3Fr μ' F m Orc.zero genv w d x' cv cl) ∨
    UbFr F cv cl ∨ ExcusedVGFr (VStepsFrN q F) F x cv :=
  blk_prefix3_fr_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hS hM hnc

/-! ## (e) The terminator, (c)+(d) a call -/

/-- **`ret`, F3fr** (copy of `RelF3Lock.atTerm_ret3` over `Good` runners) (`RelF1.atTerm_ret` with `FramesF3`, `MemF3` and `InvF3`): a block that returns
`w` on LLVM2Lean's side and `v` on Vellvm's makes `StepF3G`'s alternative 1 at `μ' = μ`, with the
returning position `y = x` (the run machine is at the `ret`). -/
theorem atTerm_ret3_fr {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF3 m cl.f cl.s0 s) (hMF : Equiv.Ops.MemF3 μ st.1 s.mem)
    (hInv : InvF3 μ ex x cl ρ s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s) :
    StepF3Fr q F m o R μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  -- the pop keeps the fast path: `leaveU` only sets the memory, drops the top activation
  have hAF' : s'.accessFree = true := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr
      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    have hs' := (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
    rw [← hs']
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hAF ⊢
    refine ⟨hAF.1, ⟨hAF.2.1.1, fun a ha =>
      hAF.2.1.2 a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩, ?_⟩
    have he := hAF.2.2
    simp only [Bool.or_eq_true, List.all_eq_true] at he ⊢
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr fun a ha => he a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2 hfr hp, trivial, hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, logMatch_popFrame hInv.1.1.2.2.2 hp,
    stackLogged_popFrame hInv.1.2.1 hp, RelF3.alignInv_popFrame hInv.1.2.2.2.2 hp, trivial⟩
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Ops.MemF3.pop hMF hp (vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp

/-- (F3fr copy of `RelF3Lock.atTerm_step3`: `Good` runners, `defOkD3 true`, `VStepFr.jump`.)
 **(e) At the terminator, F3** (`RelF2.atTerm_step2`): `ret` (alternative 1, `μ' = μ`, with
`FramesF3`'s pop), a jump (alternative 3, `VStep.jump`, `R_F3` at the target's entry), or UB. -/
theorem atTerm_step3_fr'_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3Fr μ F m o genv w d x cv cl) :
    StepF3Fr q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH0 := hH
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hInv, hrun, hS,
    hpos⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hdef' : Equiv.Corr.defOkD3 true (Equiv.Corr.defNamesD q) d = true := by
    have h := hD
    unfold InF3frD Equiv.Corr.f3frD? at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.2 d hdm
  simp only [Equiv.Corr.defOkD3, Bool.and_eq_true] at hdef'
  have hblk := List.all_eq_true.1 hdef'.2
  have hok := hblk vb hmem
  have hokt : Equiv.Corr.termOkD3 vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD3, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD3 p.1.2) = true := by
    intro v hv
    have h := Equiv.Corr.phis_of_blockOk3 (hblk v hv)
    rw [List.all_eq_true] at h ⊢
    intro x hx; exact h x hx
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hdef'.1.1.1.1)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hdef'.1.1.1.2
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hdef'.1.1.2)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  rcases Equiv.Sim.TermF3.term_sim_edge3 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) hE hterm hokt hφall hra hfacts.term o s
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge⟩
  · -- ret
    refine atTerm_ret3_fr hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl)) ?_ hpcode ⟨hFV.1, hFV.2.1, hFV.2.2⟩ hFL hMF
      hInv (fun X => (hLX X).trans hL')
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret3_fr hTy (hvoid ▸ TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode ⟨hFV.1, hFV.2.1, hFV.2.2⟩ hFL hMF hInv
      (fun X => by rw [hrun X, ht]; rfl)
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩)
  · -- jump (alternative 3): `VStep.jump`, `R_F3` at the target's entry with the same `μ`
    obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : vblockOf w d jj.target = some vbt := by simp [vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
    have hEj := hEnv hpp hnd
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.AtomF3.phiVals3 (locals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur]; exact hφ'
    have hφx : Equiv.Sim.AtomF3.phiVals3 (locals x.st) x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : VStepFr q F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3fr.VStepFr.jump (q := q) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.AtomF3.VRun_phis3 r _ _ k x.st vs' hφx)
      show VStepFr q F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    refine .inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      MemMap.Le.refl μ, x', nCalls vbt.blk_code, (hstep.vstepN_of_nil hpcode).one, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩))
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.AtomF3.VRun_phis3 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, vbt, _, vs', ρ'', s, htb, hvbt, hid, rfl, hsc2, hφc, hEj,
        ⟨hFV.1, hFV.2.1, hFV.2.2⟩, hFL, hMF, ⟨?_, hInv.2⟩, fun _ => rfl, Nat.le_refl _, ?_⟩
      · refine liveF3_jump (x := x) hInv.1 hφx ?_ (hN4 hInv.1.1.2.1) rfl (by rw [hpst]; rfl)
        intro y hy i fm dt args md hps a ha
        have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy
        rw [List.any_eq_false] at hnm
        have hb : Equiv.Corr.blockMentionsD y vbt = false := by
          cases h : Equiv.Corr.blockMentionsD y vbt
          · rfl
          · exact absurd h (by simpa using hnm vbt hvbt_mem)
        unfold Equiv.Corr.blockMentionsD at hb
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
        have h1 := hb.1.1 _ hps
        simp only [List.any_eq_true, not_exists, not_and] at h1
        cases hc : Equiv.Corr.mentionsD y a.2
        · rfl
        · exact absurd hc (h1 a ha)
      · intro y hy; cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩

/-- `atTerm_step3_fr'_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem atTerm_step3_fr' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3Fr μ F m o genv w d x cv cl) :
    StepF3Fr q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  atTerm_step3_fr'_a q ws m F genv o hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hA

/-- **(e) At the terminator, F3fr** (rel-prefix's `atTerm_step3` for `Good` runners): `ret`,
a jump (`VStepFr.jump`, `R_F3` at the target's entry, where the new segment `jumpV` starts afresh)
or UB. No `freeze` case: the terminator is F3's. -/
theorem atTerm_step3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3Fr μ F m Orc.zero genv w d x cv cl) :
    StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  atTerm_step3_fr'_a q ws m F genv Orc.zero hC hD hL hH hA

/-- `atTerm_step3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem atTerm_step3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3Fr μ F m Orc.zero genv w d x cv cl) :
    StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  atTerm_step3_fr_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hA

/-! ## (c)+(d) The call, F3fr

`RelF3Lock.call_step3` over `Good` runners, `InF3frD`/`InF3frL` and `VStepFr` (whose `call` has no
intrinsic premise). Its module facts are `RelF3Lock`'s `InF3L`/`InF3D` helpers read for F3fr: the
body clauses used are the same in `funcL3 true`/`defOkD3 true`, and the signature is `sigF3L`. -/

section CallFr
open Equiv.Whole.RelF3
open Equiv.Whole.RelEntry (ArgsRel)

theorem inF3frL_func {m : Module} (hL : InF3frL m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL3 true fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3frL, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem inF3frL_decls {m : Module} (hL : InF3frL m) : m.decls.size = 0 := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3frL, Equiv.Corr.bodyL3?, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.2

theorem inF3frL_attrs' {m : Module} (hL : InF3frL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  have := inF3frL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

theorem hM_of_InF3frL {m : Module} (hL : InF3frL m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF3frL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

theorem hcb_of_InF3frL {m : Module} (hL : InF3frL m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF3frL hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

theorem inF3frL_norec {m : Module} (hL : InF3frL m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF3frL_attrs' hL hg)]

theorem inF3frL_ret {m : Module} (hL : InF3frL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigF3L, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

theorem inF3frL_params {m : Module} (hL : InF3frL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.scalarTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigF3L, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

/-! ### The module facts at `InF3afrL`

`InF3afrL` (`Corr/FragmentAggSig.lean`) has `InF3frL`'s body check `bodyF3frL` and the signature
check `sigL3a?`; `inF3afrL_ret` and `inF3afrL_params` read `sigL3a?` (as `RelF3.inF3aL_ret`/`_params`). -/

theorem inF3afrL_func {m : Module} (hL : Equiv.Corr.InF3afrL m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL3 true fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3frL, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem inF3afrL_decls {m : Module} (hL : Equiv.Corr.InF3afrL m) : m.decls.size = 0 := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3frL, Equiv.Corr.bodyL3?, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.2

theorem inF3afrL_attrs' {m : Module} (hL : Equiv.Corr.InF3afrL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  have := inF3afrL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

theorem hM_of_InF3afrL {m : Module} (hL : Equiv.Corr.InF3afrL m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF3afrL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

theorem hcb_of_InF3afrL {m : Module} (hL : Equiv.Corr.InF3afrL m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF3afrL hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

theorem inF3afrL_norec {m : Module} (hL : Equiv.Corr.InF3afrL m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF3afrL_attrs' hL hg)]

theorem inF3afrL_ret {m : Module} (hL : Equiv.Corr.InF3afrL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

theorem inF3afrL_params {m : Module} (hL : Equiv.Corr.InF3afrL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.aggTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> decide
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

open Equiv.Corr (defOkD3 blockOkD3 instrOkD3 defNamesD) in
theorem inF3frD_hA {q : mcfg dtyp} (hD : InF3frD q) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h := Equiv.Corr.defOkD3_of_f3frD hD hd
  simp only [defOkD3, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

open Equiv.Corr (defOkD3 blockOkD3 instrOkD3 defNamesD) in
/-- The `call` instruction of a block of an F3fr definition passes `callOkD3`. -/
theorem callOkD3_of_inF3frD {q : mcfg dtyp} (hD : InF3frD q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md : Equiv.Corr.VMd}
    (hi : ((id, i), md) ∈ vb.blk_code) (hc : Equiv.Whole.RunHypF3.isCall ((id, i), md) = true) :
    Equiv.Corr.callOkD3 (defNamesD q) (Equiv.Corr.hasAllocaD d) id i = true := by
  have h := Equiv.Corr.defOkD3_of_f3frD hD hd
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.2 vb hvb
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at hb
  have := (hb.1.2 _ hi).1
  cases i <;> simp_all [Equiv.Whole.RunHypF3.isCall, instrOkD3]

/-- **The call, F3fr** (`RelF3Lock.call_step3` over `Good` runners): alternative 4 with
`VStepFr.call`, `R_F3_callee_entry` at `μ`, and the resume after the callee's `ret` (`VStepFr.ret`,
`R_F3` with `MidBlockF3` from the caller's `kV`; its `AlignInv` from `StepF3FrG`'s premise). -/
theorem call_step3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest') :
    StepF3Fr q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hf, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hInv, hrun, hfuel, hpos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' := hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := callOkD3_of_inF3frD hD hdm hmem hci rfl
  have hk : args.all (fun p => Equiv.Sim.CallF3.argOk3 p.1) = true :=
    List.all_eq_true.2 fun a ha => argOk3_of_cases (Equiv.Corr.argsOk3_of_f3frD hD hdm hmem hci a ha)
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hni : (Equiv.Corr.defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
    have h := hD
    simp only [InF3frD, Equiv.Corr.f3frD?, Bool.and_eq_true] at h
    exact h.2.1
  have hLL : Equiv.Sim.InstrF3.LocalsLive μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.LiveBridgeF3.instrLive_of_relLive hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    Equiv.Sim.CallF3.call_sim3 (o := o) hE hLL hMF.inv.wf.nonnull hI hcall hk hxa hwc
      (hM_of_InF3afrL hL) (inF3afrL_decls hL) hni
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF3frD_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  -- Facts: where each argument comes from (`argSrc3`), per index of `call_sim3`
  have hFt : ∀ p ∈ args, Equiv.Corr.tatomD3 p.1 = true := by
    have h := hcall
    simp only [Equiv.Corr.callOkD3, Bool.and_eq_true, List.all_eq_true] at h
    intro p hp; exact (h.1.1.2 p hp).1
  have hsrc := callArgs_index (cas := c.args) (ws := vsL)
    (fun p dv w => ((∃ i, p.1.2 = .EXP_Ident (.ID_Local i) ∧ Maps.lookup i (locals st) = some dv) ∨
      ((∀ p ∈ dvPtrs dv, p.2 = some []) ∧ dvAids dv = [])) ∧ (w ∈ ρ.toList ∨ valNoprov w = false))
    hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
      obtain ⟨-, hrel, hO, hv, hev, -⟩ := hpw j p a dv w h1 h2 h3 h4
      have hpm := List.mem_of_getElem? h1
      exact argSrc3 o s hE (List.all_eq_true.1 hk p hpm) (hFt p hpm) hO hv hev hrel)
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide, closed): a `tail` call is only in a function without `alloca` (`callOkD3`'s
  -- `ANN_tail Tail => !ha`, here `htha`); `hasAllocaL_le` transfers it to `cl.fn`, and `FramesF3`'s
  -- last conjunct gives `TopFrameEmpty`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hf hhl
  -- LLVM2Lean: the call step, `tail` or not
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF3afrL hL hf)
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : VStepFr q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine VStepFr.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim3`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact Equiv.Whole.RelF3Excused.forall2_evalTo_args hdvs
    · rw [hpst, hpost]
  refine .inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc X), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg, ?_, ?_, ?_,
    ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, Equiv.Whole.RunHypF3fr.VStepFrN.one ⟨hstep, hpin⟩, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩)))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (inF3afrL_attrs' hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact rootsNeeded_F3 fng vsL (inF3afrL_attrs' hL hg) (hM_of_InF3afrL hL g fng hg).1
  · -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`: an integer, or
    -- a pointer into a block with metadata (`PtrShape`); a poison pointer is GAP(argsOKr-poison)
    refine argsOKrP_aggP (hM_of_InF3afrL hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.aggTyL c.args[j].ty = true := by
      have h := inF3afrL_params hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    exact (agg_shape hsc hT hV hP).imp_right And.left
  · exact NorecOK.of_module (inF3afrL_norec hL) hFL.2.2.2.2.1
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc X)).1
  · -- the callee's entry: `R_F3_callee_entry` at `μ`
    refine R_F3_callee_entry q ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (inF3afrL_attrs' hL hg) hFL.2.2.2.2.2.1 _ rfl rfl
      hInv.1.1.2.2.2 ?_ hInv.1.2.1 ?_ hInv.1.2.2.2.1 ?_
    · refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j p a' a.2 v hp ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    · -- the arguments' pointers are live: each argument is a local of `x` or has only null
      -- pointers (`argSrc3`), and LLVM2Lean's values are in `ρ` or provenance-free-pointer free
      refine argsLive_of_localsLive hInv.1.1 rfl (fun a ha => ?_) (fun w hw => ?_)
      · obtain ⟨p, -, w, h1 | h2, -⟩ := (hsrc).1 a ha
        · obtain ⟨i, -, hi⟩ := h1; exact .inl ⟨i, by rw [hpst]; exact hi⟩
        · exact .inr h2
      · obtain ⟨p, dv, -, h⟩ := (hsrc).2 w hw; exact h
    · -- `ArgvOnly` at the callee's entry: its locals are the arguments, none `argv`
      intro i v hv _ aid hai
      obtain ⟨a, ha, rfl⟩ := lookup_argFrame dfg _ i v hv
      obtain ⟨p, hp, w, h1 | h2, -⟩ := (hsrc).1 a ha
      · obtain ⟨i', he, hi⟩ := h1
        refine hInv.1.2.2.1 i' a.2 (by rw [hpst]; exact hi) ?_ aid hai
        intro hx; exact hxa p hp i' hx he
      · rw [h2.2] at hai; cases hai
    · -- `AlignInv` at the callee's entry: the caller's log and memory
      exact hInv.1.2.2.2.2
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK _ hlx hLM2 hSL2 hAI2 _
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : VStepFr q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine VStepFr.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 (Equiv.Whole.RunHypF3fr.runsTo_fr hterm) hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    refine ⟨_, hret.vstepN_of_nil hcy0, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, nCalls rest', hfuel', ?_, d, w, hH, Or.inr ?_⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨lb, b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', isp ++ [.call c], isr2,
      Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ρ.push wr, s2,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      framesF3_resume hFL hfb hAF2, ?_, ⟨?_, ?_, ?_⟩, fun X => ?_, Nat.le_refl _, ?_⟩
    · simpa [codeSlots, List.append_assoc] using hCR2
    · have hE' := envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.push hE' (hx x' rfl) htyr hv
        simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
          using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
          using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- `LiveF3` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := plain_of_ret3 htyr hv (hfty ▸ inF3afrL_ret hL hg)
      refine liveF3_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK ?_ hfb.2.2.2 (fun aid le h => hLM2 aid le h)
        ?_ ?_ hMF2.padG
      · intro i u hu
        simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · exact .inr (Option.some.inj hu).symm
          · exact .inl hu
        | IVoid _ => exact .inl hu
      -- delta (8): the caller's blocks keep their fixed fields across the call (`StepF3G`'s premise)
      · exact hFK
      -- delta (8): the callee's `StackLogged` at its `ret`, after the pop (`StepF3G`'s premise)
      · exact fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3
      -- delta (8): the callee's `AlignInv` at its `ret`, after the pop (`StepF3G`'s premise)
      · exact hAI2
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2 hFK
    · -- The result's empty checks pass at `s2` (`PlainVS`)
      have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
        Equiv.Sim.CallF3.plainVS_of_plainV (plainV_of_ret3 htyr hv (hfty ▸ inF3afrL_ret hL hg))
      exact (Classical.choose_spec (hLc X)).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩

/-- `call_step3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem call_step3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest') :
    StepF3Fr q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  call_step3_fr_a q ws m F genv o hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hS hM id dt fe args anns obs md rest' hcode

end CallFr

/-- **(c)+(d) A stretch of code ending in a call, F3fr** (rel-prefix's `blk_call3`): the stretch by
`blk_walk3_fr` (with `freeze`s), the call (alternative 4, `R_F3_callee_entry_fr`) and the resume
after the callee's `ret` (`R_F3` with `MidBlockF3` from the caller's `kV`, which starts after the
`call`, so its runners need only the call handler). -/
theorem blk_call3_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hcall : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl := by
  obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hnc⟩ := hcall
  rcases blk_walk3_fr_a q ws m F genv hC hD hL hH hS hM pre _ hcode hnc with
    ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
  · exact stepF3Fr_pre hxx hcx hlx hμ
      (call_step3_fr_a q ws m F genv Orc.zero hC hD hL hH hS' hM' id dt fe args anns obs md rest' hcode')
  · exact .inr (.inl hub)
  · exact .inr (.inr (.inr (.inr hex)))

/-- `blk_call3_fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem blk_call3_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hcall : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  blk_call3_fr_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) hH hS hM hcall

/-! ## The lock -/

/-- **`R_F3` is closed under `StepF3Fr` at `Orc.zero`** (rel-prefix's `blockLockF3_of_sim`'s
assembly): (a), then (c)+(d) if a call is left in the block, else (b) and (e). `RelF3fr`'s
`blockLockF3fr_of_sim` is this (this file is imported by `RelF3fr`). -/
theorem blockLockF3fr_of_sim'_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m) :
    ∀ μ x cv cl, R_F3 q ws m F genv Orc.zero μ x cv cl →
      StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl := by
  rintro μ x cv cl ⟨hS0, d, w, hH, hA⟩
  have hS : SegAtFr F cv x := segAt_fr hS0
  have hM : MidBlockF3Fr μ F m Orc.zero genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with hA | hM
    · exact midBlock_fr (atBlock_mid3_fr q ws m F genv Orc.zero hH hA)
    · exact midBlock_fr hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0
  · exact blk_call3_fr_a q ws m F genv hC hD hL hH hS hM hc
  · rcases blk_prefix3_fr_a q ws m F genv hC hD hL hH hS hM hc with
      ⟨μ', x', hμ, hxx, hcx, hlx, hT⟩ | hub | hex
    · exact stepF3Fr_pre hxx hcx hlx hμ (atTerm_step3_fr_a q ws m F genv hC hD hL hH hT)
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inr (.inr hex)))

/-- `blockLockF3fr_of_sim'_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem blockLockF3fr_of_sim' (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m) :
    ∀ μ x cv cl, R_F3 q ws m F genv Orc.zero μ x cv cl →
      StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  blockLockF3fr_of_sim'_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL)

end Equiv.Whole.RelF3frLock
