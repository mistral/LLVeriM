import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.RelF6Lock
import Equiv.Whole.TermStepF6
import Equiv.Whole.TermStepF6RetW
import Equiv.Whole.ArgvStrChain
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.ArgvStrChainCaller

/-!
# Chain invariant C, case 3: the terminator

Case 3 of the argc-drop chain invariant: a terminator takes a
block position at the end of its block's code to the block entry of its successor, at the same
`μ`. This file holds the case's pieces at the L-side witnesses of `ArgvStrAccInst`
(`MidBlockF6At`, `AtBlockF6At`).

## 1. The end of a block's code, at given witnesses

`AtTermF6At … lb ρ s` is `GlueF6Step.AtTermF6`'s body with the label `lb`, the registers `ρ` and
the state `s` as parameters (`atTermF6_iff`). `midBlockF6At_end` is `RelF6Lock.mid_term6` at
given witnesses: a `MidBlockF6At … lb isp ρ s` whose Vellvm code is exhausted is an
`AtTermF6At … lb ρ s` at the same `lb`, `ρ` and `s`.

## 2. The jump

`atTermF6At_jump` is `TermStepF6.termStep6Rq`'s jump arm with the L-side witnesses kept: from
`AtTermF6At … lb ρ s` at a `Reach6` position and an LLVM2Lean run that jumps to `(lb', ρ')` with
state `s'`, the run has no events and `s' = s`, Vellvm takes one `VStep6` step to the successor's
entry `x'`, and the pair is `AtBlockF6At … lb' ρ' s` at `x'` with the same `μ` (the `R_F6R`
parameters: `OracleFrom6 … x'`, `InvF6 … x'`, `some x'`). The `ret`, `ret void` and UB arms of
`term_sim_edge5` contradict the jump.

## 3. The return

`RetF6At` is `StepF6G`'s return alternative (alternative 1) at `StepF6`'s instantiation
(`stepF6_of_retF6At`: it is `StepF6`'s first disjunct, definitionally), the data of ChainF6's
return clause. `retF6At_of_leave` is `TermStepF6.atTerm_ret6` with that conclusion (the same
proof). `atTermF6At_ret` is `termStep6Rq`'s `ret`/`ret void` arms at given witnesses: from
`AtTermF6At … lb ρ s` at a `Reach6` position and an LLVM2Lean run that returns, `RetF6At` at
`μ' = μ` and `y = x`, given the producer `TermStepF6.RetProd6`; the jump and UB arms contradict a
return. `atTermF6At_retW` is its instance at `wild := true`, with the producer
`TermStepF6RetW.retProd6WRq` (no premise beyond `CorrWith` and `InF6`).

The UB arm (`unreachable`, `br`/`switch` on poison) needs no lemma: its run is an error
(`.inr` of the machine), which ChainStep's premise excludes. That premise, quoted from
`ArgvStrChain.ChainStepIn`, is
`machineT {} m (oracleOf6 p m "todo") y = .ret l' (.inl y')`.

## 4. The L bridge at the terminator

`fnStep_term` computes LLVM2Lean's frame step at a function frame past its block's instructions
with an F6 terminator (`SimpleTerm`: `br`, `condBr`, `switch`, `ret`, `unreachable`): it is the
terminator's block run `termB`, mapped to a frame result (`termRes`). `termB_of_machineT` reads a
continuing machine step `machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl x')` there as the
block run jumping to `(lb', ρ')` with `x'` the successor's entry `jumpFr fr.fn lb' ρ'`, or
returning `r` with `x'` the popped frame `.ret r st`. `machineT_term_error`: a terminator whose
block run is an error ends the machine with `.inr`, so the UB arm is not a continuing step.

## 5. The machine step at the position

`atTermF6At_run_of_machineT` joins §4 to the position: at `AtTermF6At … lb ρ s` (with `HeadF1`)
and the LLVM2Lean frame `fr` at `cl.f`, `lb`, `ρ`, past the block's instructions, a continuing step
`.inl x'` is `cl.run` jumping to `(lb', ρ')` (`x'.1` the successor's entry) or returning `r`
(`x'.1 = .ret r st`), at the step's events and state: the premise `hL` of §2 and §3
(`simpleTerm_of_termRel`: every `Corr.TermRel` terminator is `SimpleTerm`). `atTermF6At_step_jump` and
`atTermF6At_step_ret` compose it with `atTermF6At_jump` and `atTermF6At_retW`.
`machineT_term_error_not_inl` states the UB arm's vacuity under the `.inl` premise.

## 6. Case 3 of chain invariant C

`chainStep3_of : ChainStep3` (`ArgvStrChain`, the link record). `atTermF6At_of_frame` takes
`FrameF6At`'s `MidBlockF6At` at `isp.length = fr.pc` with `headInst m fr = none` to the block's end:
the L instructions left are `[]`, so `CodeRel` leaves no Vellvm code, and `midBlockF6At_end` gives
`AtTermF6At`. Then §5 splits the step. On a jump, `atBlockF6At_mid` (case 2's, `ArgvStrChainBlock`)
gives `FrameF6At` at the successor (prefix `[]`, pc 0) at the same `μ` and link `lk` (`jumpV` and
the re-pointed `cl` keep the segment's `s0` and `dt`, so `LinkSeg lk` carries over), and `StackMove`
carries the suspended frames to Vellvm's next position (one `VStep6`, the same callers and log). On a
return, the clause is `RetF6 … lk r s'`. Two named premises of `chainStep3_of`:
`ArgvStrChain.StackMove` (`stackMove`) and `ArgvStrChain.RetPin3` (`RetF6At`
with LLVM2Lean's run pinned to `r`, `s'` is `RetF6`; proved as `retPin3`, so
`chainStep3_of_stackMove` drops it), and with `stackMove_todo` case 3 is premise-free:
`chainStep3 : ChainStep3`. `RetF6At`, `stepF6_of_retF6At` and `RetPin3` live upstream in
`ArgvStrChainClauses`/`ArgvStrChain`.

`ArgvStrChainTermExamples` (the §4 L bridge at a reached jump and a reached `ret` on g8_phi.ll,
with two mutations of the bridge).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.RelF6
open Equiv.Whole.GlueF6Step (AtTermF6)
open Equiv.Whole.TermStepF6 (liveF6_jump5 localsInLogG_jump5 rootsF4_jump5 phiVals5_fst phiVals5_getElem
  ptrOrigin_atomVal5)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Req6 Rq6 OracleFrom6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`AtTermF6` at given L-side witnesses**: `GlueF6Step.AtTermF6`'s body (at the default `Ad`)
with the label `lb`, the registers `ρ` and the state `s` as parameters. -/
def AtTermF6At (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (x : VPos) (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (wild : Bool) (lb : Label) (ρ : Env)
    (s : St) : Prop :=
  ∃ (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)) (cl.fn.endCtx lb)
      (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ st.1 s.mem wild ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m (GlueF4.declFix m X) cl.f cl.fn ρ b.term)).run o s) ∧
    SegAt F cv x ∧ RelF3.PosAt (some x) vb.blk_id [] vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) (locals st) ρ s ∧ RelF6.ActsF6 m s ∧
    LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x ∧ GlueF4.ConstGlobals μ q genv s.mem ∧
    UnnamedOk6 q μ x.st s.mem ∧ s.os.started = false ∧
    Tr (FVM.HasTicks.tick s .int)

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
  {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
  {x : VPos} {cv : SegV} {cl : SegL} {Tr : Nat → Prop} {wild : Bool}

/-- **`AtTermF6` is `AtTermF6At` at some label, registers and state** (default `Ad`). -/
theorem atTermF6_iff :
    AtTermF6 q μ F m o genv w d dead x cv cl Tr wild ↔
      ∃ lb ρ s, AtTermF6At q μ F m o genv w d dead x cv cl Tr wild lb ρ s :=
  ⟨fun ⟨lb, b, vb, sc0, st, ρ, s, h⟩ => ⟨lb, ρ, s, b, vb, sc0, st, h⟩,
    fun ⟨lb, ρ, s, b, vb, sc0, st, h⟩ => ⟨lb, b, vb, sc0, st, ρ, s, h⟩⟩

/-- **The end of a block's code at given witnesses** (`RelF6Lock.mid_term6` with `lb`, `ρ` and `s`
kept): a `MidBlockF6At … lb isp ρ s` at `x` whose Vellvm code is exhausted (`x.top.code = []`) is
an `AtTermF6At … lb ρ s`. The executed prefix `isp` is then the whole block's instructions. -/
theorem midBlockF6At_end {ws : List FnWit} {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF6At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild lb isp ρ s)
    (hos : s.os.started = false) (hx : x.top.code = []) :
    AtTermF6At q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl Tr wild lb ρ s := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, -, -, -, -⟩ := hH
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hLL, hrun, -, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  refine ⟨b, vb, sc0, st, hb, hvb, hcur, hsc, ?_, fun r hr k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hLL,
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

/-- `midBlockF6At_end` agrees with `RelF6Lock.mid_term6` (sanity: the existential closure). -/
example {ws : List FnWit} {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF6At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl Tr
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild lb isp ρ s)
    (hos : s.os.started = false) (hx : x.top.code = []) :
    AtTermF6 q μ F m o genv w d (Equiv.Corr.deadF4 q d) x cv cl Tr wild :=
  atTermF6_iff.2 ⟨lb, ρ, s, midBlockF6At_end hH hS hM hos hx⟩

/-- **The terminator's jump at given witnesses** (`TermStepF6.termStep6Rq`'s jump arm with the
L-side witnesses kept). At a `Reach6` terminator position `AtTermF6At … lb ρ s` whose LLVM2Lean run
jumps to `(lb', ρ')` with state `s'`: the run makes no event and `s' = s`; Vellvm's segment jumps to
`tgt` (state `st'`) by one `VStep6` step (`VStep.jump`) to the successor's entry `x'`; and the pair is
`AtBlockF6At … lb' ρ' s` there, at the same `μ`, with the R_F6R parameters at `x'`. The other arms of
`term_sim_edge5` contradict the jump: a `leaveB` never jumps (`TermF5EdgeSlot.noInl_leaveB`, `ret`
and `ret void`) and UB is an error (`unreachable`, `br`/`switch` on poison). -/
theorem atTermF6At_jump {p : Equiv.Fragment.Prog} {ws : List FnWit} {Rq : VPos → List F6.Req6}
    (hRqS : Equiv.Whole.F6.RqStd Rq) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {lb : Label} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {lb' : Label} {ρ' : Env} {s' : St}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hRx : F6.Reach6 p F x)
    (hA : AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      x cv cl (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) wild lb ρ s)
    (hL : cl.run X0 = .ret l (.ok (.inl (lb', ρ')), s')) :
    l = [] ∧ s' = s ∧ ∃ (tgt : block_id) (vbt : block dtyp) (st' : FusedS) (x' : VPos),
      RM.find tgt cv.bmap = some vbt ∧
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
      F6.VStep6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
      F6.Reach6 p F x' ∧ SegAt F (jumpV cv tgt vbt st') x' ∧
      HeadF1 (Equiv.Corr.lower p) ws m F genv w d (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } ∧
      AtBlockF6At (Equiv.Corr.lower p) μ m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code }
        (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x')
        (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x'
          { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                    fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } ρ mem wild)
        (some x') wild lb' ρ' s := by
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨b, vb, sc0, st, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hUO, hosT, hO⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  -- F6's fragment facts of `d` (`Corr.FactsF6`)
  obtain ⟨hpa0, hpa1, hfa⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) vb.blk_term.1.2 = true :=
    Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hdm hmem
  have hφall := Equiv.Corr.FactsF6.phiOkD5_of_inF6 hp hdm
  have hφP := Equiv.Corr.FactsF6.phiOpdPtrOk_of_inF6 hp hdm
  have hFP := Equiv.Corr.FactsF6.termOpdPtrOk_of_inF6 hp hdm hmem
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty hpa0
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 : (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, Equiv.Corr.termMentionsD y vb.blk_term.1.2 = false) ∧
      (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, ∀ b ∈ d.df_instrs.blks,
        Equiv.Whole.RelF4.phisMentionsD y b.blk_phis = false) := by
    refine ⟨fun y hy => ?_, fun y hy b hb => ?_⟩
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.2
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hb
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.1.1
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF5Edge.term_sim_edge5 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE.toEnvRel hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret: a `leaveB` never jumps
    exact absurd (hL'.symm.trans ((hLX X0).symm.trans hL))
      (Equiv.Sim.TermF5EdgeSlot.noInl_leaveB cl.fn ρ _ o s l (lb', ρ') s')
  · -- ret void: likewise
    have h := (hLX X0).symm.trans hL
    rw [ht] at h
    exact (Equiv.Sim.TermF5EdgeSlot.noInl_leaveB cl.fn ρ _ o s l (lb', ρ') s' h).elim
  · -- UB: an error, not a jump
    have h := hL'.symm.trans ((hLX X0).symm.trans hL)
    simp at h
  · -- jump (`termStep6Rq`'s jump arm)
    obtain ⟨tt, htt, hne, -, -, -, pl, hpl, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : Equiv.Whole.Scope.vblockOf w d jj.target = some vbt := by
      simp [Equiv.Whole.Scope.vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [Equiv.Corr.findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hpl hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hpl hdom
    have hnd' : (((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)).take
        tb.inherit).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup := by
      rw [← Equiv.Whole.RelF4.maskSc_take]
      exact hnd.sublist ((Equiv.Whole.RelF4.maskSc_filterMap_sublist _ _).append_right _)
    have hEj := Equiv.Whole.RelF4.EnvRel.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (hEnv hpp hnd')
    rw [Equiv.Whole.Scope.jump_ctx hW htb hpl hdom] at hEj
    simp only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.RelF4.maskSc_idem] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.TermF5.phiVals5 (locals st) (globals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur, hFV.2.1]; exact hφ'
    have hφg : Equiv.Sim.TermF5.phiVals5 (locals x.st) genv x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hφx : Equiv.Sim.TermF5.phiVals5 (locals x.st) (globals x.st) x.top.cur vbt.blk_phis =
        some vs' := by
      rw [hpst, hFV.2.1, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    -- the φ operands of the target are F5 atoms over the module's globals
    have hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ vbt.blk_phis →
        ∀ a ∈ args, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) a.2 = true := by
      intro i fm dt args md hps a ha
      have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
      simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨k0, e0⟩ := a
      exact h.2 _ ha
    -- and mention no `argv`
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y → ∀ i fm dt args md,
        ((i, Phi fm dt args), md) ∈ vbt.blk_phis → ∀ a ∈ args, Equiv.Corr.mentionsD y a.2 = false := by
      intro y hy i fm dt args md hps a ha
      have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy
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
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := Equiv.Corr.lower p) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    have hS6 : VStep6 (Equiv.Corr.lower p) F x x' := by
      refine ⟨.inl ⟨hstep, ?_, ?_⟩, ?_⟩
      · intro i c hc; rw [hpcode] at hc; cases hc
      · intro i c hc _; rw [hpcode] at hc; cases hc
      · rw [hpst]; rfl
    have hRq : Rq x = [] := by
      have hm : Equiv.Whole.GlueF4.headMalloc x = none := by
        unfold Equiv.Whole.GlueF4.headMalloc; rw [hpcode]
      rw [hRqS x hm]
      unfold Rq6; rw [hpcode]; simp [hm]
    have hO' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x' (FVM.HasTicks.tick s .int) := by
      have := Equiv.Whole.F6.oracleFrom6_step hO hS6
      rwa [hRq, List.length_nil, Nat.add_zero] at this
    have hj := hL'.symm.trans ((hLX X0).symm.trans hL)
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hj
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hj
    refine ⟨rfl, rfl, tgt, vbt, st, x', hfind, fun r hr k => (hV r hr k).trans (hV' r k _ rfl), hS6,
      rfl, rfl, Equiv.Whole.F6Mutations.Reach6.steps hRx (F6.VSteps6.step hS6 (.refl _)),
      ⟨hS.1, hS.2.1, fun r hr k => ?_⟩, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF5.VRun_phis5 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨tb, vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩,
        fun _ => rfl, Nat.le_refl _, ?_, ?_, hActs, ?_, hCG, ?_, hO'⟩
      · simp only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.GlueF1.jumpV] at hEj ⊢
        cases wild
        · exact hEj
        · -- the pairing clause after the φs (the phi-arm `WildPairs6` lemma)
          refine ⟨hEj, ?_⟩
          -- `wildPairs6_jump` on the masked source scope, then mask the target scope
          have hJW := Equiv.Whole.WildPairsF6.wildPairs6_jump (genv := genv) hE.2 hJS
            (phiVals5_fst _ _ _ _ _ hφ')
            (phiVals5_getElem _ _ _ _ _ hφ') hE.1.1 hnd' (by
              -- a non-local φ operand pairs with `WildPairV` (`wildPairV_constEval`)
              intro i y fm dt args md e v u hpi he hne hvi hu
              -- the jump slot of a non-local φ operand: the constant's evaluation, `ValRel`-related
              -- (`TermF5EdgeSlot.term_jump_slots5`, from the jump's run `hL'` and the masked `TermRel`)
              have hslot : ∃ (c : LLVM2Lean.IR.Const) (s₀ s₁ : St), Equiv.Corr.ConstRel m dt e c ∧
                  Equiv.Bridge.ValRel μ.ι dt v u ∧
                  (LLVM2Lean.IR.Const.eval c : LLVM2Lean.IR.M Val).run o s₀ = .ret [] (.ok u, s₁) := by
                -- `TermF5EdgeSlot.term_jump_slots5`, read off the jump's run `hL'`
                obtain ⟨tgt2, vb2, tb2, hf2, hl2, htb2, hsl⟩ :=
                  Equiv.Sim.TermF5EdgeSlot.term_jump_slots5 (cfg := {}) (call := Module.call {} m)
                    (f := cl.f) (genv := genv) hE.toEnvRel hterm' hokt hφall hφP hGl hfacts.term o s hGL4 hL'
                rw [hlab] at hl2; cases hl2
                rw [hft] at hf2; cases hf2
                rw [htb] at htb2; cases htb2
                obtain ⟨c, u', hK, hu', hev, hval⟩ := hsl i y fm dt args md e hpi he hne
                rw [hu] at hu'; cases hu'
                obtain ⟨e1, v1, he1, hv1, hav⟩ := phiVals5_getElem _ _ _ _ _ hφ' i y fm dt args md hpi
                rw [he] at he1; cases he1
                rw [hvi] at hv1; cases hv1
                exact ⟨c, s, s, hK, hval hpp v (by simpa [Equiv.Sim.TermF5.atomValT5] using hav), hev⟩
              obtain ⟨c, s₀, s₁, hK, hv, hev⟩ := hslot
              have hpm : ((y, Phi fm dt args), md) ∈ vbt.blk_phis := List.mem_of_getElem? hpi
              have hea : (vbt.blk_id, e) ∈ args ∨ ∃ b, (b, e) ∈ args := by
                obtain ⟨⟨b, e'⟩, hm, he'⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem he)
                exact .inr ⟨b, by simpa [← he'] using hm⟩
              obtain ⟨b, hb⟩ : ∃ b, (b, e) ∈ args := hea.elim (fun h => ⟨_, h⟩) id
              obtain ⟨e1, v1, he1, hv1, hav⟩ := phiVals5_getElem _ _ _ _ _ hφ' i y fm dt args md hpi
              rw [he] at he1; cases he1
              rw [hvi] at hv1; cases hv1
              have hav' : Equiv.Sim.OpdF5.atomVal5 (locals st) genv (some dt) e = some v := by
                simpa [Equiv.Sim.TermF5.atomValT5] using hav
              exact Equiv.Whole.WildPairsF6.wildPairV_constEval (l := locals st) hC hGL4 hK
                (hφP vbt hvbt_mem y fm dt args md hpm (b, e) hb) hv hev
                (ptrOrigin_atomVal5 (locals st) genv (some dt) e v (hat y fm dt args md hpm (b, e) hb) hav'))
          intro lvl y dv u hy hl hu
          rw [← Equiv.Whole.RelF4.maskSc_append] at hy
          refine hJW lvl y dv u ?_ hl hu
          by_cases hlt : lvl < (List.take tb.inherit (Equiv.Whole.RelF4.maskSc
              (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))).length
          · rw [List.getElem?_append_left hlt] at hy ⊢; exact hy
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hy ⊢
            exact (Equiv.Whole.RelF4.maskSc_getElem? hy).1
      · refine liveF6_jump5 (x := x) hInv.1 hφg hat ?_ hxa
          (by cases wild
              · exact hN4 hInv.1.1.2.1
              · trivial) rfl (by rw [hpst]; rfl)
          (by rw [hpst]; rfl)
        intro g gv hg hlk p hp
        obtain ⟨pv, hlk', hP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact hP
      · intro y hy
        cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩
      · have hn0 := Equiv.Whole.Scope.scope_nodup hR hW hsc
        have hlen0 : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = ρ.size := by
          simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
        exact rootsF4_jump5 hR hvbt_mem hlen0 hn0 hnd hφc (by rw [← hcur]; exact hJS) hRoots
      · intro y hy
        cases hy
        have hglx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
        refine localsInLogG_jump5 (x := x) (x' := x') hLGx hMLG hφx hat ?_ hxa rfl
          (by show globals (withLocals st _) = _; rw [hpst]; rfl)
          (by show (withLocals st _).1 = _; rw [hpst]; rfl)
          (by show locals (withLocals st _) = _; rw [hpst]; rfl)
        intro g gv hg hlk p hp aid ha
        obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [← hglx, hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact Equiv.Whole.RelF4.logG_global hg hlk ha
      · -- `UnnamedOk6` at the target's entry: a jump changes only the locals
        rintro _ ⟨⟩
        exact RelF6Unnamed.UnnamedOk6.of_genv hUO (by show (withLocals st _).2.2 = _; rw [hpst]; rfl)


/-! ## 3. The return -/

/-- **`ret`, F6, as the return clause** (`TermStepF6.atTerm_ret6` with its conclusion `RetF6At`
instead of `StepF6`; the same proof). -/
theorem retF6At_of_leave {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop}
    {New : N → Z → BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hTy : Equiv.Bridge.TyRel cv.dt cl.fn.ty.ret) (hty : Equiv.Bridge.TyRel dt cl.fn.ty.ret)
    (hv : Equiv.Bridge.ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF6 μ st.1 s.mem wild Ad)
    (hInv : InvF6 μ ex x cl ρ s.mem wild) (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hUO : GlueF6Step.UnnamedOk6 q μ st s.mem) (hMP : MemPtrsF6Defs.MemPtrsLive6 μ { x with st := st } s.mem wild)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hO : OracleFrom6 (VStep6 q F) Rq o x (FVM.HasTicks.tick s .int))
    (hRP : ∀ s' : St, (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      GlueF6Step.RetValOkAt6 F x w wild ∧ GlueF6Step.RetLive6 q F μ x s'.mem wild)
    (hos : s.os.started = false) :
    RetF6At q F o μ x cv cl wild Rq Ad := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  have hs' : ((s.setMem s'.mem).setActive (s.setMem s'.mem).active.tail).setActs
      (s.setMem s'.mem).acts.tail = s' := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr

      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    exact (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
  have hrunL : ∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s') := fun X => by
    rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  obtain ⟨hwk0, hRL⟩ := hRP s' hrunL
  have hwk := hwk0.apply hruns
  have hCK' : Equiv.Whole.RelF6.CalleeKeep6Os cl.s0 s' := by
    obtain ⟨hCa, hCg, hCv⟩ := hInv.2.2.2.1
    refine ⟨⟨?_, ?_, fun b k hk hst hh => ?_⟩, fun _ => by rw [← hs']; exact hos⟩
    · rw [← hs']; exact hAd
    · intro b k hk hg hl hh
      obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := hCg b k hk hg hl hh
      have hnf : b ∉ fr.blks := by
        intro hb
        obtain ⟨k2, hk2, hst, -⟩ := hMF.inv.wf.owned fr (by rw [hfr]; simp) b hb
        have : k1 = k2 := by
          have := hk1; simp only [StG.setMem] at this; rw [this] at hk2; exact Option.some.inj hk2
        subst this; rw [hkk] at hst; rcases hg with hg | hg <;> rw [hg] at hst <;> cases hst
      refine ⟨k1, ?_, hkk, hl1, hh1⟩
      rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
      simp [hnf]
    · obtain ⟨k1, hk1, hh1⟩ := hCv b k hk hst hh
      refine ⟨if b ∈ fr.blks then { k1 with live := .dead } else k1, ?_, ?_⟩
      · rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
        rfl
      · split <;> exact hh1
  have hAF' : s'.accessFree = true := by
    rw [← hs']
    -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
    -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); popping keeps `addrs` and drops an activation
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.all_eq_true] at hAF ⊢
    exact ⟨hAF.1, ⟨hAF.2.1.1, fun a ha =>
      hAF.2.1.2 a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩,
      hAF.2.2.imp_right fun h a ha => h a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩
  have hdt : dt = cv.dt := Equiv.Sim.Instr.TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine ⟨v, w, st, s', μ, hV, hRF, ?_, hrunL, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, hwk, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp, hCK', hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    Equiv.Whole.RelF3.stackLogged_popFrame hInv.1.2.1 hp,
    Equiv.Whole.RelF3.alignInv_popFrame hInv.1.2.2.2.2.2.1 hp,
    ⟨⟨Equiv.Whole.RelF4.heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2 hp⟩, by rw [← hs']; exact hO, hRL,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        exact RelF6Unnamed.unnamedOk6_pop hUO hp,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        exact Equiv.Whole.TermStepF6.memPtrsLive6_pop hMP hMF.inv.wf hfr hp⟩⟩
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [Equiv.Whole.RelF3.vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Whole.TermStepF6.MemF6.pop hMF hp (Equiv.Whole.RelF3.vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp



/-- **The terminator's return at given witnesses** (`TermStepF6.termStep6Rq`'s `ret`/`ret void`
arms with the L-side witnesses kept). At a `Reach6` terminator position `AtTermF6At … lb ρ s` whose
LLVM2Lean run returns (`.inr r`): the pair makes the return clause `RetF6At` (StepF6G's alternative 1,
at `μ' = μ` and `y = x`), given the returned value's producer `hRP` (`TermStepF6.RetProd6`;
`TermStepF6RetW.retProd6WRq` at `wild := true`). The jump arm and UB contradict a return. -/
theorem atTermF6At_ret {p : Equiv.Fragment.Prog} {ws : List FnWit} {Rq : VPos → List F6.Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p)
    (hRP : TermStepF6.RetProd6 p ws m F genv o wild (Rq := Rq))
    {lb : Label} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {r : Ret} {s' : St}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hRx : F6.Reach6 p F x)
    (hA : AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      x cv cl (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) wild lb ρ s)
    (hL : cl.run X0 = .ret l (.ok (.inr r), s')) :
    RetF6At (Equiv.Corr.lower p) F o μ x cv cl wild Rq := by
  have hRP' := hRP hH hRx (atTermF6_iff.2 ⟨lb, ρ, s, hA⟩)

  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨b, vb, sc0, st, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hUO, hosT, hO⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  -- F6's fragment facts of `d` (`Corr.FactsF6`)
  obtain ⟨hpa0, hpa1, hfa⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) vb.blk_term.1.2 = true :=
    Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hdm hmem
  have hφall := Equiv.Corr.FactsF6.phiOkD5_of_inF6 hp hdm
  have hφP := Equiv.Corr.FactsF6.phiOpdPtrOk_of_inF6 hp hdm
  have hFP := Equiv.Corr.FactsF6.termOpdPtrOk_of_inF6 hp hdm hmem
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty hpa0
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 : (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, Equiv.Corr.termMentionsD y vb.blk_term.1.2 = false) ∧
      (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, ∀ b ∈ d.df_instrs.blks,
        Equiv.Whole.RelF4.phisMentionsD y b.blk_phis = false) := by
    refine ⟨fun y hy => ?_, fun y hy b hb => ?_⟩
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.2
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hb
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.1.1
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  rcases Equiv.Sim.TermF5Edge.term_sim_edge5 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE.toEnvRel hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩

  · -- ret
    refine retF6At_of_leave hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMF
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (by rw [← hpst]; exact hUO)
      (by rw [← hpst]; exact hInv.1.2.2.2.2.2.2) (fun X => (hLX X).trans hL') hO (hRP' _) hosT
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine retF6At_of_leave hTy (hvoid ▸ Equiv.Bridge.TyRel.void) Equiv.Bridge.ValRel.none hva hnr
      hpa' hra (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMF hInv hAd
      (by rw [← hpst]; exact hMLG) hCG (by rw [← hpst]; exact hUO)
      (by rw [← hpst]; exact hInv.1.2.2.2.2.2.2) (fun X => by rw [hrun X, ht]; rfl) hO (hRP' _) hosT
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB: an error, not a return
    have h := hL'.symm.trans ((hLX X0).symm.trans hL)
    simp at h
  · -- jump: a jump never returns
    have h := hL'.symm.trans ((hLX X0).symm.trans hL)
    simp at h


/-- **The terminator's return at given witnesses, full F6** (`atTermF6At_ret` at `wild := true`, the
`R_F6R` parameter of the chain): the producer `hRP` is `TermStepF6RetW.retProd6WRq`, so no premise
beyond `CorrWith` and `InF6` remains. -/
theorem atTermF6At_retW {p : Equiv.Fragment.Prog} {ws : List FnWit} {Rq : VPos → List F6.Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {lb : Label} {ρ : Env} {s : St}
    {X0 : CallTarget → M Ret} {l : List Event} {r : Ret} {s' : St}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hRx : F6.Reach6 p F x)
    (hA : AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      x cv cl (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) true lb ρ s)
    (hL : cl.run X0 = .ret l (.ok (.inr r), s')) :
    RetF6At (Equiv.Corr.lower p) F o μ x cv cl true Rq :=
  atTermF6At_ret hC hp (TermStepF6RetW.retProd6WRq p ws m F genv o hC hp) hH hRx hA hL

end

/-! ## 4. The L bridge at the terminator -/

/-- The terminators of F6's correspondence (`Corr.TermRel`): `br`, `condBr`, `switch`, `ret`, `unreachable`. -/
def SimpleTerm : Term → Bool
  | .br _ | .condBr .. | .switch .. | .ret _ | .unreachable => true
  | _ => false

/-- The block entry a jump makes: function `f`, label `lb`, registers `ρ`, `pc = 0`. -/
abbrev jumpFr (f : FnId) (lb : Label) (ρ : Env) : FnFrame := { fn := f, blk := lb, pc := 0, env := ρ }

/-- A block result as a frame-step result. -/
def termRes (f : FnId) : (Label × Env) ⊕ Ret → StepRes
  | .inl (lb, ρ) => .inl (.fn (jumpFr f lb ρ))
  | .inr r => .inr (.inl r)

theorem fnStep_term {w : Who} {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (call : CallTarget → M Ret)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hpc : b.insts[fr.pc]? = none) (hT : SimpleTerm b.term = true) :
    (fnStep cfg m fr : M StepRes) = termRes fr.fn <$> blockStep (termB cfg m call fr.fn fn fr.env b.term) := by
  have hfr : ∀ (lb : Label) (ρ : Env), (CallFrame.fn { fr with blk := lb, pc := 0, env := ρ, k := .inst, tail := false, site := default, calleeRet := {}, callArgs := [], copyCharge := 0, calleeLate := {} }) = .fn (jumpFr fr.fn lb ρ) := by
    intro lb ρ; cases fr; rfl
  simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hpc]
  cases ht : b.term with
  | br j => simp [termB, jumpB, takeJump, termRes, hfr]
  | condBr c t e =>
    simp only [termB, blockStep_lift_bind, bind_assoc, _root_.map_bind]
    congr 1; funext x; congr 1; funext cv
    split <;> simp [jumpB, takeJump, termRes, hfr]
  | switch sw c dflt cases =>
    simp only [termB, blockStep_lift_bind, bind_assoc, _root_.map_bind]
    congr 1; funext x; congr 1; funext cv
    cases hfind : cases.find? (·.1 == cv) <;> simp [jumpB, takeJump, termRes, hfr]
  | ret v => cases v <;> simp [termB, termRes, leave_eq, leaveB]
  | unreachable => simp [termB]
  | invoke => simp [ht, SimpleTerm] at hT
  | resume => simp [ht, SimpleTerm] at hT
  | indirectbr => simp [ht, SimpleTerm] at hT


/-- **The L bridge at a terminator** (case 3's machine step): at a function frame past its block's
instructions, with an F6 terminator, a continuing machine step `machineT … = .ret l (.inl x')` is the
terminator's block run (at any meaning of calls) jumping to `(lb', ρ')` with `x'` the successor's
entry `jumpFr fr.fn lb' ρ'`, or returning `r` with `x'` the frame popped (`.ret r st`). A UB or other
error of the terminator is `.inr`, so it is not a continuing step. -/
theorem termB_of_machineT {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block}
    {st : List CallFrame} {s : St} {l : List Event} {x' : MCfg} (call : CallTarget → M Ret)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hpc : b.insts[fr.pc]? = none) (hT : SimpleTerm b.term = true)
    (h : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl x')) :
    (∃ lb' ρ', (haveI : Who := Who.main; blockStep (termB {} m call fr.fn fn fr.env b.term)).run o s =
        .ret l (.ok (.inl (lb', ρ')), x'.2) ∧ x'.1 = .exec (.fn (jumpFr fr.fn lb' ρ')) st) ∨
    (∃ r, (haveI : Who := Who.main; blockStep (termB {} m call fr.fn fn fr.env b.term)).run o s =
        .ret l (.ok (.inr r), x'.2) ∧ x'.1 = .ret r st) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep at h
  simp only [mstep_exec, SemM.run_map] at h
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _ at h
  rw [fnStep_term call hf hb hpc hT, SemM.run_map] at h
  generalize hR : (blockStep (termB {} m call fr.fn fn fr.env b.term)).run o s = R at h
  rcases R with ⟨l1, ⟨e | (⟨lb', ρ'⟩ | r), s1⟩⟩ | d
  · rw [T.map_ret, T.map_ret, T.map_ret] at h
    simp [route, Except.map] at h
  · left
    obtain ⟨y, s2⟩ := x'
    rw [T.map_ret, T.map_ret] at h
    simp [termRes, Except.map] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨lb', ρ', by simp, rfl⟩
  · right
    obtain ⟨y, s2⟩ := x'
    rw [T.map_ret, T.map_ret] at h
    simp [termRes, Except.map] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨r, by simp, rfl⟩
  · simp [Functor.map, T.bind] at h

/-- **The UB arm is not a continuing step**: a terminator whose block run is an error makes the
machine end (`.inr`) with that error. -/
theorem machineT_term_error {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block}
    {st : List CallFrame} {s s' : St} {l : List Event} {e : Outcome} (call : CallTarget → M Ret)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hpc : b.insts[fr.pc]? = none) (hT : SimpleTerm b.term = true)
    (hE : (haveI : Who := Who.main; blockStep (termB {} m call fr.fn fn fr.env b.term)).run o s =
      .ret l (.error e, s')) :
    machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inr (.error e, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [fnStep_term call hf hb hpc hT, SemM.run_map, hE, T.map_ret, T.map_ret, T.map_ret]
  rfl

/-! ## 5. The machine step at a terminator position -/

/-- F6's terminators (`Corr.TermRel`'s image) are `SimpleTerm`. -/
theorem simpleTerm_of_termRel {m : Module} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src : block_id} {ret : Ty} {vt : terminator dtyp} {t : Term}
    (hT : Equiv.Corr.TermRel m bs w sc src ret vt t) : SimpleTerm t = true := by
  cases hT <;> rfl

/-- **A continuing machine step at a terminator position is `cl.run`'s jump or return.** At
`AtTermF6At … lb ρ s` whose LLVM2Lean frame `fr` is the position's (`fr.fn = cl.f`, `fr.blk = lb`,
`fr.env = ρ`, past the block's instructions), a step `machineT … = .ret l (.inl x')` (ChainStep's
premise shape) is either `cl.run` jumping to `(lb', ρ')`, with `x'` the successor's entry, or `cl.run`
returning `r`, with `x'` the popped frame `.ret r st`; both at the step's events `l` and state `x'.2`.
These are the premises `hL` of `atTermF6At_jump` and `atTermF6At_ret`. A UB terminator does not reach
here: its step is `.inr` (`machineT_term_error`). -/
theorem atTermF6At_run_of_machineT {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc} {genv : rmap dvalue}
    {ws : List FnWit} {w : FnWit} {d : VDef} {dead : List local_id} {x : VPos} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {wild : Bool} {lb : Label} {ρ : Env} {s : St}
    {fr : FnFrame} {st : List CallFrame} {l : List Event} {x' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hA : AtTermF6At q μ F m o genv w d dead x cv cl Tr wild lb ρ s)
    (hfn : fr.fn = cl.f) (hlb : fr.blk = lb) (hρ : fr.env = ρ)
    (hpc : ∀ b, cl.fn.blocks[lb]? = some b → b.insts[fr.pc]? = none)
    (hM : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl x')) :
    (∃ lb' ρ', x'.1 = .exec (.fn (jumpFr cl.f lb' ρ')) st ∧
      ∀ X, cl.run X = .ret l (.ok (.inl (lb', ρ')), x'.2)) ∨
    (∃ r, x'.1 = .ret r st ∧ ∀ X, cl.run X = .ret l (.ok (.inr r), x'.2)) := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, hR, -, -, -⟩ := hH
  obtain ⟨b, vb, sc0, -, hb, -, -, -, -, -, -, -, -, -, -, -, -, hrun, -⟩ := hA
  obtain ⟨vb', -, sc0', -, -, -, -, -, hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  have hT := simpleTerm_of_termRel hterm
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hf
  have hb' : cl.fn.blocks[fr.blk]? = some b := hlb ▸ hb
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) fr.fn cl.fn fr.env b.term)).run o s := fun X => by
    rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm, hfn, hρ]
  rcases termB_of_machineT (Module.call {} m) hf' hb' (hpc b hb) hT hM with
    ⟨lb', ρ', hR', hx⟩ | ⟨r, hR', hx⟩
  · exact .inl ⟨lb', ρ', hfn ▸ hx, fun X => (hLX X).trans hR'⟩
  · exact .inr ⟨r, hx, fun X => (hLX X).trans hR'⟩

/-- **Case 3's jump, from the machine step** (`atTermF6At_run_of_machineT`'s jump arm composed with
`atTermF6At_jump`): at a `Reach6` terminator position, a continuing step to `x'` whose block run
jumps to `(lb', ρ')` (so `x'.1 = .exec (.fn (jumpFr cl.f lb' ρ')) st`) makes no event, keeps the
state, and is `AtBlockF6At … lb' ρ' s` at the successor, at the same `μ` (with `atTermF6At_jump`'s
Vellvm side). -/
theorem atTermF6At_step_jump {p : Equiv.Fragment.Prog} {ws : List FnWit} {Rq : VPos → List F6.Req6}
    {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {x : VPos} {cv : SegV} {cl : SegL} {wild : Bool}
    (hRqS : Equiv.Whole.F6.RqStd Rq) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {lb : Label} {ρ : Env} {s : St}
    {l : List Event} {x' : MCfg} {lb' : Label} {ρ' : Env}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hRx : F6.Reach6 p F x)
    (hA : AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      x cv cl (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) wild lb ρ s)
    (hL : ∀ X, cl.run X = .ret l (.ok (.inl (lb', ρ')), x'.2)) :
    l = [] ∧ x'.2 = s ∧ ∃ (tgt : block_id) (vbt : block dtyp) (st' : FusedS) (y : VPos),
      RM.find tgt cv.bmap = some vbt ∧
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
      F6.VStep6 (Equiv.Corr.lower p) F x y ∧ y.callers = x.callers ∧ y.log = x.log ∧
      F6.Reach6 p F y ∧ SegAt F (jumpV cv tgt vbt st') y ∧
      HeadF1 (Equiv.Corr.lower p) ws m F genv w d (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } ∧
      AtBlockF6At (Equiv.Corr.lower p) μ m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code }
        (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o y)
        (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) y
          { cl with run := fun X => blockL m o cl.f cl.fn (lb', ρ') s (GlueF4.declFix m X),
                    fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } ρ mem wild)
        (some y) wild lb' ρ' s :=
  atTermF6At_jump hRqS hC hp hH hRx hA (hL (haveI : Who := Who.main; Module.call {} m))

/-- **Case 3's return, from the machine step** (`atTermF6At_run_of_machineT`'s return arm composed
with `atTermF6At_retW`, `wild := true`): a continuing step to `x' = (.ret r st, _)` at a `Reach6`
terminator position makes the return clause `RetF6At`. -/
theorem atTermF6At_step_ret {p : Equiv.Fragment.Prog} {ws : List FnWit} {Rq : VPos → List F6.Req6}
    {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {x : VPos} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {lb : Label} {ρ : Env} {s : St} {l : List Event} {r : Ret} {x' : MCfg}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hRx : F6.Reach6 p F x)
    (hA : AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      x cv cl (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) true lb ρ s)
    (hL : ∀ X, cl.run X = .ret l (.ok (.inr r), x'.2)) :
    RetF6At (Equiv.Corr.lower p) F o μ x cv cl true Rq :=
  atTermF6At_retW hC hp hH hRx hA (hL (haveI : Who := Who.main; Module.call {} m))

/-- **Case 3's UB arm is vacuous under the `.inl` premise**: a terminator whose block run is an error
has no continuing machine step (`machineT_term_error` gives `.inr`). -/
theorem machineT_term_error_not_inl {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block}
    {st : List CallFrame} {s s' : St} {l l' : List Event} {e : Outcome} {x' : MCfg}
    (call : CallTarget → M Ret)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hpc : b.insts[fr.pc]? = none) (hT : SimpleTerm b.term = true)
    (hE : (haveI : Who := Who.main; blockStep (termB {} m call fr.fn fn fr.env b.term)).run o s =
      .ret l (.error e, s'))
    (hM : machineT {} m o (.exec (.fn fr) st, s) = .ret l' (.inl x')) : False := by
  rw [machineT_term_error call hf hb hpc hT hE] at hM
  cases hM

/-! ## 6. Case 3 of chain invariant C (`ArgvStrChain.ChainStep3`) -/

/-- **A frame at its terminator is past its block's instructions**: at `FrameF6At`'s witnesses, with
`headInst m fr = none`, the Vellvm code left is empty and the terminator position `AtTermF6At` holds
(`midBlockF6At_end`). -/
theorem atTermF6At_of_frame {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {fr : FnFrame}
    {isp : List Inst} {s : St}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true fr.blk isp fr.env s)
    (hos : s.os.started = false) (hT : headInst m fr = none) :
    (∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = none) ∧
    AtTermF6At (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) x cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x) true fr.blk fr.env s := by
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hpc : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = none := fun b hb => by
    simpa [headInst, hf, hb] using hT
  refine ⟨hpc, midBlockF6At_end hH hS hM hos ?_⟩
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, -, -, -, -, hins, hCR, -, -, -, -, -, -, -, -, -, -,
    -, hpos, -⟩ := hM
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have h0 := hpc b hb
  rw [hins, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h0
  have hisr : isr = [] := by
    cases isr with
    | nil => rfl
    | cons i is => simp at h0
  subst hisr
  cases hCR
  exact hpcode

/-- **Case 3 of chain invariant C** (`ArgvStrChain.ChainStep3`):
from a related, reached configuration at a function frame past its block's
instructions (`headInst m fr = none`), a machine step that continues,
`machineT {} m (oracleOf6 p m "todo") y = .ret l' (.inl y')` (ChainStepIn's premise), reaches a
related configuration.

* **Jump** (`br`, `condBr`, `switch`): `y'` is the successor's entry `jumpFr cl.f lb' ρ'` above the
  same frames. Its `FrameF6At` is at the prefix `[]` (`atBlockF6At_mid`) after `atTermF6At_step_jump`,
  at the same `μ` and link `lk` and Vellvm's next position `y` (one `VStep6`, the same callers and
  log). The suspended frames move by `StackMove` (`μ' = μ`, that `VStep6`, `LogExt.refl`).
* **Return** (`ret`, `ret void`): `y'` is `.ret r st`, whose clause `RetF6 … lk r s'` at the same `μ`
  and `x` is `RetPin3` applied to `atTermF6At_step_ret`'s `RetF6At` (link `lk`); the frames below
  are unchanged.
* **UB** (`unreachable`, `br`/`switch` on poison): no `.inl` step (`machineT_term_error_not_inl`),
  so the premise above excludes it.

`StackMove` (`ArgvStrChain`) and `RetPin3` are named premises, discharged with `CallerF6`'s and
`RetF6`'s pinning (`retPin3`: `chainStep3_of_stackMove`). `accessFree` is not used. -/
theorem chainStep3_of (hSM : ∀ p m, StackMove p m (F6.oracleOf6 p m "todo"))
    (hRP : ∀ p m, RetPin3 p m (F6.oracleOf6 p m "todo")) : ChainStep3 := by
  intro p ws m F genv f fn l s1 _hSet y y' l' _hy hCh _hAF hK hstep
  obtain ⟨fr, st, hy1, hT⟩ := hK
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨μ, x, lk, hCtx, hFr, hSt⟩ := hCh
  obtain ⟨cv, cl, isp, hLk, hfn, hlen, hS, d, w, hH, hG, hGLog, hLib, hM, hos, hRx⟩ := hFr
  obtain ⟨hC, hp, -⟩ := id hCtx
  obtain ⟨hpc, hA⟩ := atTermF6At_of_frame hH hS hfn hlen hM hos hT
  rcases atTermF6At_run_of_machineT hH hA hfn.symm rfl rfl hpc hstep with
    ⟨lb', ρ', hx1, hL⟩ | ⟨r, hx1, hL⟩
  · obtain ⟨-, hs', tgt, vbt, st', yv, -, -, hv, hcal, hlog, hRy, hSy, hHy, hAt⟩ :=
      atTermF6At_step_jump F6.rqStd_rq6 hC hp hH hRx hA hL
    obtain ⟨y1', s'⟩ := y'
    simp only at hx1 hs'
    subst hx1 hs'
    have hLk' : LinkSeg lk (jumpV cv tgt vbt st')
        { cl with run := fun X => blockL m (F6.oracleOf6 p m "todo") cl.f cl.fn (lb', ρ') s'
                    (GlueF4.declFix m X),
                  fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code } := by
      cases lk <;> exact hLk
    refine ⟨μ, yv, lk, hCtx, ⟨jumpV cv tgt vbt st',
      { cl with run := fun X => blockL m (F6.oracleOf6 p m "todo") cl.f cl.fn (lb', ρ') s'
                  (GlueF4.declFix m X),
                fuel := Equiv.Whole.RelF1.nCalls vbt.blk_code }, [], hLk', rfl, rfl, hSy, d, w, hHy,
      hG, hGLog, hLib, atBlockF6At_mid hHy hAt, hos, hRy⟩, ?_⟩
    exact hSM p m ws F genv μ μ x yv lk st hSt (Equiv.Bridge.MemMap.Le.refl μ)
      (.step hv (.refl _)) hcal (hlog ▸ Equiv.Whole.RunHypF3.LogExt.refl _)
  · have hRet := atTermF6At_step_ret hC hp hH hRx hA hL
    have hL0 : ∀ X, cl.run X = .ret [] (.ok (.inr r), y'.2) := by
      obtain ⟨v, w', st', s'', μ', -, -, -, hrun, -⟩ := hRet
      intro X
      have h := (hL X).symm.trans (hrun X)
      injection h with h1 h2
      subst h1
      exact hL X
    obtain ⟨y1', s'⟩ := y'
    simp only at hx1
    subst hx1
    exact ⟨μ, x, lk, hCtx,
      .inl ⟨hRP p m ws F genv μ x lk w d cv cl r s' hLk hH hS hRx hRet hL0, hSt⟩⟩

/-- **Case 3 with the return pin discharged** (`retPin3`): only
`StackMove` stays a premise. -/
theorem chainStep3_of_stackMove (hSM : ∀ p m, StackMove p m (F6.oracleOf6 p m "todo")) :
    ChainStep3 :=
  chainStep3_of hSM (fun p m => retPin3 p m _)

/-- **Case 3, closed**: `StackMove` is `stackMove_todo`
(`ArgvStrChainCaller`), so `ChainStep3` has no premise. -/
theorem chainStep3 : ChainStep3 := chainStep3_of_stackMove stackMove_todo

end Equiv.Whole.ArgvStrEq
