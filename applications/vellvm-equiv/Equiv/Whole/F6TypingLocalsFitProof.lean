import Equiv.Whole.F6TypingLocalsFitStep

/-!
# Stage 1's assembly: `localsFit_of_leaves`

`localsFit_of_pieces` proves `localsFit_of_leaves_stmt` (both run statements, `frmTyped_reach6_stmt`
and `localsFit_reach6_stmt`, from the five leaves) by induction over `VSteps6` from `@main`'s entry,
carrying `LocalsInv` (`F6TypingLocalsFitStep.lean`): the top frame's definition `d` and the caller
chain, each caller with its definition, its call site and its `callPost` continuation. The step
cases are named statements in `F6TypingLocalsFitStep.lean`, premises here until each is proved:

* `EntryFits` (entry), `JumpStepFits` (`VStep.jump`, with `PhiRunLeaf`), `LibStepFits`
  (`LibCallStep`, with `LibResultLeaf`).
* `InstrStepFits` (`VStep.instr`, with `LoadFitsLeaf`).
* `CallEntryFits` (`VStep.call`'s entry locals).
* `RetStepFits` (`VStep.ret`'s caller locals, with `RetEvalLeaf`, `RetVoidLeaf`).

The call case's liveness and call-site link, and the reachability of every new `cur`, are proved
here (`liveD_callee`, `reachIds_init`, `CodeSuffix`).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos VFrm VCaller VStep EvalTo isCall)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `StackOk` gives every caller frame `FrmFits`. -/
theorem StackOk.frmFits {q : mcfg dtyp} :
    ∀ {g : function_id} {cs : List VCaller}, StackOk q g cs → ∀ c ∈ cs, FrmFits q c.frm (locals c.st)
  | _, [], _, _, hc => by cases hc
  | _, c :: cs, ⟨dc, ⟨hdc, hbm, _, _, hE, _⟩, hS⟩, c', hc' => by
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨dc, hdc, hbm, hE⟩
    · exact StackOk.frmFits hS c' hc'

/-- A `Reach6` position steps to a `Reach6` position. -/
theorem reach6_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach6 p F x)
    (hxy : VStep6 (Equiv.Corr.lower p) F x y) : Reach6 p F y := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  refine ⟨fv, a, s0, x0, ht, he, ?_, h1, h2, h3, h4⟩
  clear ht he h1 h2 h3 h4
  induction hs with
  | refl => exact .step hxy (.refl _)
  | step h _ ih => exact .step h (ih hxy)

section Step

variable {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab}

/-- **One `VStep6` keeps `LocalsInv`**, given the step pieces and the leaves they take. -/
theorem localsInv_step (hIn : InstrStepFits) (hCE : CallEntryFits) (hRS : RetStepFits)
    (hJS : JumpStepFits) (hLS : LibStepFits) (hLoad : LoadFitsLeaf) (hRet : RetEvalLeaf)
    (hPhi : PhiRunLeaf) (hLib : LibResultLeaf) (hVoid : RetVoidLeaf)
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hty : TyOkD (Equiv.Corr.lower p) = true) {x y : VPos} (hR : Reach6 p F x)
    (hI : LocalsInv (Equiv.Corr.lower p) x) (h : VStep6 (Equiv.Corr.lower p) F x y) :
    LocalsInv (Equiv.Corr.lower p) y := by
  obtain ⟨d, hT, hS⟩ := hI
  rcases h with ⟨⟨hs, -, hpin⟩ | ⟨hl, hlo⟩, hg⟩
  · by_cases hcall : ∃ i c, x.top.code = i :: c ∧ isCall i = true
    · -- A call: `CallPin` names the callee and the arguments.
      obtain ⟨i, c, hcode, hic⟩ := hcall
      obtain ⟨id, dt, argsE, anns, obs, md, dvs, dfg, b0, rfl, hdfg, -, hargs, rfl⟩ :=
        hpin i c hcode hic
      obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
      obtain ⟨b, pre, hb, hbc⟩ :=
        (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (reach4_of_reach6 hR)).1
      have hi : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE
          anns obs), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
      have hb' : Equiv.Corr.findBlock x.top.cur (blks (df_instrs d)) = some b := by
        rw [← Equiv.Whole.CallGlue.findBlock_ocfg_map, ← hbm]; exact hb
      refine ⟨dfg, ⟨hdfg, rfl, liveD_callee hd (mem_reachB hcur hb') hi rfl,
        reachIds_init _ _, hCE p m F x d dfg id dt argsE anns obs md dvs c hc hp hty hR
          ⟨hd, hbm, hlive, hcur, hE⟩ hcode hdfg hargs⟩, d, ?_, hS⟩
      exact ⟨hd, hbm, hlive, hcur, hE, id, dt, argsE, anns, obs, md, b, hb, hi, rfl⟩
    · cases hs with
      | instr fr i c cs s s' log log' hcode hic hrun _ =>
        obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
        exact ⟨d, ⟨hd, hbm, hlive, hcur,
          hIn hLoad p m F _ d i c s' hc hp hty hR hd hbm hlive hcur hE hcode hic hrun⟩, hS⟩
      | call fr i c cs s s1 log dt cc fv args kV dfg b0 hcode hic =>
        exact absurd ⟨i, c, hcode, hic⟩ hcall
      | jump fr cs s s' s'' log tgt b hcode hrun hb hphi =>
        obtain ⟨hreach, hE'⟩ := hJS hPhi p m F _ d tgt b s' s'' hc hp hty hR hT hcode hrun hb hphi
        obtain ⟨hd, hbm, hlive, -, -⟩ := hT
        exact ⟨d, ⟨hd, hbm, hlive, hreach, hE'⟩, hS⟩
      | ret fr c cs s s2 s3 log v fm hcode hrun _ hk =>
        obtain ⟨dc, hdc, hS'⟩ := hS
        have hE' := hRS hRet hVoid p m F _ c cs d dc s2 s3 v fm hc hp hty hR rfl hT hdc hcode hrun hk
        obtain ⟨hd, hbm, hlive, hcur, -, -⟩ := hdc
        exact ⟨dc, ⟨hd, hbm, hlive, hcur, hE'⟩, hS'⟩
  · have hE' := hLS hLib p m F x y d hc hp hty hR hT ⟨.inr ⟨hl, hlo⟩, hg⟩ hl hlo
    cases hl with
    | intr fr i c cs s s' log log' =>
      obtain ⟨hd, hbm, hlive, hcur, -⟩ := hT
      exact ⟨d, ⟨hd, hbm, hlive, hcur, hE'⟩, hS⟩
    | io fr i c cs s s1 s' log =>
      obtain ⟨hd, hbm, hlive, hcur, -⟩ := hT
      exact ⟨d, ⟨hd, hbm, hlive, hcur, hE'⟩, hS⟩

/-- **`LocalsInv` along `VSteps6`**, from a `Reach6` position. -/
theorem localsInv_steps (hIn : InstrStepFits) (hCE : CallEntryFits) (hRS : RetStepFits)
    (hJS : JumpStepFits) (hLS : LibStepFits) (hLoad : LoadFitsLeaf) (hRet : RetEvalLeaf)
    (hPhi : PhiRunLeaf) (hLib : LibResultLeaf) (hVoid : RetVoidLeaf)
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hty : TyOkD (Equiv.Corr.lower p) = true) {x z : VPos}
    (hs : VSteps6 (Equiv.Corr.lower p) F x z) :
    Reach6 p F x → LocalsInv (Equiv.Corr.lower p) x → LocalsInv (Equiv.Corr.lower p) z := by
  induction hs with
  | refl => exact fun _ h => h
  | step h1 _ ih =>
    intro hR hI
    exact ih (reach6_step hR h1)
      (localsInv_step hIn hCE hRS hJS hLS hLoad hRet hPhi hLib hVoid hc hp hty hR hI h1)

end Step

/-- **Stage 1's assembly**: the two run statements from the five leaves, given the six step
pieces. -/
theorem localsFit_of_pieces (hIn : InstrStepFits) (hCE : CallEntryFits) (hRS : RetStepFits)
    (hEF : EntryFits) (hJS : JumpStepFits) (hLS : LibStepFits) : localsFit_of_leaves_stmt := by
  intro hLoad hRet hPhi hLib hVoid
  have key : ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos), CorrP p m →
      (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
      Reach6 p F x → LocalsInv (Equiv.Corr.lower p) x := by
    intro p m F x hc hp hty hR
    obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hR
    have hR0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
    obtain ⟨d, hd⟩ := hEF p m F fv a s0 x0 hc hp hty he h3
    have hnil : x0.callers = [] := by
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, rfl⟩ := he; rfl
    have hI0 : LocalsInv (Equiv.Corr.lower p) x0 := ⟨d, hd, by rw [hnil]; trivial⟩
    exact localsInv_steps hIn hCE hRS hJS hLS hLoad hRet hPhi hLib hVoid hc hp hty hs hR0 hI0
  refine ⟨fun p m F x hc hp hty hR => ?_, fun p m F x hc hp hty hR => ?_⟩
  · obtain ⟨d, ⟨hd, hbm, hlive, hcur, hE⟩, -⟩ := key p m F x hc hp hty hR
    exact ⟨d, hd, hbm, hlive, hcur, hE⟩
  · obtain ⟨d, ⟨hd, hbm, -, -, hE⟩, hS⟩ := key p m F x hc hp hty hR
    exact ⟨⟨d, hd, hbm, hE⟩, hS.frmFits⟩

end Equiv.Whole.F6Typing
