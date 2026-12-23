import Equiv.Whole.CallRetResumeG8csUncond
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc ArgcFileOk PadG)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Entry6 initAns6 oracleOf6 Reach6 RunHypF6 AddrAdmissible VStep6 VSteps6 Rq6 OracleFrom6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-!
# g8_callee_store: the resume position pinned

`CallRetResumeG8csUncond.g8cs_resume_rf6_reached_full` gives a position `x2` back in @main
(`x2.callers = []`) after @put's `ret void`, with `R_F6R … true`, but does not say where in @main.
This file pins it: `x2.top.code = csMainB0.blk_code.drop 4`, the `%q` load right after the call.

The pin is a `VStep` inversion at @put's terminator, in the style of
`ReachTwoFrameF6.g8ret_resume_pc`. In `CallRetResumeG8csF6.g8cs_resume`'s success case
`x2` is one `VStep6` from a position `y'` with empty code and one caller. `vstep_of6` rules out a
library step, `RunHypG8csF6State.step_nil` leaves a jump (callers unchanged, impossible as `x2` has
none) or the pop `x2.top = cl.frm` of `y'.callers = [cl]`, and the reached invariant
`RunHypG8csF6State.reach_g8csInv` gives `cl.frm.code = csMainB0.blk_code.drop 4`.

`g8cs_resume_pin` is `g8cs_resume` with the extra conjunct (same proof, plus the pin in the success
branch). `g8cs_resume_rf6_reached_pin` and `g8cs_resume_rf6_reached_pin_full` are the corollaries
`g8cs_resume_rf6_reached` and `g8cs_resume_rf6_reached_full` with the conjunct; the other disjuncts
(the disclosed LLVM2Lean UB/`ok` alternatives) are unchanged.
-/

namespace Equiv.Whole.CallRetResumeG8csPin
open Equiv.Whole.RunHypG8csF6 (csP csV csM csPutDf csMainDf csPutB0 csMainB0 inF6_cs lower_cs corrP_cs
  cs_facts putName_ne_main G8csFacts runHypF6_g8cs_of callPut)
open Equiv.Whole.RunHypG8csF6State (step_nil vstep_of6 reach_g8csInv)
open Equiv.Whole.CallRetResumeG8csF6 (walkStep6W_of_parts g8cs_call_rf6_reached)
open Equiv.Whole.CallRetResumeG8csUncond (g8csFacts_of_reach)

/-- **The resume into @main, pinned** (`CallRetResumeG8csF6.g8cs_resume` with
`x2.top.code = csMainB0.blk_code.drop 4`): from a related position `x` in @main at `wild := true`,
either the run steps to `x1` one frame deep (@put) and on to `x2` back in @main at the `%q` load
after the call, with `R_F6R … true` at `x2`, or one of the disclosed LLVM2Lean alternatives
holds. -/
theorem g8cs_resume_pin (file : String) {ws : List FnWit} {F : FTab} {genv : rmap dvalue} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (hC : CorrWith ws (Equiv.Corr.lower csP) csM)
    (hrun : RunHypF6 csP) (hx : x.callers = [])
    (hR : R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ x cv cl true) :
    (∃ (μ2 : MemMap) (x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
      VSteps6 (Equiv.Corr.lower csP) F x x1 ∧ x1.callers.length = 1 ∧
      VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
      x2.top.code = csMainB0.blk_code.drop 4 ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) ∨
    (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl.run X = .ret [] (.ok r, s')) ∨
    (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
      ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
       (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s')))) := by
  have hp := inF6_cs
  have hc := corrP_cs
  have hLib := Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp hrun.2.1
  have hlock := Equiv.Whole.GlueF6FullParts.blockLock6F_of_F6W hp hc hC hrun F genv
    (oracleOf6 csP csM file) hLib.1
  have hS := hlock μ x cv cl hR
  have hnb : ∀ z, VSteps6 (Equiv.Corr.lower csP) F x z → ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
    fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR.2 hz)
  rcases hS with (h1 | h2 | h3 | h4 | h5) | h6 | h7 | h8 | h9
  · obtain ⟨v, w, st', s', μ', -, -, -, hL, -⟩ := h1
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨-, msg', s', -, hL⟩ := h2
    exact .inr (.inl ⟨msg', s', hL⟩)
  · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := h3
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, hle1, x1, hxx1, hl1, -, ⟨n0, hent⟩, hres⟩ := h4
    have hl : x1.callers.length = 1 := by rw [hl1, hx]; rfl
    have hx1 : x1.callers ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
    -- @put's walk to its terminator
    have hp' := inF6_cs
    have hLO := hLib.1
    have hW : Equiv.Whole.RelF6Lock.WalkStep6 csP ws csM F genv (oracleOf6 csP csM file) true :=
      walkStep6W_of_parts (Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W hp' hc hC hrun) F genv _ hLO
    have hG : Equiv.Whole.ReachTwoFrameF6.InDef csPutDf x1.top := by
      rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hent.2 with ⟨h0, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · exact absurd h0 hx1
      · exact hG
    obtain ⟨b, hb, k, hk⟩ := Equiv.Whole.ReachTwoFrameF6.inDef_drop hG
    obtain ⟨-, -, -, -, -, -, -, -, hgb, -, -, -, ⟨mdI, mdS, hpb⟩, -⟩ := cs_facts
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    have hnc : Equiv.Whole.RelF4.nUCalls x1.top.code = 0 := by
      rw [hk, hpb]
      rcases k with _ | _ | _ | k <;>
        simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
    rcases Equiv.Whole.ReachDriverF6.walkSteps6_R csP ws csM F genv (oracleOf6 csP csM file) hent
        x1.top.code [] (Equiv.Whole.ReachDriverF6.preSteps6_of_walkStep6 csP ws csM F genv _ hW hnc)
        (List.append_nil _).symm with
      ⟨μ2, y, hle2, hxy, hcy, hlogy, hyt, hR2⟩ | ⟨-, msg', s', -, hL⟩ | ⟨z, hz, -, hb⟩
    · -- the lock at @put's `ret void`
      have hnb2 : ∀ z, VSteps6 (Equiv.Corr.lower csP) F y z →
          ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
        fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR2.2 hz)
      rcases hlock μ2 y _ _ hR2 with (g1 | g2 | g3 | g4 | g5) | g6 | g7 | g8 | g9
      · obtain ⟨v, w, st', s', μ', hV, ⟨⟨fm, hfm⟩, hls⟩, hgl, hL, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG,
          hAF, y', hyy', hy'c, hy't, hrt, hLE, hLM, hSL, hAI, hLK⟩ := g1
        obtain ⟨x2, hx2, hx2c, -, n', -, hR3⟩ :=
          hres μ' v w st' fm s' y' (hle2.trans hle) hval hwk
            (Equiv.Whole.F6Mutations.vsteps6_trans hxy hyy') (hy'c.trans hcy) hy't hrt hfm hls hgl hFB hAF
            (hMI fm hfm) hSK hFK hKG (hlogy.trans hLE) hLM hSL hAI hLK
        -- the pin: `x2` is the pop of @put's frame, so it resumes at the caller's saved code
        have hy'R : Reach6 csP F y' :=
          Equiv.Whole.F6Mutations.Reach6.steps hent.2 (Equiv.Whole.F6Mutations.vsteps6_trans hxy hyy')
        have hx2n : x2.callers = [] := hx2c.trans hx
        have hy'1 : y'.callers.length = 1 := by rw [hy'c.trans hcy]; exact hl
        have hpin : x2.top.code = csMainB0.blk_code.drop 4 := by
          rcases step_nil (vstep_of6 hy'R hx2).1 hy't with ⟨hcc, -⟩ | ⟨c0, cs0, hcl, hc2, htop, -⟩
          · rw [← hcc, hx2n] at hy'1; simp at hy'1
          · have hcs0 : cs0 = [] := hc2.symm.trans hx2n
            subst hcs0
            rw [htop]
            exact ((reach_g8csInv hy'R).2 c0 hcl).1
        refine .inl ⟨μ', x1, x2, _, _, hxx1, hl, ?_, hx2n, hpin, hR3⟩
        exact Equiv.Whole.F6Mutations.vsteps6_trans hxy
          (Equiv.Whole.F6Mutations.vsteps6_trans hyy' (.step hx2 (.refl _)))
      · obtain ⟨-, msg', s', -, hL⟩ := g2
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
      · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := g3
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inr ⟨_, s', hL⟩⟩))
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, x3, _, hl3, _, ⟨_, hR3⟩, _⟩ := g4
        rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hR3.2 with ⟨h0, -⟩ |
          ⟨cl3, -, -, -, -, -, -, -, -, h0, -⟩
        · rw [h0, hcy] at hl3; rw [hl] at hl3; simp at hl3
        · rw [h0, hcy, hl] at hl3; simp at hl3
      · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 g5
        exact absurd hb (hnb2 z hz)
      · obtain ⟨z, hz, -, hb⟩ := g6
        exact absurd hb (hnb2 z hz)
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := g7
        obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
        obtain ⟨-, -, hnd, -⟩ := cs_facts
        rw [lower_cs, hnd] at hvd
        simp [Equiv.Corr.keptDecls] at hvd
      · exact absurd g8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib _)
      · obtain ⟨-, msg', s', -, hL⟩ := g9
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
    · exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
    · exfalso
      exact GlueF6Step.runHypF6_not_bad6 hrun
        (Equiv.Whole.F6Mutations.Reach6.steps hent.2 hz) hb
  · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 h5
    exact absurd hb (hnb z hz)
  · obtain ⟨z, hz, -, hb⟩ := h6
    exact absurd hb (hnb z hz)
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h7
    obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
    obtain ⟨-, -, hnd, -⟩ := cs_facts
    rw [lower_cs, hnd] at hvd
    simp [Equiv.Corr.keptDecls] at hvd
  · exact absurd h8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib cl)
  · obtain ⟨-, msg', s', -, hL⟩ := h9
    exact .inr (.inl ⟨msg', s', hL⟩)

/-- **The resume into @main, reached at `wild := true`, pinned** (`g8cs_resume_rf6_reached` with
`x2.top.code = csMainB0.blk_code.drop 4`). Conditional on `hI`. -/
theorem g8cs_resume_rf6_reached_pin (file : String) (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ2 : MemMap) (y x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
        y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        VSteps6 (Equiv.Corr.lower csP) F y x1 ∧ x1.callers.length = 1 ∧
        VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
        x2.top.code = csMainB0.blk_code.drop 4 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s')) ∨
      (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
        ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
         (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s'))))) := by
  obtain ⟨ws, F, genv, f, fn, s1, n, _cv, hC, hmi, hf, hi, h⟩ := g8cs_call_rf6_reached file hI
  have hrun := runHypF6_g8cs_of hI
  refine ⟨ws, F, genv, f, fn, s1, n, hmi, hf, hi, ?_⟩
  rcases h with ⟨μ, y, hy, hyc, hR⟩ | hub
  · rcases g8cs_resume_pin file hC hrun hy hR with
      ⟨μ2, x1, x2, cv2, cl2, hyx1, hl1, hx12, hx2, hpin, hR2⟩ | hub | hok | hcal
    · exact .inl ⟨μ2, y, x1, x2, cv2, cl2, hy, hyc, hyx1, hl1, hx12, hx2, hpin, hR2⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl hok))
    · exact .inr (.inr (.inr hcal))
  · exact .inr (.inl hub)

/-- **The resume into @main, pinned, with no premise** (`g8cs_resume_rf6_reached_pin` at
`g8csFacts_of_reach`): `CallRetResumeG8csUncond.g8cs_resume_rf6_reached_full` with
`x2.top.code = csMainB0.blk_code.drop 4`, the `%q` load after the call. -/
theorem g8cs_resume_rf6_reached_pin_full (file : String) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ2 : MemMap) (y x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
        y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        VSteps6 (Equiv.Corr.lower csP) F y x1 ∧ x1.callers.length = 1 ∧
        VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
        x2.top.code = csMainB0.blk_code.drop 4 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s')) ∨
      (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
        ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
         (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s'))))) :=
  g8cs_resume_rf6_reached_pin file g8csFacts_of_reach

end Equiv.Whole.CallRetResumeG8csPin
