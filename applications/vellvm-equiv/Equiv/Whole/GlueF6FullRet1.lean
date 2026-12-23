import Equiv.Whole.RunHypTplF6
import Equiv.Whole.F6RunHypInstF4
import Equiv.Ops.MemInvInitMainExamples
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6` on `ret1.ll`, through the template

This serves the full `CorrP` witness of rule 6. `ret1.ll` (`stage0/fidelity/ret1.ll`) is
`define i32 @main() { ret i32 1 }`: one block with empty code and a `ret` terminator. Its `RunHypF6`
goes through the template `RunHypTplF6.runHypF6_of_tpl`:

* `r1Layout`: `@main` is `ret1Df`, its entry block `r1B0` and `bs = [r1B0]`. The block has no
  instruction, so the layout is call-free.
* `r1I`: the trivial table. `TplInstr` holds outright, and `TplJump` is void (`ret` never jumps).
* `headOk_nil`: at a position whose code is empty, every clause of `HeadOk` holds. That includes
  clause 7 `NoInboundsWild` (`inbWild`), since there is no `getelementptr`. Every reached position of
  `ret1.ll` is one of these: its code is `r1B0.blk_code.drop k = []`.
* `notBadPlaceInit_r1`: `AddrAdmissible`'s initialisation half. There is no global, and `@main`'s
  address is below `lowBound`.
* `runHypF6_ret1 : RunHypF6 ret1P`.

This is the missing premise of rule 6's `CorrP` witness (`GlueF6FullExamples.corrP_witness`,
`(ret1P, retM, "ret.ll")`). With `runHypF6_ret1`, every premise but `CorrP` is proved.
-/

namespace Equiv.Whole.GlueF6FullRet1
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.ExamplesRunF1 (ret1P ret1V ret1M lower_ret1)
open Equiv.Ops.MemInvInitMainExamples (ret1Df ret1_defs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Empty code: every head clause holds -/

/-- **At a position with empty code, every clause of `HeadOk` holds**: each clause names the head
instruction (`load`, `store`, `alloca`, `getelementptr`, `ptrtoint`, `icmp` or a call), and there
is none. -/
theorem headOk_nil {q : mcfg dtyp} {F : FTab} {x : VPos} (hc : x.top.code = []) : HeadOk q F x := by
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hM : GlueF4.headMemIntr x = none := by unfold GlueF4.headMemIntr; rw [hc]
  have hO : headAccessOps x = [] := by unfold headAccessOps; rw [hA, hM]; rfl
  refine HeadOk.ofNoCall (fun i c h => by rw [hc] at h; cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact F6RunHypInstF4.not_bad_nil (y := GlueF4.withLogG q x) hc
  · rintro ⟨_, _, _, _, _, _, _, _, _, h, _⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at h; rw [hc] at h; cases h
  · rintro ⟨_, _, _, _, _, _, _, _, _, h, _⟩
    rw [hc] at h; cases h
  · rintro ⟨_, _, _, _, _, _, _, h, _⟩
    rw [hc] at h; cases h
  · rintro ⟨o, _, ho, _⟩
    rw [hO] at ho; cases ho
  · rintro (⟨o, _, _, _, ho, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩)
    · have : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
      rw [this] at ho; cases ho
    · rw [hA] at h; cases h
    · rw [hc] at h; cases h
  · rintro ⟨o, _, _, _, ho, _⟩
    rw [hO] at ho; cases ho
  · rintro (⟨_, ⟨_, _, _, _, _, _, _, _, _, h, _⟩, _⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, h, _⟩, _⟩) <;>
      (rw [hc] at h; cases h)
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    rw [hc] at h; cases h

/-! ## The layout -/

/-- `ret1.ll`'s entry (and only) block. -/
def r1B0 : block dtyp := (blks (df_instrs ret1Df))[0]!

set_option maxRecDepth 10000 in
theorem r1_facts : RM.find (init (df_instrs ret1Df)) (ocfg_map (blks (df_instrs ret1Df))) = some r1B0 ∧
    r1B0.blk_code = [] ∧ ∃ iid t op md, r1B0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨by unfold r1B0 ret1Df ret1V; rfl, by unfold r1B0 ret1Df ret1V; rfl, _, _, _, _, by unfold r1B0 ret1Df ret1V; rfl⟩

/-- **`ret1.ll`'s layout**: one block, `r1B0`, with no instruction. -/
def r1Layout : Layout ret1P where
  df := ret1Df
  b0 := r1B0
  bs := [r1B0]
  defs := by rw [lower_ret1]; exact ret1_defs
  find0 := r1_facts.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; rw [r1_facts.2.1] at hi; cases hi

/-- **`ret1.ll`'s table**: trivial. -/
def r1I (_ : block dtyp) (_ : Nat) (_ : VPos) : Prop := True

theorem r1_entry : TplEntry r1Layout r1I := fun _ _ _ _ _ _ _ _ => trivial

theorem r1_instr : TplInstr r1Layout r1I := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

theorem r1_jump : TplJump r1Layout r1I := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [r1B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨-, -, iid, t, op, md, hret⟩ := r1_facts
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `ret1.ll` satisfies the template invariant.** -/
theorem reach_r1_tpl : ∀ F x, Reach6 ret1P F x → TInv r1Layout r1I x :=
  reach6_tpl r1Layout r1I r1_entry r1_instr
    (tplLib_of_callFree r1Layout (fun b hb i hi => by
      have hb : b ∈ [r1B0] := hb
      rw [List.mem_singleton] at hb; subst hb; rw [r1_facts.2.1] at hi; cases hi) r1I) r1_jump

/-! ## Module initialisation -/

set_option maxRecDepth 100000 in
theorem modF4_r1 : Equiv.Ops.MemInvInitF4.ModF4 (lower ret1P) ret1M where
  globals := by rw [lower_ret1]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_ret1]; decide +kernel
  nodup := by rw [lower_ret1]; decide +kernel
  noKernel := by decide +kernel

theorem lowBound_r1 : Equiv.Ops.MemInvInitF4.lowBound (lower ret1P) < 100 := by
  rw [lower_ret1]; decide +kernel

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `ret1.ll`**: no global, and `@main`'s address is below
`lowBound`. By `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_r1 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower ret1P) F s0 a) : ¬ BadPlaceInit (lower ret1P) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_r1 (by rw [lower_ret1]; decide +kernel)
    (by rw [lower_ret1]; decide +kernel) _ ret1Df rfl
    (by rw [lower_ret1, ret1_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ret1Df ret1V; rfl)
    (by have := lowBound_r1; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_ret1]; decide +kernel)) F s0 a hP

/-! ## `RunHypF6` -/

/-- **`RunHypF6` on `ret1.ll`**, by the template: every reached position has empty code
(`reach_r1_tpl`), so `headOk_nil` gives every run clause there, clause 7 `NoInboundsWild`
included; `notBadPlaceInit_r1` gives the initialisation half of `AddrAdmissible`. -/
theorem runHypF6_ret1 : RunHypF6 ret1P :=
  runHypF6_of_tpl r1Layout r1I reach_r1_tpl
    (fun _ x b k _ hb _ hcode _ => by
      have hb : b ∈ [r1B0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact headOk_nil (by rw [hcode, r1_facts.2.1]; exact List.drop_nil))
    (fun F _ a s0 _ _ _ hP => notBadPlaceInit_r1 F s0 a hP)

end Equiv.Whole.GlueF6FullRet1
