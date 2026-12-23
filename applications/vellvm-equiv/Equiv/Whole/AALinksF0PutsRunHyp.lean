import Equiv.Whole.AALinksF0PutsExamples
import Equiv.Whole.F6Cover
import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.EntryF6VEntryPin
import Equiv.Whole.F6EntryF0Examples
import Equiv.Whole.PutsArgSingleF6
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6AA` on `putsglobal.ll` and a reached instance of `AALeaves.hPuts`

`putsglobal.ll` (`@s = c"hi\00"`, `@main` calls `puts(@s)` and returns) is in `InF6` and calls
`puts`, so `AALinksF0Puts.hPuts_F0` applies to it, and `hPuts_F0_global` is the reached instance.

* `runHypF6_global`: `RunHypF6` by `F6Cover.runHypF6_of_typed`. F4's run hypotheses come from
  `FnF4RunHypNoMem.runHypF4_quiet` (no memory instruction). The reached positions are the
  `puts(@s)` head and the empty code after it (`global_pos`, over `PutsF4Examples.gpos_steps`).
  Neither accesses, mallocs or frees, so `NoWildAccess`, `NoDanglingObs` and `BadPlace` are trivial.
  `notBadPlaceInit_global` is `BadPlaceInit`'s initialisation arm: `@s`, `@main` and the declaration
  `@puts` are placed below `lowBound` with LLVM2Lean alignment `1` (as `RunHypG8cgF6`).
* `noRelocObs_global`: no `malloc` runs, so the log stays empty and no `RelocAid` holds.
* `runHypF6AA_global := F6FullAA.runHypF6AA_of runHypF6_global noRelocObs_global`.
* `global_puts_reached_F0`: the chosen entry (`F6EntryF0.F0_spec` at `global_entry`) is reached at
  `F0 globalP`, and its code is `[puts(@s)]`. So `CallPuts6`'s head is reached at that table.
* **Instance** `hPuts_F0_global`: `hPuts_F0` at `globalP`, with every premise discharged (`InF6`,
  `runHypF6AA_global`, `PutsArgSingleF6.putsArgSingle`).
* **Mutation**: `AALinksF0PutsExamples.putsArgSingle_needed` (a wildcard `puts` argument whose byte
  is owned by an unlogged allocation falsifies `PutsByteOwned`'s body).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.AALinksF0PutsRunHyp

open Equiv.Whole.PutsF4Examples

set_option maxRecDepth 100000 in
theorem quiet_global : FnF4RunHypNoMem.quietD (lower globalP) = true := by
  rw [lower_global]; decide +kernel

set_option maxRecDepth 100000 in
theorem noStore_global : F6Cover.noStoreD (lower globalP) = true := by
  rw [lower_global]; decide +kernel

theorem runHypF4_global : GlueF4.RunHypF4 globalP :=
  FnF4RunHypNoMem.runHypF4_quiet quiet_global putsDefined_global

set_option maxRecDepth 100000 in
theorem typedRunF4_global : F6Cover.TypedRunF4 globalP :=
  ⟨F6Cover.storeInRange_of_noStore noStore_global (F6Cover.noPtrToInt_F4 inF4_global),
    F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_global]; decide +kernel)
      (by rw [lower_global]; decide +kernel)⟩

/-- The reached positions of `putsglobal.ll`: the `puts(@s)` head at `@main`'s entry, or empty
code. -/
theorem global_pos {F : FTab} {x : VPos} (hR : Reach6 globalP F x) :
    (∃ md, x.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global putsId)) [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md)] ∧
      x.log = fun _ => none) ∨
    x.top.code = [] := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, -⟩ := reach4_of_reach6 hR
  have he' := he
  rw [lower_global] at he'
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, hal, hst, rfl⟩ := he'
  rw [global_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [global_find] at hfind
  cases hfind
  have hpos := gpos_steps (x0 := ⟨entryFrm globalDf globalB0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩)
    rfl rfl rfl (.inl rfl) hs
  rcases hpos with rfl | ⟨hc', -, -⟩
  · obtain ⟨md', hcode⟩ := global_code
    exact .inl ⟨md', hcode, rfl⟩
  · exact .inr hc'


section heads
variable {x : VPos} {md : List (metadata dtyp)}

abbrev putsHead (md : List (metadata dtyp)) : VInstrT :=
  ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global putsId)) [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md)

theorem headAccessOps_puts (hc : x.top.code = [putsHead md]) : headAccessOps x = [] := by
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hM : GlueF4.headMemIntr x = none := by unfold GlueF4.headMemIntr; rw [hc]; rfl
  unfold headAccessOps; rw [hA, hM]; rfl

theorem headAccessOps_nil (hc : x.top.code = []) : headAccessOps x = [] := by
  have hA : headAccess x = none := by unfold headAccess; rw [hc]
  have hM : GlueF4.headMemIntr x = none := by unfold GlueF4.headMemIntr; rw [hc]
  unfold headAccessOps; rw [hA, hM]; rfl

theorem headMalloc_puts (hc : x.top.code = [putsHead md]) : GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [hc]; with_unfolding_all rfl

theorem headFree_puts (hc : x.top.code = [putsHead md]) : GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [hc]; with_unfolding_all rfl

end heads

theorem headAccessOps_global {F : FTab} {x : VPos} (hR : Reach6 globalP F x) : headAccessOps x = [] := by
  rcases global_pos hR with ⟨md, hc, -⟩ | hc
  · exact headAccessOps_puts hc
  · exact headAccessOps_nil hc

/-- **NoWildAccess** on `putsglobal.ll`: no reached head accesses memory. -/
theorem noWildAccess_global : NoWildAccess globalP := by
  rintro F x hR ⟨o, a, ho, -⟩
  rw [headAccessOps_global hR] at ho; cases ho

/-- **NoDanglingObs** on `putsglobal.ll`. -/
theorem noDanglingObs_global : NoDanglingObs globalP := by
  rintro F x hR ⟨o, v, c, aid, ho, -⟩
  rw [headAccessOps_global hR] at ho; cases ho

/-- **AddrAdmissible's run arm** on `putsglobal.ll`: no `alloca`, and `puts` is not `malloc`. -/
theorem notBadPlace_global {F : FTab} {x : VPos} (hR : Reach6 globalP F x) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md', c', n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases global_pos hR with ⟨md, h, -⟩ | h <;> (rw [h] at hc; cases hc)
  · rcases global_pos hR with ⟨md, h, -⟩ | h
    · rw [headMalloc_puts h] at hm; cases hm
    · unfold GlueF4.headMalloc at hm; rw [h] at hm; cases hm

/-- **NoRelocObs** on `putsglobal.ll`: at the `puts(@s)` head the log is empty, so no allocation is
relocated; at the end of the block no arm applies. -/
theorem noRelocObs_global : F6FullAA.NoRelocObs globalP := by
  intro F x hR hB
  rcases global_pos hR with ⟨md, hc, hlog⟩ | hc
  · rcases hB with ⟨o, -, -, -, ho, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aid, -, -, -, -, -, -, -, hS⟩ | ⟨_, _, _, _, hh, -⟩
    · have : headAddrObs x = [] := by unfold headAddrObs; rw [hc]
      rw [this] at ho; cases ho
    · have : headAccess x = none := by unfold headAccess; rw [hc]
      rw [this] at hh; cases hh
    · obtain ⟨le, hl, -⟩ := hS
      rw [hlog] at hl; cases hl
    · rw [headFree_puts hc] at hh; cases hh
  · rcases hB with ⟨o, -, -, -, ho, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ | ⟨_, _, _, _, hh, -⟩
    · simp [headAddrObs, hc] at ho
    · simp [headAccess, hc] at hh
    · rw [hc] at hh; cases hh
    · simp [GlueF4.headFree, hc] at hh

/-! ## Module initialisation -/

theorem lowBound_global : Equiv.Ops.MemInvInitF4.lowBound (lower globalP) < 100 := by
  rw [lower_global]; decide +kernel

open Equiv.Whole.NotBadPlaceInitGen (GlobalsSized) in
set_option maxRecDepth 100000 in
/-- `@s` (`[3 x i8]`) is `GlobalsSized`: alloc size 3 = store size 3, alignment 1 ∣ 1. -/
theorem globalsSized_global : GlobalsSized (lower globalP) := by
  intro g hg tl htl
  rw [lower_global, global_globs, List.mem_singleton] at hg
  subst hg
  have htl' : Equiv.Bridge.toTy? globalG.g_typ = some (.arr 3 (.int 8)) := by decide +kernel
  rw [htl'] at htl
  cases htl
  exact ⟨by decide +kernel, by decide +kernel⟩


set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `putsglobal.ll`**. `@s` (`[3 x i8]`) is the only
global: Vellvm places it at a positive address below `lowBound`, with 3 bytes on both sides, and
LLVM2Lean's alignment is `1`, so `BadPlaceInit`'s global arm fails. `@main` and the declaration
`@puts` (not an intrinsic, so it is in the entry table) are below `lowBound`. As
`RunHypG8cgF6.notBadPlaceInit_cg`, with a declaration: by `NotBadPlaceInitGen.notBadPlaceInit_gen6`
with `globalsSized_global`. -/
theorem notBadPlaceInit_global (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower globalP) F s0 a) : ¬ BadPlaceInit (lower globalP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen6 (by rw [lower_global]; decide +kernel)
    (by rw [lower_global, global_globs]; decide +kernel)
    (by rw [lower_global, global_globs]; decide +kernel)
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 AALinksF0PutsExamples.inF6_global corrP_global)
    hba_global (by rw [lower_global]; decide +kernel) _ globalDf rfl
    (by rw [lower_global, global_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
    (by have := lowBound_global; unfold argvLow; omega) globalsSized_global F s0 a hP

/-! ## `RunHypF6AA` -/

/-- **AddrAdmissible** on `putsglobal.ll`. -/
theorem addrAdmissible_global : AddrAdmissible globalP :=
  ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_global F s0 a hP, fun _ _ hR => notBadPlace_global hR⟩

/-- **`RunHypF6` on `putsglobal.ll`** (`F6Cover.runHypF6_of_typed`): F4's run hypotheses from
`runHypF4_quiet` (no memory instruction; `puts(@s)` is the only call) and `putsDefined_global`. -/
theorem runHypF6_global : RunHypF6 globalP :=
  F6Cover.runHypF6_of_typed runHypF4_global addrAdmissible_global noWildAccess_global
    noDanglingObs_global (F6Cover.loadsPtrFree_F4 inF4_global) typedRunF4_global
    (F6Cover.noInboundsWild_F45 (.inl inF4_global) corrP_global)

/-- **Instance** (rule 6): `RunHypF6AA` on `putsglobal.ll`, a program that calls `puts`. -/
theorem runHypF6AA_global : F6FullAA.RunHypF6AA globalP :=
  F6FullAA.runHypF6AA_of runHypF6_global noRelocObs_global

/-! ## The reached instance of `hPuts_F0` -/

/-- `putsglobal.ll`'s run has an entry (`PutsF4Global.reach4_global_entry`'s, whose `Reach4`
existential carries `Entry6`'s six conjuncts). -/
theorem global_entry : ∃ e, Entry6 globalP e := by
  obtain ⟨F, _, -, ⟨fv, a, s0, x0, ht, he, -, hp, hg, ha, hP⟩, -⟩ := reach4_global_entry
  exact ⟨(F, fv, a, s0, x0), ht, he, hp, hg, ha, hP⟩

/-- **The `puts(@s)` head is reached at `F0 globalP`**: the chosen entry's
position, at table `F0 globalP`, is `@main`'s entry, whose code is `[puts(@s)]`. -/
theorem global_puts_reached_F0 : ∃ x md, Reach6 globalP (F6EntryF0.F0 globalP) x ∧
    x.top.code = [putsHead md] := by
  obtain ⟨he, hF⟩ := F6EntryF0.F0_spec global_entry
  have hR := F6EntryF0Examples.reach6_of_entry6 he
  rw [hF] at hR
  have hV := he.2.1
  rw [lower_global] at hV
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, -, -, hx⟩ := hV
  rw [global_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [global_find] at hfind
  cases hfind
  obtain ⟨md, hcode⟩ := global_code
  refine ⟨_, md, hR, ?_⟩
  rw [hx]
  exact hcode

/-- **Instance** (rule 6): `AALeaves.hPuts` at `F0 globalP`, with no premise left: `InF6` by
`decide`, `RunHypF6AA` by `runHypF6AA_global`, and `PutsArgSingle` by
`PutsArgSingleF6.putsArgSingle`. Its `CallPuts6` conclusion is not vacuous: the `puts(@s)` head is
reached at `F0 globalP` (`global_puts_reached_F0`), and its `∀ ws m` antecedent is satisfiable:
`PutsF4Examples.corrP_global : CorrP globalP globalM` and
`ReachPinLockExamples.corrWith_global : CorrWith globalW (lower globalP) globalM`. -/
theorem hPuts_F0_global :
    ∀ (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module), Equiv.Corr.CorrP globalP m →
    Equiv.Corr.CorrWith ws (lower globalP) m →
    ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 globalP ws m (F6EntryF0.F0 globalP) genv o true
      (Rq := F6OracleAA.Rq6AA) (Ad := RelF6.AdAA (GlueF6AALeaves.RA globalP) (RelF6.Reloc.relocK : Int))
      (Bx := AAStmtProvisional.Bad6AA (lower globalP) (F6EntryF0.F0 globalP)) :=
  AALinksF0Puts.hPuts_F0 AALinksF0PutsExamples.inF6_global runHypF6AA_global
    (PutsArgSingleF6.putsArgSingle AALinksF0PutsExamples.inF6_global)

end Equiv.Whole.AALinksF0PutsRunHyp
