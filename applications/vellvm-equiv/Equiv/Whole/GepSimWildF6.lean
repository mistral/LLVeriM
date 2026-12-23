import Equiv.Whole.OpStepWildF6
import Equiv.Whole.F6Full
import Equiv.Whole.GepSimF6
import Equiv.Whole.MemIntrF6W
import Equiv.Sim.GepF6Wild

/-!
# `getelementptr` at `wild := true` (`GepSimW6`)

`OpStepWildF6.GepSimW6` is the named premise of `opSim6W`/`opStep6W`:
`CodeStep6 … (OpSimF6.OpHead6 OpSimF6.IsGep6) true`, the per-instruction simulation of a gep head
at the full-F6 invariant. `Sim/GepF6Wild.lean` proves the instruction
lemma `GepF6Wild.gep_sim6W` (`CodeSim6A … wild` from `LocalsLive6 … wild`, `MemF6 … wild`,
`¬ GepExcused` and `¬ GepWildExcused`) and the bridge `GepF6Wild.gep_hnexW_reach`
(`NoInboundsWild` at a `Reach6` position refutes `GepWildExcused`). This file lifts them to the
class hypothesis, as `GepSimF6.gep_sim6'` lifts `GepF6.gep_sim6A` to
`CodeStep6 … (OpHead6 IsGep6)` at `false`.

## Statement

| name | kind | content |
|------|------|---------|
| `gepSimW6_of_F6` | theorem | `OpStepWildF6.GepSimW6 p ws m F genv o` from `CorrWith`, `CorrP`, `InF6`, `F6.RunHypF6` |

The premises are `GepSimF6.gep_sim6'`'s (`CorrWith`, `CorrP`, `InF6`, `RunHypF6`). `RunHypF6`
carries `NoInboundsWild` as clause 7, so no premise is added here.
`NoInboundsWild` is the only clause this lemma reads beyond `GepSimF6.gep_sim6'`. It is the
clause that excludes an `inbounds` gep off a wild base (D-0007 at a new base kind). Its rule-6 pair
is in `F6NoInbExamples`.
`GepSimW6`'s other inputs (`¬ Bad6`, `Reach6`, `InvF6 … true`, `MemF6 … true`,
`WildPairsF6.EnvRel6 true`) are `CodeStep6`'s own. So the statement adds no premise beyond
`StepParts6F`'s (`GlueF6Full`: `InF6`, `CorrP`, `CorrWith`, `RunHypF6`), and `opStep6W`'s `hGep`
is discharged with it.

## Proof

`gep_sim6'`'s proof at `wild := true`, with no `sorry`:

* the fragment facts (`GepFactsF6.gep_facts6`), `NotArgv`, `GlobalOpd`, the scope (`hx`) and
  `StepSide6` are unchanged, word for word;
* `LocalsLive6 … true` comes from `InvF6 … true`'s `LiveF6` (`MemIntrLib6.localsLive6_of_liveF6W`);
* `hnex : ¬ GepExcused` comes from `¬ Bad6` by `GepF6Excused.gep_hnex6` at `wild`. It is generalised
  over `{wild}` in place, since it reads only `MemF6.vab`/`.inv` and `InvF6`'s relevant fields;
* `hnexW : ¬ GepWildExcused` comes from `RunHypF6`'s clause 7 `NoInboundsWild` at the head's `Reach6`
  position (`GepF6Wild.gep_hnexW_reach`);
* the step is `GepF6Wild.gep_sim6W` at `true`, with `hE : WildPairsF6.EnvRel6 true`
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel ExpInstRel)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkStepF6
open Equiv.Whole.WalkOkF6
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GepSimWildF6

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

-- `hP` (`CorrP`) is in the statement for `StepParts6F`'s premise set; F6a's `gep_sim6'` does not read it either.
set_option linter.unusedVariables false in
/-- **`getelementptr` at `wild := true`** (lifted to the named premise): `GepF6Wild.gep_sim6W`
at the head, with `hnexW` from `NoInboundsWild` (`GepF6Wild.gep_hnexW_reach`). The full-F6
`gep_sim6'`.

`hrun : RunHypF6 p` carries clause 7 `NoInboundsWild`, read off by
`F6Full.noInboundsWild_of_runHypF6`. This lemma is the **sole consumer of `NoInboundsWild`**
among `GlueF6Full.StepParts6F`'s producers: every other producer takes `RunHypF6` only.

Evidence that does not discharge anything: **no hit**. It finds 0 blocking fails over 972 wild-scope
`getelementptr` heads (population, F6p and F6q), and all 8 controls fire. **Limit:** only one
all-premise `getelementptr` has a noprov base, and `BadInboundsWild` excludes it. So
`GepSimW6`'s noprov branch is exercised only by the controls. Whether any all-premise
`getelementptr` can have a noprov base is still open. -/
theorem gepSimW6_of_F6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o (Equiv.Whole.OpSimF6.OpHead6 Equiv.Whole.OpSimF6.IsGep6) true Rq Ad Bx := by
  unfold Equiv.Whole.OpSimF6.OpHead6 Equiv.Whole.OpSimF6.IsGep6
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hHd
  obtain ⟨-, e0, rfl, fl, dt, pe, idxs, rfl⟩ := hHd
  cases hI with
  | op hEI =>
  rename_i x0
  cases hEI with
  | gep ht hO hIs =>
  rename_i e t pL is
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hRq : Equiv.Whole.F6.Rq6 x = [] := by
    simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.F6.opReqs]
  rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
    (Equiv.Corr.InstRel.op (x := x0) (md := md) (Equiv.Corr.ExpInstRel.gep ht hO hIs))
  have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
    rw [List.filterMap_append] at hN
    intro hm
    exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (Equiv.Sim.VInstr.locals st) ρ true := by
    have := Equiv.Whole.MemIntrLib6.localsLive6_of_liveF6W hinv.1; rwa [hst] at this
  have hMx : MemF6 μ x.st.1 s.mem true Ad := by rw [hst]; exact hMF
  have hxa : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e := by
    refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
    have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him
    simp only [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at this
    exact this.1
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  obtain ⟨hm6, hA5, hne, hint, hgs⟩ := Equiv.Whole.GepFactsF6.gep_facts6 hF6 hdm hbm him
  have hgo : Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
    cases e
    case EXP_Ident i =>
      cases i
      case ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hA5)
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  have hSS : Equiv.Sim.GepF6Excused.StackSized μ s.mem := hMF.stackSz
  have hnex := Equiv.Sim.GepF6Excused.gep_hnex6_bad4 hcode (Equiv.Sim.GepF6Excused.not_bad4_of_X hrun hR) hMx hinv hSS hxa hC hGL
    (fun g hg => by subst hg; simpa [Equiv.Corr.atomD5] using hA5) (by rw [hst]; exact hFV.2.1) hGLog hLG
  rw [hst] at hnex
  have hnexW := Equiv.Sim.GepF6Wild.gep_hnexW_reach hrun.noInbWild hR hcode rfl
  rw [hst, hFV.2.1] at hnexW
  cases hIm with
  | op hEm =>
  cases hEm with
  | gep ht' hO' hIs' =>
  refine Equiv.Sim.GepF6Wild.gep_sim6W {} cl.f cl.fn lb o genv hE (Equiv.Corr.ExpInstRel.gep ht' hO' hIs')
    ⟨hm6, Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO hA5, hne, Equiv.Whole.RelF4.gepIdxs_atomD3 hIs hint, hgs⟩
    hx hw hL hxa hGL hgo hMF hfr hnex hnexW ?_
  intro v q hv
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
  obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hvbm := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x (by rw [hst]; exact hFV.2.1)
  unfold StepSide6
  refine ⟨fun y t anns h => by simp at h, ?_, ?_, ?_⟩
  · -- `argv` is kept: it is a parameter, so not `x0` (SSA)
    intro y hy
    have hargs : ∃ a0, d.df_args = [a0, y] := by
      unfold Equiv.Corr.argvOf at hy
      split at hy
      · split at hy
        · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
        · cases hy
      · cases hy
    obtain ⟨a0, hargs⟩ := hargs
    obtain ⟨vb', hvb', hBk⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
    rw [hvb] at hvb'; cases hvb'
    obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
      (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hBk
    rw [hsc] at hsc'
    have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
    subst hsc0
    have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
    have hne : x0 ≠ y := by
      rintro rfl
      rw [hcodeV] at hNd
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd
      have hm' : x0 ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1)
          (((IId x0, INSTR_Op (OP_GetElementPtr fl dt (DTYPE_Base DTYPE_Pointer, e) idxs)), md) :: c)).filterMap _root_.id := by
        simp [Equiv.Corr.slotOf]
      have hy0 : x0 ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some x0, List.mem_of_getElem? h1, rfl⟩
      exact (List.nodup_append.1 hNd).2.2 x0 hy0 x0 (by simp only [List.mem_append]; exact Or.inr hm') rfl
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hne, hst]
  · intro log' hlog
    have hl' : log' = x.log := by simpa [Equiv.Whole.RunHypF3.logAfter] using hlog
    subst hl'
    refine ⟨fun j w hw hj aid ha => ?_, fun _ _ _ hr => .inl (by rw [hst]; exact hr)⟩
    simp only [Equiv.Sim.VInstr.locals_withLocals] at hw
    by_cases hji : x0 = j
    · subst hji
      rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
      obtain ⟨av, hav, haa⟩ := hv aid ha
      cases hO with
      | loc hl =>
        rename_i y _
        refine .inl ⟨y, av, by rw [hst]; simpa [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
          Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hav, fun h => hxa y h rfl, haa⟩
      | const hc =>
        cases hc
        case undef | poison =>
          simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
            Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, Option.some.injEq] at hav
          subst hav; rw [Equiv.Whole.RelF4.dvAids_poison] at haa; cases haa
        case zero =>
          simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
            Equiv.Sim.InstrF2.atomVal2] at hav
          split at hav
          · rename_i w hw; cases hav
            rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (Equiv.Whole.RelF3.dvPtrs_default _ _ hw)] at haa
            cases haa
          · cases hav
        case null =>
          simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at hav
          subst hav; simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?, null] at haa
        all_goals
          revert hA5 hav
          generalize Name _ = g
          intro hA5 hav
          have hg : g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
            simpa [Equiv.Corr.atomD5] using hA5
          have hl : Maps.lookup g (globals x.st) = some av := by
            rw [hst, hFV.2.1]; simpa [Equiv.Sim.LocalsLive4.atomVal4] using hav
          rcases Equiv.Whole.RelF4.aidOrig_global hgp hg hl (fun _ => false) haa with ⟨_, _, _, h, _⟩ | h
          · cases h
          · exact .inr (.inl h)
    · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
      exact .inl ⟨j, w, by rw [hst]; exact hw, hj, ha⟩
  · rw [Equiv.Whole.RootsF4Walk.codeSlots_snoc]
    refine Equiv.Whole.RootsF4Walk.rootsF4_push hRt ?_ ?_ hN0 ?_ (fun _ _ h => h) ?_
    · have := hE.toEnvRel.1; simp only [Equiv.Whole.RelF4.maskSc_length] at this; simp [this]
    · intro n hn; rw [Array.getElem?_push, ite_eq_right_iff.mpr (fun h => by simp at hn; omega)]
    · intro y hy; exact Equiv.Sim.RMLaw.lookup_add_ne _ _ (fun h => hy (by simp [Equiv.Corr.slotOf, h]))
    · intro y hy hr
      have hem : ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (DTYPE_Base DTYPE_Pointer, e) idxs)), md) ∈ vb.blk_code := by
        rw [hcodeV]; simp
      rcases Equiv.Whole.RelF4.rootCode_cases hR0 hvbm hem hy hr with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h, -⟩
      all_goals cases h

/-- **`gepSimW6_of_F6` at `Rq6`** (`gepSimW6_of_F6_rq` at `F6.rqStd_rq6`). -/
theorem gepSimW6_of_F6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    Equiv.Whole.OpStepWildF6.GepSimW6 p ws m F genv o :=
  gepSimW6_of_F6_rq p ws m F genv o hC hP hF6 hrun Equiv.Whole.F6.rqStd_rq6

end Steps

end Equiv.Whole.GepSimWildF6
