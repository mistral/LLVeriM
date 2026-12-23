import Equiv.Whole.F6TypingLocalsFitStep
import Equiv.Whole.F6TypingLocalsFitCex
import Equiv.Whole.RelEntry

/-!
# A call's entry frame fits its callee

`callEntryFits : CallEntryFits` (statement in `F6TypingLocalsFitStep.lean`, unchanged here). The
callee's entry locals are `argFrame dfg (callArgs argsE dvs)`: the `j`-th parameter of `dfg` bound
to the `j`-th argument value, nothing else. Take a local `y` with a value `w` there and a type `t`
in `tyEnv q dfg`:

* `y` is a parameter (a local that is not one has no binding: `lookup_foldr_add_none`), say the
  `j`-th one, and `w = dvs[j]` (`RelEntry.lookup_argFrame`, with `Corr`'s `defsNodup`);
* the call is in a reachable block of the caller's live definition (`Reach4.codeSuffix`, as in
  `head_typed`), so it is a call site of `dfg`, and `TyOkD`'s `callTyOk` says the arguments' types
  are `paramTys q (dfg's name)`, one per parameter. So `t` (by `envTy_arg`, one entry per local) is
  the `j`-th argument's type;
* the `j`-th argument is an F5 typed atom (`callOkD5`'s `argsOk`) that passes `opTyOk` in the
  caller's environment (`head_typed`), evaluated from `x.st` to `dvs[j]`, so it fits its type
  (`atom_fits`).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace CallEntry

/-- A fold of `Maps.add` binds no key outside its pairs. -/
theorem lookup_foldr_add_none {V : Type} :
    ∀ (L : List (local_id × V)) (y : local_id), y ∉ L.map Prod.fst →
      Maps.lookup y (List.foldr (fun (p : local_id × V) (acc : rmap V) => Maps.add p.1 p.2 acc)
        (Maps.empty : rmap V) L) = none
  | [], _, _ => rfl
  | (k, u) :: L, y, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.foldr_cons]
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm h.1)]
      exact lookup_foldr_add_none L y h.2

/-- **The callee's entry locals bind only its parameters.** -/
theorem lookup_callSt_none (s : FusedS) (dfg : definition dtyp (cfg dtyp))
    (args : List (dtyp × dvalue)) {y : local_id} (hy : y ∉ df_args dfg) :
    Maps.lookup y (locals (callSt s dfg args)) = none := by
  simp only [locals, callSt, argFrame]
  apply lookup_foldr_add_none
  intro hm
  simp only [List.map_map, List.mem_map] at hm
  obtain ⟨⟨k, a⟩, hk, he⟩ := hm
  have hke : k = y := he
  subst hke
  exact hy (List.of_mem_zip hk).1

end CallEntry

open CallEntry in
/-- **`CallEntryFits`**: the callee's entry locals fit its static environment. -/
theorem callEntryFits : CallEntryFits := by
  intro p m F x d dfg id dt argsE anns obs md dvs c hC hp hty hr hT hcode hdfg hargs
  intro y w t hl hyt
  have h4 := reach4_of_reach6 hr
  have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hC.1 dfg hdfg
  have hNa : (df_args dfg).Nodup := (List.nodup_append.1 hN).1
  -- `y` is a parameter of `dfg`.
  by_cases hy : y ∉ df_args dfg
  · rw [lookup_callSt_none _ _ _ hy] at hl; cases hl
  simp only [Decidable.not_not] at hy
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
  -- The call is a call site of `dfg`.
  obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
  obtain ⟨b, pre, hb, hbc⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix h4).1
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hi : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns
      obs), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
  have hbR : b ∈ reachB (df_instrs d) := List.mem_filterMap.2 ⟨_, hcur, hb⟩
  have hcs : (dc_name (df_prototype dfg), dt, argsE.map fun a => a.1.1) ∈
      callSites (Equiv.Corr.lower p) := by
    simp only [callSites, List.mem_flatMap, List.mem_filterMap]
    exact ⟨d, hd, b, hbR, _, hi, rfl⟩
  have hct : callTyOk (Equiv.Corr.lower p) = true := by
    simp only [TyOkD, Bool.and_eq_true] at hty; exact hty.2
  simp only [callTyOk, List.all_eq_true] at hct
  have hct' := hct _ hcs dfg hdfg
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hct'
  have hlenA : (argsE.map fun a => a.1.1).length = (df_args dfg).length := hct'.1.1
  have hpt := dtEqL_eq hct'.1.2
  -- The `j`-th argument and its value.
  have hlenD := Equiv.Ops.MemInvInitF4.forall2_length hargs
  have hjA : j < argsE.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simp at hlenA; omega
  obtain ⟨a, ha⟩ : ∃ a, argsE[j]? = some a := ⟨_, List.getElem?_eq_getElem hjA⟩
  obtain ⟨dv, hdv⟩ : ∃ dv, dvs[j]? = some dv := ⟨_, List.getElem?_eq_getElem (hlenD ▸ hjA)⟩
  have hca : (Equiv.Sim.Call.callArgs argsE dvs)[j]? = some (a.1.1, dv) := by
    simp only [Equiv.Sim.Call.callArgs]
    rw [List.getElem?_zip_eq_some]
    exact ⟨by simp [ha], hdv⟩
  have hlenC : (Equiv.Sim.Call.callArgs argsE dvs).length = (df_args dfg).length := by
    simp only [Equiv.Sim.Call.callArgs, List.length_zip, List.length_map]
    simp at hlenA; omega
  have hw := Equiv.Whole.RelEntry.lookup_argFrame x.st dfg _ hNa hlenC hj hca
  rw [hl] at hw; cases hw
  -- Its type.
  have hty' : envTy (tyEnv (Equiv.Corr.lower p) dfg) y = some a.1.1 := by
    refine envTy_arg hN (List.mem_iff_getElem?.2 ⟨j, ?_⟩)
    rw [List.getElem?_zip_eq_some]
    refine ⟨hj, ?_⟩
    rw [← hpt]; simp [ha]
  rw [hyt] at hty'; cases hty'
  -- It fits.
  obtain ⟨d', -, hE', hops, hok⟩ := head_typed hp hty h4 ⟨d, hd, hbm, hlive, hcur, hE⟩ hcode
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hok
  have hA := hP.argsOk
  simp only [List.all_eq_true, Bool.and_eq_true] at hA
  have haM : a ∈ argsE := List.mem_of_getElem? ha
  have hta := (hA a haM).1
  simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hta
  have ho := hops a.1 (by simp only [instrOperands, List.mem_map]; exact ⟨a, haM, rfl⟩)
  have hev : EvalTo F (some a.1.1) a.1.2 x.st dv :=
    Equiv.Ops.MemInvInitF4.forall2_getElem? (R := fun (a : (dtyp × exp dtyp) × List param_attr)
      (dv : dvalue) => EvalTo F (some a.1.1) a.1.2 x.st dv) hargs ha hdv
  exact atom_fits (mcfg_ctx F) _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE'
    a.1.1 a.1.2 hta.1 hta.2 ho x.st dv (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)

end Equiv.Whole.F6Typing
