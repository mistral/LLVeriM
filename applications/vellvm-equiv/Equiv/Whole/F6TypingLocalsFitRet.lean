import Equiv.Whole.F6TypingLocalsFitStep
import Equiv.Whole.F6TypingLocalsFitCex
import Equiv.Whole.KVPostCallPost
import Equiv.Whole.InF5Facts
import Equiv.Whole.WalkLibF4
import Equiv.Whole.UBFreeF4VPOCtxReach

/-!
# The return step of `localsFit_of_leaves`

`retStepFits : RetStepFits`. A `ret` of the top frame, whose definition is `d`, to a caller `c`
whose definition is `dc` (`CallerOk`: `c.frm.cur`'s block holds `call dt @d(…)` with result `id`,
and `c.kV` is that call's `callPost`):

* the caller's continuation ends at `callWrite id v` over `retSt c.st s2 fm`
  (`KVPostCallPost.runsTo_callPost_inr`; its annotation and metadata premises come from the
  call's `callOkD5`), so the locals are the caller's, plus `id ↦ v` for `id = IId x`;
* for `IVoid`, the caller's locals are unchanged and fit by `CallerOk`;
* for `IId x`, `tyEnv q dc` types `x` at `dt` (`envTy_code`, SSA from `Corr`), and `v` fits `dt`:
  - `ret dt' e` (`RetEvalLeaf`): `callTyOk` at the call site gives `dt' = dt`, and
    `atom_fits` on the callee frame (`TopOk`, `defTyOk`, `termOkD5`) gives `fitsD dt v`;
  - `ret void`: `RetVoidLeaf` gives `dt = void`, which `callOkD5` rejects with an `IId` result.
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
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos VFrm VCaller EvalTo)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The return step keeps the caller's locals fitting**. -/
theorem retStepFits : RetStepFits := by
  intro hRet hVoid p m F x c cs d dc s2 s3 v fm hc hp hty hR _ hT hC _ hrun hk
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 id)
  obtain ⟨hdc, hbmc, -, hcurc, hEc, id, dt, argsE, anns, obs, md, b, hb, hi, hkV⟩ := hC
  rw [hbmc, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hvb : b ∈ blks (df_instrs dc) := List.mem_of_find?_eq_some hb
  have hbR : b ∈ reachB (df_instrs dc) := mem_reachB hcurc hb
  obtain ⟨hins5, hmdp⟩ := Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hdc hvb hi
  have hcall : Equiv.Corr.callOkD5
      (Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.declNamesD (Equiv.Corr.lower p)) (Equiv.Corr.globNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.hasAllocaD dc) id
      (INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype d)))) argsE anns obs) = true := by
    cases id <;> exact hins5
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hP.annsOk
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md hmdp
  rw [hkV] at hk
  have hs3 := Equiv.Whole.KVPostCallPost.runsTo_callPost_inr id dt anns md hfa hra hmd hk
  subst hs3
  cases id with
  | IVoid n => exact hEc
  | IId xid =>
    -- the callee's terminator
    have h4 := reach4_of_reach6 hR
    obtain ⟨hd, hbm, hlive, hcur, hE⟩ := hT
    obtain ⟨bt, hbt, hterm⟩ := (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.defTerm h4).1.2
    rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hbt
    have hbtv : bt ∈ blks (df_instrs d) := List.mem_of_find?_eq_some hbt
    have hbtR : bt ∈ reachB (df_instrs d) := mem_reachB hcur hbt
    have hok := termOkD5_of_f5frD hD hd hbtv
    rcases hbt_eq : bt.blk_term with ⟨⟨iid, t⟩, mdt⟩
    rw [hterm, hbt_eq] at hrun
    rw [hbt_eq] at hok
    -- the call site
    have hsite : (dc_name (df_prototype d), dt, argsE.map fun a => a.1.1) ∈
        callSites (Equiv.Corr.lower p) := by
      simp only [callSites, List.mem_flatMap, List.mem_filterMap]
      exact ⟨dc, hdc, b, hbR, _, hi, rfl⟩
    have hfit : fitsD dt v = true := by
      rcases hRet F iid t mdt x.st s2 v _ hok hrun with ⟨dt', e, s1, rfl, hev⟩ | ⟨rfl, -⟩
      · -- `callTyOk`: the `ret`'s type is the call's
        have hct : callTyOk (Equiv.Corr.lower p) = true := by
          simp only [TyOkD, Bool.and_eq_true] at hty; exact hty.2
        simp only [callTyOk, List.all_eq_true] at hct
        have h1 := hct _ hsite d hd
        simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          List.all_eq_true] at h1
        have h2 := h1.2 bt hbtR
        rw [hbt_eq] at h2
        have hdt : dt' = dt := dtEq_eq h2
        subst hdt
        -- the operand is typed in the callee's environment
        have hdt : defTyOk (Equiv.Corr.lower p) d = true := by
          simp only [TyOkD, Bool.and_eq_true, List.all_eq_true] at hty
          simpa [hlive] using hty.1 d hd
        simp only [defTyOk, Bool.and_eq_true, List.all_eq_true] at hdt
        have hto := (hdt.1 bt hbtR).2
        rw [hbt_eq] at hto
        have ho : opTyOk (tyEnv (Equiv.Corr.lower p) d) (dt', e) = true :=
          hto _ (by simp [termOperands])
        simp only [Equiv.Corr.termOkD5, Equiv.Corr.tatomD5, Bool.and_eq_true] at hok
        exact atom_fits _ _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE dt' e
          hok.1 hok.2 ho s1 v hev
      · -- `ret void`: the call is at `void`, which `callOkD5` rejects with an `IId` result
        have hv := hVoid p m hc hp d hd bt hbtR (by rw [hbt_eq]) _ dt _ hsite rfl
        have hty5 := hP.ty
        rw [hv] at hty5
        simp at hty5
    have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hc.1 dc hdc
    have henv : envTy (tyEnv (Equiv.Corr.lower p) dc) xid = some dt :=
      envTy_code hN hvb hi rfl
    intro z w u hl hu
    change Maps.lookup z (Maps.add xid v (locals c.st)) = some w at hl
    rw [Equiv.Sim.RMLaw.lookup_add] at hl
    split at hl
    · rename_i hxz
      subst hxz
      rw [henv] at hu
      cases hu; cases hl; exact hfit
    · exact hEc z w u hl hu

end Equiv.Whole.F6Typing
