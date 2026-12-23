import Equiv.Whole.FnF4PtrLocalSiteExamples

/-!
# Rule 6 for `equiv_F4_call_ptr_local`

`fn_call_ptr_local.ll`: `@main`'s `call @wr9(ptr %p)`, where `%p` points into `@main`'s own
`alloca` block.

* The setting (`LegCtx`) on `fn_call_ptr_local.ll` at `Orc.zero`: `setting_local`, `start_local`,
  and the syntactic `Kept` conjuncts (`InboundsInObject4`, `MallocBound`, `IntrRange64`,
  `AlignedRunL`, `AllocEndVec`): no position of the run has a `getelementptr`, a `malloc`, a memory
  intrinsic or an `alloca` without `align` at its head (`okI_local`, decided over every instruction).
* `conclusion_local`: the statement `equiv_F4_call_ptr_local_stmt`, taken as a hypothesis,
  applied at the closed `PtrCallSite` instance
  (`FnF4PtrLocalSiteExamples.ptrCallSite_local_wr9`).

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.FnF4PtrLocalProofExamples

open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues
open ITree Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos VStep FTab VInstrT)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.UBFreeF4 (Kept Setting UBFreeL)
open Equiv.Whole.PrefixLockL4 (LegCtx)
open Equiv.Whole.FnF4PtrLocal (PtrCallSite runVCallAt equiv_F4_call_ptr_local_stmt)
open Equiv.Whole.FnF4 (CallRet)
open Equiv.Whole.GlueF1 (callL)
open Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Whole.FnF4PtrLocalSiteExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The file name LLVM2Lean's `main` is started with (`@main` takes no argument, so any name). -/
abbrev file : String := "fn_call_ptr_local.ll"

/-! ## The setting -/

theorem setting_local : Setting localP localM file :=
  ⟨inF4_local, scalarParams_local, corrP_local, by unfold Equiv.Whole.FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 2) (fn := mainFn) _ (by decide +kernel) mainFn_get
      (by decide +kernel)⟩

theorem start_local : Equiv.Whole.startL localM file = some (2, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := mainFn) (by decide +kernel) mainFn_get (by decide +kernel)

theorem legCtx_local (hK : Kept localP) :
    LegCtx localP localM file localW FVM.Orc.zero 2 (pure []) :=
  ⟨setting_local, hK, lower_local ▸ corrWith_local, start_local, Equiv.Whole.libOk_zero _ _⟩

/-! ## The syntactic `Kept` conjuncts -/

/-- An instruction that is no `getelementptr`, no `malloc` or memory-intrinsic call, and no
`alloca` without an explicit `align`. -/
def okI (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Op (OP_GetElementPtr _ _ _ _) => false
  | INSTR_Alloca _ anns => (Vellvm.Semantics.Attributes.explicit_alignment anns).isSome
  | INSTR_Call (_, f) _ _ _ =>
      !Equiv.Whole.GlueF4.isMallocExp f &&
        (match f with
         | EXP_Ident (ID_Global (Name s)) => (Equiv.Corr.memIntr? s).isNone
         | _ => true)
  | _ => true

/-- Every instruction of `fn_call_ptr_local.ll` is `okI` (kernel). -/
theorem okI_local : localV.m_definitions.all (fun d => (blks (df_instrs d)).all fun b =>
    b.blk_code.all okI) = true := by decide +kernel

theorem okI_mem {d : definition dtyp (cfg dtyp)} (hd : d ∈ localV.m_definitions)
    {b : block dtyp} (hb : b ∈ blks (df_instrs d)) {i : VInstrT} (hi : i ∈ b.blk_code) : okI i = true :=
  List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 okI_local d hd) b hb) i hi

/-- The head of every reachable position is `okI`. -/
theorem okI_head {F : FTab} {x : VPos} (hR : Reach4 localP F x) {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) : okI i = true := by
  obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hR hc
  rw [lower_local] at hd
  exact okI_mem hd hb hi

theorem inbounds_local : UBFreeF4.InboundsInObject4 localP := by
  intro F x hR hB
  obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := Equiv.Whole.RunHypF3.badInbounds_head hB
  have := okI_head hR hc
  simp [okI] at this

theorem mallocBound_local : GlueF4.MallocBound localP := by
  rintro F x hR ⟨t, e, v, vb, h, -⟩
  unfold GlueF4.headMalloc at h
  split at h
  · rename_i hc
    have hk := okI_head hR hc
    simp only [okI, Bool.and_eq_true, Bool.not_eq_true'] at hk
    rw [hk.1] at h; cases h
  · cases h

theorem intrRange64_local : UBFreeF4.IntrRange64 localP := by
  rintro F x hR ⟨i, args, _, _, _, _, _, _, _, _, _, h, -⟩
  unfold GlueF4.headMemIntr at h
  split at h
  · rename_i hc
    have hk := okI_head hR hc
    simp only [okI, Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    rw [hk.2] at h; cases h
  · cases h

theorem alignedRunL_local : UBFreeF4.AlignedRunL localP := by
  rintro F x hR ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hC, -⟩
  rw [lower_local] at hC
  rcases hC with ⟨g, _, _, _, hg, -⟩ | ⟨-, d, b, iid, t, anns, md, u, hd, hb, hi, hn, -⟩
  · rw [globals_nil] at hg; cases hg
  · have := okI_mem hd hb hi
    simp [okI, hn] at this

/-- `Kept` on `fn_call_ptr_local.ll`, given its two semantic conjuncts. -/
theorem kept_local (hMB : UBFreeF4.MemBound4 localP) (hAR : UBFreeF4.AccessInRange64 localP) :
    Kept localP :=
  ⟨inbounds_local, hMB, mallocBound_local, hAR, intrRange64_local, allocEndVec_local, alignedRunL_local⟩

/-! ## The conclusion at the closed instance -/

/-- **Rule 6, conclusion instance**: at the closed pointer call site of `fn_call_ptr_local.ll`
(`ptrCallSite_local_wr9`), `equiv_F4_call_ptr_local_stmt` gives Vellvm's call an observation that
agrees with LLVM2Lean's call. -/
theorem conclusion_local (H : equiv_F4_call_ptr_local_stmt) (hK : Kept localP)
    (hU : UBFreeL localM file) :
    ∃ F x μ dt fv a st1 g fn vs tys s1,
      PtrCallSite localP localM localW FVM.Orc.zero F x μ dt fv a st1 g fn vs tys s1 ∧
      ∃ oV, Equiv.ObsV (runVCallAt F dt fv a st1) oV ∧
        Equiv.Agree (CallRet μ dt) oV (Equiv.ObsL (callL localM FVM.Orc.zero g vs tys s1)) := by
  obtain ⟨F, x, μ, dt, fv, a, st1, g, fn, vs, tys, s1, h⟩ := ptrCallSite_local_wr9
  exact ⟨F, x, μ, dt, fv, a, st1, g, fn, vs, tys, s1, h,
    H _ _ _ _ _ _ _ (legCtx_local hK) hU F x μ dt fv a st1 g fn vs tys s1 h⟩

end Equiv.Whole.FnF4PtrLocalProofExamples
