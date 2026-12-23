import Equiv.Whole.FnF4
import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Whole.FnF3RunHyp

/-!
# Function-level equivalence at F1, F2 and F3

`FnF4.equiv_F4_call`/`equiv_F4_call_mem` at the lower fragments, as corollaries.
`FnF4.lean`, `FnF4Defs.lean` and `FnF4RunHypNoMem.lean` are reused unchanged.

**What each one removes from `RunHypF4Call`.** `RunHypF4Call p dt f a` is six run hypotheses over the
call's positions (`Reach4Call p dt f a`). At the lower fragments, most of them follow from the syntax:
* **F1, F2**: five of the six (`Bad`, `BadConstWrite`, `BadBoundMalloc`, `BadIntrAccess`, `BadFree`).
  An F2 program has no `load`, `store`, `alloca` or `getelementptr` (`instrF3` and `opF3` are gated by
  `3 ≤ k`) and no declaration (gated by `4 ≤ k`), so every callee is a definition. No definition is
  named as an intrinsic (D-0046), so `lower p` is `quietD` (`quietD_of_inF2`), and
  `FnF4RunHypNoMem.runHypF4Call_quiet5` gives the five.
* **F3**: four of the six (`BadConstWrite`, `BadBoundMalloc`, `BadIntrAccess`, `BadFree`): there is no
  global, no declaration and so no intrinsic or memory-intrinsic call head
  (`FnF3RunHyp.runHypF4Call_F3_4`). `Bad`, F3's own run hypothesis (`RunHypF3.Bad`, the memory
  accesses), stays a premise, as `RunHypF3` does for `equiv_F3`.

**`BadPutsByte` stays a premise** at every level, in the form `runHypF4Call_quiet` takes. It reads
the callee's binding in the ghost function table `F`, so it is not syntactic. It is discharged by
reusing the VNormRunner lemma.

The other premises are `equiv_F4_call`'s: `CorrP`, `scalarParamsD`, `ScalarCall`, `TyRel`,
`ArgsRelEntry`. The F1/F2 statements also take `x3OkP p` (`argvUnused` and `ptrConstOk`), the premise
of `FragmentXMono.InF2.inF3`.
-/

set_option autoImplicit false

namespace Equiv.Whole.FnLower

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole.FnF4
open Equiv.Bridge (MemMap MemRel ValRel)
open Equiv.Whole.GlueF4 (withLogG BadConstWrite BadBoundMalloc BadPutsByte BadIntrAccess BadFree)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The syntactic lemmas -/

section Quiet
open Vellvm.Syntax.CFG Equiv.Whole.FnF4RunHypNoMem Equiv.Corr

/-- One F2 instruction (at `fr = false`) is quiet, given that no definition is named as an intrinsic. -/
theorem quietI_of_instrOkD2 (defs : List function_id)
    (hdefs : ∀ f ∈ defs, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic f = false)
    (i : Equiv.Whole.RunHypF3.VInstrT) (h : Equiv.Corr.instrOkD2 false (some defs) i.1 = true) :
    Equiv.Whole.FnF4RunHypNoMem.quietI i = true := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fe args anns obs =>
    obtain ⟨t, e⟩ := fe
    by_cases he : ∃ f, e = EXP_Ident (ID_Global f)
    · obtain ⟨f, rfl⟩ := he
      simp only [instrOkD2, callOkD2, Bool.and_eq_true, List.contains_iff_mem] at h
      have hf := hdefs f h.1.1.1.1
      cases f with
      | Name s =>
        simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hf
        split at hf
        · cases hf
        · rename_i hl
          simp [quietI, Equiv.Whole.RunHypF3NoMem.noMemI, Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hl, memIntr?]
      | Anon n => simp [quietI, Equiv.Whole.RunHypF3NoMem.noMemI, Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
      | Raw n => simp [quietI, Equiv.Whole.RunHypF3NoMem.noMemI, Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
    · simp only [instrOkD2] at h
      unfold callOkD2 at h
      split at h
      · rename_i heq; cases heq; exact absurd ⟨_, rfl⟩ he
      · cases h
  | INSTR_Op op =>
    cases op
    case OP_GetElementPtr => cases id <;> simp [instrOkD2, opOkD2, opOkD] at h
    all_goals rfl
  | _ => first | rfl | simp [instrOkD2] at h

/-- The decidable F2 check gives `quietD`. -/
theorem quietD_of_f2frD {q : Vellvm.Syntax.CFG.mcfg dtyp} (hq : Equiv.Corr.f2frD? false q = true) : Equiv.Whole.FnF4RunHypNoMem.quietD q = true := by
  simp only [f2frD?, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdefs⟩, hni⟩ := hq
  have hni' : ∀ f ∈ defNamesD q, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic f = false := by
    intro f hf; have := List.all_eq_true.1 hni f hf; simpa using this
  unfold quietD
  refine List.all_eq_true.2 fun df hdf => List.all_eq_true.2 fun b hb => List.all_eq_true.2 fun i hi => ?_
  have hd := List.all_eq_true.1 hdefs df hdf
  simp only [defOkD2, Bool.and_eq_true] at hd
  have hb' := List.all_eq_true.1 hd.2 b hb
  simp only [blockOkD2, Bool.and_eq_true] at hb'
  have hi' := List.all_eq_true.1 hb'.1.2 i hi
  simp only [Bool.and_eq_true] at hi'
  exact quietI_of_instrOkD2 _ hni' i hi'.1

/-- **An F2 program lowers to a quiet one** (tier 2a): no memory instruction, no intrinsic call and
no call of a memory intrinsic by name, in any block of any definition. -/
theorem quietD_of_inF2 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF2 p) :
    Equiv.Whole.FnF4RunHypNoMem.quietD (Equiv.Corr.lower p) = true := 
  quietD_of_f2frD (Equiv.Corr.lower_F2 p hp)

end Quiet

/-- **Four syntactic clauses of `RunHypF4Call`**, over every call's
positions. -/
theorem runHypF4Call_F3_4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF3 p)
    (dt : dtyp) (f : String) (a : List (dtyp × dvalue)) :
    (∀ F x, Reach4Call p dt f a F x → ¬ BadConstWrite (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadBoundMalloc F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadIntrAccess (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadFree F x) :=
  Equiv.Whole.FnF3RunHyp.runHypF4Call_F3_4 hp dt f a

/-! ## F3 -/

/-- **F3, per call.** `equiv_F4_call` with `RunHypF4Call` reduced to F3's `Bad` and `BadPutsByte`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F3_call (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF3 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hB : ∀ F x, Reach4Call p dt f a F x →
      ¬ Equiv.Whole.RunHypF3.Bad F (withLogG (Equiv.Corr.lower p) x))
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x) :
    E1okCall p m dt f a vs :=
  let ⟨h2, h3, h5, h6⟩ := runHypF4Call_F3_4 hp dt f a
  equiv_F4_call p m hp.inF4 hi hc f g fn hg hfn hsc dt hdt a vs hA ⟨hB, h2, h3, hP, h5, h6⟩

/-- **F3, per call, final memory.** `equiv_F4_call_mem` with `equiv_F3_call`'s run premises.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F3_call_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF3 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hB : ∀ F x, Reach4Call p dt f a F x →
      ¬ Equiv.Whole.RunHypF3.Bad F (withLogG (Equiv.Corr.lower p) x))
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w :=
  let ⟨h2, h3, h5, h6⟩ := runHypF4Call_F3_4 hp dt f a
  equiv_F4_call_mem p m hp.inF4 hi hc f g fn hg hfn hsc dt hdt a vs hA ⟨hB, h2, h3, hP, h5, h6⟩ o ho hV hL

/-! ## F2 and F1 -/

/-- **F2, per call.** No run hypothesis except `BadPutsByte`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F2_call (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF2 p) (hx : Equiv.FragX.x3OkP p = true)
    (hi : Equiv.Corr.scalarParamsD p = true) (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x) :
    E1okCall p m dt f a vs :=
  equiv_F4_call p m (hp.inF3 hx).inF4 hi hc f g fn hg hfn hsc dt hdt a vs hA
    (Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet (quietD_of_inF2 hp) dt f a hP)

/-- **F2, per call, final memory.**
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F2_call_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF2 p) (hx : Equiv.FragX.x3OkP p = true)
    (hi : Equiv.Corr.scalarParamsD p = true) (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w :=
  equiv_F4_call_mem p m (hp.inF3 hx).inF4 hi hc f g fn hg hfn hsc dt hdt a vs hA
    (Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet (quietD_of_inF2 hp) dt f a hP) o ho hV hL

/-- **F1, per call.** No run hypothesis except `BadPutsByte`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F1_call (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF1 p) (hx : Equiv.FragX.x3OkP p = true)
    (hi : Equiv.Corr.scalarParamsD p = true) (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x) :
    E1okCall p m dt f a vs :=
  equiv_F2_call p m hp.inF2 hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP

/-- **F1, per call, final memory.**
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F1_call_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF1 p) (hx : Equiv.FragX.x3OkP p = true)
    (hi : Equiv.Corr.scalarParamsD p = true) (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hP : ∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w :=
  equiv_F2_call_mem p m hp.inF2 hx hi hc f g fn hg hfn hsc dt hdt a vs hA hP o ho hV hL

end Equiv.Whole.FnLower
