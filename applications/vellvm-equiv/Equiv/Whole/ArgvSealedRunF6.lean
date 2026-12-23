import Equiv.Whole.ArgvSealedStepF6
import Equiv.Whole.ProvMonoRunF6

/-!
# `ArgvSealed` along the run, and the operand corollaries

The statements are `ArgvSealedF6`'s from `ArgvSealedF6.lean`. This module exists
because the step is assembled from the case lemmas of `ArgvSealedStepF6`, which imports
`ArgvSealedF6`. The namespace is still `Equiv.Whole.ArgvSealedF6`, so the names are unchanged.

* `argvSealed_step` := `ArgvSealedStepF6.argvSealed_step'` at `hPM`, discharged by
  `ProvGe2F6.vstep6_mono (ProvMonoF6.runProvMono F)`.
* `argvSealed_reach6`: induction along `Reach6` from `argvSealed_entry`.
* `argvSealed_opd`, `argvSealed_opd_ptr`, `argvSealed_notArgvVal`: the corollaries for
  `MemF6.addr`'s consumers (see `ArgvSealedF6`'s module doc).
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Corr (CorrP lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo ptrOf)
open Equiv.Whole.F6
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.ProvGe2Defs (ProvGe2)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Preservation along `Reach6` -/

/-- **Step**: one `VStep6` from a reached position of an F6 program without wild accesses keeps
`ArgvSealed`. -/
theorem argvSealed_step {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x y : VPos} (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F)
    (hx : Reach6 p F x) (hxy : VStep6 (lower p) F x y) (h : ArgvSealed (lower p) x) :
    ArgvSealed (lower p) y :=
  Equiv.Whole.ArgvSealedStepF6.argvSealed_step' hc hp hW hOD hPG
    (fun _ _ _ h => Equiv.Whole.ProvGe2F6.vstep6_mono (Equiv.Whole.ProvMonoF6.runProvMono F) h) hx hxy h

/-- **`ArgvSealed` along `p`'s run** (an F6 program in correspondence, without wild accesses). -/
theorem argvSealed_reach6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F) (hx : Reach6 p F x) :
    ArgvSealed (lower p) x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have h0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hI := argvSealed_entry hc hp hS0 he h1 h2 h3 h4
  clear ht he
  induction hs with
  | refl => exact hI
  | step hxy _ ih =>
    exact ih (F6Mutations.Reach6.steps h0 (.step hxy (.refl _))) (argvSealed_step hc hp hW hOD hPG h0 hxy hI)

/-! ## The corollary: operands carry no `ArgvAid` -/

/-- **The corollary for `MemF6.addr`'s consumers**: at a `Reach6` position of an F6 program without
wild accesses, every operand of the head instruction evaluates to a value carrying no `ArgvAid`. -/
theorem argvSealed_opd {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp} {v : dvalue}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : EvalTo F (some o.1) o.2 x.st v) : ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ¬ ArgvAid k := by
  suffices H : ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k from
    fun k hk hA => H k (Equiv.Whole.AidsDeep.dvAids_sub_deep v k hk) (.inl hA)
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    PrefixLockDefBmap.Reach4.head_in_def (F6.reach4_of_reach6 hx) hcode
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have hi0 : ((iid, ins), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  refine argvSealed_eval (argvSealed_reach6 hc hp hS0 hW hOD hPG hx)
    (atomD5_of_opd hp hd0 (Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0) hi0 ho) ?_ he
  rintro y ⟨d, hd, hbm, hy⟩
  obtain ⟨b, pre, hb, hbc⟩ := (PrefixLockCodeSuffix.Reach4.codeSuffix (F6.reach4_of_reach6 hx)).1
  rw [hbm] at hb
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hi : ((iid, ins), md) ∈ b.blk_code := by
    rw [hbc, hcode]; exact List.mem_append_right _ List.mem_cons_self
  exact mentionsD_of_instrOpdsD ho
    (Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd) hy hbd hi)

/-- The allocation id of a pointer value is among its `dvAids`. -/
theorem mem_dvAids_of_ptrOf {v : dvalue} {c : Z} {aid : N} (h : ptrOf v = some (c, aid)) :
    aid ∈ Equiv.Whole.RelF3.dvAids v := by
  match v, h with
  | DVALUE_Base (DVALUE_Pointer a), h =>
    simp only [ptrOf, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨aid', ha, -, rfl⟩ := h
    simp [Equiv.Whole.RelF3.dvAids, ha]

/-- **The corollary at a pointer**: an operand of the head instruction that evaluates to a pointer
with one allocation id `aid` has `¬ ArgvAid aid`. -/
theorem argvSealed_opd_ptr {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp}
    {v : dvalue} {c' : Z} {aid : N}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : EvalTo F (some o.1) o.2 x.st v) (hv : ptrOf v = some (c', aid)) : ¬ ArgvAid aid :=
  argvSealed_opd hc hp hS0 hW hOD hPG hx hcode ho he aid (mem_dvAids_of_ptrOf hv)

/-- **The corollary in `InstrF6Ptr`'s form** (`hna`, the premise of `F6RelIface`'s pointer steps): an
operand of the head instruction whose F5 atom value is `v` (`atomVal5` at
Vellvm's locals and globals) does not point into `argv` (`InstrF6Ptr.NotArgvVal v`). -/
theorem argvSealed_notArgvVal {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hOD : OpDeepAids p) (hPG : ProvGe2 p F) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2) :
    ∀ v, Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st)
        (some o.1) o.2 = some v → Equiv.Sim.InstrF6Ptr.NotArgvVal v := by
  intro v hv q aid hq hqa
  have he : EvalTo F (some o.1) o.2 x.st v :=
    fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ hv
  refine argvSealed_opd hc hp hS0 hW hOD hPG hx hcode ho he aid ?_
  subst hq
  rcases q with ⟨a, pr⟩
  simp only at hqa
  subst hqa
  simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

end Equiv.Whole.ArgvSealedF6
