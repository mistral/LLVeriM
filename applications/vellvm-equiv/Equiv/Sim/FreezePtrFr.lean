import Equiv.Sim.InstrFr
import Equiv.Whole.F1fr
import Equiv.Whole.RelF3

/-!
# `freeze ptr` under the fr runners: Vellvm's `null` against LLVM2Lean's `noprov`

Option (b): relate LLVM2Lean's
provenance-free frozen pointer to Vellvm's `null`. Nothing here changes an F3/F3fr statement.

* **Vellvm** (`VRun_freeze_ptr`): `%x = freeze ptr a` under every runner with the draw law
  (`InstrFr.DrawLaw`, so every `F1fr.Good` runner, `vrun_freeze_ptr_good`) writes `a`'s value if it
  is a pointer and Vellvm's `null` = `(0, some [])` if it is `poison` (`default_ptr`, the draw
  handler's `default_dvalue_of_dtyp`).
* **LLVM2Lean** (`freezeVal_ptr_poison`): `freeze` of a `poison` pointer is `noprov c` for the
  oracle's answer `c` at the internal counter; `noprov 0` at `Orc.zero`.
* **Related exactly at answer 0** (`freeze_ptr_poison_rel_iff`): the two results are `ValRel`-related
  iff the oracle's answer, at 64 bits, is `0`; then by `PtrRel.noprovNil 0` (`freeze_ptr_poison_rel`
  at every such oracle, `Orc.zero` included; `freeze_ptr_step` combines both sides with the
  `atomVal`/`opd` premises of `InstrFr.freeze_step`). At any other answer the results are unrelated:
  D-0037's both-allowed freeze value, pointer instance (`freeze_ptr_poison_gap`).
* **The obstruction** (`frozen_noprov`): the related LLVM2Lean value has a `noprov` leaf
  (`RelF3.valNoprov = true`), which `InstrF3.NoNoprov` (conjunct 2 of `LocalsLive`, RelF3's L4)
  forbids in an environment. That invariant, not the value relation, is what option (b) must relax.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Sim.InstrFr
open Equiv.Bridge (PtrMap PtrRel ValRel)
open Equiv.Ops (RetsTo vfreeze runMG)
open LLVM2Lean.IR (Val PPtr StG LHeap freezeVal FreezeChoice)

set_option autoImplicit false

namespace Equiv.Sim.FreezePtrFr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Vellvm's `ptr`. -/
abbrev ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer

/-- Vellvm's `null`, as a `dvalue`. -/
abbrev vnull : dvalue := .DVALUE_Base (.DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)

/-- The draw handler's answer at `ptr` is `null`. -/
theorem default_ptr : default_dvalue_of_dtyp ptrT = raise_ret vnull := by
  rw [default_dvalue_of_dtyp]; rfl

/-- Vellvm's `freeze ptr poison` returns `null` (after one silent step). -/
theorem vfreeze_ptr_poison : RetsTo (vfreeze ptrT (.DVALUE_Base .DVALUE_Poison)) vnull :=
  ⟨1, Equiv.Ops.vfreeze_poison _ _ default_ptr⟩

/-! ## Vellvm -/

/-- **`%x = freeze ptr a`** under a runner with the draw law: the atom's value `dv` (a pointer or
`poison`, as `ValRel` at `ptr` allows) frozen as `vfreeze` does (`RetsTo`), then written. The
`ptr` twin of `InstrFr.VRun_freeze`. -/
theorem VRun_freeze_ptr {R O : Type} (r : Runner R O) (hD : DrawLaw r) (x : raw_id)
    (a : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    {ι : PtrMap} {dv rv : dvalue} {w : Val}
    (hv : atomVal (locals s) (some ptrT) a = some dv) (hrel : ValRel ι ptrT dv w)
    (hr : RetsTo (vfreeze ptrT dv) rv) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_Freeze (ptrT, a))), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x rv (locals s)))) := by
  rw [denote_instr_op, denote_exp'_freeze]
  simp only [bind_bind]
  refine (VRun_atom r _ a _ s dv hv).trans ?_
  cases hrel with
  | ptr p q _ =>
    have hrv := Equiv.Ops.RetsTo.unique hr ⟨0, Equiv.Ops.vfreeze_nonpoison _ _ nofun nofun⟩
    subst hrv
    have : (withCall (Vellvm.Semantics.Operations.Freeze.freeze ptrT
        (.DVALUE_Base (.DVALUE_Pointer p))) : CFGtop dvalue) = Ret (.DVALUE_Base (.DVALUE_Pointer p)) := by
      simp only [Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
        Vellvm.Semantics.Operations.Freeze.freeze_base, withCall]
      show translate _ (ITree.map _ (Ret _)) = _
      simp
    rw [this, bind_ret_l, lwrite_eq, bind_vis]
    refine (r.write _ _ _ s).trans (.of_eq ?_)
    simp only [bind_ret_l]
  | poison _ t ht =>
    have hrv := Equiv.Ops.RetsTo.unique hr vfreeze_ptr_poison
    subst hrv
    have : (withCall (Vellvm.Semantics.Operations.Freeze.freeze ptrT
        (.DVALUE_Base .DVALUE_Poison)) : CFGtop dvalue) = Vis (drawE ptrT) Ret := by
      rw [← withCall_draw]
      simp only [Vellvm.Semantics.Operations.Freeze.freeze, Vellvm.Semantics.Operations.Freeze.freeze.freeze_h,
        Vellvm.Semantics.Operations.Freeze.freeze_base]
    rw [this, bind_vis]
    refine (hD _ _ s _ default_ptr).trans ?_
    rw [bind_ret_l, lwrite_eq, bind_vis]
    refine (r.write _ _ _ s).trans (.of_eq ?_)
    simp only [bind_ret_l]

/-- At every `F1fr.Good` runner, `%x = freeze ptr poison` writes `null`. -/
theorem vrun_freeze_ptr_good (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {R O : Type}
    (r : Runner R O) (hG : Equiv.Whole.F1fr.Good F r) (x : raw_id) (md : List (metadata dtyp))
    (va : Option _) (k : Unit → CFGtop R) (s : FusedS) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_Freeze (ptrT, EXP_Poison))), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x vnull (locals s)))) :=
  VRun_freeze_ptr (ι := PtrMap.empty) (dv := .DVALUE_Base .DVALUE_Poison) r hG.2 x EXP_Poison md va k s
    (w := .ptr .poison) (by simp [atomVal, poison_of_dtyp, dtyp_is_empty]) (.poison _ (.ptr 0) rfl) vfreeze_ptr_poison

/-! ## LLVM2Lean -/

section L
variable {H : Type} [LHeap H]

/-- LLVM2Lean's `freeze` of a `poison` pointer is `noprov c`, `c` the oracle's answer at the
internal counter, at 64 bits. -/
theorem freezeVal_ptr_poison (o : FVM.Orc) (s : StG H) :
    runMG o (freezeVal (H := H) (.ptr .poison)) s =
      .ok (.ptr (.noprov (BitVec.ofNat 64 (o.int (FVM.HasTicks.tick s .int))))) := by
  rw [Equiv.Ops.runMG_freezeVal_scalar _ rfl]
  simp [LLVM2Lean.IR.Val.freezeWith, LLVM2Lean.IR.PPtr.freezeWith, FreezeChoice.ofList]

/-- **Related exactly at answer 0**: Vellvm's `null` and LLVM2Lean's `noprov c` are `ValRel`-related
at `ptr` iff `c = 0`. -/
theorem noprov_rel_null_iff (ι : PtrMap) (c : BitVec 64) :
    ValRel ι ptrT vnull (.ptr (.noprov c)) ↔ c = 0 := by
  constructor
  · intro h
    cases h with
    | ptr _ _ hp =>
      cases hp with
      | noprovNil a res sole _ => rfl
  · rintro rfl
    exact .ptr _ _ (.noprovNil 0 none false)

/-- The same on the `freeze` step: at oracle `o`, the two sides' frozen `poison` pointers are related
iff `o`'s answer is `0` at 64 bits. -/
theorem freeze_ptr_poison_rel_iff (ι : PtrMap) (o : FVM.Orc) (s : StG H) :
    ∃ x', runMG o (freezeVal (H := H) (.ptr .poison)) s = .ok x' ∧
      (ValRel ι ptrT vnull x' ↔ BitVec.ofNat 64 (o.int (FVM.HasTicks.tick s .int)) = 0) :=
  ⟨_, freezeVal_ptr_poison o s, noprov_rel_null_iff ι _⟩

/-- **E2 for `freeze ptr poison`**, at every oracle answering `0` (`Orc.zero` included): Vellvm's
`null` (at every `DrawLaw` runner) and LLVM2Lean's `noprov 0` are related by `PtrRel.noprovNil`. -/
theorem freeze_ptr_poison_rel (ι : PtrMap) (o : FVM.Orc) (s : StG H)
    (h0 : o.int (FVM.HasTicks.tick s .int) = 0) :
    RetsTo (vfreeze ptrT (.DVALUE_Base .DVALUE_Poison)) vnull ∧
      runMG o (freezeVal (H := H) (.ptr .poison)) s = .ok (.ptr (.noprov 0)) ∧
      ValRel ι ptrT vnull (.ptr (.noprov 0)) := by
  refine ⟨vfreeze_ptr_poison, ?_, (noprov_rel_null_iff ι 0).2 rfl⟩
  rw [freezeVal_ptr_poison, h0]; rfl

/-- `Orc.zero` answers `0`. -/
theorem freeze_ptr_poison_zero (ι : PtrMap) (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.ptr .poison)) s = .ok (.ptr (.noprov 0)) ∧
      ValRel ι ptrT vnull (.ptr (.noprov 0)) :=
  (freeze_ptr_poison_rel ι FVM.Orc.zero s rfl).2

/-- **The gap** (D-0037's both-allowed value, pointer instance): an oracle answering `1` freezes the
`poison` pointer to `noprov 1`, which is not related to Vellvm's `null`. -/
theorem freeze_ptr_poison_gap (ι : PtrMap) (s : StG H) :
    ∃ o x', runMG o (freezeVal (H := H) (.ptr .poison)) s = .ok x' ∧ ¬ ValRel ι ptrT vnull x' := by
  refine ⟨⟨fun _ => 1, fun _ => 0⟩, _, freezeVal_ptr_poison _ s, ?_⟩
  rw [noprov_rel_null_iff]
  show ¬ BitVec.ofNat 64 1 = 0
  decide

end L

/-! ## The obstruction: F3's `NoNoprov` -/

/-- The related LLVM2Lean value has a provenance-free leaf, which `InstrF3.NoNoprov` (RelF3's L4)
forbids in a local: so `freeze ptr` stays outside F3fr until that invariant admits `noprov`-vs-`null`
leaves (option (b)). -/
theorem frozen_noprov : Equiv.Whole.RelF3.valNoprov (.ptr (.noprov 0)) = true := rfl

/-- A defined pointer is unchanged by `freeze` on both sides (`Ops.freeze_agree_defined` at `ptr`):
only the `poison` case produces a new `noprov` leaf. -/
theorem freeze_ptr_defined {H : Type} [LHeap H] (ι : PtrMap) (p : Equiv.Bridge.VPtr) (q : PPtr)
    (hpq : PtrRel ι p q) (o : FVM.Orc) (s : StG H) :
    RetsTo (vfreeze ptrT (.DVALUE_Base (.DVALUE_Pointer p))) (.DVALUE_Base (.DVALUE_Pointer p)) ∧
      runMG o (freezeVal (H := H) (.ptr q)) s = .ok (.ptr q) :=
  Equiv.Ops.freeze_agree_defined ι .ptr (.ptr p q hpq) nofun o s

/-- **`%x = freeze ptr a`, both sides' values at an LLVM2Lean oracle answering `0`** (`Orc.zero`
included): the `ptr` twin of `Instr.freeze_sim`, from `EnvRel`/`OpdRel` as `InstrFr.freeze_step`
takes them. The atom's value `dv` and LLVM2Lean's `w` are related; Vellvm's frozen `rv` and
LLVM2Lean's `x'` are related. Poison: `null` against `noprov 0`. -/
theorem freeze_ptr_step {H : Type} [LHeap H] [LLVM2Lean.IR.Who] {ι : PtrMap}
    {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx} {l : local_env}
    {ρ : LLVM2Lean.IR.Env} {e : exp dtyp} {a : LLVM2Lean.IR.Opd}
    (hE : Equiv.Sim.Instr.EnvRel ι sc Γ l ρ) (ho : Equiv.Corr.OpdRel m sc ptrT e a)
    (ha : Equiv.Corr.atomD e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.freeze (.ptr 0) a) = .ok ()) (o : FVM.Orc) (s : StG H)
    (h0 : o.int (FVM.HasTicks.tick s .int) = 0) :
    ∃ (dv : dvalue) (w : Val) (rv : dvalue) (x' : Val),
      atomVal l (some ptrT) e = some dv ∧ ValRel ι ptrT dv w ∧ RetsTo (vfreeze ptrT dv) rv ∧
      runMG o (LLVM2Lean.IR.Inst.exec ρ (.freeze (.ptr 0) a) : LLVM2Lean.IR.MG H Val) s = .ok x' ∧
      ValRel ι ptrT rv x' := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc := hops (a, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w, hv, he, hr⟩ := Equiv.Sim.Instr.opd_sim (H := H) hE ho ha Equiv.Bridge.TyRel.ptr hc
  have hex : (LLVM2Lean.IR.Inst.exec ρ (.freeze (.ptr 0) a) : LLVM2Lean.IR.MG H Val) =
      freezeVal w := by
    simp [LLVM2Lean.IR.Inst.exec, he]
  rw [hex]
  cases hr with
  | ptr p q hpq =>
    obtain ⟨h1, h2⟩ := freeze_ptr_defined ι p q hpq o s
    exact ⟨_, _, _, _, hv, .ptr p q hpq, h1, h2, .ptr p q hpq⟩
  | poison _ t ht =>
    cases ht
    obtain ⟨h1, h2, h3⟩ := freeze_ptr_poison_rel ι o s h0
    exact ⟨_, _, _, _, hv, .poison _ _ rfl, h1, h2, h3⟩

end Equiv.Sim.FreezePtrFr
