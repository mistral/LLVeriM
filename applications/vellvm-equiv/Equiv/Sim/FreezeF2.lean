import Equiv.Sim.InstrF2
import Equiv.Sim.CodeCallFr

/-!
# `freeze` at F2 types (helper lemmas for `InstrF2fr.prefix_sim2_fr`)

One `freeze` at an aggregate or vector type (F2) freezes each scalar leaf. Vellvm's
`freeze.freeze_h` draws one `default_dvalue_of_dtyp` per poison leaf (the draw law fixes it to the
zero value); LLVM2Lean's `freezeVal` draws one integer choice per leaf, which `Orc.zero` makes `0`.

* `zc`: the all-zero `FreezeChoice`; `freeze_poisonOf`: freezing `poisonOf t` with it gives
  `zeroOf t` at every F2 type.
* `FrzTo fz a`: under every runner with the draw law, `fz` reaches `a` silently.
* `frz_rel` (with `frz_fields`/`frz_elts`): **the generic aggregate freeze lemma**. If `dv` and `w`
  are related at an F2 type `dt`, Vellvm's freeze of `dv` reaches some `rv`, and `rv` is related
  to LLVM2Lean's `w.freezeWith zc j`.
* `freezeVal_zero`: LLVM2Lean's `freezeVal x` at `Orc.zero` returns `x.freezeWith zc 0` and moves
  only the ticks.
* `VRun_freeze2`: Vellvm's `%x = freeze dt a` instruction under a runner with the draw law.
* Instance and mutation, at the lemma level: `frz_vec_inst` freezes `<2 x i32> <poison, 1>` to
  `<0, 1>` on both sides; `frz_vec_not_11` refutes `<1, 1>` as LLVM2Lean's frozen value.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Sim.Instr Equiv.Sim.InstrFr Equiv.Sim.InstrF2
open Equiv.Bridge (PtrMap TyRel TyRelList ValRel ValRelFields ValRelElts)
open Equiv.Corr (tyD2 tyD2L)
open LLVM2Lean.IR (Val FreezeChoice M St)
open Vellvm.Semantics.Operations.Freeze (freeze)

set_option autoImplicit false
namespace Equiv.Sim.FreezeF2

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The all-zero freeze choice. -/
def zc : FreezeChoice := fun _ _ => 0

theorem ofList_replicate_zero (n : Nat) : FreezeChoice.ofList (List.replicate n 0) = zc := by
  funext k w
  simp only [FreezeChoice.ofList, zc, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem tyD2_vec {b : Bool} {n : N} {dt : dtyp} (h : tyD2 (.DTYPE_Array b n dt) = true) : tyD2 dt = true := by
  unfold tyD2 at h; split at h <;> first | (simp_all [tyD2]; done) | (cases h) | skip

theorem freezeList_replicate {v u : Val} (h : ∀ j, (v.freezeWith zc j).1 = u) :
    ∀ (n j : Nat), (Val.freezeList zc j (List.replicate n v)).1 = List.replicate n u
  | 0, _ => rfl
  | n + 1, j => by
    simp only [List.replicate_succ, Val.freezeList, h, freezeList_replicate h n]

mutual
theorem freeze_poisonOf : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → tyD2 dt = true →
    ∀ j, ((Val.poisonOf t).freezeWith zc j).1 = Val.zeroOf t
  | _, _, .int sz, _, j => rfl
  | _, _, .byte _, hd, _ | _, _, .ptr, hd, _ | _, _, .void, hd, _ | _, _, .fp _ _ _, hd, _ => by
    simp [tyD2] at hd
  | _, _, .struct p dts ts h, hd, j => by
    cases p
    · have := freeze_poisonOfL h (by simpa [tyD2] using hd) j
      simp only [Val.poisonOf, Val.zeroOf, Val.fill, Val.freezeWith] at this ⊢
      rw [this]
    · simp [tyD2] at hd
  | _, _, .arr n dt t h, hd, j => by
    have := freezeList_replicate (freeze_poisonOf h (by simpa [tyD2] using hd)) n.toNat j
    simp only [Val.poisonOf, Val.zeroOf, Val.fill, Val.freezeWith] at this ⊢
    rw [this]
  | _, _, .vec n dt t h, hd, j => by
    have := freezeList_replicate (freeze_poisonOf h (tyD2_vec hd)) n.toNat j
    simp only [Val.poisonOf, Val.zeroOf, Val.fill, Val.freezeWith] at this ⊢
    rw [this]
theorem freeze_poisonOfL : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    tyD2L dts = true → ∀ j,
    (Val.freezeList zc j (Val.fillList ⟨fun _ => .poison, .poison⟩ ts)).1 = Val.fillList zL ts
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, hd, j => by
    simp only [tyD2L, Bool.and_eq_true] at hd
    have h1 := freeze_poisonOf h hd.1 j
    simp only [Val.poisonOf, Val.zeroOf] at h1
    simp only [Val.fillList, Val.freezeList, h1, freeze_poisonOfL hs hd.2]
end

/-- `fz` (Vellvm, before the call handler) returns `a` under every runner with the draw law, after
silent steps. -/
structure FrzTo {A : Type} (fz : MCFGtop A) (a : A) : Prop where
  run : ∀ {T O : Type} (r : Runner T O), DrawLaw r → ∀ (k : A → CFGtop T) (s : FusedS),
    TauTo (r.run (ITree.bind (withCall fz) k) s) (r.run (k a) s)

theorem map_pure_itree {A B : Type} (f : A → B) (x : A) : (f <$> (pure x : MCFGtop A)) = Ret (f x) := by
  show ITree.map f (Ret x) = _; simp [ITree.map_eq_bind]

theorem FrzTo.ret {A : Type} (a : A) : FrzTo (Ret a : MCFGtop A) a := by
  constructor; intro T O r _ k s; rw [withCall_ret', bind_ret_l]; exact .refl _

theorem FrzTo.bind {A B : Type} {t : MCFGtop A} {f : A → MCFGtop B} {a : A} {b : B}
    (h1 : FrzTo t a) (h2 : FrzTo (f a) b) : FrzTo (ITree.bind t f) b := by
  constructor; intro T O r hD k s
  rw [withCall_bind, bind_bind]
  exact (h1.run r hD _ s).trans (h2.run r hD k s)

theorem FrzTo.draw {dt : dtyp} {v : dvalue} (h : default_dvalue_of_dtyp dt = raise_ret v) :
    FrzTo (draw dt : MCFGtop dvalue) v := by
  constructor; intro T O r hD k s
  rw [withCall_draw, bind_vis]
  refine (hD dt _ s v h).trans ?_
  rw [bind_ret_l]; exact .refl _

mutual
theorem frz_rel {ι : PtrMap} : ∀ {dt : dtyp} {dv : dvalue} {w : Val}, ValRel ι dt dv w → tyD2 dt = true →
    ∃ rv, FrzTo (freeze.freeze_h (E := MCFGEtop) dv dt) rv ∧ ∀ j, ValRel ι dt rv (w.freezeWith zc j).1
  | _, _, _, .int sz x, _ => by
    refine ⟨_, ?_, fun j => .int sz x⟩
    simp only [freeze.freeze_h, Vellvm.Semantics.Operations.Freeze.freeze_base, map_pure_itree]
    exact FrzTo.ret _
  | _, _, _, .float _, hd | _, _, _, .double _, hd | _, _, _, .ptr _ _ _, hd | _, _, _, .none, hd => by
    simp [tyD2] at hd
  | _, _, _, .poison dt t ht, hd => by
    obtain ⟨dv0, hd0, hr0⟩ := zero_rel (ι := ι) (Equiv.Bridge.toTy?_sound ht) hd
    refine ⟨dv0, ?_, fun j => ?_⟩
    · simp only [freeze.freeze_h, Vellvm.Semantics.Operations.Freeze.freeze_base]
      exact FrzTo.draw hd0
    · rw [freeze_poisonOf (Equiv.Bridge.toTy?_sound ht) hd j]; exact hr0
  | _, _, _, .struct p dts vs ws hF, hd => by
    cases p
    · obtain ⟨rvs, hz, hr⟩ := frz_fields hF (by simpa [tyD2] using hd)
      refine ⟨.DVALUE_Struct false rvs, ?_, fun j => .struct false dts rvs _ (hr j)⟩
      simp only [freeze.freeze_h, ITree.bind_eq, ITree.pure_eq]
      exact FrzTo.bind (by simpa using hz []) (FrzTo.ret _)
    · simp [tyD2] at hd
  | _, _, _, .arr n dt t vs ws ht hl hE, hd => by
    obtain ⟨rvs, hlen, hz, hr⟩ := frz_elts hE (by simpa [tyD2] using hd)
    refine ⟨.DVALUE_Array false rvs, ?_, fun j => .arr n dt t rvs _ ht (by rw [hlen, hl]) (hr j)⟩
    simp only [freeze.freeze_h, ITree.bind_eq, ITree.pure_eq]
    exact FrzTo.bind (by simpa using hz []) (FrzTo.ret _)
  | _, _, _, .vec n dt t vs ws ht hl hE, hd => by
    obtain ⟨rvs, hlen, hz, hr⟩ := frz_elts hE (tyD2_vec hd)
    refine ⟨.DVALUE_Array true rvs, ?_, fun j => .vec n dt t rvs _ ht (by rw [hlen, hl]) (hr j)⟩
    simp only [freeze.freeze_h, ITree.bind_eq, ITree.pure_eq]
    exact FrzTo.bind (by simpa using hz []) (FrzTo.ret _)
theorem frz_fields {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    ValRelFields ι dts vs ws → tyD2L dts = true →
    ∃ rvs, (∀ acc, FrzTo (freeze.freeze_fields (E := MCFGEtop) vs dts acc) (acc.reverse ++ rvs)) ∧
      ∀ j, ValRelFields ι dts rvs (Val.freezeList zc j ws).1
  | _, _, _, .nil, _ => ⟨[], fun acc => by
      simp only [freeze.freeze_fields, ITree.pure_eq, List.reverseAux_eq, List.append_nil]
      exact FrzTo.ret _, fun _ => .nil⟩
  | _, _, _, .cons h hs, hd => by
    simp only [tyD2L, Bool.and_eq_true] at hd
    obtain ⟨rv, hz1, hr1⟩ := frz_rel h hd.1
    obtain ⟨rvs, hz2, hr2⟩ := frz_fields hs hd.2
    refine ⟨rv :: rvs, fun acc => ?_, fun j => .cons (hr1 j) (hr2 _)⟩
    simp only [freeze.freeze_fields, ITree.bind_eq]
    refine FrzTo.bind hz1 ?_
    simpa using hz2 (rv :: acc)
theorem frz_elts {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    ValRelElts ι dt vs ws → tyD2 dt = true →
    ∃ rvs, rvs.length = vs.length ∧
      (∀ acc, FrzTo (freeze.freeze_elts (E := MCFGEtop) dt vs acc) (acc.reverse ++ rvs)) ∧
      ∀ j, ValRelElts ι dt rvs (Val.freezeList zc j ws).1
  | _, _, _, .nil dt, _ => ⟨[], rfl, fun acc => by
      simp only [freeze.freeze_elts, ITree.pure_eq, List.reverseAux_eq, List.append_nil]
      exact FrzTo.ret _, fun _ => .nil _⟩
  | _, _, _, .cons h hs, hd => by
    obtain ⟨rv, hz1, hr1⟩ := frz_rel h hd
    obtain ⟨rvs, hl, hz2, hr2⟩ := frz_elts hs hd
    refine ⟨rv :: rvs, by simp [hl], fun acc => ?_, fun j => .cons (hr1 j) (hr2 _)⟩
    simp only [freeze.freeze_elts, ITree.bind_eq]
    refine FrzTo.bind hz1 ?_
    simpa using hz2 (rv :: acc)
end

theorem chooseInts_zero : ∀ (n : Nat) (s : St), ∃ tk : FVM.Ticks,
    (LLVM2Lean.IR.chooseInts (H := LLVM2Lean.IR.Mem) n).run FVM.Orc.zero s =
      .ret [] (.ok (List.replicate n 0), s.setTicks tk)
  | 0, s => ⟨s.ticks, by cases s; rfl⟩
  | n + 1, s => by
    obtain ⟨tk, h⟩ := chooseInts_zero n (FVM.HasTicks.bump s .int)
    refine ⟨tk, ?_⟩
    simp only [LLVM2Lean.IR.chooseInts]
    rw [LLVM2Lean.IR.run_bind_ret (FVM.SemM.run_choose _ _ _), LLVM2Lean.IR.run_bind_ret h]
    rfl

/-- **LLVM2Lean's `freeze` at `Orc.zero`**: every leaf's choice is `0`, and only the ticks move. -/
theorem freezeVal_zero (x : Val) (s : St) : ∃ tk : FVM.Ticks,
    (LLVM2Lean.IR.freezeVal (H := LLVM2Lean.IR.Mem) x).run FVM.Orc.zero s =
      .ret [] (.ok (x.freezeWith zc 0).1, s.setTicks tk) := by
  obtain ⟨tk, h⟩ := chooseInts_zero x.leaves s
  refine ⟨tk, ?_⟩
  unfold LLVM2Lean.IR.freezeVal
  rw [LLVM2Lean.IR.run_bind_ret h, ofList_replicate_zero]; rfl

theorem opOkD2_fr {e : exp dtyp} (h : Equiv.Corr.opOkD2 true e = true) :
    Equiv.Corr.opOkD2 false e = true ∨ ∃ dt a, e = OP_Freeze (dt, a) := by
  rcases Bool.or_eq_true_iff.1 h with h1 | h1
  · rcases opOkD_fr h1 with h2 | h2
    · exact .inl (by simp [Equiv.Corr.opOkD2, h2])
    · exact .inr h2
  · by_cases hf : ∃ dt a, e = OP_Freeze (dt, a)
    · exact .inr hf
    · left; unfold Equiv.Corr.opOkD2; rw [Bool.or_eq_true_iff]; right
      revert h1; split <;> simp_all
      exact absurd rfl (hf _ _)

/-- **`%x = freeze ty a`** on Vellvm's side, at an F2 type, under a runner with the draw law. -/
theorem VRun_freeze2 {R O : Type} (r : Runner R O) (hD : DrawLaw r) (x : raw_id) (dt : dtyp)
    (a : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS)
    {dv rv : dvalue} (hv : Equiv.Sim.InstrF2.atomVal2 (locals s) (some dt) a = some dv)
    (hz : FrzTo (freeze.freeze_h (E := MCFGEtop) dv dt) rv) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_Freeze (dt, a))), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x rv (locals s)))) := by
  rw [denote_instr_op, denote_exp'_freeze]
  simp only [bind_bind]
  refine (VRun_atom2 r _ a _ s dv hv).trans ?_
  refine (hz.run r hD _ s).trans ?_
  rw [lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]


/-! ## Instance and mutation: `freeze <2 x i32> <poison, 1>` -/

section Examples
open Vellvm.Numeric.Integers (repr)

abbrev v2i32 : dtyp := .DTYPE_Array true 2 (.DTYPE_Base (.DTYPE_I 32))
abbrev dvPV : dvalue := .DVALUE_Array true [.DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1)))]
abbrev wPV : Val := .vec [.int 32 .poison, .int 32 (.val 1)]
abbrev dv01 : dvalue := .DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 0))), .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1)))]
abbrev w01 : Val := .vec [.int 32 (.val 0), .int 32 (.val 1)]
abbrev w11 : Val := .vec [.int 32 (.val 1), .int 32 (.val 1)]

theorem rel_PV : ValRel PtrMap.empty v2i32 dvPV wPV := by decide
theorem rel_01 : ValRel PtrMap.empty v2i32 dv01 w01 := by decide
theorem frz_w : (wPV.freezeWith zc 0).1 = w01 := by decide

/-- **Instance**: `freeze <2 x i32> <poison, 1>`. LLVM2Lean at `Orc.zero` gives `<0, 1>`, and
Vellvm's freeze reaches a value related to it. -/
theorem frz_vec_inst (s : St) :
    (∃ tk, (LLVM2Lean.IR.freezeVal (H := LLVM2Lean.IR.Mem) wPV).run FVM.Orc.zero s =
      .ret [] (.ok w01, s.setTicks tk)) ∧
    ∃ rv, FrzTo (freeze.freeze_h (E := MCFGEtop) dvPV v2i32) rv ∧ ValRel PtrMap.empty v2i32 rv w01 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tk, h⟩ := freezeVal_zero wPV s; exact ⟨tk, frz_w ▸ h⟩
  · obtain ⟨rv, hz, hr⟩ := frz_rel rel_PV (by decide)
    exact ⟨rv, hz, frz_w ▸ hr 0⟩

/-- Mutation: `<1, 1>` is not LLVM2Lean's frozen value at `Orc.zero`, and is not related to
Vellvm's frozen `<0, 1>`. -/
theorem frz_vec_not_11 : (wPV.freezeWith zc 0).1 ≠ w11 ∧ ¬ ValRel PtrMap.empty v2i32 dv01 w11 := by
  decide
end Examples

end Equiv.Sim.FreezeF2
