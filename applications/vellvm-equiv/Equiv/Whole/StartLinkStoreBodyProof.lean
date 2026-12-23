import Equiv.Whole.StartLinkLoadBody
import Equiv.Whole.StartLinkStoreBody

/-!
# The `store` arm's body under the renaming: the proof

The `store` arm
(`MemCase QStore`, StartLinkStepMem) is split like the `load` arm:

* `storeBody_stmt` (StartLinkStoreBody): the plain `store` body, `Inst.exec … []`
  on the fast path, is related by `VR c` at a pinned `StRen` pair, given S1 (`PNotDead`) at the
  `.val` pointer the unlinked pointer operand evaluates to;
* **this file**: its proof, `storeBody : storeBody_stmt`, by `storeBody_core` (the same
  premises, as explicit arguments);
* the glue (StartLinkStoreArm).

Route: both operands keep the state (`opdEval_keep`), so `RRAt.bind_keep` threads the pinned
states and hands the pointer operand's run to `hND`; `rr_opdEval` (value), `rr_opdEval_np`
(pointer), `rr_asPtr`, `resolveR` is the identity off `.noprov` (`resolveR_notNoprov`), `vol =
false`, `access_mem`/`memAccess_store` then `RRAt.memWrite` with `MemRen.storeVia_pair`
(StartLinkLoadStorePair) and `StRen.setMem` (the new exception list is `zDrop Z …`, `zDrop_sub`),
then `pure .unit` (`renVal_unit`).

No new premise, no `sorry`; `#print axioms` is the standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkStoreBodyProof
open Equiv.Whole.StartLinkRelCtlStep (VR TopNP)
open Equiv.Whole.StartLinkLoadBody (RRAt.bind_keep opdEval_keep asPtr_run resolveR_notNoprov)
set_option autoImplicit false

section
variable {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **The write**, at a pointer that is not `.noprov`, under S1 at it: the two `storeVia`s are
related, and the states move to an `StRen` pair at `zDrop Z …`. -/
theorem rrAt_storeTail (t : Ty) (q : PPtr) (v : Val) (a : Nat) {Z : List (BlockId × Nat)}
    {sU sL : St} (hS : StRen c k δ Z startFn sU sL) (hp : PNotDead sU.mem q) :
    RRAt SInv.top c k δ startFn oU oL (fun _ _ => True)
      (memWrite (·.storeVia {} t q v a) : M Unit)
      (memWrite (·.storeVia {} t (renPPtr c.ren q) (renVal c.ren v) a)) Z sU sL := by
  refine RRAt.memWrite ?_ hS trivial
  have h := hS.mem.storeVia_pair t q v a hp
  revert h
  cases sU.mem.storeVia {} t q v a <;> cases sL.mem.storeVia {} t (renPPtr c.ren q) (renVal c.ren v) a
  · exact id
  · exact id
  · exact id
  · rintro ⟨q', _, hm⟩
    exact ⟨_, StRen.setMem hS hm fun _ hc => zDrop_sub hc, trivial⟩

end

/-- **The store body, related** (`storeBody_stmt`'s premises as arguments; `I := SInv.top`). -/
theorem storeBody_core (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc)
    (fn : Func) (l : Label) (tU tL : Target) (ρ : Env) (t : Ty) (v p : Opd) (al : Nat)
    (Z : List (BlockId × Nat)) (sU sL : St)
    (_hmt : Equiv.Corr.memTyL t = true) (hv4 : Equiv.Corr.opdL4 v = true)
    (hp4 : Equiv.Corr.opdL4 p = true) (hvG : opdG c.g v = true) (hpG : opdG c.g p = true)
    (hnp : ∀ (n : Nat) (w : Val), ρ[n]? = some w → TopNP w)
    (hS : StRen c k δ Z startFn sU sL)
    (hND : ∀ (q : Ptr) (l' : List Event) (s1 : St),
      (haveI : Who := Who.main; (p.eval ρ : M Val)).run oU sU = .ret l' (.ok (.ptr (.val q)), s1) →
      PNotDead sU.mem (.val q)) :
    letI : Who := Who.main
    RRAt SInv.top c k δ startFn oU oL (VR c)
      (Inst.exec ρ (.store t v p al false none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none {})) tU : M Val)
      (Inst.exec (ρ.map (renVal c.ren)) (.store t v p al false none {}) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none {})) tL : M Val) Z sU sL := by
  letI : Who := Who.main
  simp only [Inst.exec, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess_store]
  refine RRAt.bind_keep
    (StartLinkRel.rr_opdEval rfl v hv4 hvG Z sU sL hS trivial)
    (fun l a t h => opdEval_keep ρ v hv4 _ _ _ _ _ h)
    (fun l a t h => opdEval_keep _ v hv4 _ _ _ _ _ h) fun w w' _ hw _ => ?_
  subst hw
  refine RRAt.bind_keep
    (StartLinkRelCtlStep.rr_opdEval_np rfl hnp p hp4 hpG Z sU sL hS trivial)
    (fun l a t h => opdEval_keep ρ p hp4 _ _ _ _ _ h)
    (fun l a t h => opdEval_keep _ p hp4 _ _ _ _ _ h) fun u u' l hu hrun => ?_
  obtain ⟨rfl, hu⟩ := hu
  refine RRAt.bind_keep (StartLinkRelCtlStep.rr_asPtr u hu Z sU sL hS trivial)
    (fun _ _ _ h => (asPtr_run _ _ _ _ _ _ h).2) (fun _ _ _ h => (asPtr_run _ _ _ _ _ _ h).2)
    fun q q' l2 hq hrun2 => ?_
  obtain ⟨rfl, hq⟩ := hq
  obtain rfl := (asPtr_run _ _ _ _ _ _ hrun2).1
  have hq' : ∀ a r s st, renPPtr c.ren q ≠ .noprov a r s st := by
    intro a r s st h
    cases q with
    | val _ => cases h
    | noprov a' r' s' st' => exact hq a' r' s' st' rfl
    | poison => cases h
  rw [resolveR_notNoprov q hq, resolveR_notNoprov _ hq']
  simp only [pure_bind]
  have hp : PNotDead sU.mem q := by
    intro q0 e; subst e; exact hND q0 l sU hrun q0 rfl
  exact RRAt.bind (rrAt_storeTail t q w _ hS hp) fun _ _ Z' t1 t1' _ hs1 hI1 =>
    RRAt.pure (by simp [VR]) hs1 hI1

/-- **`storeBody_stmt`, proved.** -/
theorem storeBody : StartLinkStoreBody.storeBody_stmt := by
  intro c k δ startFn oU oL fn l tU tL ρ t v p al Z sU sL hmt hv4 hp4 hvG hpG hnp hS hND
  exact storeBody_core c k δ startFn oU oL fn l tU tL ρ t v p al Z sU sL hmt hv4 hp4 hvG hpG hnp hS
    hND

end Equiv.Whole.StartLinkStoreBodyProof
