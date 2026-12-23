import Equiv.Whole.UBFreeOracleIndepAStepMemLoadCase

/-!
# Oracle independence (A): a non-memory instruction's value avoids `A`

For `FnStepCase` of `EnvAvoidReach` (`UBFreeOracleIndepAEnvAvoid`), arms (a) and (d).

`keeps_exec_vAvoid` is `UBFreeOracleIndepAOps.keeps_exec` with its conclusion `VK false (OpsBlk ρ a)`
replaced by `VAvoid A`. `OpsBlk ρ a` contains the leaf blocks of every register, `argv`'s included,
and those blocks are in `A`, so `VAvoid A` does not follow from `keeps_exec`'s conclusion. Instead,
`argv` being unread (`instUsesLoc_argv`) enters at the operands: each operand of `i` avoids `A`
(`EnvAvoidL.opd`, `keeps_opdEval_vAvoid`), and every value operation of F4 keeps `VAvoid A`
(share I's `I.*_avoid`, `UBFreeOracleIndepBInst`). The proof follows `keeps_exec` arm by arm.

`keeps_exec_vAvoid` is a proof lemma; its target
`FnStepCase` is stated in `UBFreeOracleIndepAEnvAvoid`.
Status: 0 sorry; `keeps_exec_vAvoid` uses only `[propext, Classical.choice, Quot.sound]`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAOps
open Equiv.Ops.AddrsKeep
open Equiv.Ops (binOp_MG_all icmp_MG_all select_MG_all extractValue_MG insertValue_MG extractElement_MG insertElement_MG shuffle_MG cast_MG_all)
set_option autoImplicit false

section
variable {A : List BlockId}

/-- A pointer avoiding `A` has its `.val` block outside `A` and is no `.noprov`. -/
theorem pk_of_pAvoid {p : PPtr} (h : PAvoid A p) : PK false (· ∉ A) p := by
  cases p with
  | val q => exact h.1 q rfl
  | poison => trivial
  | noprov a r s st => exact absurd rfl (h.2 a r s st)

theorem pAvoid_of_pk {p : PPtr} (h : PK false (· ∉ A) p) : PAvoid A p := by
  cases p with
  | val q => exact PAvoid.val h
  | poison => exact PAvoid.poison A
  | noprov => exact absurd h Bool.false_ne_true

variable [Who] {a : Addrs} {mm : Mem}

omit [Who] in
theorem keeps_asPtr_avoid {v : Val} (hv : VAvoid A v) :
    Keeps a mm (PAvoid A) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact Keeps.pure' hp
  | _ => exact Keeps.throw' _

/-- **One non-memory instruction of F4 gives a value avoiding `A`**: not a
call, a load or a store, in a frame whose registers avoid `A` except `@main`'s `argv`
(`EnvAvoidL`), which `i` does not read; the table avoids `A` (`AddrsA`). The table and the memory
are kept, as in `keeps_exec`. -/
theorem keeps_exec_vAvoid (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label) (ρ : Env)
    (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hld : ∀ t p al vol md atm sp, i ≠ .load t p al vol md atm sp)
    (hst : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp)
    (hA : AddrsA A a) (hρ : EnvAvoidL A fn ρ)
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k i = false) :
    Keeps a mm (VAvoid A) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) := by
  have hO : ∀ (o : Opd), o ∈ i.opdTys.map Prod.fst → Equiv.Corr.opdL4 o = true →
      Keeps a mm (VAvoid A) (o.eval ρ : M Val) := fun o hmem ho => by
    obtain ⟨⟨o, t⟩, hot, rfl⟩ := List.mem_map.mp hmem
    exact keeps_opdEval_vAvoid hA o ho (EnvAvoidL.opd hρ hu hot)
  cases i with
  | bin op fl w x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hi.1) fun va _ => Keeps.bind' (hO y (by simp [Inst.opdTys]) hi.2) fun vb _ =>
      (binOp_MG_all (H := Mem) op fl w va vb) ▸ Keeps.liftExcept' _ fun v hv => I.binOp_avoid A hv
  | icmp p sg t x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨ht, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    obtain ⟨w, hw⟩ : ∃ w, ∀ x y : Val, icmpVal (H := Mem) p sg t x y = Val.icmp p sg w x y := by
      cases t with
      | int w => exact ⟨w, fun _ _ => rfl⟩
      | vec n e =>
        cases e with
        | int w => exact ⟨w, fun _ _ => rfl⟩
        | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
      | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va _ => Keeps.bind' (hO y (by simp [Inst.opdTys]) hy) fun vb _ =>
      (hw va vb).symm ▸ (icmp_MG_all (H := Mem) p sg w va vb) ▸
        Keeps.liftExcept' _ fun v hv => I.icmp_avoid A hv
  | select ct t c x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨_, _⟩, hc'⟩, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO c (by simp [Inst.opdTys]) hc') fun vc _ => Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va hva =>
      Keeps.bind' (hO y (by simp [Inst.opdTys]) hy) fun vb hvb =>
      (select_MG_all (H := Mem) t vc va vb) ▸ Keeps.liftExcept' _ fun v hv => I.select_avoid hva hvb hv
  | extractValue t x is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hi.2) fun va hva =>
      (extractValue_MG (H := Mem) va is) ▸ Keeps.liftExcept' _ fun v hv => I.extractValue_avoid is hva hv
  | insertValue t x et e is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, _⟩, he⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va hva => Keeps.bind' (hO e (by simp [Inst.opdTys]) he) fun ve hve =>
      (insertValue_MG (H := Mem) va ve is) ▸ Keeps.liftExcept' _ fun v hv => I.insertValue_avoid is hva hve hv
  | extractElement t x iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va hva => Keeps.bind' (hO j (by simp [Inst.opdTys]) hj) fun vj _ =>
      (extractElement_MG (H := Mem) t iw va vj) ▸ Keeps.liftExcept' _ fun v hv => I.extractElement_avoid hva hv
  | insertElement t x e iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, he⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va hva => Keeps.bind' (hO e (by simp [Inst.opdTys]) he) fun ve hve =>
      Keeps.bind' (hO j (by simp [Inst.opdTys]) hj) fun vj _ =>
      (insertElement_MG (H := Mem) t iw va ve vj) ▸ Keeps.liftExcept' _ fun v hv => I.insertElement_avoid hva hve hv
  | shuffleVector t x y mask =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va hva => Keeps.bind' (hO y (by simp [Inst.opdTys]) hy) fun vb hvb =>
      (shuffle_MG (H := Mem) t.vecElt va vb mask) ▸ Keeps.liftExcept' _ fun v hv => I.shuffle_avoid hva hvb hv
  | cast op fl src dst x =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hop, hs⟩, hd'⟩, hx⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    have hpr : ∀ v : Val, (∀ p, v ≠ .ptr p) →
        provRes (H := Mem) ρ (Inst.i2pSlice fn l (.cast op fl src dst x)) v = pure v := by
      intro v hv
      unfold provRes
      split
      · rfl
      · exact absurd rfl (hv _)
      · rfl
    have hcv : ∀ u : Val, Keeps a mm (fun v => VAvoid A v ∧ ∀ p, v ≠ .ptr p)
        (castVal (H := Mem) op fl src dst u : M Val) := by
      intro u
      have hc1 : ∀ w w', Keeps a mm (fun v => VAvoid A v ∧ ∀ p, v ≠ .ptr p)
          (Val.cast (m := M) op fl w w' u) := fun w w' =>
        (cast_MG_all (H := Mem) op fl w w' u) ▸ Keeps.liftExcept' _ fun v hv =>
          ⟨I.cast_avoid A hv, I.cast_notPtr hv⟩
      rcases hop with rfl | rfl | rfl <;> (simp only [castVal]; split) <;>
        first | exact hc1 _ _ | exact Keeps.throw' _
    exact Keeps.bind' (hO x (by simp [Inst.opdTys]) hx) fun va _ => Keeps.bind' (hcv va) fun v hv =>
      (hpr v hv.2).symm ▸ Keeps.pure' hv.1
  | call c => exact absurd rfl (hc c)
  | alloca t cw cnt al sd =>
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure]
    exact Keeps.throw' _
  | load t p al vol md atm sp => exact absurd rfl (hld t p al vol md atm sp)
  | store t v p al vol atm sp => exact absurd rfl (hst t v p al vol atm sp)
  | gep fl t b is as =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hb⟩, his⟩, _⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
    refine Keeps.bind' (hO b (by simp [Inst.opdTys]) hb) fun v hv => Keeps.bind' (keeps_asPtr_avoid hv) fun q hq => ?_
    refine Keeps.bind' (Keeps.mapM' (Pa := fun x : Nat × Opd => x ∈ is ∧ Equiv.Corr.opdL4 x.2 = true)
      (Pb := fun _ => True) (fun x hx => Keeps.bind' (hO x.2
        (by simp only [Inst.opdTys, List.map_cons, List.mem_cons, List.map_map, List.mem_map]
            exact .inr ⟨x, hx.1, rfl⟩) hx.2)
        fun w _ => Keeps.bind' (Q := fun _ => True) ?_ fun _ _ => Keeps.pure' trivial) is
      (fun x h => ⟨h, List.all_eq_true.mp his x h⟩)) fun xs _ => ?_
    · unfold Val.asInt; split
      · split
        · exact Keeps.pure' trivial
        · exact Keeps.throw' _
      · exact Keeps.throw' _
    · exact Keeps.bind' (keeps_gep fl t (pk_of_pAvoid hq) xs as) fun r hr => Keeps.pure' (.ptr _ (pAvoid_of_pk hr))
  | _ => simp [Equiv.Corr.instL4] at hi

end

end Equiv.Whole.UBFreeOracleIndepAStepMem
