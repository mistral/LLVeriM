import Equiv.Whole.UBFreeOracleIndepAStepMemAcc
import Equiv.Whole.UBFreeOracleIndepBIntrX
import Equiv.Whole.UBFreeOracleIndepAOps
import Equiv.Whole.UBFreeOracleIndepAStep

/-!
# Oracle independence (A): the effect checks are blind under any memory invariant

(B)'s `selfR_checkEffect`
(`UBFreeOracleIndepBEnvStdio`), `X.selfR_checkRead`/`checkWrite`/`poisonInits`
(`UBFreeOracleIndepBIntrX`) are stated at `SelfR (MemJ A)`, but their proofs use no fact of `MemJ A`.
(A)'s cases run under `.c2`'s `J4 A p` (`MemJ4 A ∧ PLive p`), so this file restates them at
`SelfR J` for every `J : Mem → Prop`, with the same proofs. Shared by the `load`,
`store` and intrinsic
cases.

The second part, `## The shared kit`, is the step invariant `JS A S` (`MemJ4 A` and the blocks of
`S` live) and the self-relation `SelfS` under it with the table frozen, with their kit, for the
`store` and `load` files.

**Status: statements and proofs**, with no `sorry`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
set_option autoImplicit false

variable {J : Mem → Prop}

/-- `checkEffect` is blind under any memory invariant (`selfR_checkEffect`'s proof). -/
theorem selfRJ_checkEffect [Who] (p : PPtr) (n : Nat) (w d : Bool) :
    SelfR J (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect
  refine SelfR.get_bind (fun s => ?_) (fun s => ?_)
  · show (if (St.blind s).accessFree = true then _ else _) = if s.accessFree = true then _ else _
    have ha : (St.blind s).accessFree = s.accessFree := rfl
    rw [ha]
    split
    · rfl
    · cases p with
      | val q =>
        simp only [St.accessVerdict_eq, checkForeign_mem, rootSets_blind]
        rw [accessVerdictIn_blind,
          show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, accessVerdictIn_blind]
        cases accessVerdictIn s q n w true with
        | error e =>
          cases accessVerdictIn s.relaxNone q n false true with
          | error e' => rfl
          | ok r => cases r with
            | none => rfl
            | some t => rfl
        | ok r => cases r with
          | none => rfl
          | some t => rfl
      | _ => rfl
  · split
    · exact SelfR.pure' _
    · split
      · rename_i q
        simp only [checkForeign_mem]
        refine SelfR.bind (SelfR.pure' _) fun _ => ?_
        split
        · split
          · split
            · exact SelfR.ub' _
            · exact SelfR.pure' _
            · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
          · exact SelfR.ub' _
        · exact SelfR.pure' _
        · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
      · exact SelfR.pure' _

/-- `checkRead` is blind under any memory invariant. -/
theorem selfRJ_checkRead [Who] (p : PPtr) (n : Nat) :
    SelfR J (checkRead p n : M (List Nat × Option InitPz)) := by
  unfold checkRead
  refine SelfR.get_bind (fun s => by rw [X.readInits_blind]) fun s => ?_
  exact SelfR.bind (selfRJ_checkEffect p n false true) fun _ => SelfR.pure' _

/-- `checkWrite` is blind under any memory invariant. -/
theorem selfRJ_checkWrite [Who] (p : PPtr) (n : Nat) :
    SelfR J (checkWrite p n : M (List Nat × Option InitPz)) := by
  unfold checkWrite
  exact SelfR.bind (selfRJ_checkEffect p n true false) fun _ => SelfR.pure' _

/-- `poisonInits` is blind under any memory invariant. -/
theorem selfRJ_poisonInits [Who] (z : Option InitPz) : SelfR J (poisonInits z : M Unit) := by
  unfold poisonInits
  split
  · exact SelfR.pure' _
  · split
    · exact SelfR.pure' _
    · exact SelfR.ub' _


/-! ## The shared kit of the `load`, `store` and intrinsic cases

`UBFreeOracleIndepAStepMemStore`: `JS`, `pLive_of_pk`, `rsi_of_RS_keeps`, and `rsiS_opdEval`.
`UBFreeOracleIndepAStepMemLoadCase`: `SelfS` and its kit, `vAvoid_of_vk`, `keepsL_and`,
`keeps_opdEval_vAvoid`, and `jS_of_hyp`. The three cases share one copy.
-/

section Kit
open Equiv.Whole.UBFreeOracleIndepAMemJ Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepARoute Equiv.Ops.AddrsKeep

/-- **The store step's memory invariant**: `MemJ4 A` and every block of `S` live. -/
def JS (A : List BlockId) (S : BlockId → Prop) (m : Mem) : Prop :=
  MemJ4 A m ∧ ∀ b, S b → BlkLive m b

/-- A pointer with no `.noprov` whose block is in a live set is live. -/
theorem pLive_of_pk {S : BlockId → Prop} {m : Mem} (h : ∀ b, S b → BlkLive m b) {p : PPtr}
    (hp : PK false S p) : PLive m p := by
  cases p with
  | val q => exact .ptr q (h _ hp)
  | poison => exact .poison
  | noprov => exact absurd hp Bool.false_ne_true

/-- **A renaming simulation that keeps the table and the memory** is an `RSI` under a memory
invariant with the table frozen, with `Keeps`'s result predicate. -/
theorem rsi_of_RS_keeps {α : Type} {J : Mem → Prop} {a : Addrs} {P : α → Prop} {x : M α}
    (h : RS Eq x x) (hk : ∀ mm, Keeps a mm P x) :
    RSI (fun s => J s.mem ∧ s.addrs = a) (fun u w => u = w ∧ P u) x x := by
  intro o o' s s' l r t _he hI hI' hs hr
  rcases h o o' s s' l r t hs hr with h1 | h1 | ⟨r', t', hy, hR, ht⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · obtain ⟨ha, hm, hP⟩ := hk s.mem o s l r t hI.2 rfl hr
    obtain ⟨ha', hm', -⟩ := hk s'.mem o' s' l r' t' hI'.2 rfl hy
    refine .inr (.inr ⟨r', t', hy, ?_, ht, ⟨by rw [hm]; exact hI.1, ha⟩,
      ⟨by rw [hm']; exact hI'.1, ha'⟩⟩)
    cases r with
    | ok u =>
      cases r' with
      | ok w => exact ⟨hR, hP u rfl⟩
      | error _ => exact hR.elim
    | error e =>
      cases r' with
      | ok _ => exact hR.elim
      | error e' => exact .inl hR

/-- **An F4 operand** under a memory invariant with the table frozen to `a`: the same value on
both runs, with no pointer without provenance and its leaves in `OpsBlk ρ a`. -/
theorem rsiS_opdEval [Who] {J : Mem → Prop} {a : Addrs} {ρ : Env}
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) (o : Opd)
    (h : Equiv.Corr.opdL4 o = true) :
    RSI (fun s => J s.mem ∧ s.addrs = a) (fun u w => u = w ∧ VK false (OpsBlk ρ a) u)
      (o.eval ρ : M Val) (o.eval ρ) :=
  rsi_of_RS_keeps
    (UBFreeOracleIndepAAlloc.RS.opdEval o fun k hk => by
      subst hk; exact UBFreeOracleIndepB.cblind_of_constL4 k h)
    fun _ => keeps_opdEval hρ o h

/-- **The step's self-relation** with the table frozen to `a`: an `RSI` under `JS A S ·.mem ∧
·.addrs = a`, the same result on both sides, satisfying `P`. -/
def SelfS {α : Type} (A : List BlockId) (S : BlockId → Prop) (a : Addrs) (P : α → Prop)
    (x : M α) : Prop :=
  RSI (fun s => JS A S s.mem ∧ s.addrs = a) (fun u w => u = w ∧ P u) x x

section
variable {A : List BlockId} {S : BlockId → Prop} {a : Addrs}

theorem SelfS.pure {α : Type} {P : α → Prop} {v : α} (h : P v) :
    SelfS A S a P (Pure.pure v : M α) := RSI.pure ⟨rfl, h⟩

theorem SelfS.throw {α : Type} {P : α → Prop} (e : Outcome) : SelfS A S a P (throw e : M α) :=
  RSI.throw e

theorem SelfS.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfS A S a P x) (hf : ∀ v, P v → SelfS A S a Q (f v)) : SelfS A S a Q (x >>= f) :=
  RSI.bind hx fun v _ h => h.1 ▸ hf v h.2

/-- A blind program that keeps the address table. -/
theorem SelfS.ofR {α : Type} {P : α → Prop} {x : M α} (h : SelfR (JS A S) x)
    (hx : Fixes StG.addrs x) (hP : ∀ v, P v) : SelfS A S a P x :=
  RSI.mono (RSI.addrsK (fun b => b = a) h hx hx) fun v _ hvw => ⟨hvw, hP v⟩

theorem SelfS.bindR {α β : Type} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfR (JS A S) x) (hxk : Fixes StG.addrs x) (hf : ∀ v, SelfS A S a Q (f v)) :
    SelfS A S a Q (x >>= f) :=
  SelfS.bind (P := fun _ => True) (SelfS.ofR hx hxk fun _ => trivial) fun v _ => hf v

theorem SelfS.get_bind {α : Type} {P : α → Prop} {k : St → M α}
    (hk : ∀ s, k (St.blind s) = k s) (hk' : ∀ s, SelfS A S a P (k s)) :
    SelfS A S a P (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t he hI hI' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t he hI hI' hs hx

theorem SelfS.read {α : Type} {P : α → Prop} {f : Mem → Except Outcome α}
    (h : ReadBlind (JS A S) f) (hP : ∀ mm v, f mm = .ok v → P v) :
    SelfS A S a P (memRead f : M α) :=
  RSI.addrsK (fun b => b = a) (x := (memRead f : M α)) (y := (memRead f : M α)) (R := fun u w => u = w ∧ P u)
    (fun o o' s s' l r t _ hI hI' hs hx => by
      rw [run_memRead] at hx; cases hx
      refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs, hI, hI'⟩)
      have hR := h _ _ hs.mem hI hI'
      cases h1 : f s.mem <;> cases h2 : f s'.mem <;> rw [h1, h2] at hR
      · exact hR
      · exact hR.elim
      · exact hR.elim
      · exact ⟨hR, hP _ _ h1⟩)
    (akeeps_memRead _) (akeeps_memRead _)

/-- `asPtr` of a value with no pointer without provenance, its leaves in `S'`, avoiding `A`. -/
theorem SelfS.asPtr {S' : BlockId → Prop} {v : Val} (hv : VK false S' v ∧ VAvoid A v) :
    SelfS A S a (fun p => PK false S' p ∧ PAvoid A p) (v.asPtr : M PPtr) := by
  obtain ⟨hk, hav⟩ := hv
  cases hk with
  | ptr p hp => cases hav with | ptr _ hpa => exact SelfS.pure ⟨hp, hpa⟩
  | _ => exact SelfS.throw _

/-- `resolveR` of such a pointer is `pure`. -/
theorem SelfS.resolveR {S' : BlockId → Prop} {p : PPtr} (hp : PK false S' p ∧ PAvoid A p)
    (n al : Nat) :
    SelfS A S a (fun r : PPtr × Nat => PK false S' r.1 ∧ PAvoid A r.1)
      (p.resolveR n al : M (PPtr × Nat)) := by
  unfold PPtr.resolveR
  split
  · exact absurd rfl (hp.2.2 _ _ _ _)
  · exact SelfS.pure hp
  · exact SelfS.pure hp

end

/-- `VK false (· ∉ A)` is `VAvoid A`. -/
theorem vAvoid_of_vk {A : List BlockId} {v : Val} (h : VK false (fun b => b ∉ A) v) :
    VAvoid A v := by
  induction h with
  | int w x => exact .int w x
  | ptr p hp =>
    refine .ptr p ?_
    cases p with
    | val q => exact PAvoid.val hp
    | poison => exact PAvoid.poison A
    | noprov => exact absurd hp Bool.false_ne_true
  | byte bs _ => exact .byte bs
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

theorem keepsL_and {α : Type} {a : Addrs} {mm : Mem} {P Q : α → Prop} {x : M α}
    (h1 : Keeps a mm P x) (h2 : Keeps a mm Q x) : Keeps a mm (fun v => P v ∧ Q v) x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1a, h1m, hP⟩ := h1 o s l r s₁ ha hm hx
    ⟨h1a, h1m, fun v hv => ⟨hP v hv, (h2 o s l r s₁ ha hm hx).2.2 v hv⟩⟩

/-- **An F4 operand avoids `A`** when its register does (`EnvAvoidL.opd`) and the table does. -/
theorem keeps_opdEval_vAvoid [Who] {A : List BlockId} {a : Addrs} {mm : Mem} {ρ : Env}
    (ha : AddrsA A a) (o : Opd) (h : Equiv.Corr.opdL4 o = true)
    (hA : ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v) :
    Keeps a mm (VAvoid A) (o.eval ρ : M Val) := by
  cases o with
  | loc lvl =>
    cases hv : ρ[lvl]? with
    | some v => rw [Opd.eval_loc hv]; exact Keeps.pure' (hA lvl v rfl hv)
    | none =>
      simp only [Opd.eval, hv]
      exact Keeps.throwIllFormed' _
  | const c =>
    rw [Opd.eval_const]
    exact (keeps_constEval (P := fun b => b ∉ A) ha.null
      (fun g p hg => ha.globals p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))) c h).mono
      fun _ => vAvoid_of_vk

/-- **An F4 operand under `SelfS`**: no pointer without provenance, leaves in `OpsBlk ρ a`, and
avoiding `A`. -/
theorem SelfS.opdEval [Who] {A : List BlockId} {S : BlockId → Prop} {a : Addrs} {ρ : Env}
    (ha : AddrsA A a) (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) (o : Opd)
    (h : Equiv.Corr.opdL4 o = true) (hA : ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v) :
    SelfS A S a (fun u => VK false (OpsBlk ρ a) u ∧ VAvoid A u) (o.eval ρ : M Val) :=
  rsi_of_RS_keeps
    (UBFreeOracleIndepAAlloc.RS.opdEval o fun k hk => by
      subst hk; exact UBFreeOracleIndepB.cblind_of_constL4 k h)
    fun _ => keepsL_and (keeps_opdEval hρ o h) (keeps_opdEval_vAvoid ha o h hA)

/-- `JS` at a configuration that satisfies the memory-access hypotheses and `InvOwn4`. -/
theorem jS_of_hyp {A : List BlockId} {fn : Func} {fr : FnFrame} {st : List CallFrame} {s : St}
    (hA : MemAccHyp A fn fr s) (hI : InvOwn4 (.exec (.fn fr) st, s)) :
    JS A (OpsBlk fr.env s.addrs) s.mem ∧
      ∀ (l : Nat) (v : Val), fr.env[l]? = some v → NoNoprov v := by
  obtain ⟨-, -, ⟨henv, -⟩, -⟩ := hI
  have hv : ∀ (l : Nat) (v : Val), fr.env[l]? = some v → VLive s.mem v := fun l v hv =>
    (henv v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv))).1
  refine ⟨⟨hA.memJ, fun b hb => ?_⟩, fun l v h => noNoprov_of_vLive (hv l v h)⟩
  rcases hb with ⟨lvl, w, q, hw, hq, rfl⟩ | rfl | ⟨g, q, hg, rfl⟩
  · exact blkLive_of_leaf (hv lvl w hw) hq
  · exact hA.nullLive
  · exact hA.globLive g q hg

end Kit

end Equiv.Whole.UBFreeOracleIndepAStepMem
