import Equiv.Ops.PlainActsF4Leaves
import Equiv.Whole.StartLinkActsUPieces

/-!
# `StartActPlain_stmt`'s depth half: the `NF` kit

`StartLinkActPlain` tracks the
`nofree` flags of the live activations, `NF s = s.acts.map (·.nofree)`, across a function step at
the linked module (`nf_fnStep_lm`, `StartLinkActPlainNF`). Only a `ret` changes them (its
`popFrame` drops the head); every other step keeps them.

The invariant every arm keeps is `PNF v s := PF s && decide (NF s = v)`, from `PF` (`PlainActsF4`,
which makes `checkEffect` a no-op and `finalizeInit` write nothing), at the value `v` the flags had
before the step: `KeepsPNF v x := FixesFrom (PNF v) true x`.

* `KeepsPNF.of_afProj`: a `Fixes afProj` step keeps the activations, hence `PF` and `NF`.
* `keepsPNF_checkEffect`: a no-op under `PF`.
* `keepsPNF_vaNoteCall`: `Act.vaSetCall` rewrites only the head's `vaCall`.
* `keepsPNF_modify`, the bind/map rules and the `pnf_steps` macro (the `pf_steps` twin).

No premise; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainNF

open Equiv.Ops

/-- The `nofree` flags of the live activations, innermost first. -/
def NF (s : St) : List Bool := s.acts.map (·.nofree)

/-- What a function step does to the flags: a return (`.inr (.inl _)`) drops the innermost one,
every other result keeps them. -/
def NFStep : StepRes → List Bool → List Bool → Prop
  | .inr (.inl _), old, new => new = old.tail
  | _, old, new => new = old

/-- **`PF`, with the flags at `v`.** -/
def PNF (v : List Bool) (s : St) : Bool := PF s && decide (NF s = v)

theorem PNF_iff (v : List Bool) (s : St) : PNF v s = true ↔ PF s = true ∧ NF s = v := by
  simp [PNF]

theorem PF_of_PNF {v : List Bool} {s : St} (h : PNF v s = true) : PF s = true :=
  ((PNF_iff v s).1 h).1

theorem NF_of_PNF {v : List Bool} {s : St} (h : PNF v s = true) : NF s = v :=
  ((PNF_iff v s).1 h).2

/-- **`x` keeps `PF` and the flags at `v`.** -/
abbrev KeepsPNF {α : Type} (v : List Bool) (x : M α) : Prop := FixesFrom (PNF v) true x

/-- The flags of every run that ends, from `PNF`. -/
theorem KeepsPNF.run {α : Type} {x : M α} (h : ∀ v, KeepsPNF v x) {o : Orc} {s s' : St}
    {l : List Event} {r : Except Outcome α} (hs : PF s = true) (hr : x.run o s = .ret l (r, s')) :
    PF s' = true ∧ NF s' = NF s :=
  (PNF_iff _ _).1 (h (NF s) o s l r s' ((PNF_iff _ _).2 ⟨hs, rfl⟩) hr)

theorem PNF_of_afProj {v : List Bool} {s s' : St} (h : afProj s' = afProj s) :
    PNF v s' = PNF v s := by
  have hp := PF_of_afProj h
  simp only [afProj, Prod.mk.injEq] at h
  simp only [PNF, NF, hp, h.2.1]
  rfl

theorem KeepsPNF.of_afProj {α : Type} {v : List Bool} {x : M α} (h : Fixes afProj x) :
    KeepsPNF v x :=
  fun _ _ _ _ _ hv hr => (PNF_of_afProj (h.run hr)).trans hv

theorem keepsPNF_nh {α : Type} {v : List Bool} {x : M α} (h : Fixes StG.nonHeap x) :
    KeepsPNF v x :=
  KeepsPNF.of_afProj (Fixes.afProj_of_nonHeap h)

theorem KeepsPNF.map {α β : Type} {v : List Bool} {x : M α} {g : α → β} (h : KeepsPNF v x) :
    KeepsPNF v (g <$> x) := by
  rw [map_eq_pure_bind]
  exact FixesFrom.bind h fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem KeepsPNF.discard {α : Type} {v : List Bool} {x : M α} (h : KeepsPNF v x) :
    KeepsPNF v (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact h.map

theorem KeepsPNF.seq_right {α β : Type} {v : List Bool} {x : M α} {y : M β}
    (hx : KeepsPNF v x) (hy : KeepsPNF v y) : KeepsPNF v (x *> y) := by
  rw [seqRight_eq_bind]; exact FixesFrom.bind hx fun _ => hy

theorem keepsPNF_checkEffect {v : List Bool} {p : PPtr} {n : Nat} {write defer : Bool} :
    KeepsPNF v (checkEffect p n write defer : M (List Nat)) := by
  intro o s l r s' hv hr
  rw [run_checkEffect_free (accessFree_of_PF (PF_of_PNF hv))] at hr
  cases hr; exact hv

theorem keepsPNF_modify {v : List Bool} {g : St → St}
    (hg : ∀ s, PF s = true → PF (g s) = true ∧ NF (g s) = NF s) :
    KeepsPNF v (modify g : M Unit) := by
  intro o s l r s' hv hr
  have : (modify g : M Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]
  obtain ⟨hp, hn⟩ := (PNF_iff v s).1 hv
  obtain ⟨h1, h2⟩ := hg s hp
  exact (PNF_iff v _).2 ⟨h1, h2.trans hn⟩

/-- **Two runs**: `PF` and the flags from `KeepsPF` and a proof that the flags are kept. -/
theorem KeepsPNF.of_keepsPF {α : Type} {v : List Bool} {x : M α} (hp : KeepsPF x)
    (hn : ∀ o s l r s', PF s = true → x.run o s = .ret l (r, s') → NF s' = NF s) :
    KeepsPNF v x := by
  intro o s l r s' hv hr
  obtain ⟨h1, h2⟩ := (PNF_iff v s).1 hv
  exact (PNF_iff v s').2 ⟨hp o s l r s' h1 hr, (hn o s l r s' h1 hr).trans h2⟩

theorem NF_vaSetCall (w : Option (List (Ty × Option (Nat × Nat)))) :
    ∀ acts : List Act, (Act.vaSetCall w acts).map (·.nofree) = acts.map (·.nofree)
  | [] => rfl
  | _ :: _ => rfl

theorem NF_setCbLate (l : CalleeLate) :
    ∀ acts : List Act, (Act.setCbLate l acts).map (·.nofree) = acts.map (·.nofree)
  | [] => rfl
  | _ :: _ => rfl

/-- **`vaNoteCall` keeps the flags**: it rewrites only the head's `vaCall`. -/
theorem keepsPNF_vaNoteCall {v : List Bool} (fty : FnTy) (code : Code) (args : List Arg) :
    KeepsPNF v (vaNoteCall fty code args : M Unit) := by
  refine KeepsPNF.of_keepsPF (keepsPF_vaNoteCall fty code args) fun o s l r s' _ hr => ?_
  unfold vaNoteCall at hr
  split at hr
  · split at hr
    · simp only [SemM.run_modify, T.ret.injEq, Prod.mk.injEq] at hr
      rw [← hr.2.2]
      exact NF_vaSetCall _ s.acts
    · cases hr; rfl
  · cases hr; rfl

/-- **A proof of `KeepsPNF` that follows the code** (`pf_steps`' twin). -/
syntax "pnf_steps" : tactic
macro_rules
  | `(tactic| pnf_steps) => `(tactic| repeat' (first
    | with_reducible exact keepsPNF_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPNF.map ?_
    | with_reducible refine KeepsPNF.seq_right ?_ ?_
    | with_reducible refine KeepsPNF.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPNF.of_afProj ?_; af_fixes; done)))

end Equiv.Whole.StartLinkActPlainNF
