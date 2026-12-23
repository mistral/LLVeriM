import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Hand`: a join hands over join permissions

A toy of three threads: the root spawns `A`, `A` spawns `B` and finishes holding `B`'s join
permission, which `A`'s index says it hands over; the root joins `A`, receives `B`'s permission
and joins `B`. The tests follow the ghost state along those moves (`Ghost.spawn`, `Ghost.joinH`,
`Ghost.join`), check the joiner's view the component computes (`syncJoined`) against it, check the
end condition a finishing `A` meets (`HandEnd`), and check the line the hand-over draws: without
it, the root never gets `B`'s permission; a thread that hands nothing over is joined as before.
`SyncHandRun` proves the same toy as a program.

At the default `none` the hand-overs change nothing: the joiner's view is its view without the
joined thread's permission (`syncJoined`), a step's end owes nothing (`HandEndO`), and so the
field `join` of `SyncSpec`, and that of `BarSpec.toSyncSpec`, which builds a `SyncSpec` at the
default, have the form they had without the parameter.
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncHand

open FVM FVM.Concurrency

/-- The toy's roles, its specification indices. -/
inductive Role where
  /-- the root, which spawns `A` and joins `A`, then `B` -/
  | root
  /-- `A`, which spawns `B` and finishes without joining it -/
  | a
  /-- `B`, which `A` spawns -/
  | b
  deriving DecidableEq

/-- `A`'s id: the root's first child. -/
def aId : Tid := Tid.root.child 0

/-- `B`'s id: `A`'s first child. -/
def bId : Tid := aId.child 0

/-- What a finished thread hands over: `A` hands over `B`'s permission; the others nothing. -/
def es : Role → Option (Perms Role)
  | .a => some fun u => if u = bId then some .b else none
  | _ => none

/-- The root alone. -/
def g₀ : Ghost Role := Ghost.start fun _ => .root

/-- The root spawned `A`, passing it nothing. -/
def g₁ : Ghost Role := g₀.spawn .root aId .a Perms.empty

/-- `A` spawned `B`, passing it nothing. -/
def g₂ : Ghost Role := g₁.spawn aId bId .b Perms.empty

/-- The root joined `A`, which handed over what its index names. -/
def g₃ : Ghost Role := g₂.joinH .root aId (estOf es (g₂.ix aId))

/-- The root joined `B`. -/
def g₄ : Ghost Role := g₃.join bId

/-- The root holds `A`'s permission and `A` holds `B`'s before the join. -/
example : g₂.perms .root aId = some .a ∧ g₂.perms aId bId = some .b ∧ g₂.perms .root bId = none := by
  decide

/-- `A`, finishing, holds what it hands over: its finishing step meets the end condition. -/
example {σ μ C R Blk Loc Cell Info : Type} (W : BarView Blk Loc Cell Info)
    (U : RdvView Blk Loc Cell Info) (n : Nat) (r : R) :
    HandEnd (σ := σ) (μ := μ) (C := C) es .a (g₂.perms aId, W, U, n) (.done r) := by
  intro u x hx
  simp only [es, estOf, Option.getD_some] at hx
  split at hx
  · cases hx; subst u; show g₂.perms aId bId = some .b; decide
  · cases hx

/-- **The hand-over**: after the root joined `A`, it holds `B`'s permission, and nobody holds
`A`'s. -/
example : g₃.perms .root bId = some .b ∧ g₃.hold aId = none := by decide

/-- The root's view after the join, as the component computes it from its view before
(`syncJoined`), names `B` and no longer `A`, as the ghost state does. -/
example {Blk Loc Cell Info : Type} (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info)
    (n : Nat) :
    (syncJoined (some es) (g₂.perms .root, W, U, n) aId).1 bId = g₃.perms .root bId ∧
      (syncJoined (some es) (g₂.perms .root, W, U, n) aId).1 aId = g₃.perms .root aId := by
  show (g₂.perms .root).handed aId ((g₂.perms .root aId).elim Perms.empty (estOf es)) bId =
      g₃.perms .root bId ∧
    (g₂.perms .root).handed aId ((g₂.perms .root aId).elim Perms.empty (estOf es)) aId =
      g₃.perms .root aId
  decide

/-- Then the root joins `B`: after it, it holds no permission. -/
example : g₄.perms .root aId = none ∧ g₄.perms .root bId = none := by decide

/-- **Without the hand-over** the root never gets `B`'s permission: a join consumes `A`'s and
hands nothing. -/
example : (g₂.join aId).perms .root bId = none := by decide

/-- A thread that hands nothing over is joined as without hand-overs. -/
example : g₂.joinH aId bId (estOf es .b) = g₂.join bId := by
  simp [Ghost.joinH, Ghost.join, es, estOf, Perms.empty]

/-- The holders of the toy stay acyclic along the moves. -/
example : g₃.Acyclic := by
  have h₀ : g₀.Acyclic := Ghost.start_acyclic _
  have h₁ : g₁.Acyclic := h₀.spawn (by decide) (fun t h => by simp [g₀, Ghost.start] at h)
    (by decide) (Perms.empty_sub _)
  have h₂ : g₂.Acyclic := h₁.spawn (by decide) (fun t h => by
      by_cases ht : t = aId
      · subst ht; revert h; decide
      · simp [g₁, g₀, Ghost.spawn, Ghost.start, Perms.empty, ht] at h)
    (by decide) (Perms.empty_sub _)
  exact h₂.joinH _ (by decide)

/-! ## At the default `none` -/

section Default

open FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- Without hand-overs, the joiner's view is its view without the joined thread's permission. -/
example (v : SyncV X Blk Loc Cell Info) (t : Tid) :
    syncJoined none v t = (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) := rfl

/-- Without hand-overs, a step's end owes them nothing. -/
example (x : X) (v : SyncV X Blk Loc Cell Info) (nx : Next σ μ C R) :
    HandEndO none x v nx = True := rfl

/-- **`SyncSpec`'s join at the default**, either way: the joiner resumes without the joined
thread's permission. -/
example (Inv : Tid → X → SyncV X Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → SyncV X Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E) :
    (∀ i x (v : SyncV X Blk Loc Cell Info) t f xt r o s h o' s' h' a, v.1 t = some xt →
      (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a →
      Inv i x (syncJoined none v t) (f r) o s h a) ↔
    (∀ i x (v : SyncV X Blk Loc Cell Info) t f xt r o s h o' s' h' a, v.1 t = some xt →
      (Wt i x v (.join t f) o s h ∗ Post t xt r o' s' h') a →
      Inv i x (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) (f r) o s h a) := Iff.rfl

/-- A `SyncSpec` at the default: its join, without the joined thread's permission. -/
example {p : Prog σ μ ε E C R M}
    (sp : SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    ∀ i x v t f xt r o s h o' s' h' a, v.1 t = some xt →
      (sp.Wt i x v (.join t f) o s h ∗ sp.Post t xt r o' s' h') a →
      sp.Inv i x (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) (f r) o s h a :=
  sp.join

/-- **`BarSpec.toSyncSpec` builds a `SyncSpec` at the default**, whose join is the barrier
specification's, lifted, at the view without the joined thread's permission. -/
example {p : Prog σ μ ε E C R M}
    (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X none :=
  sp.toSyncSpec

example {p : Prog σ μ ε E C R M}
    (sp : BarSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X) :
    ∀ i x v t f xt r o s h o' s' h' a, v.1 t = some xt →
      (sp.liftWt i x v (.join t f) o s h ∗ sp.Post t xt r o' s' h') a →
      sp.liftInv i x (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) (f r) o s h a :=
  sp.toSyncSpec.join

end Default

end FVM.Tests.Concurrency.PoolLogic.SyncHand
