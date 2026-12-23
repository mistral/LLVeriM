import FVM.Core.Memory.ProgUnknown

/-!
# Two lenses as one lens onto the pair

Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

A language state that holds two memories reaches each through a lens of its own; the product of
the two memory models (`FVM.Libraries.Memory.Product.Model`) is reached through one lens onto the
pair (docs: memory products, "One lens onto two memories"). This module builds that lens:

* `Lens.pair L₁ L₂ hd hc`: reads both components, writes the first and then the second. It needs
  the two lenses disjoint (`LensDisjoint L₁ L₂`, writing either leaves what the other reads) and
  their writes to commute (`hc`). Disjointness alone gives the lens laws `get_set` and `set_get`
  but not `set_set`: a state may record the order of two writes that touch different components,
  so that the last write through the pair would not erase the first. Two fields of a record satisfy
  both conditions (`Lens.pair_get`, `Lens.pair_set` read the lens back).
* `Lens.pair_disjoint`: a lens disjoint from both components is disjoint from the pair, so that a
  thread's state beside two memories stays beside their pair.
* `LensDisjoint.symm`: disjointness read the other way, for the second component's lifts.
* `MemPres.memOp_disjoint`: a request through one lens keeps a disjoint lens, the hypothesis that
  the lifts of `FVM.Libraries.Memory.Product.Lift` ask of a program made of one memory's requests.

**Credits.** `Lens` and its three laws are the very well-behaved lenses of Foster et al. (2007)
(docs: credits, "The memory layer"); the pair of two lenses follows the lens sum of Foster, Zeyda
and Woodcock (2016) (docs: credits, "Memory products").
-/

namespace FVM.Memory

variable {σ μ₁ μ₂ τ : Type}

/-- Disjointness read the other way: writing through the first lens leaves what the second reads,
and conversely. -/
theorem LensDisjoint.symm {L₁ : Lens σ μ₁} {L₂ : Lens σ μ₂} (h : LensDisjoint L₁ L₂) :
    LensDisjoint L₂ L₁ :=
  ⟨h.getT_set, h.get_setT⟩

/-- **One lens onto two memories**: reads both components, writes the first and then the second.
The lenses are disjoint (`hd`) and their writes commute (`hc`), as two fields of a record are:
disjointness gives `get_set` and `set_get`, and the commuting writes give `set_set`. After the
lens sum of Foster, Zeyda and Woodcock (2016) (docs: memory products, "One lens onto two
memories"). -/
def Lens.pair (L₁ : Lens σ μ₁) (L₂ : Lens σ μ₂) (hd : LensDisjoint L₁ L₂)
    (hc : ∀ m₁ m₂ s, L₁.set m₁ (L₂.set m₂ s) = L₂.set m₂ (L₁.set m₁ s)) : Lens σ (μ₁ × μ₂) where
  get s := (L₁.get s, L₂.get s)
  set m s := L₂.set m.2 (L₁.set m.1 s)
  get_set m s := by
    show (L₁.get (L₂.set m.2 (L₁.set m.1 s)), L₂.get (L₂.set m.2 (L₁.set m.1 s))) = m
    rw [hd.get_setT, L₁.get_set, L₂.get_set]
  set_get s := by
    show L₂.set (L₂.get s) (L₁.set (L₁.get s) s) = s
    rw [L₁.set_get, L₂.set_get]
  set_set m m' s := by
    show L₂.set m'.2 (L₁.set m'.1 (L₂.set m.2 (L₁.set m.1 s))) = L₂.set m'.2 (L₁.set m'.1 s)
    rw [hc, L₂.set_set, L₁.set_set]

section Pair

variable {L₁ : Lens σ μ₁} {L₂ : Lens σ μ₂} {hd : LensDisjoint L₁ L₂}
  {hc : ∀ m₁ m₂ s, L₁.set m₁ (L₂.set m₂ s) = L₂.set m₂ (L₁.set m₁ s)}

@[simp] theorem Lens.pair_get (s : σ) : (Lens.pair L₁ L₂ hd hc).get s = (L₁.get s, L₂.get s) :=
  rfl

@[simp] theorem Lens.pair_set (m : μ₁ × μ₂) (s : σ) :
    (Lens.pair L₁ L₂ hd hc).set m s = L₂.set m.2 (L₁.set m.1 s) :=
  rfl

/-- **A lens disjoint from both components is disjoint from the pair**: a thread's state beside
two memories stays beside their pair. -/
theorem Lens.pair_disjoint {LT : Lens σ τ} (h₁ : LensDisjoint L₁ LT) (h₂ : LensDisjoint L₂ LT) :
    LensDisjoint (Lens.pair L₁ L₂ hd hc) LT where
  get_setT t s := by
    show (L₁.get (LT.set t s), L₂.get (LT.set t s)) = (L₁.get s, L₂.get s)
    rw [h₁.get_setT, h₂.get_setT]
  getT_set m s := by
    show LT.get (L₂.set m.2 (L₁.set m.1 s)) = LT.get s
    rw [h₂.getT_set, h₁.getT_set]

/-- **A request through one lens keeps a disjoint lens**: a request of the first memory leaves the
second memory alone, the hypothesis `MemPres` of the lifts `LTriple.inl` and `LTriple.inr`
(`FVM.Libraries.Memory.Product.Lift`). -/
theorem MemPres.memOp_disjoint {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err ε E β : Type}
    [MemModel μ₁ Blk Loc Cell Info Γ Op Err] (h : LensDisjoint L₁ L₂) (ι : Err → ε) (o : Op β) :
    MemPres L₂ (memOp L₁ ι o : SemM ε σ E β) := by
  intro or s l r s' hr
  rw [run_memOp] at hr
  revert hr
  cases MemModel.run o (L₁.get s) with
  | ok vm => intro hr; cases hr; exact h.getT_set _ _
  | error e => intro hr; cases hr; rfl

end Pair

end FVM.Memory
