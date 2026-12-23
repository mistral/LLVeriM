import FVM.Core.Memory.Prog
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# A whole-state triple as a local triple, through a memory relation

The ownership logic states LLVM's contracts as local triples through the lens `stL`
(`LTriple`, `FVM/Core/Memory/Prog.lean`). A proof on the whole-state logic says what a program
returns, but not what it does to the memory. This module lifts such a proof with a second
whole-state triple that says only that: every finished run, returning or failing, ends in a memory
related to the one it started in by a relation `Rel`, and `Rel` keeps every owned resource
(`KeepsOwn G Rel`, from a memory satisfying `G`). Then the first triple holds as a local triple
whose owned memory passes the run unchanged (`ltripleL_of_rel`).

* `Rel` the identity is a step that leaves the memory alone (`MemPres`): `LTriple.ofPres`, with
  the memory's preservation as a whole-state triple (`ltripleL_of_eq`).
* LLVM's function bodies that touch no memory but their own frame's pop at the return relate the
  memory to the same memory or to the frame popped (`PopRel`, `IR/Own/Frame.lean`).

The relation's triple is proved by the whole-state generator on the same program, with the memory
at entry as a parameter; it asks no total correctness (its divergence postcondition is `True`), so
the divergence postcondition of the local triple is the first triple's.

The lemmas are stated over any memory model and lens: nothing here is LLVM's.
-/

open Std.WP

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

variable (μ Blk Loc Cell Info) in
/-- **A memory relation that keeps every owned resource**: from an invariant memory satisfying
`G`, a memory related by `Rel` is invariant and owns every resource the first one owns. -/
def KeepsOwn (G : μ → Prop) (Rel : μ → μ → Prop) : Prop :=
  ∀ m m' (X : MProp Blk Loc Cell Info), Wf m → G m → Rel m m' → own X m → Wf m' ∧ own X m'

/-- The identity keeps every owned resource. -/
theorem keepsOwn_eq (G : μ → Prop) : KeepsOwn μ Blk Loc Cell Info G (fun m m' => m' = m) :=
  fun _ _ _ hwf _ he hown => he ▸ ⟨hwf, hown⟩

/-- **A whole-state triple and a memory relation give a local triple.** `ht` says what the
program does; `hrel` that every finished run from a state of `Φ`, whose memory satisfies `G` and
the invariant, ends in a memory related by `Rel` to the memory it started in; `Rel` keeps every
owned resource from a memory satisfying `G`. Then any owned memory `F` passes the run: on a return
with `Ψ`, on an error with `EΦ`. The divergence postcondition is `ht`'s. -/
theorem ltripleL_of_relWf {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {EΦ : ε → σ → List E → Prop} {D : DivPost E} {G : μ → Prop}
    {Rel : μ → μ → Prop} (hk : KeepsOwn μ Blk Loc Cell Info G Rel) (ht : Triple x Φ Ψ (EΦ, D))
    (hrel : ∀ m₀, Triple x
      (fun o s hi => Φ o s hi ∧ G (L.get s) ∧ Wf (L.get s) ∧ L.get s = m₀)
      (fun _ _ s _ => Rel m₀ (L.get s)) (fun _ s _ => Rel m₀ (L.get s), fun _ => True))
    (F : MProp Blk Loc Cell Info) :
    LTriple L x (fun o s hi r => (Φ o s hi ∧ G (L.get s)) ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, ⟨hΦ, hG⟩, hF⟩ => ?_⟩
  have h₁ := ht.le_wp o s hi hΦ
  have h₂ := (hrel (L.get s)).le_wp o s hi ⟨hΦ, hG, hwf, rfl⟩
  have hown : own (R ∗ F) (L.get s) := ⟨b, c, hj, r₁, r₂, hr, hR, hF⟩
  rw [wp_eq] at h₁ h₂ ⊢
  revert h₁ h₂
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a =>
      intro hΨ hrl
      obtain ⟨hw', b', c', hj', r₁', r₂', hr', hR', hF'⟩ := hk _ _ _ hwf hG hrl hown
      exact ⟨hw', b', c', hj', r₁', r₂', hr', hR', hΨ, hF'⟩
    | error e =>
      intro hE hrl
      obtain ⟨hw', b', c', hj', r₁', r₂', hr', hR', hF'⟩ := hk _ _ _ hwf hG hrl hown
      exact ⟨hw', b', c', hj', r₁', r₂', hr', hR', hE, hF'⟩
  | div t => exact fun h _ => h

/-- `ltripleL_of_relWf` with a relation triple that needs neither `G` nor the invariant. -/
theorem ltripleL_of_rel {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {EΦ : ε → σ → List E → Prop} {D : DivPost E} {G : μ → Prop}
    {Rel : μ → μ → Prop} (hk : KeepsOwn μ Blk Loc Cell Info G Rel) (ht : Triple x Φ Ψ (EΦ, D))
    (hrel : ∀ m₀, Triple x (fun o s hi => Φ o s hi ∧ L.get s = m₀)
      (fun _ _ s _ => Rel m₀ (L.get s)) (fun _ s _ => Rel m₀ (L.get s), fun _ => True))
    (F : MProp Blk Loc Cell Info) :
    LTriple L x (fun o s hi r => (Φ o s hi ∧ G (L.get s)) ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  ltripleL_of_relWf hk ht
    (fun m₀ => ⟨fun o s hi ⟨hΦ, _, _, he⟩ => (hrel m₀).le_wp o s hi ⟨hΦ, he⟩⟩) F

/-- **A step that leaves the memory alone, as a whole-state triple**: `LTriple.ofPres` with the
preservation proved by the whole-state generator. -/
theorem ltripleL_of_eq {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} {Φ : Assn σ E}
    {Ψ : α → Assn σ E} {EΦ : ε → σ → List E → Prop} {D : DivPost E} (ht : Triple x Φ Ψ (EΦ, D))
    (hrel : ∀ m₀, Triple x (fun o s hi => Φ o s hi ∧ L.get s = m₀)
      (fun _ _ s _ => L.get s = m₀) (fun _ s _ => L.get s = m₀, fun _ => True))
    (F : MProp Blk Loc Cell Info) :
    LTriple L x (fun o s hi r => Φ o s hi ∧ F r)
      (fun v o s hi r => Ψ v o s hi ∧ F r) (fun e s hi r => EΦ e s hi ∧ F r) D :=
  (ltripleL_of_rel (keepsOwn_eq (fun _ => True)) ht hrel F).pre
    fun _ _ _ _ ⟨hΦ, hF⟩ => ⟨⟨hΦ, trivial⟩, hF⟩

end LLVM2Lean.IR.Own
