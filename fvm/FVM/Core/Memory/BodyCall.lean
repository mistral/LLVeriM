import FVM.Core.Memory.Body

/-!
# The body view at allocations, frame pops and calls

Part of the memory layer's program logic (docs: memory layer, "The body view").
`FVM.Core.Memory.Body` walks the steps that touch an atom in place (`LTriple.bodySpecAt`, the answer
fixed, no error) or none (`LTriple.bodySpec0`). A function's body also creates atoms (an allocation:
the answer is the new block, which the language's definition chooses), drops them (the pop of its
call frame at its exit frees its own blocks), and hands some to a callee (a call: the callee's
local triple on the atoms it needs, the others beside it). This module gives those steps their
forms on the body's state, each a plain triple that holds at every postcondition, as
`LTriple.bodySpecAt`:

* `LTriple.bodySpecV`: the general step, the atoms `As` at a known position replaced by `Bs v`, the
  answer `v` free, an error allowed (`Ε`, which the local triple's error assertion reads through
  `hE`); `LTriple.bodySpecVLit`, its form for the body walk (the lists before and after literal,
  equal by `rfl`);
* `LTriple.bodySpecNew`: a step that creates one atom, put in front of the list (`A' v :: As`, the
  rest of the list whatever it is, so that a walk unifies it with the body's state);
  `LTriple.bodySpec0V`: a step that touches no atom, with its answer free (a read of an oracle);
* `LTriple.bodySpecDrop`, `LTriple.bodySpecDropLit`: a step that consumes atoms and gives back what
  the body no longer needs (the blocks that a frame's pop frees), dropped since ownership is affine
  (`own_weaken`);
* `LTriple.bodySpecCall`, `LTriple.bodySpecCallLit`, `LTriple.bodySpecCallAt`,
  `LTriple.bodySpecCallAtLit`: a callee's local triple, stated from its entry state `s₀` (so that
  its postcondition can say what the call keeps of `s₀`), on the atom at a known position, the
  other atoms and `R` beside it; its error assertion read by the body's through `hE`.

The positions are given before the walk (literal lists, holes `_` for the atoms that the step does
not touch): no witness is searched, and an atom at a position that does not match the step's own
fails the step's `Body` premise.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

variable {L : Lens σ μ} {α : Type}

/-- The atoms `As` in the middle of a list, moved to the front. -/
theorem sepList_mid (l₁ As l₂ : List (MProp Blk Loc Cell Info)) :
    sepList (l₁ ++ As ++ l₂) = (sepList As ∗ sepList (l₁ ++ l₂)) := by
  rw [← sepList_append]
  exact sepList_perm (by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := l₁) (l₂ := As)).append_right l₂)

/-- Owning `R` beside `A` and the rest is owning `R` and the rest beside `A`. -/
theorem sep_swap_out (R A Rest : MProp Blk Loc Cell Info) :
    (R ∗ (A ∗ Rest)) = ((R ∗ Rest) ∗ A) := by
  rw [sep_comm A Rest, sep_assoc]

/-- **The general step**: the atoms `As` at position `|l₁|` replaced by `Bs v`, the answer `v`
free, an error `Ε` allowed, which the local triple's error assertion `QE` takes whatever the atoms
(`hE`). -/
theorem LTriple.bodySpecV {x : SemM ε σ E α} {As : List (MProp Blk Loc Cell Info)}
    {Bs : α → List (MProp Blk Loc Cell Info)} {Φ C : σ → Prop} {Ψ : α → σ → Prop}
    {Ε : ε → σ → List E → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (sepList As ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (sepList (Bs v) ∗ F) r) (fun e s hi r => Ε e s hi ∧ F r) D)
    (R : MProp Blk Loc Cell Info) (l₁ l₂ : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, Ε e s hi → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ As ++ l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (l₁ ++ Bs v ++ l₂) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have hown : own (R ∗ (sepList As ∗ sepList (l₁ ++ l₂))) (L.get s) := by
    have := hb.own; rwa [sepList_mid] at this
  have := (h (sepList (l₁ ++ l₂)) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨⟨hb.facts, hc⟩, hown⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_) (fun e s' hi' herr => ?_) this
  · obtain ⟨hwf, hown'⟩ := hpost
    obtain ⟨hΨ, hown''⟩ := own_sep_pure.1 hown'
    refine hk v s' hi' ⟨hwf, ?_, hΨ⟩
    rw [sepList_mid]; exact hown''
  · obtain ⟨hwf, hown'⟩ := herr
    obtain ⟨hΕ, hown''⟩ := own_sep_pure.1 hown'
    exact ⟨hwf, own_mono (sep_mono fun r _ => hE e s' hi' r hΕ) hown''⟩

/-- `bodySpecV` for the body walk: the lists before (`As₀`) and after (`Bs₀ v`) literal, equal to
`l₁ ++ As ++ l₂` and `l₁ ++ Bs v ++ l₂` by `rfl`. -/
theorem LTriple.bodySpecVLit {x : SemM ε σ E α} {As : List (MProp Blk Loc Cell Info)}
    {Bs : α → List (MProp Blk Loc Cell Info)} {Φ C : σ → Prop} {Ψ : α → σ → Prop}
    {Ε : ε → σ → List E → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (sepList As ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (sepList (Bs v) ∗ F) r) (fun e s hi r => Ε e s hi ∧ F r) D)
    (R : MProp Blk Loc Cell Info) (As₀ : List (MProp Blk Loc Cell Info))
    (Bs₀ : α → List (MProp Blk Loc Cell Info)) (l₁ l₂ : List (MProp Blk Loc Cell Info))
    (hA : As₀ = l₁ ++ As ++ l₂) (hB : ∀ v, Bs₀ v = l₁ ++ Bs v ++ l₂) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, Ε e s hi → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R As₀ Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (Bs₀ v) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  have hB' : Bs₀ = fun v => l₁ ++ Bs v ++ l₂ := funext hB
  subst hA hB'; exact LTriple.bodySpecV h R l₁ l₂ Q QE hE

/-- **A step that creates one atom** `A' v` (an allocation: the answer `v` the new block), put in
front of the body's atoms `As`, whatever they are; an error `Ε` allowed (`hE`). -/
theorem LTriple.bodySpecNew {x : SemM ε σ E α} {A' : α → MProp Blk Loc Cell Info}
    {Φ C : σ → Prop} {Ψ : α → σ → Prop} {Ε : ε → σ → List E → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ F r)
      (fun v _ s _ r => Ψ v s ∧ (A' v ∗ F) r) (fun e s hi r => Ε e s hi ∧ F r) D)
    (R : MProp Blk Loc Cell Info) (As : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, Ε e s hi → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R As Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (A' v :: As) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  have h' : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (sepList [] ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (sepList [A' v] ∗ F) r) (fun e s hi r => Ε e s hi ∧ F r) D := by
    intro F
    simp only [sepList, emp_sep, sep_emp]
    exact h F
  exact LTriple.bodySpecV h' R [] As Q QE hE

/-- **A step that touches no atom, its answer free** (a read of an oracle): the facts move from `Φ`
to `Ψ v`, the atoms stay. -/
theorem LTriple.bodySpec0V {x : SemM ε σ E α} {Φ C : σ → Prop} {Ψ : α → σ → Prop}
    {D : DivPost E}
    (h : ∀ F : MProp Blk Loc Cell Info, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ F r)
      (fun v _ s _ r => Ψ v s ∧ F r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (As : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R As Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R As (Ψ v) s' → Q v o s' hi')) Q (EU, D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have := (h (sepList As) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨⟨hb.facts, hc⟩, hb.own⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_)
    (fun _ _ _ ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr fun _ h => h).elim) this
  obtain ⟨hwf, hown'⟩ := hpost
  obtain ⟨hΨ, hown''⟩ := own_sep_pure.1 hown'
  exact hk v s' hi' ⟨hwf, hown'', hΨ⟩

/-- **A step that consumes the atoms `Ds`** at position `|l₁|` and gives back `A' v`, which the body
drops (ownership is affine): the blocks that the pop of a call frame frees. -/
theorem LTriple.bodySpecDrop {x : SemM ε σ E α} {Ds : List (MProp Blk Loc Cell Info)}
    {A' : α → MProp Blk Loc Cell Info} {Φ C : σ → Prop} {Ψ : α → σ → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (sepList Ds ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (A' v ∗ F) r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (l₁ l₂ : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ Ds ++ l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (l₁ ++ l₂) (Ψ v) s' → Q v o s' hi')) Q (EU, D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have hown : own (R ∗ (sepList Ds ∗ sepList (l₁ ++ l₂))) (L.get s) := by
    have := hb.own; rwa [sepList_mid] at this
  have := (h (sepList (l₁ ++ l₂)) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨⟨hb.facts, hc⟩, hown⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_)
    (fun _ _ _ ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr fun _ h => h).elim) this
  obtain ⟨hwf, hown'⟩ := hpost
  obtain ⟨hΨ, hown''⟩ := own_sep_pure.1 hown'
  rw [sep_swap_out] at hown''
  exact hk v s' hi' ⟨hwf, own_weaken hown'', hΨ⟩

/-- `bodySpecDrop` for the body walk: the lists before and after literal, by `rfl`. -/
theorem LTriple.bodySpecDropLit {x : SemM ε σ E α} {Ds : List (MProp Blk Loc Cell Info)}
    {A' : α → MProp Blk Loc Cell Info} {Φ C : σ → Prop} {Ψ : α → σ → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (sepList Ds ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (A' v ∗ F) r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (As₀ Bs₀ l₁ l₂ : List (MProp Blk Loc Cell Info))
    (hA : As₀ = l₁ ++ Ds ++ l₂) (hB : Bs₀ = l₁ ++ l₂) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R As₀ Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R Bs₀ (Ψ v) s' → Q v o s' hi')) Q (EU, D) := by
  subst hA hB; exact LTriple.bodySpecDrop h R l₁ l₂ Q EU

/-- **A call through the callee's local triple**, on the atom `A` at position `|l₁|`: the triple
stated from the entry state `s₀` (where the body's facts `Φ` and the call's side condition `C`
hold), so that its postcondition `Ψ v` can carry what the call keeps of `s₀`; the other atoms and
`R` beside it; its answer free; its error assertion `QEc` read by the body's `QE` (`hE`). -/
theorem LTriple.bodySpecCall {x : SemM ε σ E α} {A : MProp Blk Loc Cell Info}
    {A' : α → MProp Blk Loc Cell Info} {Φ C : σ → Prop} {Ψ : α → σ → Prop}
    {QEc : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ s₀, Φ s₀ → C s₀ → LTriple L x (fun _ s _ r => s = s₀ ∧ A r)
      (fun v _ s _ r => Ψ v s ∧ A' v r) QEc D)
    (R : MProp Blk Loc Cell Info) (l₁ l₂ : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, QEc e s hi r → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ A :: l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (l₁ ++ A' v :: l₂) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have hown : own ((R ∗ sepList (l₁ ++ l₂)) ∗ A) (L.get s) := by
    have := hb.own; rwa [sepList_perm List.perm_middle, sepList, sep_swap_out] at this
  have := (h s hb.facts hc (R ∗ sepList (l₁ ++ l₂))).le_wp o s hi
    ⟨hb.wf, own_sep_pure.2 ⟨rfl, hown⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_) (fun e s' hi' herr => ?_) this
  · obtain ⟨hwf, hown'⟩ := hpost
    obtain ⟨hΨ, hown''⟩ := own_sep_pure.1 hown'
    refine hk v s' hi' ⟨hwf, ?_, hΨ⟩
    rw [sepList_perm List.perm_middle, sepList, sep_swap_out]; exact hown''
  · obtain ⟨hwf, hown'⟩ := herr
    rw [sep_assoc, sep_comm (sepList (l₁ ++ l₂)), ← sep_assoc] at hown'
    exact ⟨hwf, own_mono (sep_mono fun r h => hE e s' hi' r h) (own_weaken hown')⟩

/-- `bodySpecCall` for the body walk: the lists before and after literal, by `rfl`. -/
theorem LTriple.bodySpecCallLit {x : SemM ε σ E α} {A : MProp Blk Loc Cell Info}
    {A' : α → MProp Blk Loc Cell Info} {Φ C : σ → Prop} {Ψ : α → σ → Prop}
    {QEc : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ s₀, Φ s₀ → C s₀ → LTriple L x (fun _ s _ r => s = s₀ ∧ A r)
      (fun v _ s _ r => Ψ v s ∧ A' v r) QEc D)
    (R : MProp Blk Loc Cell Info) (As₀ : List (MProp Blk Loc Cell Info))
    (Bs₀ : α → List (MProp Blk Loc Cell Info)) (l₁ l₂ : List (MProp Blk Loc Cell Info))
    (hA : As₀ = l₁ ++ A :: l₂) (hB : ∀ v, Bs₀ v = l₁ ++ A' v :: l₂) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, QEc e s hi r → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R As₀ Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (Bs₀ v) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  have hB' : Bs₀ = fun v => l₁ ++ A' v :: l₂ := funext hB
  subst hA hB'; exact LTriple.bodySpecCall h R l₁ l₂ Q QE hE

/-- **A call through the callee's local triple, its answer fixed** (`v = e`, so that the rest of
the program sees the value), the atom `A` at position `|l₁|` becoming `A'`: `bodySpecCall` with the
answer substituted. -/
theorem LTriple.bodySpecCallAt {x : SemM ε σ E α} {A A' : MProp Blk Loc Cell Info}
    {Φ C Ψ : σ → Prop} {e : α} {QEc : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ s₀, Φ s₀ → C s₀ → LTriple L x (fun _ s _ r => s = s₀ ∧ A r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ A' r) QEc D)
    (R : MProp Blk Loc Cell Info) (l₁ l₂ : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, QEc e s hi r → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ A :: l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R (l₁ ++ A' :: l₂) Ψ s' → Q e o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  refine (LTriple.bodySpecCall (A' := fun _ => A') (Ψ := fun v s => v = e ∧ Ψ s) h R l₁ l₂ Q QE
    hE).le_wp o s hi (by
      simp only [meet_apply_3]
      refine ⟨⟨hb, hc⟩, fun v s' hi' hb' => ?_⟩
      obtain ⟨hv, hΨ⟩ := hb'.facts
      subst hv
      exact hk s' hi' ⟨hb'.wf, hb'.own, hΨ⟩)

/-- `bodySpecCallAt` for the body walk: the lists before and after literal, by `rfl`. -/
theorem LTriple.bodySpecCallAtLit {x : SemM ε σ E α} {A A' : MProp Blk Loc Cell Info}
    {Φ C Ψ : σ → Prop} {e : α} {QEc : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ s₀, Φ s₀ → C s₀ → LTriple L x (fun _ s _ r => s = s₀ ∧ A r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ A' r) QEc D)
    (R : MProp Blk Loc Cell Info) (As₀ Bs₀ l₁ l₂ : List (MProp Blk Loc Cell Info))
    (hA : As₀ = l₁ ++ A :: l₂) (hB : Bs₀ = l₁ ++ A' :: l₂) (Q : α → Assn σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (hE : ∀ e s hi r, QEc e s hi r → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R As₀ Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R Bs₀ Ψ s' → Q e o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) := by
  subst hA hB; exact LTriple.bodySpecCallAt h R l₁ l₂ Q QE hE

end FVM.Memory
