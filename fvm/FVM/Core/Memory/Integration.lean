import FVM.Core.Memory.Prog

/-!
# Integration: a whole program over any lawful memory, through a lens

A language that puts its memory behind `memOp` proves a whole-program triple whose errors keep
the assertion beside it, with an oracle-chosen allocation, from the requests' `LocalG`s, for
**any** lawful memory model behind any lens whose oracle counters lie outside the memory, when the
allocation fails only as `exhausted`. A program that reads an allocation answer from the oracle
(`decode`), allocates with it (a family of requests `alc c`, the answer an argument of the
request), then uses the new block (`use v`) has a local triple that keeps the assertion `F` beside
it on return and on error (`kindQE`). Only the rules `decode`, `memOp`, `bind`, `conseq` and `frame`
of `FVM.Core.Memory.Prog` are used, and `run` is never unfolded.

`alloc_then_use_guarded` is the general form: the use's guard `Gu c v`, a fact on the global part,
must follow from the allocation's modifies relation `G' c` (`hGu`), since no other fact on the
global part reaches the use. `alloc_then_use` is its corollary for a use whose guard is `True`. An
instance whose accesses are guarded by a fact on the global part (a block alive and in bounds)
instantiates the general form, with an allocation whose `G'` establishes that guard for the new
block; it cannot instantiate the corollary.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] [LawfulMemModel μ] {σ ε E : Type} [HasTicks σ]

/-- **An oracle-chosen allocation, then a guarded use of the new block**, over any lawful memory
behind a lens that leaves the oracle's counters outside the memory (`hT`): the assertion `F` beside
the triple is kept on return and on error, from the two requests' `LocalG`s (`halc`, `huse`), when
the allocation fails only as `exhausted` (`hfails`) and each failure of the use is an error that the
error assertion allows (`hfails₂`). The use's guard `Gu c v` holds after the allocation because
the allocation's modifies relation `G' c` gives it (`hGu`). -/
theorem alloc_then_use_guarded (L : Lens σ μ) (ι : Err → ε) (κ : ε → ErrKind)
    (tp : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E)
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    {β γ : Type} (alc : Nat → Op β) (use : β → Op γ) (G : Γ → Prop)
    (post : Nat → β → MProp Blk Loc Cell Info) (post₂ : Nat → β → γ → MProp Blk Loc Cell Info)
    (G' : Nat → β → Γ → Γ → Prop) (Gu : Nat → β → Γ → Prop) (G'' : β → γ → Γ → Γ → Prop)
    (fails fails₂ : Err → Prop)
    (halc : ∀ c, LocalG μ (alc c) G MProp.emp (post c) (G' c) fails)
    (hfails : ∀ e, fails e → κ (ι e) = .exhausted)
    (hGu : ∀ c v g g', G' c v g g' → Gu c v g')
    (huse : ∀ c v, LocalG μ (use v) (Gu c v) (post c v) (post₂ c v) (G'' v) fails₂)
    (hfails₂ : ∀ c v e, fails₂ e → ∀ s hi r, post c v r → kindQE κ tp (ι e) s hi r)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (decode .int id >>= fun c => memOp L ι (alc c) >>= fun v => memOp L ι (use v) :
        SemM ε σ E γ)
      (fun _ s _ => F ∗ fun r => G (glob (L.get s)) ∧ MProp.emp r)
      (fun w _ _ _ => F ∗ fun r => ∃ c v, post₂ c v w r)
      (fun e s hi => F ∗ kindQE κ tp e s hi) D := by
  refine LTriple.frame F ?_
  refine LTriple.bind (Q := fun c _ s _ r => G (glob (L.get s)) ∧ MProp.emp r)
    ((LTriple.decode (L := L) (QE := kindQE κ tp) (D := D)
      (Q := fun c _ s _ r => G (glob (L.get s)) ∧ MProp.emp r) hT .int id).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun c => ?_
  · rintro o s hi r ⟨hg, he⟩
    refine ⟨?_, he⟩
    show G (glob (L.get (HasTicks.setTicks s _)))
    rw [hT]; exact hg
  · refine LTriple.bind (Q := fun v _ s _ r => Gu c v (glob (L.get s)) ∧ post c v r)
      ((LTriple.memOp (L := L) (ι := ι) (QE := kindQE κ tp) (D := D) (halc c)
        (fun _ s _ => G (glob (L.get s))) (fun v _ s _ => Gu c v (glob (L.get s)))
        (fun _ _ _ h => h)
        (fun v _ s _ m' _ hg' => by
          show Gu c v (glob (L.get (L.set m' s)))
          rw [L.get_set]; exact hGu c v _ _ hg')
        (fun e he _ s hi r _ _ => kindQE_exhausted (hfails e he) s hi r)).conseq
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun v => ?_
    exact (LTriple.memOp (L := L) (ι := ι) (QE := kindQE κ tp) (D := D) (huse c v)
      (fun _ s _ => Gu c v (glob (L.get s))) (fun _ _ _ _ => True) (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ => trivial) (fun e he _ s hi r _ hp => hfails₂ c v e he s hi r hp)).conseq
      (fun _ _ _ _ h => h) (fun w _ _ _ r h => ⟨c, v, h.2⟩) (fun _ _ _ _ h => h)

/-- **An oracle-chosen allocation, then a use of the new block whose guard is `True`**: the
corollary of `alloc_then_use_guarded` with `Gu := True`, so no fact on the global part needs to
reach the use. -/
theorem alloc_then_use (L : Lens σ μ) (ι : Err → ε) (κ : ε → ErrKind)
    (tp : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E)
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s)
    {β γ : Type} (alc : Nat → Op β) (use : β → Op γ) (G : Γ → Prop)
    (post : Nat → β → MProp Blk Loc Cell Info) (post₂ : Nat → β → γ → MProp Blk Loc Cell Info)
    (G' : Nat → β → Γ → Γ → Prop) (G'' : β → γ → Γ → Γ → Prop)
    (fails fails₂ : Err → Prop)
    (halc : ∀ c, LocalG μ (alc c) G MProp.emp (post c) (G' c) fails)
    (hfails : ∀ e, fails e → κ (ι e) = .exhausted)
    (huse : ∀ c v, LocalG μ (use v) (fun _ => True) (post c v) (post₂ c v) (G'' v) fails₂)
    (hfails₂ : ∀ c v e, fails₂ e → ∀ s hi r, post c v r → kindQE κ tp (ι e) s hi r)
    (F : MProp Blk Loc Cell Info) :
    LTriple L (decode .int id >>= fun c => memOp L ι (alc c) >>= fun v => memOp L ι (use v) :
        SemM ε σ E γ)
      (fun _ s _ => F ∗ fun r => G (glob (L.get s)) ∧ MProp.emp r)
      (fun w _ _ _ => F ∗ fun r => ∃ c v, post₂ c v w r)
      (fun e s hi => F ∗ kindQE κ tp e s hi) D :=
  alloc_then_use_guarded L ι κ tp D hT alc use G post post₂ G' (fun _ _ _ => True) G'' fails
    fails₂ halc hfails (fun _ _ _ _ _ => trivial) huse hfails₂ F

end FVM.Memory
