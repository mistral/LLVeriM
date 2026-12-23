import FVM.Core.Memory.Prog

/-!
# Partial correctness for the local triple

The local triple `LTriple` (`FVM/Core/Memory/Prog.lean`) proves loops, control-flow graphs and
recursive functions by fixpoint induction (`LTriple.iter_inv`, `LTriple.runBM`, `LTriple.rec`), for a
divergence postcondition admissible after every history that the invariant allows. This module
gives them the forms that a proof of partial correctness uses, and two forms that a proof states
its parts in (docs: memory layer, "Partial correctness"):

* **at `DivPost.partial`**, the admissibility side condition discharged (`divOK_partial`):
  `LTriple.iter_partial`, `LTriple.runBM_partial`, `LTriple.rec_partial`;
* **a control-flow graph with its blocks stated apart** (`blockPostP`, `BlockTripleP`): the
  postcondition of a block entered from the cut map `I`, a jump into `I` or a return in `Q`, as a
  definition, so that a block proved as a lemma of its own states it in the same terms;
  `LTriple.runBM_of` assembles the blocks for any admissible divergence postcondition (trace safety
  `DivPost.always G` with a safe history in the cut map, `always_adm_of_inv`), and
  `LTriple.runBM_partial_of` at `DivPost.partial`. `blockPostP` is `blockPost` without the measure
  (`FVM/Core/Memory/ProgTotal.lean`), and `lvcgen` sees through both;
* **a family of contracts indexed by a logical call** (`LTriple.rec_ghost`): the contracts of a
  recursive function `f` stated over a type `A` of logical calls (the arguments and ghosts such as
  the caller's state), each mapped to `f`'s argument by `tgt`, by fixpoint induction. A ghost lets
  the postcondition relate the final state to the caller's; `LTriple.rec` is the case `tgt = id`;
  the admissibility of its motive is `LTriple.admissible_family`;
* **a program below another** (`LTriple.of_le_partial`): in `SemM`'s order, a program below `y`
  (an approximant of a fixpoint, below the fixpoint) meets every partial-correctness triple that `y`
  meets, so the body of a recursive function proved at an approximant can use the contract of a
  callee outside the family it is proved with.

The total rules (`FVM/Core/Memory/ProgTotal.lean`) need none of this: a measure replaces the
admissibility condition.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}
  {L : Lens σ μ} {QE : SEAssn Blk Loc Cell Info ε σ E}

/-! ## A program below another -/

/-- **A program below another meets its partial-correctness triples.** In `SemM`'s order
(pointwise in the oracles and the state, the trace base's on the runs), a run of `x` is the run of
`y` or a divergence that `DivPost.partial` allows (`T.eq_of_ret_le`: a run that halted is
maximal). -/
theorem LTriple.of_le_partial {α : Type} {x y : SemM ε σ E α} (hxy : x ⊑ y)
    {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L y P Q QE DivPost.partial) : LTriple L x P Q QE DivPost.partial := by
  intro R
  refine ⟨fun o s hi hp => ?_⟩
  have hy := (h R).le_wp o s hi hp
  have hr : x.run o s ⊑ y.run o s := hxy o s
  rw [SemM.wp_eq] at hy ⊢
  cases hx : x.run o s with
  | div t => trivial
  | ret l p =>
    rw [hx] at hr
    rw [T.eq_of_ret_le hr] at hy
    exact hy

/-! ## Loops -/

/-- **The loop rule, partial correctness** (`LTriple.iter` at `DivPost.partial`): an invariant
`Inv` kept by the step proves the loop; a run that never ends meets any specification. -/
theorem LTriple.iter_partial {S T' : Type} {step : S → SemM ε σ E (S ⊕ T')}
    (Inv : S → SAssn Blk Loc Cell Info σ E) (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hstep : ∀ s, LTriple L (step s) (Inv s)
      (fun r => match r with | .inl s' => Inv s' | .inr t => Post t) QE DivPost.partial)
    (s₀ : S) :
    LTriple L (FVM.iter step s₀) (Inv s₀) Post QE DivPost.partial :=
  LTriple.iter Inv Post (fun hi => divOK_partial hi) hstep s₀

/-! ## Control-flow graphs -/

section CFG

variable {Label Args T' : Type} {body : Label × Args → BM Label Args (SemM ε σ E) T'}

/-- **A control-flow graph, partial correctness** (`LTriple.runBM` at `DivPost.partial`): a cut map
`I` on jumps such that every block entered in `I j` returns in `Q` or jumps into `I` gives the
triple of the graph from every jump in `I`. -/
theorem LTriple.runBM_partial (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with | .error j' => I j' | .ok v => Q v) QE DivPost.partial)
    (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE DivPost.partial :=
  LTriple.runBM I Q (fun _ _ _ hi _ _ => divOK_partial hi) hbody j

/-- **The postcondition of a block of a control-flow graph, with no measure**, under the cut map
`I` and the returns' assertion `Q`: a jump `.error j'` reaches the cut map at `j'`, a return
`.ok v` gives `Q v`. `LTriple.runBM`'s, as a definition (`LTriple.runBM_of`); `blockPost` without
the measure. -/
def blockPostP (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E) :
    Except (Label × Args) T' → SAssn Blk Loc Cell Info σ E
  | .error j' => I j'
  | .ok v => Q v

/-- **A block of a control-flow graph with no measure, its contract named once**: block `j` of
`body`, from the cut map `I` to `blockPostP I Q`, what `LTriple.runBM_of` asks of every block. A
proof abbreviates it once per graph, its parameters fixed, and states each block as a lemma of its
own at it. -/
abbrev BlockTripleP (L : Lens σ μ) (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) (j : Label × Args) : Prop :=
  LTriple L (body j).run (I j) (blockPostP I Q) QE D

/-- **A control-flow graph, its blocks stated with `blockPostP`**: `LTriple.runBM`, the blocks'
postcondition a definition rather than a `match`, for a divergence postcondition admissible after
every history that the cut map allows. -/
theorem LTriple.runBM_of {D : DivPost E} (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ j o st hi r, I j o st hi r → admissible (fun t => D (Str.prepend hi t)))
    (hbody : ∀ j, LTriple L (body j).run (I j) (blockPostP I Q) QE D) (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.runBM I Q hD (fun j => (hbody j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A control-flow graph, partial correctness, its blocks stated with `blockPostP`**
(`LTriple.runBM_of` at `DivPost.partial`). -/
theorem LTriple.runBM_partial_of (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j) (blockPostP I Q) QE DivPost.partial)
    (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE DivPost.partial :=
  LTriple.runBM_of I Q (fun _ _ _ hi _ _ => divOK_partial hi) hbody j

/-- **A control-flow graph from its entry, partial correctness**: `LTriple.runBM_partial_of` from
a precondition `P` that gives the cut map at the entry jump `j`, the form a function body takes. -/
theorem LTriple.runBM_partial_entry {P : SAssn Blk Loc Cell Info σ E}
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (j : Label × Args) (hentry : ∀ o s hi r, P o s hi r → I j o s hi r)
    (hbody : ∀ j, LTriple L (body j).run (I j) (blockPostP I Q) QE DivPost.partial) :
    LTriple L (FVM.runBM body j) P Q QE DivPost.partial :=
  (LTriple.runBM_partial_of I Q hbody j).pre hentry

end CFG

/-! ## Recursive functions -/

section Rec

variable {C T' : Type} {f : C → SemM ε σ E T'} {F : (C → SemM ε σ E T') → C → SemM ε σ E T'}
  {D : DivPost E}

/-- **A family of local triples over the calls of a function is admissible**, beside every
assertion, for a divergence postcondition admissible after every history that the preconditions
allow: the motive of a fixpoint induction over contracts indexed by a logical call
(`LTriple.rec_ghost`; at a fixpoint whose induction carries more, the caller builds its own motive
from it). -/
theorem LTriple.admissible_family {A : Type} (tgt : A → C) (P : A → SAssn Blk Loc Cell Info σ E)
    (Q : A → T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ a o st hi r, P a o st hi r → admissible (fun t => D (Str.prepend hi t))) :
    admissible (fun g : C → SemM ε σ E T' => ∀ a, LTriple L (g (tgt a)) (P a) (Q a) QE D) := by
  refine admissible_pi _ fun a => ?_
  refine admissible_apply (β := fun _ => SemM ε σ E T')
    (fun _ x => LTriple L x (P a) (Q a) QE D) (tgt a) ?_
  unfold LTriple
  refine admissible_pi _ fun R => admissible_triple (m := SemM ε σ E) _ _ _ ?_
  intro o st hi h
  obtain ⟨_, _, _, _, _, r₂, _, _, hP⟩ := h
  exact hD a o st hi r₂ hP

/-- **A recursive function, its contracts indexed by a logical call**: the contracts of `f` stated
over a type `A` (the arguments and ghosts, such as the caller's state), the logical call `a`
running `f (tgt a)`. Provisional. From `f`'s fixpoint induction principle `induct` with functional
`F`: the body `F g` meets every contract whenever every call through `g` does, as `LTriple.rec`,
beside every assertion. The divergence postcondition is as `LTriple.iter_inv`'s. -/
theorem LTriple.rec_ghost {A : Type}
    (induct : ∀ motive : (C → SemM ε σ E T') → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (tgt : A → C) (P : A → SAssn Blk Loc Cell Info σ E)
    (Q : A → T' → SAssn Blk Loc Cell Info σ E)
    (hD : ∀ a o st hi r, P a o st hi r → admissible (fun t => D (Str.prepend hi t)))
    (hbody : ∀ g, (∀ a, LTriple L (g (tgt a)) (P a) (Q a) QE D) →
      ∀ a, LTriple L (F g (tgt a)) (P a) (Q a) QE D) :
    ∀ a, LTriple L (f (tgt a)) (P a) (Q a) QE D :=
  induct _ (LTriple.admissible_family tgt P Q hD) hbody

/-- **A recursive function, partial correctness** (`LTriple.rec` at `DivPost.partial`). -/
theorem LTriple.rec_partial
    (induct : ∀ motive : (C → SemM ε σ E T') → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (P : C → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ g, (∀ c, LTriple L (g c) (P c) (Q c) QE DivPost.partial) →
      ∀ c, LTriple L (F g c) (P c) (Q c) QE DivPost.partial) :
    ∀ c, LTriple L (f c) (P c) (Q c) QE DivPost.partial :=
  LTriple.rec induct P Q (fun _ _ _ hi _ _ => divOK_partial hi) hbody

/-- **A recursive function, its contracts indexed by a logical call, partial correctness**
(`LTriple.rec_ghost` at `DivPost.partial`). Provisional. -/
theorem LTriple.rec_partial_ghost {A : Type}
    (induct : ∀ motive : (C → SemM ε σ E T') → Prop, admissible motive →
      (∀ g, motive g → motive (F g)) → motive f)
    (tgt : A → C) (P : A → SAssn Blk Loc Cell Info σ E)
    (Q : A → T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ g, (∀ a, LTriple L (g (tgt a)) (P a) (Q a) QE DivPost.partial) →
      ∀ a, LTriple L (F g (tgt a)) (P a) (Q a) QE DivPost.partial) :
    ∀ a, LTriple L (f (tgt a)) (P a) (Q a) QE DivPost.partial :=
  LTriple.rec_ghost induct tgt P Q (fun _ _ _ hi _ _ => divOK_partial hi) hbody

end Rec

end FVM.Memory
