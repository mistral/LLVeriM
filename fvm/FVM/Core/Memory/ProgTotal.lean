import FVM.Core.Memory.Prog
import FVM.Core.Effects.Terminates

/-!
# Total rules for the local triple

The rules of `FVM.Core.Memory.Prog` prove loops, control-flow graphs and recursive functions by
fixpoint induction (`LTriple.iter_inv`, `LTriple.runBM`, `LTriple.rec`), which asks the divergence
postcondition to be admissible: partial correctness. This module adds the total rules, which take a
measure instead and hold for **any** divergence postcondition, `False` included, so they prove
total correctness (docs: memory layer, "Total rules"):

* `LTriple.iter_total_ghost`: a loop whose step decreases a ghost measure. The invariant is indexed by
  a `Nat`, and every back edge reaches the invariant at a smaller index. The index may depend on
  anything the invariant names: the loop state, the owned memory, the other components of the
  state. `LTriple.iter_total` is its form with a measure on the loop state, the decrease a pure
  conjunct `μ s' < μ s` of the back edge's postcondition.
* `LTriple.runBM_total_ghost` and `LTriple.runBM_total`: the same for a control-flow graph
  (`FVM.runBM`), with a cut map on jumps and a measure that decreases along every jump;
  `LTriple.runBM_total_entry` starts it from a precondition that gives the cut map at the entry.
  `LTriple.runBM_total_of` states the blocks' postcondition as a definition, `blockPost`, so that
  each block can be a lemma of its own, stated at `BlockTriple`; `LTriple.runBM_one` proves a graph
  whose entry block never jumps from that block alone.
* `LTriple.rec_total_ghostMeasure` and `LTriple.rec_total`: a recursive function from its unfolding equation
  (`f.eq_1` for a `partial_fixpoint` definition), the contract assumed for every call of smaller
  measure, as `rec_total` (`FVM/Core/Logic/Calls.lean`) for plain triples. As in `LTriple.rec`, the
  assumed contract is a local triple, so it holds beside every assertion.

Each rule has a form with a **well-founded measure** (suffix `_wf`): the index or the measure lives
in any type `W` with a relation `rel` and its well-foundedness `hwf : WellFounded rel`, the first
argument (a lexicographic order on pairs, `Measure.lexNat`, for a counter that an outer step resets
to a value that nothing bounds). The `Nat` rules are their instances at `Nat`'s order, with their
statements unchanged: `LTriple.iter_total_ghost_wf`, `LTriple.iter_total_wf`, `LTriple.runBM_total_ghost_wf`,
`LTriple.runBM_total_wf`, `LTriple.runBM_total_of_wf` (blocks at `BlockTripleWF`, postcondition
`blockPostWF`), `LTriple.runBM_total_entry_wf`, `LTriple.rec_total_ghostMeasure_wf`, `LTriple.rec_total_wf`.
A graph whose measure reads the state, such as a counter kept in memory, states its blocks with a
ghost index instead (`blockPostG`, `BlockTripleG`, `LTriple.runBM_total_of_ghost_wf`,
`LTriple.runBM_total_of_ghost`), from a precondition that gives the cut map at some index
(`LTriple.runBM_total_entry_ghost_wf`). A recursive function whose measure reads the state states
its contracts indexed by a ghost as well as by the call (`LTriple.rec_total_ghost_wf`,
`LTriple.rec_total_ghost`): the postcondition may read the ghost, and a call site picks the
callee's ghost, which may differ from the caller's.

Each rule rests on well-founded induction on the measure and the unfolding equation (`iter_unfold`,
or the function's own), so there is no admissibility side condition. `LTriple.iter_total_ghost_wf` is the
plain ghost rule `iter_total_ghost_wf` (`FVM/Core/Logic/Floyd.lean`) beside each assertion, and the
loop and graph rules follow from it. `LTriple.rec_total_ghost_wf`, of which `LTriple.rec_total_ghostMeasure_wf`
is an instance, is proved on the local triple itself: the contract it assumes for the calls inside
must hold beside every assertion, while the plain rule fixes one exception postcondition, which
holds the assertion beside the outer call, for all calls. The plain rules they follow are
`iter_total_wf` (`FVM/Core/Logic/Floyd.lean`), `runBM_total_wf` (`FVM/Core/Logic/Jumps.lean`) and
`rec_total_wf` (`FVM/Core/Logic/Calls.lean`). `lvcgen` applies the loop and graph rules
(`FVM.Memory.VCGen`).

**Termination** (`LTriple.terminates`; docs: effects layer, "Proving termination"): a total local
triple of a call, whose precondition holds of the start state's memory at every oracle and whose
error assertion holds at no bad outcome, makes the machine's run from the call terminate at every
oracle. It is the local triple read as a plain triple (`LTriple.toTriple`) given to
`Terminates.of_triple`. The error assertion `kindQE` lets a run end in an exhausted resource, which
a termination claim counts as bad: the error assertion for termination is `termQE`, and
`LTriple.terminatesTerm` (`FVM.Core.Memory.ProgTerm`) is this theorem under it.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}
  {L : Lens σ μ} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-! ## Loops -/

section Loops

variable {S T' : Type} {step : S → SemM ε σ E (S ⊕ T')}

/-- **The loop rule, total correctness, with a well-founded ghost measure.** Provisional. An
invariant `Inv s n` indexed by `n : W`, `W` a type with a well-founded relation `rel`; from
`Inv s n`, the step returns in `Post` or reaches the invariant at an index `n'` below `n`
(`rel n' n`). Any divergence postcondition `D`: a run of the loop diverges only if one of its steps
does. The index is a ghost: it may depend on the owned memory and on the state, which a measure on
the loop state cannot read. For each assertion `R` beside it, `iter_total_ghost_wf`
(`FVM/Core/Logic/Floyd.lean`), the existential index of the back edge read as its `⨆`. -/
theorem LTriple.iter_total_ghost_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (Inv : S → W → SAssn Blk Loc Cell Info σ E) (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hstep : ∀ s n, LTriple L (step s) (Inv s n)
      (fun r => match r with
        | .inl s' => fun o st hi r => ∃ n', rel n' n ∧ Inv s' n' o st hi r
        | .inr t => Post t) QE D) (s₀ : S) (n₀ : W) :
    LTriple L (FVM.iter step s₀) (Inv s₀ n₀) Post QE D := by
  intro R
  -- the invariant beside `R`, as an assertion of `Triple`
  let I : S → W → Assn σ E := fun s n o st hi =>
    Wf (L.get st) ∧ own (R ∗ Inv s n o st hi) (L.get st)
  refine FVM.iter_total_ghost_wf (m := SemM ε σ E) hwf I
    (fun s n => ⟨fun o st hi hpre => wp_mono (fun r o' st' hi' h => ?_) (fun _ _ _ h => h)
      ((hstep s n R).le_wp o st hi hpre)⟩) s₀ n₀
  cases r with
  | inl s' =>
    obtain ⟨hwf, b, c, hj, r₁, r₂, hr, hR, n', hlt, hI⟩ := h
    have hle : I s' n' ⊑ ⨆ n'', ⌜rel n'' n⌝ ⊓ I s' n'' :=
      le_iSup_of_le n' (le_meet _ _ _ (le_ofProp _ _ hlt) PartialOrder.rel_refl)
    exact hle o' st' hi' ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hI⟩
  | inr t => exact h

/-- **The loop rule, total correctness, with a ghost measure.** Provisional. An invariant `Inv s n`
indexed by a `Nat`; from `Inv s n`, the step returns in `Post` or reaches the invariant at a smaller
index `n' < n`. Any divergence postcondition `D`: a run of the loop diverges only if one of its
steps does. The index is a ghost: it may depend on the owned memory and on the state, which a
measure on the loop state cannot read. `LTriple.iter_total_ghost_wf` at `Nat`'s order. -/
theorem LTriple.iter_total_ghost (Inv : S → Nat → SAssn Blk Loc Cell Info σ E)
    (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hstep : ∀ s n, LTriple L (step s) (Inv s n)
      (fun r => match r with
        | .inl s' => fun o st hi r => ∃ n', n' < n ∧ Inv s' n' o st hi r
        | .inr t => Post t) QE D) (s₀ : S) (n₀ : Nat) :
    LTriple L (FVM.iter step s₀) (Inv s₀ n₀) Post QE D :=
  LTriple.iter_total_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf Inv Post hstep s₀ n₀

/-- **The loop rule, total correctness, with a well-founded measure on the loop state.** As
`iter_total_wf` (`FVM/Core/Logic/Floyd.lean`) beside every assertion: the step's back edge carries
the decrease `rel (m s') (m s)` as a pure conjunct. Any divergence postcondition. -/
theorem LTriple.iter_total_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (Inv : S → SAssn Blk Loc Cell Info σ E) (m : S → W) (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hstep : ∀ s, LTriple L (step s) (Inv s)
      (fun r => match r with
        | .inl s' => fun o st hi r => rel (m s') (m s) ∧ Inv s' o st hi r
        | .inr t => Post t) QE D) (s₀ : S) :
    LTriple L (FVM.iter step s₀) (Inv s₀) Post QE D := by
  refine (LTriple.iter_total_ghost_wf hwf (fun s n o st hi r => m s = n ∧ Inv s o st hi r) Post
    (fun s n => LTriple.pure_pre fun hn => (hstep s).post ?_) s₀ (m s₀)).pre
    fun _ _ _ _ h => ⟨rfl, h⟩
  intro r o st hi r' h
  cases r with
  | inl s' => exact ⟨m s', hn ▸ h.1, rfl, h.2⟩
  | inr t => exact h

/-- **The loop rule, total correctness, with a measure on the loop state.** As `iter_total`
(`FVM/Core/Logic/Floyd.lean`) beside every assertion: the step's back edge carries the decrease
`μ s' < μ s` as a pure conjunct. Any divergence postcondition. `LTriple.iter_total_wf` at `Nat`'s
order. -/
theorem LTriple.iter_total (Inv : S → SAssn Blk Loc Cell Info σ E) (m : S → Nat)
    (Post : T' → SAssn Blk Loc Cell Info σ E)
    (hstep : ∀ s, LTriple L (step s) (Inv s)
      (fun r => match r with
        | .inl s' => fun o st hi r => m s' < m s ∧ Inv s' o st hi r
        | .inr t => Post t) QE D) (s₀ : S) :
    LTriple L (FVM.iter step s₀) (Inv s₀) Post QE D :=
  LTriple.iter_total_wf (rel := (· < ·)) Nat.lt_wfRel.wf Inv m Post hstep s₀

end Loops

/-! ## Control-flow graphs -/

section CFG

variable {Label Args T' : Type} {body : Label × Args → BM Label Args (SemM ε σ E) T'}

/-- **A control-flow graph, total correctness, with a well-founded ghost measure.** Provisional. A
cut map `I j n` on jumps indexed by `n : W`, `W` a type with a well-founded relation `rel`; every
block entered in `I j n` returns in `Q` or jumps into the cut map at an index below `n`. Any
divergence postcondition (`LTriple.iter_total_ghost_wf` on `blockStep`). -/
theorem LTriple.runBM_total_ghost_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (I : Label × Args → W → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j n, LTriple L (body j).run (I j n)
      (fun r => match r with
        | .error j' => fun o st hi r => ∃ n', rel n' n ∧ I j' n' o st hi r
        | .ok v => Q v) QE D) (j : Label × Args) (n : W) :
    LTriple L (FVM.runBM body j) (I j n) Q QE D :=
  LTriple.iter_total_ghost_wf (step := fun j => blockStep (body j)) hwf I Q
    (fun j n => LTriple.bind_ret (hbody j n) fun r _ _ _ _ h => by cases r <;> exact h) j n

/-- **A control-flow graph, total correctness, with a ghost measure.** Provisional. A cut map
`I j n` on jumps indexed by a `Nat`; every block entered in `I j n` returns in `Q` or jumps into the
cut map at a smaller index. Any divergence postcondition (`LTriple.runBM_total_ghost_wf` at `Nat`'s
order). -/
theorem LTriple.runBM_total_ghost (I : Label × Args → Nat → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j n, LTriple L (body j).run (I j n)
      (fun r => match r with
        | .error j' => fun o st hi r => ∃ n', n' < n ∧ I j' n' o st hi r
        | .ok v => Q v) QE D) (j : Label × Args) (n : Nat) :
    LTriple L (FVM.runBM body j) (I j n) Q QE D :=
  LTriple.runBM_total_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf I Q hbody j n

/-- **A control-flow graph, total correctness, with a well-founded measure** (`FVM.runBM`): a cut
map `I` and a measure `m` on jumps into a type with a well-founded relation `rel`, that decreases
along every jump, the decrease a pure conjunct of the jump's postcondition, as `runBM_total_wf`
(`FVM/Core/Logic/Jumps.lean`) beside every assertion. Any divergence postcondition. -/
theorem LTriple.runBM_total_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → W)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with
        | .error j' => fun o st hi r => rel (m j') (m j) ∧ I j' o st hi r
        | .ok v => Q v) QE D) (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.iter_total_wf (step := fun j => blockStep (body j)) hwf I m Q
    (fun j => LTriple.bind_ret (hbody j) fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A control-flow graph, total correctness** (`FVM.runBM`): a cut map `I` and a measure `m`
on jumps that decreases along every jump, the decrease a pure conjunct of the jump's
postcondition, as `runBM_total` (`FVM/Core/Logic/Jumps.lean`) beside every assertion. Any divergence
postcondition, `False` included. `LTriple.runBM_total_wf` at `Nat`'s order. -/
theorem LTriple.runBM_total (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (m : Label × Args → Nat) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with
        | .error j' => fun o st hi r => m j' < m j ∧ I j' o st hi r
        | .ok v => Q v) QE D) (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.runBM_total_wf (rel := (· < ·)) Nat.lt_wfRel.wf I m Q hbody j

/-- **The postcondition of a block of a control-flow graph, with a well-founded measure**, from the
jump `j`, under the cut map `I`, the measure `m` into a type with the relation `rel`, and the
returns' assertion `Q`: a jump `.error j'` reaches the cut map at `j'` with the measure down
(`rel (m j') (m j)`), a return `.ok v` gives `Q v`. `LTriple.runBM_total_wf`'s, as a definition
(`LTriple.runBM_total_of_wf`). -/
def blockPostWF {W : Type} (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (rel : W → W → Prop) (m : Label × Args → W) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (j : Label × Args) : Except (Label × Args) T' → SAssn Blk Loc Cell Info σ E
  | .error j' => fun o st hi r => rel (m j') (m j) ∧ I j' o st hi r
  | .ok v => Q v

/-- **The postcondition of a block of a control-flow graph**, from the jump `j`, under the cut map
`I`, the measure `m` and the returns' assertion `Q`: a jump `.error j'` reaches the cut map at `j'`
with the measure down, a return `.ok v` gives `Q v`. `LTriple.runBM_total`'s, as a definition, so
that a block stated on its own (a lemma per block) states it in the same terms
(`LTriple.runBM_total_of`). `blockPostWF` at `Nat`'s order, kept a definition of its own so that
the walk unfolds it as before. -/
def blockPost (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → Nat)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (j : Label × Args) :
    Except (Label × Args) T' → SAssn Blk Loc Cell Info σ E
  | .error j' => fun o st hi r => m j' < m j ∧ I j' o st hi r
  | .ok v => Q v

/-- **A control-flow graph, total correctness, with a well-founded measure, its blocks stated with
`blockPostWF`**: `LTriple.runBM_total_wf`, the blocks' postcondition a definition rather than a
`match`, so that blocks proved apart need no bridge between two `match`es. -/
theorem LTriple.runBM_total_of_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → W)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j) (blockPostWF I rel m Q j) QE D)
    (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.runBM_total_wf hwf I m Q
    (fun j => (hbody j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A control-flow graph, total correctness, its blocks stated with `blockPost`**:
`LTriple.runBM_total`, the blocks' postcondition a definition rather than a `match`, so that
blocks proved apart need no bridge between two `match`es. `LTriple.runBM_total_of_wf` at `Nat`'s
order. -/
theorem LTriple.runBM_total_of (I : Label × Args → SAssn Blk Loc Cell Info σ E)
    (m : Label × Args → Nat) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j, LTriple L (body j).run (I j) (blockPost I m Q j) QE D) (j : Label × Args) :
    LTriple L (FVM.runBM body j) (I j) Q QE D :=
  LTriple.runBM_total_of_wf (rel := (· < ·)) Nat.lt_wfRel.wf I m Q
    (fun j => (hbody j).post fun r _ _ _ _ h => by cases r <;> exact h) j

/-- **A block of a control-flow graph, its contract named once, with a well-founded measure**:
block `j` of `body`, from the cut map `I` to `blockPostWF I rel m Q j`, what
`LTriple.runBM_total_of_wf` asks of every block; `BlockTriple` with a measure into a type with a
well-founded relation `rel`. -/
abbrev BlockTripleWF {W : Type} (L : Lens σ μ)
    (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (rel : W → W → Prop) (m : Label × Args → W)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E)
    (j : Label × Args) : Prop :=
  LTriple L (body j).run (I j) (blockPostWF I rel m Q j) QE D

/-- **A block of a control-flow graph, its contract named once**: block `j` of `body`, from the cut
map `I` to `blockPost I m Q j` (a jump into the cut map with the measure `m` down, or a return in
`Q`), what `LTriple.runBM_total_of` asks of every block. A proof abbreviates it once per graph,
its parameters fixed, states each block as a lemma of its own at it (each block its own
declaration, with its own heartbeat budget), and assembles them by `runBM_total_of`. -/
abbrev BlockTriple (L : Lens σ μ) (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → Nat)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E)
    (j : Label × Args) : Prop :=
  LTriple L (body j).run (I j) (blockPost I m Q j) QE D

/-- **The postcondition of a block of a control-flow graph, with a ghost measure**, entered at the
index `n` of the cut map `I`: a jump `.error j'` reaches the cut map at `j'` at an index below `n`
in `rel`, a return `.ok v` gives `Q v`. Provisional. `LTriple.runBM_total_ghost_wf`'s, as a
definition (`LTriple.runBM_total_of_ghost_wf`). The index is a ghost that the cut map ties to the
state, so the measure may read what a jump does not carry, such as a counter kept in memory. -/
def blockPostG {W : Type} (I : Label × Args → W → SAssn Blk Loc Cell Info σ E)
    (rel : W → W → Prop) (Q : T' → SAssn Blk Loc Cell Info σ E) (n : W) :
    Except (Label × Args) T' → SAssn Blk Loc Cell Info σ E
  | .error j' => fun o st hi r => ∃ n', rel n' n ∧ I j' n' o st hi r
  | .ok v => Q v

/-- **A block of a control-flow graph with a ghost measure, its contract named once**: block `j`
of `body` at the index `n`, from `I j n` to `blockPostG I rel Q n`, what
`LTriple.runBM_total_of_ghost_wf` asks of every block. Provisional. -/
abbrev BlockTripleG {W : Type} (L : Lens σ μ)
    (body : Label × Args → BM Label Args (SemM ε σ E) T')
    (I : Label × Args → W → SAssn Blk Loc Cell Info σ E) (rel : W → W → Prop)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E)
    (j : Label × Args) (n : W) : Prop :=
  LTriple L (body j).run (I j n) (blockPostG I rel Q n) QE D

/-- **A control-flow graph, total correctness, with a well-founded ghost measure, its blocks stated
with `blockPostG`** (`LTriple.runBM_total_ghost_wf`). Provisional. -/
theorem LTriple.runBM_total_of_ghost_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (I : Label × Args → W → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j n, LTriple L (body j).run (I j n) (blockPostG I rel Q n) QE D)
    (j : Label × Args) (n : W) :
    LTriple L (FVM.runBM body j) (I j n) Q QE D :=
  LTriple.runBM_total_ghost_wf hwf I Q
    (fun j n => (hbody j n).post fun r _ _ _ _ h => by cases r <;> exact h) j n

/-- **The same with a ghost index in `Nat`** (`LTriple.runBM_total_of_ghost_wf` at `Nat`'s order).
Provisional. -/
theorem LTriple.runBM_total_of_ghost (I : Label × Args → Nat → SAssn Blk Loc Cell Info σ E)
    (Q : T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ j n, LTriple L (body j).run (I j n) (blockPostG I (· < ·) Q n) QE D)
    (j : Label × Args) (n : Nat) :
    LTriple L (FVM.runBM body j) (I j n) Q QE D :=
  LTriple.runBM_total_of_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf I Q hbody j n

/-- **A control-flow graph from its entry, total correctness, with a well-founded measure**:
`LTriple.runBM_total_wf` from a precondition `P` that gives the cut map at the entry jump `j`, as
`runBM_total_entry_wf` (`FVM/Core/Logic/Contracts.lean`). -/
theorem LTriple.runBM_total_entry_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    {P : SAssn Blk Loc Cell Info σ E}
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → W)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (j : Label × Args)
    (hentry : ∀ o st hi r, P o st hi r → I j o st hi r)
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with
        | .error j' => fun o st hi r => rel (m j') (m j) ∧ I j' o st hi r
        | .ok v => Q v) QE D) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  (LTriple.runBM_total_wf hwf I m Q hbody j).pre hentry

/-- **A control-flow graph from its entry, total correctness, with a well-founded ghost measure**:
`LTriple.runBM_total_ghost_wf` from a precondition `P` that gives the cut map at the entry jump `j` at
some index, which the entry chooses, as `runBM_total_entry_ghost_wf`
(`FVM/Core/Logic/Contracts.lean`). Provisional. -/
theorem LTriple.runBM_total_entry_ghost_wf {W : Type} {rel : W → W → Prop}
    (hwf : WellFounded rel) {P : SAssn Blk Loc Cell Info σ E}
    (I : Label × Args → W → SAssn Blk Loc Cell Info σ E) (Q : T' → SAssn Blk Loc Cell Info σ E)
    (j : Label × Args) (hentry : ∀ o st hi r, P o st hi r → ∃ n, I j n o st hi r)
    (hbody : ∀ j n, LTriple L (body j).run (I j n)
      (fun r => match r with
        | .error j' => fun o st hi r => ∃ n', rel n' n ∧ I j' n' o st hi r
        | .ok v => Q v) QE D) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  (LTriple.exists fun n => LTriple.runBM_total_ghost_wf hwf I Q hbody j n).pre hentry

/-- **A control-flow graph from its entry, total correctness**: `LTriple.runBM_total` from a
precondition `P` that gives the cut map at the entry jump `j`, the form a function's body takes. -/
theorem LTriple.runBM_total_entry {P : SAssn Blk Loc Cell Info σ E}
    (I : Label × Args → SAssn Blk Loc Cell Info σ E) (m : Label × Args → Nat)
    (Q : T' → SAssn Blk Loc Cell Info σ E) (j : Label × Args)
    (hentry : ∀ o st hi r, P o st hi r → I j o st hi r)
    (hbody : ∀ j, LTriple L (body j).run (I j)
      (fun r => match r with
        | .error j' => fun o st hi r => m j' < m j ∧ I j' o st hi r
        | .ok v => Q v) QE D) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  (LTriple.runBM_total I m Q hbody j).pre hentry

/-- **A control-flow graph whose entry block jumps nowhere, total correctness**: the entry block
`j₀` from `P`, returning in `Q` and never jumping (every jump's postcondition `False`), gives the
run from `j₀`, with no cut map and no measure (`LTriple.runBM_total` at the cut map `j = j₀ ∧ P`
and the measure `0`). Any divergence postcondition. -/
theorem LTriple.runBM_one {j₀ : Label × Args} {P : SAssn Blk Loc Cell Info σ E}
    {Q : T' → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L (body j₀).run P
      (fun r => match r with
        | .error _ => fun _ _ _ _ => False
        | .ok v => Q v) QE D) :
    LTriple L (FVM.runBM body j₀) P Q QE D :=
  (LTriple.runBM_total (fun j o st hi r => j = j₀ ∧ P o st hi r) (fun _ => 0) Q (fun j => by
    by_cases hj : j = j₀
    · subst hj
      exact (h.pre fun _ _ _ _ hp => hp.2).post fun r _ _ _ _ hq => by
        cases r
        · exact hq.elim
        · exact hq
    · exact LTriple.of_false fun _ _ _ _ hp => hj hp.1) j₀).pre fun _ _ _ _ hp => ⟨rfl, hp⟩

end CFG

/-! ## Recursive functions -/

section Rec

variable {C T' : Type} {f : C → SemM ε σ E T'} {F : (C → SemM ε σ E T') → C → SemM ε σ E T'}

/-- **A recursive function, total correctness, with contracts indexed by a ghost and a well-founded
measure**, as `rec_total_ghost_wf` (`FVM/Core/Logic/Contracts.lean`) beside every assertion: the
contract `P c g`, `Q c g` of the call `c` at the ghost `g`, and a measure `μ c g` on calls and
ghosts into a type with a well-founded relation `rel`. Provisional. The body meets the contract at
`(c, g)` assuming it at every call `c'` and ghost `g'` of smaller measure, the decrease a pure
conjunct of the assumed precondition. The ghost may name what the call does not carry, such as a
counter kept in memory, and the postcondition may read it. A call site picks the callee's ghost
`g'`, which may differ from the caller's: `lvcgen … specs [ih]` finds it at the entailment of the
assumed precondition. Any divergence postcondition. -/
theorem LTriple.rec_total_ghost_wf {G W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (hunfold : ∀ c, f c = F f c) (P : C → G → SAssn Blk Loc Cell Info σ E)
    (Q : C → G → T' → SAssn Blk Loc Cell Info σ E) (μ : C → G → W)
    (hbody : ∀ c g, (∀ c' g', LTriple L (f c')
        (fun o st hi r => rel (μ c' g') (μ c g) ∧ P c' g' o st hi r) (Q c' g') QE D) →
      LTriple L (F f c) (P c g) (Q c g) QE D) :
    ∀ c g, LTriple L (f c) (P c g) (Q c g) QE D := by
  suffices key : ∀ w c g, μ c g = w → LTriple L (f c) (P c g) (Q c g) QE D from
    fun c g => key _ c g rfl
  intro w
  induction w using hwf.induction with
  | _ w ih =>
    intro c g hw
    rw [hunfold]
    exact hbody c g fun c' g' => LTriple.pure_pre fun hlt => ih _ (hw ▸ hlt) c' g' rfl

/-- **A recursive function, total correctness, with a well-founded ghost measure.** Provisional.
From the unfolding equation `hunfold` (`f.eq_1` for a `partial_fixpoint` definition): the body meets
the contract at index `n : W` assuming it for every call at an index below `n` for the well-founded
relation `rel`, whose precondition is the existential `∃ n', rel n' n ∧ P c' n'`. Any divergence
postcondition. `LTriple.rec_total_ghost_wf` with the index as both the ghost and the measure, the
assumed precondition's existential taken apart by `LTriple.exists`. -/
theorem LTriple.rec_total_ghostMeasure_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (hunfold : ∀ c, f c = F f c)
    (P : C → W → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ c n, (∀ c', LTriple L (f c') (fun o st hi r => ∃ n', rel n' n ∧ P c' n' o st hi r)
      (Q c') QE D) → LTriple L (F f c) (P c n) (Q c) QE D) :
    ∀ c n, LTriple L (f c) (P c n) (Q c) QE D :=
  LTriple.rec_total_ghost_wf hwf hunfold P (fun c _ => Q c) (fun _ n => n) fun c n ih =>
    hbody c n fun c' => LTriple.exists fun n' => ih c' n'

/-- **A recursive function, total correctness, with a ghost measure.** Provisional. From the
unfolding equation `hunfold` (`f.eq_1` for a `partial_fixpoint` definition): the body meets the
contract at index `n` assuming it for every call at a smaller index, whose precondition is the
existential `∃ n' < n, P c' n'`. Any divergence postcondition. `LTriple.rec_total_ghostMeasure_wf`
at `Nat`'s order. -/
theorem LTriple.rec_total_ghostMeasure (hunfold : ∀ c, f c = F f c)
    (P : C → Nat → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E)
    (hbody : ∀ c n, (∀ c', LTriple L (f c') (fun o st hi r => ∃ n', n' < n ∧ P c' n' o st hi r)
      (Q c') QE D) → LTriple L (F f c) (P c n) (Q c) QE D) :
    ∀ c n, LTriple L (f c) (P c n) (Q c) QE D :=
  LTriple.rec_total_ghostMeasure_wf (rel := (· < ·)) Nat.lt_wfRel.wf hunfold P Q hbody

/-- **A recursive function, total correctness, with a well-founded measure**, as `rec_total_wf`
(`FVM/Core/Logic/Calls.lean`) beside every assertion: a measure `m` on calls into a type with a
well-founded relation `rel`, and the body proved assuming the contract of every call `c'` with the
decrease `rel (m c') (m c)` as a pure conjunct of its precondition. Any divergence postcondition. -/
theorem LTriple.rec_total_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    (hunfold : ∀ c, f c = F f c)
    (P : C → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E) (m : C → W)
    (hbody : ∀ c, (∀ c', LTriple L (f c') (fun o st hi r => rel (m c') (m c) ∧ P c' o st hi r)
      (Q c') QE D) → LTriple L (F f c) (P c) (Q c) QE D) :
    ∀ c, LTriple L (f c) (P c) (Q c) QE D := by
  intro c
  refine (LTriple.rec_total_ghostMeasure_wf hwf hunfold (fun c n o st hi r => m c = n ∧ P c o st hi r) Q
    (fun c n ih => LTriple.pure_pre fun hn => hbody c fun c' => ?_) c (m c)).pre
    fun _ _ _ _ h => ⟨rfl, h⟩
  exact (ih c').pre fun _ _ _ _ h => ⟨m c', hn ▸ h.1, rfl, h.2⟩

/-- **A recursive function, total correctness**, as `rec_total` (`FVM/Core/Logic/Calls.lean`) beside
every assertion: a measure `m` on calls, and the body proved assuming the contract of every call
`c'` with the decrease `m c' < m c` as a pure conjunct of its precondition, which a call site
proves next to the callee's precondition. Any divergence postcondition. `LTriple.rec_total_wf` at
`Nat`'s order. -/
theorem LTriple.rec_total (hunfold : ∀ c, f c = F f c)
    (P : C → SAssn Blk Loc Cell Info σ E) (Q : C → T' → SAssn Blk Loc Cell Info σ E) (m : C → Nat)
    (hbody : ∀ c, (∀ c', LTriple L (f c') (fun o st hi r => m c' < m c ∧ P c' o st hi r)
      (Q c') QE D) → LTriple L (F f c) (P c) (Q c) QE D) :
    ∀ c, LTriple L (f c) (P c) (Q c) QE D :=
  LTriple.rec_total_wf (rel := (· < ·)) Nat.lt_wfRel.wf hunfold P Q m hbody

/-- **A recursive function, total correctness, with contracts indexed by a ghost**:
`LTriple.rec_total_ghost_wf` with a `Nat` measure on calls and ghosts, the decrease
`μ c' g' < μ c g`. Provisional. -/
theorem LTriple.rec_total_ghost {G : Type} (hunfold : ∀ c, f c = F f c)
    (P : C → G → SAssn Blk Loc Cell Info σ E) (Q : C → G → T' → SAssn Blk Loc Cell Info σ E)
    (μ : C → G → Nat)
    (hbody : ∀ c g, (∀ c' g', LTriple L (f c')
        (fun o st hi r => μ c' g' < μ c g ∧ P c' g' o st hi r) (Q c' g') QE D) →
      LTriple L (F f c) (P c g) (Q c g) QE D) :
    ∀ c g, LTriple L (f c) (P c g) (Q c g) QE D :=
  LTriple.rec_total_ghost_wf (rel := (· < ·)) Nat.lt_wfRel.wf hunfold P Q μ hbody

end Rec

/-! ## Termination -/

section Terminates

variable {C Fr R : Type} {F : FrameSem (SemM ε σ E) C Fr R} {bad : ε → Prop}

/-- **Termination from a total local triple of a call**: with primitives that never diverge, a
local triple of the big-step call at the divergence postcondition `DivPost.total`, whose
precondition holds of the start state at every oracle and whose error assertion holds of no bad
outcome, makes the machine's run from the call on the empty stack halt at every oracle, with no bad
outcome (`LTriple.toTriple`, then `Terminates.of_triple`). -/
theorem LTriple.terminates (hF : F.PrimsNoDivAll) {c : C} {s₀ : σ}
    {P : SAssn Blk Loc Cell Info σ E} {Q : R → SAssn Blk Loc Cell Info σ E}
    (h : LTriple L (callBig F c) P Q QE DivPost.total)
    (hP : ∀ o, Wf (L.get s₀) ∧ own (P o s₀ []) (L.get s₀))
    (hQE : ∀ e s t, Wf (L.get s) ∧ own (QE e s t) (L.get s) → ¬ bad e) :
    Terminates F bad (.call c [], s₀) :=
  Terminates.of_triple hF h.toTriple hP hQE

end Terminates

end FVM.Memory
