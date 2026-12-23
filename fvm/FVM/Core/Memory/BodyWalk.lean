import Lean
import FVM.Core.Memory.Body
import FVM.Core.Memory.VCGen
import FVM.Core.Logic.Floyd

/-!
# The body walk: a deterministic walker over a body's whole state

Part of the memory layer's automation (docs: memory layer, "The body view"). The body walk
(`BodyWalk.start`, with a configuration from `BodyWalk.Config.make`; a language wraps the two in a
tactic of its own) proves a plain triple `Triple x P Q (EU, D)` of a block of a body whose
precondition is the body's state (`Body L R As Φ s`, `FVM/Core/Memory/Body.lean`), with no search:
every rule is a backward rule, applied once, and what no rule closes is a verification condition
(VC) left to the proof.

**The entry.** A block stated from its entry in a cut map (`cutBody L F Φ As R (l, ρ)`, or any cut
map whose last argument is the block's label and arguments `(l, ρ)`, `ρ` free) is first opened
(`openEntry`, rules `bw_pre_ex`, `bw_pre_and`, `bw_pre_ex_and`, `bw_pre_and_r`): the entry's
existentials become variables, its conjuncts free of the state hypotheses, and an equation of `ρ` or
of one of those variables is substituted, until the precondition is the body's state over literal
arguments. The blocks of a control-flow graph stated this way assemble into its local triple
(`LTriple.runBM_body`) by a `match` on the label alone.

**The walk**, after `Triple` is opened to `wp x Q EP o s hi` with the precondition as a hypothesis
(`bw_start`, any program type with a `WP` interpretation over `Assn σ E`):

* *the program*, a program of the semantic monad `SemM` or of a block monad over it
  (`ExceptT J (SemM ε σ E)`, a jump an exception), each with its rules (`bw_*`, `bw_block_*`), so
  that a block is walked as it is written, with no rewriting of its run beforehand: a `let` is
  substituted; `x >>= f` steps into `x` at the continuation `fun a => wp (f a) Q EP` (`bw_bind`,
  `bw_block_bind`); `pure a` gives the postcondition at `a` (`bw_pure`, `bw_block_pure`); `throw e`
  the error assertion at `e`, in a block monad the jump's assertion (`bw_throw`, `bw_block_throw`);
  a step of `SemM` lifted into a block monad is walked in `SemM` (`bw_block_lift`). An `if` splits
  unless the language's literal set decides its condition (`bw_ite_pos`, `bw_ite_neg`); a `dite`
  always splits (`bw_dite`); a `match` is reduced when its discriminants are constructors or literal
  reads, else decided by the read set and then the literal set, else split. A head in the closed
  unfold set (`@[bwalk_unfold]`, the block monad's `jump`, and the set the language passes) is
  unfolded one step (`unfoldDefinition?`: delta or smart unfolding, so a definition by well-founded
  recursion is not unfolded), its `match`es on constructors reduced at reducible transparency, its
  literal parts reduced (`normLit`: a field of a literal structure, an element of a literal array
  at a literal index, a push onto or an append of literal arrays). Any other step takes the
  **first specification that matches it**: the specifications given to the walk, in the order
  given, then the `@[bwalk_spec]` table, then the `@[lspec_pres]` table, each table in the
  discrimination tree's order (a more general key first). They are looked up in the tree on the
  program, matched at reducible transparency and applied as a backward rule (`bw_triple`); every
  such specification holds at every postcondition, so the goal becomes the specification's
  precondition at the rest of the program. A specification whose `Body` conjunct does not fit the
  state is skipped, and so is one with a closed side condition decided false (a general
  specification whose guard fails, ahead of a specific one). A step that no specification matches
  is rewritten once by the literal set (a value that an earlier step computed) and looked up again;
  then the walk stops with "no spec", listing each candidate and why it was skipped.
* *the assertions*: a `wp` is walked; a meet `⊓` splits left to right; `∀` and `→` are introduced;
  `True` closes; a pure assertion `⌜p⌝` becomes `p`; a `Body` goal closes by `assumption` at
  reducible transparency (the lists are literal, `LTriple.bodySpecAtLit`); a head in the unfold set
  is unfolded (`pushExcept`: the block's end). Anything else is a VC, closed only by a `False`
  hypothesis or `rfl` on a closed equation.

Nothing is entailed, no precondition is normalised and no solver runs. The program is unfolded only
through the unfold set; the literal steps read through reducible constants, and the `rfl` of a
closed equation is checked at default transparency. A cut map (`cutBody`) is a VC with its literal
target. The VCs are tagged `vc1`, `vc2`, … in the walk's order (left branch first).

The module also gives the walk's form of `LTriple.bodySpecAt` with the atom lists named
(`LTriple.bodySpecAtLit`), and a function of one block in the body view
(`LTriple.runBM_one_body`).
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type} {L : Lens σ μ}

/-- **`bodySpecAt` with the atom lists named**: the lists before and after the step are given
literally (`As`, `Bs`), with the step's position as an equation (`rfl` on literal lists), so that
the walk meets `Body L R As Φ s` as it is in the context. -/
theorem LTriple.bodySpecAtLit {α : Type} {x : SemM ε σ E α} {A A' : MProp Blk Loc Cell Info}
    {Φ Ψ C : σ → Prop} {e : α} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (A ∗ F) r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ (A' ∗ F) r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (As Bs l₁ l₂ : List (MProp Blk Loc Cell Info))
    (hA : As = l₁ ++ A :: l₂) (hB : Bs = l₁ ++ A' :: l₂) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R As Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R Bs Ψ s' → Q e o s' hi')) Q (EU, D) := by
  subst hA hB; exact LTriple.bodySpecAt h R l₁ l₂ Q EU

/-! ## The body walk's rules

Each a backward rule on a goal `wp x Q EP o s hi` (or an assertion applied to `o s hi`), used by
the body walk below. -/

section Rules
variable {α β : Type}

theorem bw_start {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {x : T}
    {P : Assn σ E} {Q : α → Assn σ E} {EP : EPred}
    (h : ∀ o s hi, P o s hi → wp x Q EP o s hi) : Triple x P Q EP := ⟨h⟩

theorem bw_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} {Q : β → Assn σ E}
    {EP : EPost ε σ E} {o : Orc} {s : σ} {hi : List E}
    (hw : wp x (fun a => wp (f a) Q EP) EP o s hi) : wp (x >>= f) Q EP o s hi :=
  WPMonad.bind_le_wp_bind x f Q EP o s hi hw

theorem bw_pure {a : α} {Q : α → Assn σ E} {EP : EPost ε σ E} {o : Orc} {s : σ}
    {hi : List E} (hq : Q a o s hi) : wp (pure a : SemM ε σ E α) Q EP o s hi :=
  by rw [wp_eq, run_pure]; simpa using hq

theorem bw_throw {e : ε} {Q : α → Assn σ E} {EU : ε → σ → List E → Prop} {D : DivPost E}
    {o : Orc} {s : σ} {hi : List E} (he : EU e s hi) :
    wp (throw e : SemM ε σ E α) Q (EU, D) o s hi := by
  rw [wp_eq, run_throw]; simpa using he

theorem bw_ite {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {c : Prop}
    [Decidable c] {x y : T} {Q : α → Assn σ E} {EP : EPred} {o : Orc} {s : σ} {hi : List E}
    (h₁ : c → wp x Q EP o s hi) (h₂ : ¬c → wp y Q EP o s hi) :
    wp (if c then x else y) Q EP o s hi := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact h₁ hc
  · rw [ite_eq_right hc]; exact h₂ hc

theorem bw_ite_pos {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {c : Prop}
    [Decidable c] {x y : T} {Q : α → Assn σ E} {EP : EPred} {o : Orc} {s : σ} {hi : List E}
    (hc : c) (h : wp x Q EP o s hi) : wp (if c then x else y) Q EP o s hi := by
  rw [ite_eq_left hc]; exact h

theorem bw_ite_neg {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {c : Prop}
    [Decidable c] {x y : T} {Q : α → Assn σ E} {EP : EPred} {o : Orc} {s : σ} {hi : List E}
    (hc : ¬c) (h : wp y Q EP o s hi) : wp (if c then x else y) Q EP o s hi := by
  rw [ite_eq_right hc]; exact h

theorem bw_dite {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {c : Prop}
    [Decidable c] {x : c → T} {y : ¬c → T} {Q : α → Assn σ E} {EP : EPred} {o : Orc} {s : σ}
    {hi : List E} (h₁ : ∀ hc : c, wp (x hc) Q EP o s hi) (h₂ : ∀ hc : ¬c, wp (y hc) Q EP o s hi) :
    wp (dite c x y) Q EP o s hi := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact h₁ hc
  · rw [dite_eq_right hc]; exact h₂ hc

theorem bw_triple {x : SemM ε σ E α} {P : Assn σ E} {Q : α → Assn σ E} {EP : EPost ε σ E}
    (t : Triple x P Q EP) {o : Orc} {s : σ} {hi : List E} (hp : P o s hi) : wp x Q EP o s hi :=
  t.le_wp o s hi hp

theorem bw_meet {P₁ P₂ : Assn σ E} {o : Orc} {s : σ} {hi : List E} (h₁ : P₁ o s hi)
    (h₂ : P₂ o s hi) : (P₁ ⊓ P₂) o s hi := by
  simp only [meet_apply_3]; exact ⟨h₁, h₂⟩

/-- **A function of one block, in the body view**: its block's run from the body's state beside
every assertion `R`, to a return (the local triple's postcondition beside `R`), with no jump
(`LTriple.runBM_one` in the body view). -/
theorem LTriple.runBM_one_body {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'} {j₀ : Label × Args} {Φ : σ → Prop}
    {As : List (MProp Blk Loc Cell Info)} {Q : T' → SAssn Blk Loc Cell Info σ E}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ R, Triple (body j₀).run (fun _ s _ => Body L R As Φ s)
      (pushExcept (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
        (fun _ _ _ _ => False))
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D)) :
    LTriple L (FVM.runBM body j₀) (fun _ s _ r => Φ s ∧ sepList As r) Q QE D := by
  refine LTriple.runBM_body (fun R j _ s _ => j = j₀ ∧ Body L R As Φ s) (fun _ => 0) j₀
    (fun R _ _ _ hp => ⟨rfl, Body.ofPre hp⟩) fun R j => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  subst hj
  exact wp_mono_at (x := (body j).run) (fun a _ _ hq => by
      cases a with
      | ok v => exact hq
      | error e => exact (hq : False).elim) (fun _ _ _ hq => hq) ((h R).le_wp o s hi hb)

/-- A pure assertion at a state: its proposition. -/
theorem bw_ofProp {p : Prop} {o : Orc} {s : σ} {hi : List E} (h : p) :
    (CompleteLattice.ofProp p : Assn σ E) o s hi := by
  simpa using h

/-! ### The block monad over the semantic monad

A block of a control-flow graph is a program of `ExceptT J (SemM ε σ E)` (a jump an exception,
`FVM.jump`). The walk steps through it directly, with no rewriting of its run into a program of
`SemM`: a bind, a return, a jump and a lifted step of `SemM` each have their rule below (from
`Std.WP`'s `ExceptT` instance); a lifted step is then walked in `SemM`, its specification found as
any other. -/

variable {J : Type}

theorem bw_block_bind {x : ExceptT J (SemM ε σ E) α} {f : α → ExceptT J (SemM ε σ E) β}
    {Q : β → Assn σ E} {EP : (J → Assn σ E) × EPost ε σ E} {o : Orc} {s : σ} {hi : List E}
    (hw : wp x (fun a => wp (f a) Q EP) EP o s hi) : wp (x >>= f) Q EP o s hi :=
  WPMonad.bind_le_wp_bind x f Q EP o s hi hw

theorem bw_block_pure {a : α} {Q : α → Assn σ E} {EP : (J → Assn σ E) × EPost ε σ E} {o : Orc}
    {s : σ} {hi : List E} (hq : Q a o s hi) : wp (pure a : ExceptT J (SemM ε σ E) α) Q EP o s hi :=
  WPMonad.pure_le_wp_pure (m := ExceptT J (SemM ε σ E)) a Q EP o s hi hq

theorem bw_block_throw {j : J} {Q : α → Assn σ E} {EJ : J → Assn σ E} {EP : EPost ε σ E} {o : Orc}
    {s : σ} {hi : List E} (he : EJ j o s hi) :
    wp (throw j : ExceptT J (SemM ε σ E) α) Q (EJ, EP) o s hi :=
  WPMonad.le_wp_throw_ExceptT_apply (m := SemM ε σ E) (post := Q) (epost := (EJ, EP)) j o s hi he

theorem bw_block_lift {x : SemM ε σ E α} {Q : α → Assn σ E} {EJ : J → Assn σ E} {EP : EPost ε σ E}
    {o : Orc} {s : σ} {hi : List E} (hw : wp x Q EP o s hi) :
    wp (liftM x : ExceptT J (SemM ε σ E) α) Q (EJ, EP) o s hi :=
  WPMonad.le_wp_monadLift_ExceptT_apply (m := SemM ε σ E) x Q (EJ, EP) o s hi hw

/-- A block stated over its run (`pushExcept`) is walked over the block monad. -/
theorem bw_toRun {x : ExceptT J (SemM ε σ E) α} {P : Assn σ E} {Q : α → Assn σ E}
    {EJ : J → Assn σ E} {EP : EPost ε σ E} (h : Triple x P Q (EJ, EP)) :
    Triple x.run P (pushExcept Q EJ) EP := ⟨h.le_wp⟩

/-! ### A block from its cut entry

A block stated from its entry in a cut map (`cutBody L F Φ As R (l, ρ)`, the arguments `ρ` free) is
opened before the walk (`BodyWalk.openEntry`), by these rules: each existential of the entry becomes
a variable, each conjunct free of the state a hypothesis, until the precondition is the body's
state. -/

/-- An existential precondition: a triple from each witness. -/
theorem bw_pre_ex.{u} {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {ω : Sort u}
    {x : T} {P : ω → Assn σ E} {Q : α → Assn σ E} {EP : EPred}
    (h : ∀ b, Triple x (P b) Q EP) : Triple x (fun o s hi => ∃ b, P b o s hi) Q EP :=
  ⟨fun o s hi ⟨b, hb⟩ => (h b).le_wp o s hi hb⟩

/-- A fact free of the state before the precondition: a hypothesis. -/
theorem bw_pre_and {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {φ : Prop} {x : T}
    {P : Assn σ E} {Q : α → Assn σ E} {EP : EPred}
    (h : φ → Triple x P Q EP) : Triple x (fun o s hi => φ ∧ P o s hi) Q EP :=
  ⟨fun o s hi ⟨hφ, hp⟩ => (h hφ).le_wp o s hi hp⟩

/-- An existential fact free of the state before the precondition: a variable and its fact. -/
theorem bw_pre_ex_and.{u} {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred]
    {ω : Sort u} {A : ω → Prop} {x : T} {P : Assn σ E} {Q : α → Assn σ E} {EP : EPred}
    (h : ∀ b, A b → Triple x P Q EP) : Triple x (fun o s hi => (∃ b, A b) ∧ P o s hi) Q EP :=
  ⟨fun o s hi ⟨⟨b, hb⟩, hp⟩ => (h b hb).le_wp o s hi hp⟩

/-- A fact free of the state after the precondition: a hypothesis. -/
theorem bw_pre_and_r {T EPred : Type} [Assertion EPred] [WP T α (Assn σ E) EPred] {φ : Prop}
    {x : T} {P : Assn σ E} {Q : α → Assn σ E} {EP : EPred}
    (h : φ → Triple x P Q EP) : Triple x (fun o s hi => P o s hi ∧ φ) Q EP :=
  ⟨fun o s hi ⟨hp, hφ⟩ => (h hφ).le_wp o s hi hp⟩

end Rules

end FVM.Memory

namespace FVM.Memory.BodyWalk

open Lean Meta Elab Tactic

/-- `@[bwalk_unfold]`: a definition the body walk unfolds one step when it meets it at a program's
head (block structure of a semantics, not its operations). -/
register_label_attr bwalk_unfold

/-- `@[bwalk_spec]`: a plain triple that the body walk takes, after the specifications given to it
and before the `@[lspec_pres]` table: a step that a body walks over the whole state and `lvcgen`
takes through a local triple, such as a policy's check. -/
register_label_attr bwalk_spec

/-- Where a specification comes from: a term given to the walk, or a table. -/
inductive Src where
  /-- the `i`-th specification given to the walk -/
  | loc (i : Nat)
  /-- a table's specification and the table's rank (`@[bwalk_spec]` 1, `@[lspec_pres]` 2) -/
  | tbl (n : Name) (pri : Nat)
  deriving Inhabited, BEq

/-- A walk's configuration, built once per walk (`Config.make`). -/
structure Config where
  /-- every specification, by its program's key path -/
  tree : DiscrTree Src
  /-- the specifications given to the walk, elaborated once, opened afresh at every use -/
  locals : Array AbstractMVarsResult
  /-- the closed unfold set -/
  unfold : NameSet
  /-- the language's literal set, for a step's condition or `match`, and the hypotheses that a
  split introduces -/
  ctx : Simp.Context
  /-- the default simprocs (literal arithmetic, literal array reads), with the literal set -/
  simprocs : Simp.SimprocsArray
  /-- the language's read set (the reads of an element of a literal environment), with no simprocs:
  tried first on a `match` step, whose discriminant is such a read -/
  readCtx : Simp.Context
  /-- the steps walked and the specifications applied (statistics) -/
  steps : IO.Ref (Nat × Nat)
  /-- the meta work by kind: calls and nanoseconds (`Config.tm`) -/
  stats : IO.Ref (Std.HashMap String (Nat × Nat))
  /-- why each candidate specification of the last step looked up was skipped -/
  skips : IO.Ref (Array MessageData)

/-- The program of a plain triple's type. -/
def tripleProg? (ty : Expr) : Option Expr :=
  if ty.isAppOf ``Std.WP.Triple && ty.getAppNumArgs ≥ 5 then
    some (ty.getArg! (ty.getAppNumArgs - 5))
  else none

/-- `wp x Q EP …`: its program, postcondition, error postcondition. -/
def wpParts? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOf ``Std.WP.WP.wp && e.getAppNumArgs ≥ 10 then
    some (e.getArg! 7, e.getArg! 8, e.getArg! 9)
  else none

/-- `wp x …` with the program replaced. -/
def setProg (e x : Expr) : Expr := mkAppN e.getAppFn (e.getAppArgs.set! 7 x)

/-- The key path of a specification's program. -/
def specPath? (ty : Expr) : MetaM (Option (Array DiscrTree.Key)) := do
  let (_, _, body) ← forallMetaTelescopeReducing (← instantiateMVars ty)
  let some x := tripleProg? (← whnfR body).consumeMData | return none
  return some (← DiscrTree.mkPath x)

/-- **What a walk's configuration takes from the environment and the language only**: the tables'
discrimination tree and the unfold set. Built once per file (`tableCache`) and reused while the key
is the same: the tables' names in order, the hash of each specification's statement, the unfold set
and the language's names (a local `attribute [-lspec_pres] … in` changes it, and the cache is
rebuilt). The simprocs are read afresh at every walk. Not in the key: the reducibility of the
constants a specification's program mentions, which the tree's keys depend on; a file that changes
it between walks of the same specification would need the cache cleared. -/
structure TableCache where
  /-- the tables' names with their statements' hashes, the unfold set, and the language's names -/
  key : Array (Name × UInt64) × Array Name × Array Name × Array Name × Array Name
  /-- the tables' specifications, by their programs' key paths -/
  tree : DiscrTree Src
  /-- the closed unfold set -/
  unfold : NameSet

/-- The table part of the last walk's configuration (one `lean` process elaborates one file). -/
initialize tableCache : IO.Ref (Option TableCache) ← IO.mkRef none

/-- The table part, from the cache or built. -/
def TableCache.get (simpNames unfold readNames : Array Name) : MetaM TableCache := do
  let spec ← labelled `bwalk_spec
  let pres ← labelled `lspec_pres
  let unf ← labelled `bwalk_unfold
  let env ← getEnv
  let stmt (n : Name) : Name × UInt64 := (n, ((env.find? n).map (·.type.hash)).getD 0)
  let key := ((spec.map stmt) ++ #[(`_, 0)] ++ (pres.map stmt), unf, simpNames, unfold, readNames)
  if let some c ← tableCache.get then
    if c.key == key then return c
  let mut tree : DiscrTree Src := {}
  for (n, pri) in (spec.map (·, 1)) ++ (pres.map (·, 2)) do
    let st ← saveState
    let path? ← specPath? (← inferType (← mkConstWithFreshMVarLevels n))
    st.restore
    if let some path := path? then tree := tree.insertKeyValue path (.tbl n pri)
  let mut set : NameSet := (({} : NameSet).insert ``Lean.Order.pushExcept).insert ``FVM.jump
  for n in unf do set := set.insert n
  for n in unfold do set := set.insert n
  let c : TableCache := { key, tree, unfold := set }
  tableCache.set (some c)
  return c

/-- **A walk's configuration**: the specifications given to it, the `@[bwalk_spec]` table and the
`@[lspec_pres]` table in one discrimination tree, the literal set (`simpNames`, `facts`), the
unfold set (`@[bwalk_unfold]`, `unfold`, `pushExcept`). -/
def Config.make (locals : Array AbstractMVarsResult) (simpNames : Array Name) (facts : Array Expr)
    (unfold : Array Name) (readNames : Array Name := #[]) : MetaM Config := do
  let tc ← TableCache.get simpNames unfold readNames
  let mut tree := tc.tree
  for h : i in [0:locals.size] do
    let s ← saveState
    let (_, _, p) ← openAbstractMVarsResult locals[i]
    let ty ← inferType p
    -- a plain triple under its binders as stated, not a local triple (`LTriple` unfolds to a
    -- `Triple` beside each assertion, which the walk cannot apply)
    let (_, _, body) ← forallMetaTelescope (← instantiateMVars ty)
    let isTriple := (tripleProg? (← whnfR body).consumeMData).isSome
    let path? ← specPath? ty
    s.restore
    let some path := (if isTriple then path? else none)
      | throwError "bwalk: specification {i + 1} is not a plain triple: \
          {← inferType (← openAbstractMVarsResult locals[i]).2.2}"
    tree := tree.insertKeyValue path (.loc i)
  -- the literal set is built per walk: `addConst` of a lemma that is not an equation adds an
  -- auxiliary lemma to the current declaration's environment, which another declaration lacks
  let mut thms : SimpTheorems := {}
  for n in simpNames do thms ← thms.addConst n
  let mut rthms : SimpTheorems := {}
  for n in readNames do rthms ← rthms.addConst n
  for e in facts do
    let o : Origin := if let .fvar f := e then .fvar f else .other `bwalk
    thms ← thms.add o #[] e
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let readCtx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[rthms]) (congrTheorems := ← getSimpCongrTheorems)
  let steps ← IO.mkRef (0, 0)
  let stats ← IO.mkRef {}
  let skips ← IO.mkRef #[]
  let simprocs : Simp.SimprocsArray := #[← Simp.getSimprocs]
  return { tree, locals, unfold := tc.unfold, ctx, simprocs, readCtx, steps, stats, skips }

/-- Times `x` under the kind `k` in the walk's statistics (calls, nanoseconds). -/
def Config.tm {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (cfg : Config)
    (k : String) (x : m α) : m α := do
  let t0 ← IO.monoNanosNow
  let r ← x
  let t1 ← IO.monoNanosNow
  (cfg.stats.modify fun h => let (n, t) := h.getD k (0, 0); h.insert k (n + 1, t + (t1 - t0)) :
    BaseIO Unit)
  return r

/-- The statistics, by time. -/
def Config.report (cfg : Config) : BaseIO String := do
  let l := (← cfg.stats.get).toArray.qsort (fun a b => a.2.2 > b.2.2)
  return ", ".intercalate (l.toList.map fun (k, n, t) =>
    s!"{k} {n}x {t / 1000000}.{(t / 100000) % 10}ms")

/-- An instance argument, synthesised. -/
def synthInst (m : MVarId) : MetaM Unit := do
  let inst ← synthInstance (← instantiateMVars (← m.getType))
  unless ← isDefEq (mkMVar m) inst do throwError "bwalk: no instance {← m.getType}"

/-- Applies `pf` backward at `g`, its conclusion unified with the goal at reducible transparency;
`none` when it does not unify, else the premises left, in order (instance arguments synthesised). -/
def applyRule (g : MVarId) (pf : Expr) : MetaM (Option (List MVarId)) := do
  let (mvs, bis, concl) ← forallMetaTelescope (← inferType pf)
  unless ← withReducible (isDefEq concl (← g.getType)) do return none
  let mut out := []
  for h : i in [0:mvs.size] do
    let m := mvs[i].mvarId!
    if ← m.isAssigned then continue
    if bis[i]! == .instImplicit then
      synthInst m
    else out := out ++ [m]
  g.assign (mkAppN pf mvs)
  return some out

/-- `applyRule` of a constant; an error when it does not apply. -/
def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  let some gs ← applyRule g (← mkConstWithFreshMVarLevels n)
    | throwError "bwalk: {n} does not apply to{indentExpr (← g.getType)}"
  return gs

/-- The elements of a literal list (`a :: l`, `[]`, `l₁ ++ l₂`), syntactically. -/
partial def litList? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``List.nil 1 then some #[]
  else if e.isAppOfArity ``List.cons 3 then (litList? (e.getArg! 2)).map (#[e.getArg! 1] ++ ·)
  else if e.isAppOfArity ``HAppend.hAppend 6 then do
    let a ← litList? (e.getArg! 4)
    let b ← litList? (e.getArg! 5)
    some (a ++ b)
  else none

/-- The elements of a literal array (`List.toArray l` or `Array.mk l`, `l` a literal list),
syntactically. -/
def litArrS? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``List.toArray 2 || e.isAppOfArity ``Array.mk 2 then litList? (e.getArg! 1)
  else none

/-- The literal array `List.toArray l` of the elements `es`, at the universe `us` of a list. -/
def mkLitArr (us : List Level) (ty : Expr) (es : Array Expr) : Expr :=
  let l := es.foldr (fun h t => mkApp3 (.const ``List.cons us) ty h t)
    (mkApp (.const ``List.nil us) ty)
  mkApp2 (.const ``List.toArray us) ty l

/-- **One literal step**: a projection of a constructor application, reduced (a field of a literal
structure); a push onto a literal array or an append of two, made literal (`#[a, b].push c` and
`#[a, b] ++ #[c]` are `#[a, b, c]`). Each is a definitional step, which the kernel checks by
evaluation. -/
def litStep? (env : Environment) (e : Expr) : Option Expr :=
  match e with
  | .proj _ i s =>
    let s := s.consumeMData
    match s.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo ci) =>
        if s.getAppNumArgs == ci.numParams + ci.numFields then some (s.getArg! (ci.numParams + i))
        else none
      | _ => none
    | _ => none
  | _ =>
    match e.getAppFn with
    | .const f us =>
      if f == ``Array.push && e.getAppNumArgs == 3 then
        match litArrS? (e.getArg! 1).consumeMData with
        | some es => some (mkLitArr us (e.getArg! 0) (es.push (e.getArg! 2)))
        | none => none
      else if f == ``HAppend.hAppend && e.getAppNumArgs == 6 then
        let ty := e.getArg! 0
        if ty.isAppOfArity ``Array 1 then
          match litArrS? (e.getArg! 4).consumeMData, litArrS? (e.getArg! 5).consumeMData,
            (e.getArg! 4).consumeMData.getAppFn with
          | some a, some b, .const _ us' => some (mkLitArr us' (ty.getArg! 0) (a ++ b))
          | _, _, _ => none
        else none
      else match env.getProjectionFnInfo? f with
        | some info =>
          if info.fromClass || e.getAppNumArgs ≤ info.numParams then none else
          let s := (e.getArg! info.numParams).consumeMData
          if s.isAppOfArity info.ctorName (info.numParams + (match env.find? info.ctorName with
              | some (.ctorInfo ci) => ci.numFields | _ => 0)) then
            some (mkAppN (s.getArg! (info.numParams + info.i))
              (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs))
          else none
        | none => none
    | _ => none

/-- The elements of a literal array (`litArrS?`). -/
abbrev litArr? (e : Expr) : Option (Array Expr) := litArrS? e

/-- A literal index of type `Nat`: a raw literal, or `OfNat.ofNat Nat n _`. -/
def natIdx? (i : Expr) : Option Nat :=
  if let some k := i.rawNatLit? then some k
  else if i.isAppOfArity ``OfNat.ofNat 3 && (i.getArg! 0).isConstOf ``Nat then
    (i.getArg! 1).rawNatLit?
  else none

/-- **An element of a literal array at a literal index** (`xs[k]`, with its bound), the array behind
reducible constants and projections (a literal function's blocks): the element, a definitional
step. -/
def litGet? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``GetElem.getElem 8 do return none
  let i ← instantiateMVars (e.getArg! 6)
  let some k := natIdx? i | return none
  let xs := e.getArg! 5
  let es ← match litArr? xs with
    | some es => pure (some es)
    | none => pure (litArr? (← whnfR xs))
  let some es := es | return none
  return es[k]?

/-- Every literal step of `e` (`litStep?`, `litGet?`), inside out. -/
def normLit (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Core.transform e (post := fun t => do
    if let some t' := litStep? env t then return .visit t'
    if let some t' ← litGet? t then return .visit t'
    return .done t)

/-- A definition of the unfold set at the head of `e`, unfolded one step (`unfoldDefinition?`:
delta or smart unfolding), its literal parts reduced (`normLit`), its head `match`es reduced at
reducible transparency (a discriminant that is not a constructor there is left to `matchStep`),
and its literal parts reduced again. -/
def unfoldHead? (e : Expr) : MetaM (Option Expr) := do
  let some e' ← unfoldDefinition? e | return none
  return some (← normLit (← withReducible (whnfCore (← normLit e'))))

/-- **A read of a literal array at a literal index** (`l.toArray[k]?`, `l` a literal list): its
answer, `some l[k]` or `none`, found syntactically. The walk replaces the read by it as a
definitional step, which the kernel checks by evaluation; the elaborator does not `whnf` it. -/
def readLit? (d : Expr) : MetaM (Option Expr) := do
  unless d.isAppOfArity ``GetElem?.getElem? 7 do return none
  let xs := d.getArg! 5
  -- an array behind reducible constants and projections (a literal function's blocks)
  let es ← match litArr? xs with
    | some es => pure (some es)
    | none => pure (litArr? (← whnfR xs))
  let some es := es | return none
  let i ← instantiateMVars (d.getArg! 6)
  let some k := natIdx? i | return none
  let elemTy := d.getArg! 2
  if h : k < es.size then return some (← mkSome elemTy es[k])
  else return some (← mkNone elemTy)

/-- The goal's program rewritten by the literal set's result `r` on it. -/
def rewriteProg (g : MVarId) (ty x : Expr) (r : Simp.Result) : MetaM MVarId := g.withContext do
  let some pf := r.proof? | return ← g.replaceTargetDefEq (setProg ty r.expr)
  let motive ← withLocalDeclD `y (← inferType x) fun y => do mkLambdaFVars #[y] (setProg ty y)
  g.replaceTargetEq (setProg ty r.expr) (← mkCongrArg motive pf)

/-- The hypotheses a split introduced (those not in `orig`), rewritten by the literal set: `none`
when one becomes `False`. -/
def simpNew (cfg : Config) (orig : LocalContext) (g : MVarId) : MetaM (Option MVarId) :=
  g.withContext do
    let news ← (← getLCtx).getFVarIds.filterM fun f => do
      return !orig.contains f && !(← f.getDecl).isImplementationDetail &&
        (← isProp (← f.getType))
    if news.isEmpty then return some g
    let (r, _) ← simpGoal g cfg.ctx (simprocs := cfg.simprocs) (simplifyTarget := false)
      (fvarIdsToSimp := news)
    return r.map (·.2)

/-- The leftmost conjunct of a precondition at the state (`(A ⊓ B) o s hi`), when it is a `Body`. -/
partial def leftBody? (e : Expr) : Option Expr :=
  let e := e.headBeta
  if e.isAppOf ``FVM.Memory.Body then some e
  else if e.getAppFn.isConstOf ``Lean.Order.meet && e.getAppNumArgs ≥ 4 then
    leftBody? (mkAppN (e.getArg! 2) (e.getAppArgs.extract 4 e.getAppNumArgs))
  else none

/-- **A specification's `Body` conjunct against the body's state**: unified (reducible) with a
`Body` hypothesis, the latest first, which fixes the atoms and facts the program left open. `true`
when the precondition has no `Body` conjunct (a table specification). -/
def bodyMatches (gs : List MVarId) : MetaM Bool := do
  let some g := gs.head? | return true
  g.withContext do
    let some b := leftBody? (← instantiateMVars (← g.getType)) | return true
    let ds := (← getLCtx).foldl (fun acc d => d :: acc) []
    for d in ds do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOf ``FVM.Memory.Body then
        if ← withReducible (isDefEq t b) then return true
    return false

/-- **The leaf closers**: a `False` hypothesis, `rfl` on a closed equation. -/
def closeLeaf (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.isConstOf ``False then
      g.assign (← mkFalseElim t d.toExpr)
      return true
  if !t.hasFVar && !t.hasMVar then
    if let some (_, a, b) := t.consumeMData.eq? then
      if ← isDefEq a b then
        g.assign (← mkEqRefl a)
        return true
  return false

/-- **A side condition decided false**: closed (no free or meta variable), an equation whose two
sides reduce to applications of different constructors. -/
def closedFalse (m : MVarId) : MetaM Bool := do
  let t ← instantiateMVars (← m.getType)
  if t.hasFVar || t.hasMVar then return false
  let some (_, a, b) := t.consumeMData.eq? | return false
  let a ← whnfD a; let b ← whnfD b
  match a.getAppFn, b.getAppFn with
  | .const ca _, .const cb _ =>
    return ca != cb && (← isConstructorApp a) && (← isConstructorApp b)
  | _, _ => return false

/-- A `Body` goal by a hypothesis, at reducible transparency. -/
def closeBody (g : MVarId) : MetaM Bool :=
  withReducible g.assumptionCore

mutual

/-- **The walk** of the goal `g`: a `wp` goal by its program, any other by its assertion. -/
partial def walk (cfg : Config) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← cfg.tm "instMVars" (instantiateMVars (← g.getType))).headBeta
  if let some (x, _, _) := wpParts? ty then
    cfg.steps.modify fun (a, b) => (a + 1, b)
    return ← prog cfg g ty x.headBeta false
  post cfg g ty

/-- The walk of each goal in turn, assigned ones skipped. -/
partial def walkAll (cfg : Config) (gs : List MVarId) : TacticM (List MVarId) := do
  let mut out := []
  for g in gs do
    unless ← g.isAssigned do out := out ++ (← walk cfg g)
  return out

/-- A program step (`norm`: the literal set already rewrote it). -/
partial def prog (cfg : Config) (g : MVarId) (ty x : Expr) (norm : Bool) :
    TacticM (List MVarId) := do
  unless norm do cfg.skips.set #[]
  if let some x' := VCGen.zetaProg? x then
    return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq (setProg ty x'))
  -- a step of the block monad (`ExceptT` over the semantic monad) or of the semantic monad
  let blk := (← cfg.tm "monad" (whnfR (ty.getArg! 0))).isAppOf ``ExceptT
  if x.isAppOfArity ``Bind.bind 6 then
    let x₁ := (x.getArg! 4).headBeta
    if let some x₁' := VCGen.zetaProg? x₁ then
      return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq
        (setProg ty (mkAppN x.getAppFn (x.getAppArgs.set! 4 x₁'))))
    return ← walkAll cfg
      (← cfg.tm "rule" <| applyConst g (if blk then ``bw_block_bind else ``bw_bind))
  if x.isAppOfArity ``Pure.pure 4 then
    return ← walkAll cfg
      (← cfg.tm "rule" <| applyConst g (if blk then ``bw_block_pure else ``bw_pure))
  if x.isAppOf ``MonadExcept.throw then
    return ← walkAll cfg
      (← cfg.tm "rule" <| applyConst g (if blk then ``bw_block_throw else ``bw_throw))
  -- a step of the semantic monad lifted into the block monad: walked in the semantic monad
  if blk && (x.isAppOfArity ``liftM 5 || x.isAppOfArity ``monadLift 5 ||
      x.isAppOfArity ``MonadLiftT.monadLift 5) then
    return ← walkAll cfg (← cfg.tm "rule" <| applyConst g ``bw_block_lift)
  if x.isAppOfArity ``ite 5 then return ← iteStep cfg g x
  if x.isAppOfArity ``dite 5 then return ← splitStep cfg g ``bw_dite
  if let some c := x.getAppFn.constName? then
    if ← isMatcher c then return ← matchStep cfg g ty x
    if cfg.unfold.contains c then
      if let some x' ← cfg.tm "unfold" (unfoldHead? x) then
        return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq (setProg ty x'))
  -- after the literal set, a numeral in its normal form (a bit-vector literal) against a spec's
  -- plain numeral: instances transparency
  if let some out ← useSpec cfg g x (if norm then .instances else .reducible) then return out
  unless norm do
    let (r, _) ← cfg.tm "simp:retry" (simp x cfg.ctx (simprocs := cfg.simprocs))
    if r.expr != x then
      let g' ← cfg.tm "rewrite" (rewriteProg g ty x r)
      let ty' := (← instantiateMVars (← g'.getType)).headBeta
      return ← prog cfg g' ty' r.expr.headBeta true
  let n ← g.withContext do return (← cfg.tree.getMatch x).size
  let progs ← g.withContext do cfg.locals.mapM fun a => do
    let (_, _, p) ← openAbstractMVarsResult a
    let (_, _, b) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType p))
    return (tripleProg? (← whnfR b).consumeMData).getD (mkConst `none)
  let skips ← cfg.skips.get
  let why : MessageData := if skips.isEmpty then m!"" else
    m!"\ncandidates skipped:{MessageData.joinSep (skips.toList.map (m!"\n  " ++ ·)) m!""}"
  throwError "bwalk: no spec for{indentExpr x}\n({n} candidates; the given specifications' \
    programs: {progs}){why}"

/-- A conditional: decided by the literal set on its condition, else split. -/
partial def iteStep (cfg : Config) (g : MVarId) (x : Expr) : TacticM (List MVarId) := do
  let (r, _) ← cfg.tm "simp:cond"
    (g.withContext do simp (x.getArg! 1) cfg.ctx (simprocs := cfg.simprocs))
  if r.expr.isConstOf ``True || r.expr.isConstOf ``False then
    let pos := r.expr.isConstOf ``True
    match ← cfg.tm "rule" <| applyConst g (if pos then ``bw_ite_pos else ``bw_ite_neg) with
    | [hc, hk] =>
      let pf ← g.withContext do
        let p ← r.getProof
        if pos then mkOfEqTrue p else mkOfEqFalse p
      hc.assign pf
      return ← walk cfg hk
    | _ => throwError "bwalk: bw_ite_pos"
  splitStep cfg g ``bw_ite

/-- A split by `rule` (two premises, each under the branch's hypothesis): each branch's hypothesis
rewritten by the literal set (a decided branch closes), then walked. -/
partial def splitStep (cfg : Config) (g : MVarId) (rule : Name) : TacticM (List MVarId) := do
  let orig ← g.withContext getLCtx
  let mut out := []
  for b in ← cfg.tm "rule" (applyConst g rule) do
    let (_, b) ← cfg.tm "intro" b.intro1
    let some b ← cfg.tm "simp:hyps" (simpNew cfg orig b) | continue
    out := out ++ (← walk cfg b)
  return out

/-- A `match`: decided by the literal set on the step, else split. -/
partial def matchStep (cfg : Config) (g : MVarId) (ty x : Expr) : TacticM (List MVarId) := do
  -- only on constructor discriminants: `reduceMatcher?` would `whnf` a read `ρ[i]?` of a literal
  -- environment at default transparency (slow on a large environment)
  if let some info ← getMatcherInfo? x.getAppFn.constName! then
    let ds := x.getAppArgs.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs)
    if ← ds.allM fun d => isConstructorApp d then
      if let .reduced x' ← cfg.tm "matcher" (g.withContext (reduceMatcher? x)) then
        return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq (setProg ty x'))
  -- a read of a literal environment at a literal index: its answer, then the `match` reduced
  if let some info ← getMatcherInfo? x.getAppFn.constName! then
    let mut args := x.getAppArgs
    let mut hit := false
    for j in [info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs] do
      if let some v ← cfg.tm "read:lit" (readLit? args[j]!) then
        args := args.set! j v
        hit := true
    if hit then
      if let .reduced x' ←
          cfg.tm "matcher" (g.withContext (reduceMatcher? (mkAppN x.getAppFn args))) then
        return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq (setProg ty x'))
  -- the read set first: a read `ρ[i]?` of a literal environment, decided without the language's
  -- whole set and its simprocs over every value of the environment
  let (r0, _) ← cfg.tm "simp:read" (g.withContext do simp x cfg.readCtx)
  if r0.expr != x then
    return ← walk cfg (← cfg.tm "rewrite" (rewriteProg g ty x r0))
  let (r, _) ← cfg.tm "simp:match" (g.withContext do simp x cfg.ctx (simprocs := cfg.simprocs))
  if r.expr != x then
    return ← walk cfg (← cfg.tm "rewrite" (rewriteProg g ty x r))
  let orig ← g.withContext getLCtx
  setGoals [g]
  cfg.tm "split" (evalTactic (← `(tactic| split)))
  let mut out := []
  for b in ← getGoals do
    let some b ← cfg.tm "simp:hyps" (simpNew cfg orig b) | continue
    out := out ++ (← walk cfg b)
  return out

/-- **A step through the first specification that matches it**: the discrimination tree's
candidates, those given to the walk first, in their order, then each table by rank in the tree's
order; each opened and its program unified with the step at reducible transparency; the first that
unifies, applies, fits the body's state and has no closed side condition decided false
(`closedFalse`) is applied backward (`bw_triple`). Its arguments that the unification left (its
binders, and the holes of a specification given to the walk) are side goals when they are
propositions; any other left open is an error. Each candidate skipped is recorded with the reason
(`Config.skips`), for the "no spec" error. -/
partial def useSpec (cfg : Config) (g : MVarId) (x : Expr) (tr : TransparencyMode := .reducible) :
    TacticM (Option (List MVarId)) :=
  g.withContext do
  let cands ← cfg.tm "lookup" (cfg.tree.getMatch x)
  -- the specifications given to the walk first, in their order, then `@[bwalk_spec]`, then
  -- `@[lspec_pres]`, each in the tree's order (a more general key first)
  let rank : Src → Nat := fun | .loc _ => 0 | .tbl _ p => p
  let locs := (cands.filterMap fun | .loc i => some i | _ => none).qsort (· < ·)
  let cands := locs.map Src.loc ++ (cands.filter (rank · == 1)) ++ (cands.filter (rank · == 2))
  let name : Src → MessageData := fun
    | .loc i => m!"specification {i + 1}"
    | .tbl n _ => m!"{n}"
  let skip (c : Src) (why : String) : BaseIO Unit := cfg.skips.modify (·.push m!"{name c}: {why}")
  for c in cands do
    let s ← saveState
    let (pf, holes, mvs, bis, body) ← cfg.tm "spec:open" do
      let (pf, holes) ← match c with
        | .loc i => do
          let (hs, _, p) ← openAbstractMVarsResult cfg.locals[i]!
          pure (p, hs)
        | .tbl n _ => do pure (← mkConstWithFreshMVarLevels n, #[])
      let (mvs, bis, body) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType pf))
      pure (pf, holes, mvs, bis, (← whnfR body).consumeMData)
    let some x' := tripleProg? body | s.restore; skip c "not a plain triple"; continue
    unless ← cfg.tm "spec:match" (withTransparency tr (isDefEq x' x)) do
      s.restore; skip c "its program does not unify with the step"; continue
    -- matched above reducible transparency: the goal's program restated as the spec's
    let g ← if tr == .reducible then pure g else do
      let gty := (← instantiateMVars (← g.getType)).headBeta
      g.replaceTargetDefEq (setProg gty (← instantiateMVars x'))
    let some gs ← cfg.tm "spec:apply" (do applyRule g (← mkAppM ``bw_triple #[mkAppN pf mvs]))
      | s.restore; skip c "its postcondition does not unify with the continuation"; continue
    -- its `Body` conjunct against the body's state: a spec whose atoms are not the current ones is
    -- not this step's (the next candidate is tried), and atoms it leaves open come from the state
    unless ← cfg.tm "spec:body" (bodyMatches gs) do
      s.restore; skip c "its `Body` does not fit the body's state"; continue
    let mut side := []
    for h : i in [0:mvs.size] do
      let m := mvs[i].mvarId!
      if ← m.isAssigned then continue
      if bis[i]! == .instImplicit then
        synthInst m
      else if ← isProp (← m.getType) then side := side ++ [m]
      else throwError "bwalk: a specification left an argument undetermined: {← m.getType}"
    -- the holes (`_`) of a specification given to the walk, as its binders
    for hv in holes do
      let m := hv.mvarId!
      if ← m.isAssigned then continue
      let mty ← instantiateMVars (← m.getType)
      if (← isClass? mty).isSome then
        synthInst m
      else if ← isProp mty then side := side ++ [m]
      else throwError "bwalk: {name c} left a hole undetermined: {mty}"
    -- a side condition that is closed and false (an equation between two different constructors):
    -- this specification cannot be the step's, try the next one (a general specification tried
    -- before a specific one whose guard holds)
    if let some bad ← cfg.tm "spec:side" (side.findM? fun m => closedFalse m) then
      let bty ← instantiateMVars (← bad.getType)
      s.restore; skip c s!"a side condition is false: {← ppExpr bty}"; continue
    cfg.steps.modify fun (a, b) => (a, b + 1)
    return some (← walkAll cfg (gs ++ side))
  return none

/-- An assertion goal. -/
partial def post (cfg : Config) (g : MVarId) (ty : Expr) : TacticM (List MVarId) := do
  let ty ← cfg.tm "whnfR" (g.withContext (whnfR ty))
  if (wpParts? ty).isSome then return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq ty)
  let f := ty.getAppFn
  if f.isConstOf ``Lean.Order.meet then
    return ← walkAll cfg (← cfg.tm "rule" <| applyConst g ``bw_meet)
  if f.isConstOf ``Lean.Order.CompleteLattice.ofProp then
    return ← walkAll cfg (← cfg.tm "rule" <| applyConst g ``bw_ofProp)
  if ty.isForall then
    let (_, g') ← cfg.tm "intro" g.intros
    return ← walk cfg g'
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if ty.isAppOf ``FVM.Memory.Body then
    if ← cfg.tm "close:body" (closeBody g) then return [] else return [g]
  if let some c := f.constName? then
    if cfg.unfold.contains c then
      if let some ty' ← cfg.tm "unfold" (g.withContext (unfoldHead? ty)) then
        return ← walk cfg (← cfg.tm "change" <| g.replaceTargetDefEq ty')
  if ← cfg.tm "close:leaf" (closeLeaf g) then return []
  return [g]

end

/-- **A block from its cut entry** (`bw_pre_ex`, `bw_pre_and`, `bw_pre_ex_and`, `bw_pre_and_r`): a
plain triple whose precondition is a cut map's entry at a block, `C (l, ρ)`
(`cutBody L F Φ As R (l, ρ)`, or any cut map whose last argument is the block's label and
arguments), is opened until the precondition is the body's state. The entry is reduced (`whnfD` at each state) to its existentials
and conjuncts; each existential becomes a variable named after its binder; each conjunct free of
the state a hypothesis (an inaccessible name, which a block's proof names by `rename_i`), a
conjunct `∃ b, A b` its variable and its fact; an equation of a variable of the arguments `ρ` or of
the entry's own existentials is substituted, that variable eliminated (`ρ` against its literal
form, so that the walk meets literal arguments); any other equation stays a hypothesis. Any other
triple is returned as it is. A language's tactic opens the entry before it elaborates the
specifications given to the walk, so that they can name the entry's variables (`start` opens it
again, which does nothing). -/
partial def openEntry (g : MVarId) (vars : Array FVarId := #[]) : MetaM MVarId := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOf ``Std.WP.Triple && ty.getAppNumArgs ≥ 5 do return g
  let k := ty.getAppNumArgs - 3
  let pre := (ty.getArg! k).headBeta
  -- the entry at a block `(l, ρ)`: each state's assertion reduced
  if !pre.isLambda && pre.isApp && pre.appArg!.isAppOfArity ``Prod.mk 4 then
    let vars := (collectFVars {} (← instantiateMVars pre.appArg!)).fvarIds
    let p ← forallTelescopeReducing (← inferType pre) fun xs _ => do
      mkLambdaFVars xs (← whnfD (mkAppN pre xs))
    return ← openEntry (← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! k p))) vars
  let .lam _ _ (.lam _ _ (.lam _ _ b _) _) _ := pre | return g
  -- a fact: an equation of one of `vars` substituted, that variable eliminated
  let fact (g : MVarId) (h : FVarId) (vars : Array FVarId) : MetaM MVarId := g.withContext do
    let isVar (e : Expr) : Bool := e.isFVar && vars.contains e.fvarId!
    if let some (_, a, c) := (← instantiateMVars (← h.getType)).consumeMData.eq? then
      if isVar a then
        if let some (_, g') ← substCore? g h (symm := false) then return g'
      if isVar c then
        if let some (_, g') ← substCore? g h (symm := true) then return g'
    return g
  if b.isAppOfArity ``Exists 2 then
    let .lam n .. := b.appArg! | return g
    let [g'] ← applyConst g ``bw_pre_ex | return g
    let (v, g') ← g'.intro n
    return ← openEntry g' (vars.push v)
  if b.isAppOfArity ``And 2 then
    let l := b.appFn!.appArg!
    if !l.hasLooseBVars && l.isAppOfArity ``Exists 2 then
      let .lam n .. := l.appArg! | return g
      let [g'] ← applyConst g ``bw_pre_ex_and | return g
      let (v, g') ← g'.intro n
      let (h, g') ← g'.intro1
      return ← openEntry (← fact g' h (vars.push v)) (vars.push v)
    let rule ← if !l.hasLooseBVars then pure ``bw_pre_and
      else if !b.appArg!.hasLooseBVars then pure ``bw_pre_and_r
      else return g
    let [g'] ← applyConst g rule | return g
    let (h, g') ← g'.intro1
    return ← openEntry (← fact g' h vars) vars
  return g

/-- **The body walk of the main goal**: a block stated from its cut entry opened (`openEntry`), the
triple opened (`bw_start`), the precondition introduced and beta-reduced, the walk, the VCs tagged
`vc1`, `vc2`, …. -/
def start (cfg : Config) (g : MVarId) : TacticM (List MVarId) := do
  let g ← cfg.tm "entry" (openEntry g)
  let g ← g.replaceTargetDefEq (← whnfR (← instantiateMVars (← g.getType)))
  let [g] ← applyConst g ``bw_start | throwError "bwalk: not a plain triple"
  let (fvs, g) ← g.introN 4
  let g ← g.withContext do
    let h := fvs[3]!
    g.replaceLocalDeclDefEq h (← whnfR (← h.getType))
  let gs ← cfg.tm "total" (walk cfg g)
  let mut k := 0
  for v in gs do
    k := k + 1
    v.setTag (Name.mkSimple s!"vc{k}")
  return gs

/-- The specifications given to the walk, each elaborated once with its metavariables
abstracted. -/
def elabSpecs (stxs : Array Syntax) : TacticM (Array AbstractMVarsResult) :=
  withMainContext do
    let mut out := #[]
    for h : i in [0:stxs.size] do
      let s := stxs[i]
      -- a spec that does not elaborate stops the walk, naming it (no error recovery to `sorry`)
      let e ← try
          (Term.withoutErrToSorry do
            let e ← Term.elabTerm s none
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e : TermElabM Expr)
        catch ex =>
          throwErrorAt s "bwalk: specification {i + 1} `{s}` does not elaborate: {ex.toMessageData}"
      if e.hasSorry then
        throwErrorAt s "bwalk: specification {i + 1} `{s}` elaborates to a term with `sorry`"
      out := out.push (← abstractMVars e)
    return out

/-- The facts given to the literal set; one that does not elaborate, or holds a `sorry`, stops the
walk, naming it. -/
def elabFacts (stxs : Array Syntax) : TacticM (Array Expr) :=
  withMainContext do
    let mut out := #[]
    for h : i in [0:stxs.size] do
      let s := stxs[i]
      let e ← try
          (Term.withoutErrToSorry do
            let e ← Term.elabTerm s none
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars e : TermElabM Expr)
        catch ex =>
          throwErrorAt s "bwalk: fact {i + 1} `{s}` does not elaborate: {ex.toMessageData}"
      if e.hasSorry then
        throwErrorAt s "bwalk: fact {i + 1} `{s}` elaborates to a term with `sorry`"
      out := out.push e
    return out

end FVM.Memory.BodyWalk
