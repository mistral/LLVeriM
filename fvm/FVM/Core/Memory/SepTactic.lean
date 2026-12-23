import Lean
import FVM.Core.Memory.Sep

/-!
# Separation tactics

The separating conjunction is associative and commutative with unit `emp`
(`FVM/Core/Memory/Sep.lean`), so a proof that one conjunction of resources gives another is
bookkeeping: put the shared atoms in the same order, cancel them, and prove what is left. These
tactics do that bookkeeping, so that a client proves only what is left (docs: memory layer,
"Separation tactics").

* `sep_frame h` closes the goal `Q r` from `h : P r`, where `P` and `Q` are separating
  conjunctions of atoms. It cancels every atom of `Q` against an atom of `P`: one that is
  definitionally equal (which may instantiate metavariables of `Q`, as the witness of an
  existential); then it tries the given lemmas (`sep_frame h using l₁, …`): an entailment
  `∀ …, ∀ r, (A₁ ∗ … ∗ Aₖ) r → (B₁ ∗ … ∗ Bₗ) r` turns atoms of `P` into atoms of `Q`, an equation
  `∀ …, A = B` one atom into another either way, the lemma's hypotheses found in the context.
  An atom of `Q` that is a metavariable (an assertion that a triple leaves open) receives the
  atoms of `P` left over (an atom that mentions variables the metavariable cannot see is first
  unfolded one step). What remains is the goal `∀ r, P' r → Q' r` between the leftovers, closed
  when they agree, and returned otherwise.
* `sep_norm` (at a hypothesis or the goal) puts every separating conjunction into a normal form:
  `emp` dropped, a pure fact beside a resource (`fun r => φ ∧ A r`) hoisted out as a conjunct, an
  existential beside a resource hoisted to the front, a disjunction beside a resource distributed
  over the separating conjunction, nested conjunctions to the right.
* `sep_elim` takes the hypotheses apart: conjunctions, existentials and disjunctions split (a
  disjunction into one goal per case), `False` closes the goal, a fact beside a resource that does
  not depend on it (`fun _ => φ`) is extracted, and equations with a variable side are
  substituted.
* `sep_entail` proves an entailment `∀ x₁ … xₙ r, A … r → B … r` between assertions (the obligation
  a consequence rule leaves): it introduces, normalises both sides, eliminates the hypothesis, and
  then on the goal: splits conjunctions, opens existentials as metavariables, tries each disjunct,
  cancels separating conjunctions against the hypothesis (`sep_frame`), and leaves pure goals to
  `assumption`, `rfl`, `simp_all`, `omega` and `grind`, the last within a heartbeat budget
  (`sep_entail.grindHeartbeats`, in thousands): a leaf it has not proved by then is left, since a
  failing `grind` is what the leaves left to a caller cost most. A solver's failure, the recursion
  depth included, stays its own: the next solver runs, and only the declaration's heartbeat limit
  ends the entailment (`ownFailure`). The witnesses of the existentials are fixed by the resources
  cancelled, then by the disjunctions, then by the equations, before any other pure goal: a witness
  that an equation leaves open (its value not computed yet) is not fixed by a fact it happens to
  fit, and the goals left that mention it are returned as one existential, beside what was proved.
  `sep_entail [d₁, …] using l₁, …` also unfolds the definitions `dᵢ` (a theorem or a local fact `dᵢ`
  is a rewrite rule); the lemmas `lⱼ` serve `sep_frame`, close a leftover entailment (`apply`,
  premises by assumption) and close pure goals.

The tactics see an atom as opaque: an assertion defined as a separating conjunction is unfolded only
when it is reducible or passed to `sep_entail`.
-/

namespace FVM.Memory.SepTactic

open Lean Meta Elab Tactic
open MProp

section Lemmas

variable {Blk Loc Cell Info : Type} {A A' B B' P Q : MProp Blk Loc Cell Info}
  {r : Res Blk Loc Cell Info}

/-- Transport along an equation of assertions (an `ac_rfl` rearrangement). -/
theorem of_eq (e : P = Q) (h : P r) : Q r := e ▸ h

/-- Entailment between separating conjunctions, side by side. -/
theorem cancel (hA : ∀ r, A r → A' r) (hB : ∀ r, B r → B' r) : ∀ r, (A ∗ B) r → (A' ∗ B') r :=
  fun _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, hA a ha, hB b hb⟩

/-- An equation between assertions, as an entailment. -/
theorem ent_of_eq (e : A = B) : ∀ r, A r → B r := fun _ h => e ▸ h

/-- An equation between assertions, as an entailment the other way. -/
theorem ent_of_eq_symm (e : A = B) : ∀ r, B r → A r := fun _ h => e ▸ h

/-- Entailment of an assertion by itself. -/
theorem refl (P : MProp Blk Loc Cell Info) : ∀ r, P r → P r := fun _ h => h

/-- A pure fact on the left side of a separating conjunction comes out. -/
theorem pure_sep {φ : Prop} : ((fun r => φ ∧ A r) ∗ B) r ↔ φ ∧ (A ∗ B) r :=
  ⟨fun ⟨a, b, hj, ⟨hφ, ha⟩, hb⟩ => ⟨hφ, a, b, hj, ha, hb⟩,
    fun ⟨hφ, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨hφ, ha⟩, hb⟩⟩

/-- A pure fact on the right side of a separating conjunction comes out. -/
theorem sep_pure {φ : Prop} : (A ∗ fun r => φ ∧ B r) r ↔ φ ∧ (A ∗ B) r :=
  ⟨fun ⟨a, b, hj, ha, ⟨hφ, hb⟩⟩ => ⟨hφ, a, b, hj, ha, hb⟩,
    fun ⟨hφ, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, ⟨hφ, hb⟩⟩⟩

/-- A pure fact after a resource, on the left side, comes out. -/
theorem pure_sep' {φ : Prop} : ((fun r => A r ∧ φ) ∗ B) r ↔ φ ∧ (A ∗ B) r :=
  ⟨fun ⟨a, b, hj, ⟨ha, hφ⟩, hb⟩ => ⟨hφ, a, b, hj, ha, hb⟩,
    fun ⟨hφ, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨ha, hφ⟩, hb⟩⟩

/-- A pure fact after a resource, on the right side, comes out. -/
theorem sep_pure' {φ : Prop} : (A ∗ fun r => B r ∧ φ) r ↔ φ ∧ (A ∗ B) r :=
  ⟨fun ⟨a, b, hj, ha, ⟨hb, hφ⟩⟩ => ⟨hφ, a, b, hj, ha, hb⟩,
    fun ⟨hφ, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, ⟨hb, hφ⟩⟩⟩

/-- An existential on the left side of a separating conjunction comes out. -/
theorem exists_sep {Y : Sort _} {A : Y → MProp Blk Loc Cell Info} :
    ((fun r => ∃ y, A y r) ∗ B) r ↔ ∃ y, (A y ∗ B) r :=
  ⟨fun ⟨a, b, hj, ⟨y, ha⟩, hb⟩ => ⟨y, a, b, hj, ha, hb⟩,
    fun ⟨y, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨y, ha⟩, hb⟩⟩

/-- An existential on the right side of a separating conjunction comes out. -/
theorem sep_exists {Y : Sort _} {B : Y → MProp Blk Loc Cell Info} :
    (A ∗ fun r => ∃ y, B y r) r ↔ ∃ y, (A ∗ B y) r :=
  ⟨fun ⟨a, b, hj, ha, ⟨y, hb⟩⟩ => ⟨y, a, b, hj, ha, hb⟩,
    fun ⟨y, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, ⟨y, hb⟩⟩⟩

/-- A disjunction on the left side of a separating conjunction distributes. -/
theorem or_sep {A₁ A₂ : MProp Blk Loc Cell Info} :
    ((fun r => A₁ r ∨ A₂ r) ∗ B) r ↔ (A₁ ∗ B) r ∨ (A₂ ∗ B) r :=
  ⟨fun ⟨a, b, hj, ha, hb⟩ =>
    ha.elim (fun h => .inl ⟨a, b, hj, h, hb⟩) (fun h => .inr ⟨a, b, hj, h, hb⟩),
    fun h => h.elim (fun ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, .inl ha, hb⟩)
      (fun ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, .inr ha, hb⟩)⟩

/-- A disjunction on the right side of a separating conjunction distributes. -/
theorem sep_or {B₁ B₂ : MProp Blk Loc Cell Info} :
    (A ∗ fun r => B₁ r ∨ B₂ r) r ↔ (A ∗ B₁) r ∨ (A ∗ B₂) r :=
  ⟨fun ⟨a, b, hj, ha, hb⟩ =>
    hb.elim (fun h => .inl ⟨a, b, hj, ha, h⟩) (fun h => .inr ⟨a, b, hj, ha, h⟩),
    fun h => h.elim (fun ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, .inl hb⟩)
      (fun ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, .inr hb⟩)⟩

/-- A fact that does not depend on the resource, beside a resource, holds. -/
theorem const_of_sep_r {φ : Prop} (h : (A ∗ fun _ => φ) r) : φ :=
  let ⟨_, _, _, _, hb⟩ := h; hb

/-- A fact that does not depend on the resource, beside a resource, holds. -/
theorem const_of_sep_l {φ : Prop} (h : ((fun _ => φ) ∗ B) r) : φ :=
  let ⟨_, _, _, ha, _⟩ := h; ha

/-- `emp` is the separating conjunction's unit, for `ac_rfl` (which then drops it). -/
instance instLawfulIdentitySep :
    Std.LawfulIdentity (α := MProp Blk Loc Cell Info) MProp.sep emp where
  left_id := emp_sep
  right_id := MProp.sep_emp

end Lemmas

/-! ## Atoms -/

/-- Whether `e` is a separating conjunction `A ∗ B`, unapplied (`MProp.sep` with its six
arguments): where `atoms` splits. -/
def isSep (e : Expr) : Bool := e.isAppOfArity ``MProp.sep 6

/-- Whether `e` is `emp`, unapplied (`MProp.emp` with its four arguments): the atom that `atoms`
drops. -/
def isEmp (e : Expr) : Bool := e.isAppOfArity ``MProp.emp 4

/-- The atoms of a separating conjunction, left to right, `emp` dropped. A reducible definition is
unfolded when it unfolds to a separating conjunction or to `emp`. -/
partial def atoms (e : Expr) : MetaM (Array Expr) := do
  let e := (← instantiateMVars e).cleanupAnnotations.headBeta
  if isSep e then return (← atoms (e.getArg! 4)) ++ (← atoms (e.getArg! 5))
  if isEmp e then return #[]
  let e' ← whnfR e
  if isSep e' || isEmp e' then atoms e' else return #[e]

/-- `e` with every reducible definition that unfolds to a separating conjunction or to `emp`
unfolded, its tree otherwise kept: definitionally equal to `e`, with the atoms of `atoms` as
leaves (and `emp`), so that `ac_rfl` sees the same atoms. -/
partial def unfoldSep (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).cleanupAnnotations.headBeta
  if isSep e then
    return mkAppN e.getAppFn (e.getAppArgs.set! 4 (← unfoldSep (e.getArg! 4))
      |>.set! 5 (← unfoldSep (e.getArg! 5)))
  if isEmp e then return e
  let e' ← whnfR e
  if isSep e' || isEmp e' then unfoldSep e' else return e

/-- The right-nested separating conjunction of `es`, `emp` when empty. -/
def mkSep (emp : Expr) : List Expr → MetaM Expr
  | [] => return emp
  | [a] => return a
  | a :: as => do mkAppM ``MProp.sep #[a, ← mkSep emp as]

/-- Whether `e` is a metavariable, possibly applied: an assertion that a triple leaves open. -/
def isFrameVar (e : Expr) : MetaM Bool := do
  return (← instantiateMVars e).getAppFn.isMVar

/-- Proves `lhs = rhs` by `ac_rfl`, or by `rfl` when both are syntactically equal, in `MetaM`
(through `AC.rewriteUnnormalized`): for the lemmas that `tryLemma` applies, outside a tactic. -/
def acEqM (lhs rhs : Expr) : MetaM Expr := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then return ← mkEqRefl lhs
  let g ← mkFreshExprMVar (← mkEq lhs rhs)
  let r ← Lean.Meta.AC.rewriteUnnormalized g.mvarId!
  r.refl
  instantiateMVars g

/-- Proves `lhs = rhs` by `ac_rfl`, or by `rfl` when both are syntactically equal, by running the
`ac_rfl` tactic in `TacticM`: for the rearrangements of the whole hypothesis and goal in
`frameCore`. -/
def acEq (lhs rhs : Expr) : TacticM Expr := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then return ← mkEqRefl lhs
  let g ← mkFreshExprMVar (← mkEq lhs rhs)
  let gs ← Tactic.run g.mvarId! (evalTactic (← `(tactic| ac_rfl)))
  unless gs.isEmpty do throwError "sep_frame: ac_rfl left goals for{indentExpr (← mkEq lhs rhs)}"
  instantiateMVars g

/-- One slot of a cancellation: an atom of the hypothesis, an atom of the goal, and an entailment
between them. -/
structure Slot where
  /-- The hypothesis's side. -/
  p : Expr
  /-- The goal's side. -/
  q : Expr
  /-- A proof of `∀ r, p r → q r`. -/
  pf : Expr

/-- The entailment `∀ r, p r → q r`. -/
def entailType (p q : Expr) : MetaM Expr := do
  let ty ← inferType p
  let ty ← whnfR ty
  let .forallE _ resTy _ _ := ty | throwError "sep_frame: not an assertion{indentExpr p}"
  withLocalDeclD `r resTy fun r => do
    mkForallFVars #[r] (← mkArrow (mkApp p r).headBeta (mkApp q r).headBeta)

/-- A lemma given to the tactics: its metavariables abstracted, so that each use instantiates
them afresh. -/
abbrev Lemma := AbstractMVarsResult

/-- Elaborates the lemmas given to a tactic. -/
def elabLemmas (ts : Array Syntax) : TacticM (Array Lemma) :=
  ts.mapM fun t => do abstractMVars (← instantiateMVars (← elabTerm t none))

/-- Discharges the hypotheses of a lemma left open after unification, from the context. -/
def dischargeHyps (xs : Array Expr) : MetaM Bool := do
  for x in xs do
    let x ← instantiateMVars x
    unless x.isMVar do continue
    if ← isProp (← inferType x) then
      unless ← x.mvarId!.assumptionCore do return false
  return true

/-- The entailment `∀ r, (p₁ ∗ … ∗ pₖ) r → (x₁ ∗ … ∗ xₖ) r` between atoms that are
definitionally equal pairwise, right-nested. -/
def chainRefl (emp : Expr) : List (Expr × Expr) → MetaM Expr
  | [] => mkAppM ``refl #[emp]
  | [(p, _)] => mkAppM ``refl #[p]
  | (p, _) :: rest => do mkAppM ``cancel #[← mkAppM ``refl #[p], ← chainRefl emp rest]

/-- Matches each of `xs` against a distinct entry of `avail` (index, atom), greedily, by
definitional equality; the chosen entries in the order of `xs`. -/
def matchAtoms (xs : Array Expr) (avail : Array (Nat × Expr)) :
    MetaM (Option (List (Nat × Expr × Expr))) := do
  let mut chosen : List (Nat × Expr × Expr) := []
  for x in xs do
    let mut found := false
    for (i, p) in avail do
      if chosen.any (·.1 == i) then continue
      let s ← saveState
      if ← isDefEq x p then
        chosen := chosen ++ [(i, p, x)]
        found := true
        break
      s.restore
    unless found do return none
  return some chosen

/-- What a lemma covers: the atoms of the hypothesis and of the goal it uses (by index), their
separating conjunctions, and the entailment between them. -/
structure LemmaUse where
  /-- The hypothesis's atoms used. -/
  ps : List Nat
  /-- The goal's atoms covered. -/
  qs : List Nat
  /-- The separating conjunction of the hypothesis's atoms. -/
  pS : Expr
  /-- The separating conjunction of the goal's atoms. -/
  qS : Expr
  /-- A proof of `∀ r, pS r → qS r`. -/
  pf : Expr

/-- Tries `lem` to turn atoms of the hypothesis (`availP`, with their indices) into atoms of the
goal (`availQ`): an equation `∀ …, A = B` used either way, one atom for one; or an entailment
`∀ …, ∀ r, (A₁ ∗ … ∗ Aₖ) r → (B₁ ∗ … ∗ Bₗ) r`, the conclusion's atoms matched first (which fixes
the lemma's parameters), then the premise's. Hypotheses of the lemma left open are found in the
context. -/
def tryLemma (lemma : Lemma) (emp : Expr) (availP availQ : Array (Nat × Expr)) :
    MetaM (Option LemmaUse) := do
  let s ← saveState
  let (_, _, lem) ← openAbstractMVarsResult lemma
  let (xs, _, body) ← forallMetaTelescopeReducing (← inferType lem)
  if body.isAppOfArity ``Eq 3 then
    let e := mkAppN lem xs
    for (j, qa) in availQ do
      for (i, pa) in availP do
        for (a, b, rule) in [(body.getArg! 1, body.getArg! 2, ``ent_of_eq),
            (body.getArg! 2, body.getArg! 1, ``ent_of_eq_symm)] do
          let s' ← saveState
          if (← isDefEq b qa) && (← isDefEq a pa) && (← dischargeHyps xs) then
            return some ⟨[i], [j], pa, qa, ← instantiateMVars (← mkAppM rule #[e])⟩
          s'.restore
    s.restore
    return none
  -- the last two binders are the resource and the hypothesis
  if xs.size < 2 then
    s.restore
    return none
  let r := xs[xs.size - 2]!
  let pre := xs.extract 0 (xs.size - 2)
  let .app B _ := body.cleanupAnnotations.headBeta | s.restore; return none
  let some cq ← matchAtoms (← atoms B) availQ | s.restore; return none
  let hTy := (← instantiateMVars (← inferType xs[xs.size - 1]!)).cleanupAnnotations.headBeta
  let .app X _ := hTy | s.restore; return none
  let some cp ← matchAtoms (← atoms X) availP | s.restore; return none
  unless ← dischargeHyps pre do
    s.restore
    return none
  let pS ← mkSep emp (cp.map (·.2.1))
  let qS ← mkSep emp (cq.map (·.2.1))
  -- `pS r` to the premise, through the lemma, the conclusion to `qS r`
  let eX ← acEqM (← mkSep emp (cp.map (·.2.2))) (← unfoldSep X)
  let eB ← acEqM (← unfoldSep (← instantiateMVars B)) (← mkSep emp (cq.map (·.2.2)))
  let chP ← chainRefl emp (cp.map (·.2))
  let chQ ← chainRefl emp (cq.map fun (_, q, b) => (b, q))
  let rTy ← instantiateMVars (← inferType r)
  let pf ← withLocalDeclD `r rTy fun r' => do
    withLocalDeclD `h (mkApp pS r').headBeta fun h => do
      let hx ← mkAppM ``of_eq #[eX, mkApp2 chP r' h]
      let hb ← mkAppM ``of_eq #[eB, mkApp2 (mkAppN lem pre) r' hx]
      mkLambdaFVars #[r', h] (← instantiateMVars (mkApp2 chQ r' hb))
  return some ⟨cp.map (·.1), cq.map (·.1), pS, qS, pf⟩

/-- **The frame step.** From `h : P r`, proves the goal `Q r` (see the module doc); returns the
leftover entailment goals. -/
def frameCore (g : MVarId) (h : Expr) (lemmas : Array Lemma) : TacticM (List MVarId) :=
  g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  let .app Q r := tgt | throwError "sep_frame: the goal is not an assertion applied to a resource"
  let hTy := (← instantiateMVars (← inferType h)).cleanupAnnotations.headBeta
  let .app P r' := hTy | throwError "sep_frame: the hypothesis is not an assertion applied"
  unless ← isDefEq r r' do throwError "sep_frame: the hypothesis is about another resource"
  let resTy ← whnfR (← inferType r)
  let emp ← mkAppOptM ``MProp.emp (resTy.getAppArgs.map some)
  let pa ← atoms P
  let qa ← atoms Q
  let mut used := Array.replicate pa.size false
  let mut done := Array.replicate qa.size false
  let mut slots : Array (Option Slot) := Array.replicate qa.size none
  -- pass 0: syntactic equality; 1: reducible; 2: default. An atom of `Q` whose head is a
  -- metavariable waits: it may be assigned by another match, or be an open assertion.
  for pass in [0:3] do
    for j in [:qa.size] do
      if done[j]! then continue
      let q ← instantiateMVars qa[j]!
      if q.getAppFn.isMVar then continue
      for i in [:pa.size] do
        if used[i]! then continue
        let p ← instantiateMVars pa[i]!
        let found ← match pass with
          | 0 => pure (p == q)
          | 1 => withReducible (isDefEq p q)
          | _ => pure !p.getAppFn.isMVar <&&> isDefEq p q
        if found then
          used := used.set! i true
          done := done.set! j true
          slots := slots.set! j (some ⟨p, q, ← mkAppM ``refl #[p]⟩)
          break
  -- pass 3: lemmas, whose premise and conclusion may take several atoms
  for j in [:qa.size] do
    if done[j]! then continue
    let q ← instantiateMVars qa[j]!
    if q.getAppFn.isMVar then continue
    let availP := ((List.range pa.size).filter (fun i => !used[i]!)).toArray.map
      fun i => (i, pa[i]!)
    let others := (List.range qa.size).filter fun j' => j' != j && !done[j']!
    let availQ := #[(j, q)] ++ others.toArray.map fun j' => (j', qa[j']!)
    for lem in lemmas do
      if let some u ← tryLemma lem emp availP availQ then
        unless u.qs.contains j do continue
        for i in u.ps do used := used.set! i true
        for j' in u.qs do done := done.set! j' true
        slots := slots.set! j (some ⟨u.pS, u.qS, u.pf⟩)
        break
  let mut frames : Array Nat := #[]
  for j in [:qa.size] do
    if !done[j]! && (← isFrameVar qa[j]!) then frames := frames.push j
  let restP := (List.range pa.size).filter (fun i => !used[i]!) |>.map (pa[·]!)
  let restQ := (List.range qa.size).filter (fun j => !done[j]! && !frames.contains j)
    |>.map (qa[·]!)
  -- an open assertion takes the leftover atoms
  let mut goals : List MVarId := []
  let mut lastSlot : Option Slot := none
  match frames.toList with
  | [j] =>
    let pRest ← mkSep emp restP
    if restQ.isEmpty then
      -- an atom that mentions variables the open assertion cannot see is unfolded one step (an
      -- argument its definition ignores, such as the state of a shared resource that does not
      -- read it)
      let lctx := (← (← instantiateMVars qa[j]!).getAppFn.mvarId!.getDecl).lctx
      let restP' ← restP.mapM fun a => do
        if a.hasAnyFVar (fun fv => !lctx.contains fv) then
          if let some a' ← unfoldDefinition? a then return (← whnfCore a')
        return a
      let pRest' ← mkSep emp restP'
      unless ← isDefEq qa[j]! pRest' do throwError "sep_frame: cannot assign the frame"
      lastSlot := some ⟨pRest, pRest', ← mkAppM ``refl #[pRest]⟩
    else
      throwError
        "sep_frame: goal atoms left over beside an open frame:{indentD (toMessageData restQ)}"
  | [] =>
    if !(restP.isEmpty && restQ.isEmpty) then
      let pRest ← mkSep emp restP
      let qRest ← mkSep emp restQ
      let ety ← entailType pRest qRest
      let s ← saveState
      if ← isDefEq pRest qRest then
        lastSlot := some ⟨pRest, qRest, ← mkAppM ``refl #[pRest]⟩
      else
        s.restore
        -- tagged under the goal's own tag, so that a caller that tagged it (`lvcgen`'s `endTag`)
        -- still reads where the open assertion comes from
        let m ← mkFreshExprSyntheticOpaqueMVar ety (tag := (← g.getTag) ++ `frame)
        goals := [m.mvarId!]
        lastSlot := some ⟨pRest, qRest, m⟩
  | _ => throwError "sep_frame: more than one open frame"
  let mut ss : Array Slot := #[]
  for j in [:qa.size] do
    if let some s := slots[j]! then ss := ss.push s
  if let some s := lastSlot then ss := ss.push s
  -- the entailment, slot by slot
  let ent ← (do
    match ss.toList.reverse with
    | [] => mkAppM ``refl #[emp]
    | last :: rest => rest.foldlM (fun acc s => mkAppM ``cancel #[s.pf, acc]) last.pf)
  let P' ← mkSep emp (ss.toList.map (·.p))
  let Q' ← mkSep emp (ss.toList.map (·.q))
  let eP ← acEq (← unfoldSep P) P'
  let eQ ← acEq Q' (← unfoldSep Q)
  let pf ← mkAppM ``of_eq #[eQ, mkApp2 ent r (← mkAppM ``of_eq #[eP, h])]
  g.assign pf
  return goals

/-- The hypotheses `h : P r` about the goal's resource, most recent first. -/
def resHyps (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
  let .app _ r := tgt | return #[]
  let mut out := #[]
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations.headBeta
    if let .app _ r' := ty then
      if r' == r && !(ty.isAppOf ``And) && !(ty.isAppOf ``Exists) then out := out.push d.toExpr
  return out

/-- `sep_frame` with a hypothesis, or the first hypothesis about the goal's resource that works. -/
def frameAuto (g : MVarId) (h? : Option Expr) (lemmas : Array Lemma) : TacticM (List MVarId) := do
  match h? with
  | some h => frameCore g h lemmas
  | none =>
    for h in ← resHyps g do
      let s ← saveState
      try return ← frameCore g h lemmas
      catch _ => s.restore
    throwError "sep_frame: no hypothesis frames the goal"

/-- The items of an optional `[…]` or `using …` list. -/
def optSepArgs (s : Syntax) : Array Syntax :=
  if s.getNumArgs ≥ 2 then s[1].getSepArgs else #[]

/-- `sep_frame`, `sep_frame h`, `sep_frame h using l₁, …`, `sep_frame using l₁, …`: closes `Q r`
from a hypothesis `P r` by cancelling atoms; see the module doc. -/
syntax (name := sepFrame) "sep_frame" (ppSpace colGt term:max)? (" using " term,+)? : tactic

/-- The elaborator of `sep_frame`. -/
@[tactic sepFrame] def evalSepFrame : Tactic := fun stx => withMainContext do
  let h? ← stx[1].getOptional?.mapM fun t => elabTerm t none
  let lemmas ← elabLemmas (optSepArgs stx[2])
  let g ← getMainGoal
  let gs ← frameAuto g h? lemmas
  replaceMainGoal gs

/-! ## Normalising, eliminating, entailing -/

/-- `sep_norm [d₁, …] at loc`: the normal form of the module doc, the definitions `dᵢ` unfolded
first. Never fails. -/
syntax (name := sepNorm) "sep_norm" (" [" term,* "]")? (Lean.Parser.Tactic.location)? : tactic

/-- The rules of the normal form. -/
def normLemmas : Array Name :=
  #[``pure_sep, ``sep_pure, ``pure_sep', ``sep_pure', ``exists_sep, ``sep_exists, ``or_sep,
    ``sep_or, ``MProp.emp_sep, ``MProp.sep_emp, ``MProp.sep_assoc, ``and_assoc, ``and_true,
    ``true_and, ``exists_prop, ``exists_and_left, ``exists_and_right, ``not_true_eq_false,
    ``not_false_eq_true]

/-- The `simp only` call of `sep_norm`, with the terms `args` first. -/
def normSyntax (args : Array Term) (loc : Option (TSyntax ``Lean.Parser.Tactic.location)) :
    MacroM (TSyntax `tactic) := do
  let ts := args ++ normLemmas.map fun n => (mkCIdent n : Term)
  let ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
    ts.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  let ls : Array (TSyntax [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
    ``Lean.Parser.Tactic.simpLemma]) := ls.map (⟨·.raw⟩)
  `(tactic| simp -failIfUnchanged only [$ls,*] $[$loc]?)

macro_rules
  | `(tactic| sep_norm $[[$args,*]]? $[$loc]?) =>
    normSyntax ((args.map (·.getElems)).getD #[]) loc

/-- **A failure that stays the solver's own**: any error but the heartbeat limit, the recursion
depth included (which one solver's computation reaches: a `rfl`, an `assumption` or a substitution
that evaluates a large literal). The heartbeat limit is the declaration's budget, spent whichever
solver ran: it is raised again, so that an elaboration over budget stops where it ran out. -/
def ownFailure (e : Exception) : Bool := !e.isMaxHeartbeat

/-- The equations with a variable side, substituted one at a time; an equation whose substitution
fails, at the recursion depth included, stays a hypothesis (`ownFailure`). The hypotheses `isOld`
accepts are skipped (`elimCore`). -/
partial def substEach (g : MVarId) (isOld : FVarId → Bool := fun _ => false) :
    MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail || isOld d.fvarId then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isFVar || b.isFVar do continue
    let s ← saveState
    let r ← tryCatchRuntimeEx (some <$> Lean.Meta.subst g d.fvarId) fun e => do
      unless ownFailure e do throw e
      s.restore; pure none
    if let some g' := r then return ← substEach g' isOld
  return g

/-- `MVarId.substEqs` on the hypotheses `isOld` rejects: `cases` on each of their equations
(a substitution, an injection, a clash of constructors closing the goal), recursively; `none` when
the goal is closed. -/
def substEqsOf (g : MVarId) (isOld : FVarId → Bool) : MetaM (Option MVarId) := do
  let gs ← g.casesRec fun d => do
    if d.isImplementationDetail || isOld d.fvarId then return false
    let ty ← instantiateMVars d.type
    return ty.isEq || ty.isHEq
  match gs with
  | [] => return none
  | [g'] => return some g'
  | _ => throwError "substEqsOf: more than one goal"

/-- `substEqsOf`, which can reach the recursion depth (on an equation whose side is a large
computation such as a literal list's length): then the equations are substituted one at a time
(`substEach`), and such an equation stays a hypothesis. `none` when the goal is closed, the goal
itself on another error; the heartbeat limit is raised again (`ownFailure`). The hypotheses `isOld`
accepts are skipped (`elimCore`). -/
def substEqsSafe (g : MVarId) (isOld : FVarId → Bool := fun _ => false) :
    MetaM (Option MVarId) := do
  let s ← saveState
  tryCatchRuntimeEx (substEqsOf g isOld) fun e => do
    unless ownFailure e do throw e
    s.restore
    if e.isMaxRecDepth then substEach g isOld else pure (some g)

/-- Takes the hypotheses apart: conjunctions, existentials and disjunctions split, `False`
closes, a fact beside a resource that does not depend on it (`fun _ => φ`) is extracted, and
equations with a variable side are substituted (`substEqsSafe`).

**Only the hypotheses `isOld` rejects** are looked at: by default all of them. A walk that takes
apart the hypotheses each step introduces (`lvcgen`, `VCGen.elimStep`) passes those it took apart
before, which are not looked at again: on its own, `elimCore` goes over the whole context at every
call, which a walk with many hypotheses pays at every step. A hypothesis that a substitution
introduces again is new to the next call. -/
def elimCore (g : MVarId) (isOld : FVarId → Bool := fun _ => false) : MetaM (List MVarId) := do
  let gs ← g.casesRec fun d => do
    if d.isImplementationDetail || isOld d.fvarId then return false
    let ty ← instantiateMVars d.type
    return ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Or 2 ||
      ty.isFalse
  let mut out := []
  for g in gs do
    let g ← extractConst g
    if let some g' ← substEqsSafe g isOld then out := out ++ [g']
  return out
where
  /-- Adds `φ` for each hypothesis `(A ∗ fun _ => φ) r` or `((fun _ => φ) ∗ B) r`, of those
  `isOld` rejects. -/
  extractConst (g : MVarId) : MetaM MVarId := g.withContext do
    let mut g := g
    for d in (← getLCtx) do
      if d.isImplementationDetail || isOld d.fvarId then continue
      let ty := (← instantiateMVars d.type).cleanupAnnotations.headBeta
      unless ty.isAppOfArity ``MProp.sep 7 do continue
      for (lem, arg) in [(``const_of_sep_r, ty.getArg! 5), (``const_of_sep_l, ty.getArg! 4)] do
        if let .lam _ _ body _ := arg then
          unless body.hasLooseBVars do
            let pf ← mkAppM lem #[d.toExpr]
            let (_, g') ← (← g.assert `hc body pf).intro1P
            g := g'
    return g

/-- `sep_elim`: see `elimCore`. -/
elab "sep_elim" : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← elimCore g)

/-- The goal is a resource assertion `X r` (with `r` a resource). -/
def isResGoal (ty : Expr) : MetaM Bool := do
  let ty := ty.headBeta
  let .app _ r := ty | return false
  if ty.isAppOf ``And || ty.isAppOf ``Or || ty.isAppOf ``Exists || ty.isAppOf ``Eq then return false
  let rty ← whnfR (← inferType r)
  return rty.isAppOf ``Res

/-- An existential of the goal that `leavesD` opened: the goal, `@Exists.intro α p`, the witness
and the body. Its proof is assigned once the leaves are tried (`closeOpened`). -/
structure Opened where
  /-- the goal `∃ w, p w` -/
  g : MVarId
  /-- `@Exists.intro α p` -/
  intro : Expr
  /-- the witness, a metavariable the leaves may fix -/
  w : MVarId
  /-- the goal `p w` -/
  body : MVarId

/-- Splits the goal into leaves: conjunctions split, existentials opened as metavariables (recorded
in `acc`, their proofs left to the caller), `True` closed, assertions unfolded when reducible. -/
partial def leavesD (acc : IO.Ref (Array Opened)) (g : MVarId) : MetaM (List MVarId) :=
  g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM (leavesD acc)).flatten
  if ty.isAppOfArity ``Exists 2 then
    let p := ty.getArg! 1
    let .lam _ α _ _ := p | return [g]
    let w ← mkFreshExprMVar α
    let body ← mkFreshExprSyntheticOpaqueMVar (p.beta #[w]) (← g.getTag)
    acc.modify (·.push ⟨g, mkApp2 (mkConst ``Exists.intro ty.getAppFn.constLevels!) α p,
      w.mvarId!, body.mvarId!⟩)
    return ← leavesD acc body.mvarId!
  if ty.isTrue then
    g.assign (mkConst ``True.intro)
    return []
  if ty.isForall then
    let (_, g') ← g.intro1P
    return ← leavesD acc g'
  return [g]

/-- Splits the goal into leaves (`leavesD`), the existentials' proofs assigned at once. -/
def leaves (g : MVarId) : MetaM (List MVarId) := do
  let acc ← IO.mkRef #[]
  let ls ← leavesD acc g
  for o in ← acc.get do o.g.assign (mkApp2 o.intro (.mvar o.w) (.mvar o.body))
  return ls

/-- `e` mentions a metavariable satisfying `p` (`e` instantiated). -/
def mentionsMVar (e : Expr) (p : MVarId → Bool) : Bool :=
  e.hasExprMVar && (e.find? fun x => match x with | .mvar m => p m | _ => false).isSome

/-- A proof of conjunct `i` of the `n` right-nested conjuncts that `h` proves. -/
def projConjAt (h : Expr) : Nat → Nat → MetaM Expr
  | 0, 1 => return h
  | 0, _ => mkAppM ``And.left #[h]
  | i + 1, n => do projConjAt (← mkAppM ``And.right #[h]) i (n - 1)

/-- **The existential of what is left about a witness no leaf fixed**: the opened existential `o`
whose witness is still open, and the leaves left `us` that mention it (in the goal's context).
Proves `o`'s goal from a new goal `∃ w, U₁ w ∧ … ∧ Uₖ w` (`Exists.elim`), returned; `none` when
the leaves do not abstract (another context, the witness in another open goal). -/
def reclose (o : Opened) (w : Expr) (us : List MVarId) : MetaM (Option MVarId) := o.g.withContext do
  let lctx ← getLCtx
  for u in us do
    unless (← u.getDecl).lctx.all fun d => lctx.contains d.fvarId do return none
  let wTy ← inferType w
  let tys ← us.mapM fun u => do instantiateMVars (← u.getType)
  let pf0 ← instantiateMVars (mkApp2 o.intro w (.mvar o.body))
  let n := us.length
  let usIds := us.toArray
  let pred ← withLocalDeclD `w wTy fun x => do
    mkLambdaFVars #[x] (mkAndN (tys.map (·.replace fun e => if e == w then some x else none)))
  let G ← mkAppM ``Exists #[pred]
  let pf ← withLocalDeclD `w wTy fun x => do
    withLocalDeclD `hw (pred.beta #[x]) fun hw => do
      let projs ← (List.range n).toArray.mapM fun i => projConjAt hw i n
      let pf1 := pf0.replace fun e =>
        if e == w then some x
        else if let .mvar m := e then (usIds.idxOf? m).map (projs[·]!)
        else none
      if mentionsMVar pf1 (· == w.mvarId!) then return none
      for m in (← getMVars pf1) do
        if mentionsMVar (← instantiateMVars (← m.getType)) (· == w.mvarId!) then return none
      return some (← mkLambdaFVars #[x, hw] pf1)
  let some pf := pf | return none
  let gG ← mkFreshExprSyntheticOpaqueMVar G (← o.g.getTag)
  let tgt ← instantiateMVars (← o.g.getType)
  o.g.assign (← mkAppOptM ``Exists.elim #[wTy, pred, tgt, gG, pf])
  return some gG.mvarId!

/-- **The existentials' proofs, once the leaves are tried**, innermost first: the witness a leaf
fixed (or that nothing mentions); else `reclose`, the leaves left that mention the witness
replaced by their existential. Returns the leaves left. -/
def closeOpened (ops : Array Opened) (left : List MVarId) : MetaM (List MVarId) := do
  let mut left := left
  for o in ops.reverse do
    let w ← instantiateMVars (.mvar o.w)
    let us ← if w.isMVar then left.filterM fun u => do
        if ← u.isAssigned then return false
        return mentionsMVar (← instantiateMVars (← u.getType)) (· == w.mvarId!)
      else pure []
    if !us.isEmpty then
      if let some gG ← reclose o w us then
        left := left.filter (!us.contains ·) ++ [gG]
        continue
    o.g.assign (mkApp2 o.intro w (.mvar o.body))
  return left

/-- Closes the goal by one of the lemmas, its premises by assumption; fails otherwise. A lemma's
failure, at the recursion depth included, moves on to the next lemma; the heartbeat limit is
raised again (`ownFailure`). -/
def lemmaSolvers (lemmas : Array Lemma) : TacticM Unit := do
  let g ← getMainGoal
  for l in lemmas do
    let s ← saveState
    let ok ← tryCatchRuntimeEx (do
        let (_, _, l) ← openAbstractMVarsResult l
        let gs ← g.apply l
        for g in gs do
          unless ← g.isAssigned do
            setGoals [g]
            evalTactic (← `(tactic| first | assumption | exact rfl | trivial))
        setGoals []
        pure true)
      fun e => do
        unless ownFailure e do throw e
        s.restore; pure false
    if ok then return
  throwError "sep_entail: no lemma applies"

/-- The heartbeats (in thousands) the pure solvers give `grind` on one leaf. -/
register_option sep_entail.grindHeartbeats : Nat := {
  defValue := 4000
  descr := "heartbeats (in thousands) the pure solvers of `sep_entail` and `lvcgen` give `grind` \
    on one leaf, 0 for the ambient limit: a leaf `grind` cannot prove (a measure's decrease, an \
    environment's equation, left to the caller) costs it the most" }

/-- The pure solvers, in order, each on its own: the lemmas, `assumption`, `rfl`, `trivial`,
`omega`, `simp_all`; `grind` last, within `sep_entail.grindHeartbeats`: a leaf it has not proved by
then is left to the caller. A solver's failure stays its own, at the recursion depth included
(which a `rfl` or a `decide` that evaluates a large literal reaches): the state is restored and
the next solver runs, so such a leaf is proved by a later solver or left to the caller, and never
aborts the entailment or the walk. The declaration's heartbeat limit is not a solver's failure
(`ownFailure`): it ends the walk, so that an elaboration over budget stops where it ran out.
`grind`'s budget is its own (with `sep_entail.grindHeartbeats` at 0, the declaration's: then its
heartbeat limit is the declaration's and ends the walk). -/
def pureSolvers (lemmas : Array Lemma) : TacticM Unit := do
  let s ← saveState
  -- one solver: `true` when it proved the leaf; on its own failure the state is restored
  let run (t : TacticM Unit) : TacticM Bool :=
    tryCatchRuntimeEx (do t; pure true) fun e => do
      unless ownFailure e do throw e
      s.restore; pure false
  if ← run (lemmaSolvers lemmas) then return
  for t in [← `(tactic| assumption), ← `(tactic| exact rfl), ← `(tactic| trivial),
      ← `(tactic| omega), ← `(tactic| (simp_all; done))] do
    if ← run (evalTactic t) then return
  let grind : TacticM Unit := do evalTactic (← `(tactic| grind))
  let cap := sep_entail.grindHeartbeats.get (← getOptions)
  if cap == 0 then
    -- the declaration's budget: its heartbeat limit ends the walk; the recursion depth is
    -- `grind`'s own failure, the leaf left
    tryCatchRuntimeEx grind fun e => do
      unless ownFailure e do throw e
      s.restore
      if e.isMaxRecDepth then throwError "sep_entail: grind reached the recursion depth"
      else throw e
    return
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := cap * 1000 })
      (withCurrHeartbeats grind))
    fun e => do
      s.restore
      if e.isRuntime then throwError "sep_entail: grind ran out of its heartbeats" else throw e

mutual

/-- Proves the goal from the context: leaves, resource leaves cancelled first, then disjunctions,
then pure leaves. Returns what is left. -/
partial def entailGoal (lemmas : Array Lemma) (fuel : Nat) (g : MVarId) :
    TacticM (List MVarId) := do
  let opened ← IO.mkRef #[]
  let ls ← leavesD opened g
  let mut res := #[]
  let mut ors := #[]
  let mut pures := #[]
  for l in ls do
    let ty ← l.withContext do whnfR (← instantiateMVars (← l.getType))
    if ← l.withContext (isResGoal ty) then res := res.push l
    else if ty.isAppOfArity ``Or 2 then ors := ors.push l
    else pures := pures.push l
  let mut left := []
  for l in res do
    let s ← saveState
    try
      let gs ← l.withContext (frameAuto l none lemmas)
      left := left ++ (← gs.mapM (closeFrame lemmas fuel)).flatten
    catch _ =>
      s.restore
      left := left ++ [l]
  for l in ors do
    left := left ++ (← entailOr lemmas fuel l)
  -- the equations that fix a witness first; a witness an equation left open is not fixed by
  -- another leaf (a fact it happens to fit), but left to the caller (`closeOpened`)
  let eqs ← pures.filterM fun l => do
    let ty ← instantiateMVars (← l.getType)
    return ty.isAppOfArity ``Eq 3 && ty.hasExprMVar
  let rest := pures.filter (!eqs.contains ·)
  let mut blocked : Array MVarId := #[]
  let mut leftP : Array MVarId := #[]
  for l in eqs ++ rest do
    if ← l.isAssigned then continue
    let ty ← instantiateMVars (← l.getType)
    if mentionsMVar ty blocked.contains then
      leftP := leftP.push l
      continue
    let s ← saveState
    try
      setGoals [l]
      l.withContext (pureSolvers lemmas)
    catch _ =>
      s.restore
      leftP := leftP.push l
      if eqs.contains l then
        blocked := blocked ++ (← getMVars ty).filter (· != l)
  -- the leaves left in the goal's order
  left := left ++ pures.toList.filter leftP.contains
  closeOpened (← opened.get) left

/-- A disjunction: the left disjunct if it is proved in full, else the right one, else neither. -/
partial def entailOr (lemmas : Array Lemma) (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := do
  for c in [``Or.inl, ``Or.inr] do
    let s ← saveState
    try
      let [g'] ← g.apply (mkConst c) | throwError "sep_entail: or"
      if (← entailGoal lemmas fuel g').isEmpty then return []
      s.restore
    catch _ => s.restore
  return [g]

/-- A leftover entailment of `sep_frame`: introduced, eliminated and proved again. -/
partial def closeFrame (lemmas : Array Lemma) (fuel : Nat) (g : MVarId) :
    TacticM (List MVarId) := do
  if fuel == 0 then return [g]
  let s ← saveState
  try
    setGoals [g]
    lemmaSolvers lemmas
    return []
  catch _ => s.restore
  try
    let (_, g') ← g.intros
    let gs ← elimCore g'
    let left ← gs.mapM (entailGoal lemmas (fuel - 1))
    if left.flatten.isEmpty then return []
    s.restore
    return [g]
  catch _ =>
    s.restore
    return [g]

end

/-- The binder names of the leading universal quantifiers, accessible: an anonymous or hygienic
one becomes `h₀`, `h₁`, …. -/
def binderNames : Expr → Nat → List Name
  | .forallE n _ b _, i =>
    (if n.hasMacroScopes || n.isAnonymous then Name.mkSimple s!"h{i}" else n) ::
      binderNames b (i + 1)
  | _, _ => []

/-- Introduces the leading universal quantifiers with accessible names, so that the tactics can
name them. -/
def introNamed (g : MVarId) : MetaM (Array FVarId × MVarId) := do
  let ty ← instantiateMVars (← g.getType)
  let ns := binderNames ty 0
  g.introN ns.length ns

/-- The simp context of the normal form, with the definitions `extra` unfolded (or, for a theorem,
used as a rewrite rule) and the facts `facts` (proofs, such as local hypotheses) as rewrite rules.
-/
def normCtx (extra : Array Name) (facts : Array Expr := #[]) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in normLemmas do thms ← thms.addConst n
  for n in extra do
    match ← getConstInfo n with
    | .thmInfo _ => thms ← thms.addConst n
    | _ => thms ← thms.addDeclToUnfold n
  for e in facts do
    let o : Origin := if let .fvar f := e then .fvar f else .other `normCtx
    thms ← thms.add o #[] e
  Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[thms])

/-- Normalises the goal and the hypotheses `fvs`; `none` when it closed the goal. -/
def normGoal (ctx : Simp.Context) (g : MVarId) (fvs : Array FVarId) : MetaM (Option MVarId) := do
  let (r, _) ← simpGoal g ctx (fvarIdsToSimp := fvs)
  return r.map (·.2)

/-- **The entailment step** under the normal form's simp context `ctx` (`normCtx`, built once by a
caller that entails many times): introduces, normalises, eliminates, normalises what elimination
produced, eliminates again, then proves the goal (`entailGoal`). Returns what is left. A walk's
entailment passes the hypotheses the walk already took apart as `isOld`, which elimination skips
(`elimCore`). -/
def entailCtx (ctx : Simp.Context) (lemmas : Array Lemma) (g : MVarId)
    (isOld : FVarId → Bool := fun _ => false) : TacticM (List MVarId) := do
  let orig ← g.withContext do return (← getLCtx).getFVarIds
  let (fvs, g) ← introNamed g
  let fvs ← g.withContext <| fvs.filterM fun f => do isProp (← f.getType)
  let some g ← normGoal ctx g fvs | return []
  let mut left := []
  for g in ← elimCore g isOld do
    let news ← g.withContext do
      (← getLCtx).getFVarIds.filterM fun f => do
        return !orig.contains f && !(← f.getDecl).isImplementationDetail && (← isProp (← f.getType))
    let some g ← normGoal ctx g news | continue
    for g in ← elimCore g isOld do
      left := left ++ (← entailGoal lemmas 2 g)
  return left

/-- **The entailment step** with the definitions `names` unfolded and the facts `facts` rewritten
with (`entailCtx` at `normCtx names facts`). -/
def entailCore (names : Array Name) (lemmas : Array Lemma) (g : MVarId)
    (facts : Array Expr := #[]) : TacticM (List MVarId) := do
  entailCtx (← normCtx names facts) lemmas g

/-- The global constants named by `args`. -/
def argNames (args : Array Syntax) : TacticM (Array Name) :=
  args.mapM fun t => realizeGlobalConstNoOverloadWithInfo t

/-- The items of a `[…]` clause: a global constant (a definition to unfold, a theorem to rewrite
with) by its name, any other term (a local hypothesis, a proof) as a fact to rewrite with. -/
def argTerms (args : Array Syntax) : TacticM (Array Name × Array Expr) := do
  let mut names := #[]
  let mut facts := #[]
  for t in args do
    let n? ← if t.isIdent && !(← getLCtx).usesUserName t.getId then
        try some <$> realizeGlobalConstNoOverloadWithInfo t catch _ => pure none
      else pure none
    match n? with
    | some n => names := names.push n
    | none =>
      let e ← instantiateMVars (← elabTerm t none)
      unless ← isProp (← inferType e) do
        throwErrorAt t "neither a global constant nor a proof:{indentExpr e}"
      facts := facts.push e
  return (names, facts)

/-- `sep_entail [d₁, …] using l₁, …`: see the module doc. -/
syntax (name := sepEntail) "sep_entail" (" [" term,* "]")? (" using " term,+)? : tactic

/-- The elaborator of `sep_entail`. -/
@[tactic sepEntail] def evalSepEntail : Tactic := fun stx => withMainContext do
  let lemmas ← elabLemmas (optSepArgs stx[2])
  let (names, facts) ← argTerms (optSepArgs stx[1])
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let left ← entailCore names lemmas g facts
  setGoals (left ++ rest)

end FVM.Memory.SepTactic
