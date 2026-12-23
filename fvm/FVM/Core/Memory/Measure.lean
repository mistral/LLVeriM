import Lean

/-!
# Loop measures for `lvcgen`: `@[lvcgen_measure]`

Part of the memory layer's automation (docs: memory layer, "The symbolic executor"). A total rule
for a control-flow graph takes a measure on its jumps (`μ : Label × Args → Nat`), and `lvcgen`
leaves one decrease per jump, `μ j' < μ (l, ρ)`, at labels and arguments that the walk has made
literal. The decrease is arithmetic once `μ` is read at each label and its reads of the arguments
are computed; left to the pure solvers, `μ`'s `match` is unfolded against the jump's arguments at
every attempt, and fails slowly.

`@[lvcgen_measure] def μ …` states the measure once, by pattern matching on the jump:

* **the walk rewrites `μ` by its own equations** (Lean's per-pattern equation lemmas `μ.eq_n`,
  generated with the attribute, through the normal form's unfolding of a definition), so a decrease
  at a literal label is the arithmetic of the label's branch;
* **the functions that the measure applies to its reads of the arguments** (`natOf (ρ.getD 0 d)`:
  `natOf`, defined by pattern matching) are unfolded with it, and a read at a literal index of a
  literal array is computed (`getD_toArray_cons_zero`, `getD_toArray_cons_succ`), so the decrease
  is `omega`'s;
* **`μ`, these readers and the helpers it applies to the arguments themselves are irreducible
  elsewhere** (the attribute sets `[irreducible]`, with its own kind:
  `attribute [local lvcgen_measure] μ` sets `[local irreducible]`): the solvers never unfold them,
  so a decrease that the walk leaves fails at once in their `rfl` and `assumption`, and a proof
  outside the walk unfolds them by name (`simp [μ]`) or by their `@[simp]` lemmas.

Every walk (`lvcgen`, and a language's, through `VCGen.Config.make`) reads the measures tagged in
scope (`measureNames`); with none, a walk's normal form is unchanged. The module imports only
`Lean`.
-/

namespace FVM.Memory.VCGen

open Lean Meta

/-- **A read at index `0` of a literal array.** -/
theorem getD_toArray_cons_zero {α : Type _} (a : α) (l : List α) (d : α) :
    (a :: l).toArray.getD 0 d = a := by
  simp

/-- **A read at index `i + 1` of a literal array** is a read at `i` of its tail: with
`getD_toArray_cons_zero`, a literal index of a literal array is computed. -/
theorem getD_toArray_cons_succ {α : Type _} (a : α) (l : List α) (i : Nat) (d : α) :
    (a :: l).toArray.getD (i + 1) d = l.toArray.getD i d := by
  simp

/-- The measures tagged `@[lvcgen_measure]`, each with the functions its equations apply to its
reads of the arguments (`readers`). -/
initialize measureExt : SimpleScopedEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s (n, rs) => s.insert n rs
    initial := {} }

/-- **The functions that an equation of a measure applies to its reads of the arguments**: in the
right-hand side, the head constant of every application with an argument that is itself an
application to a variable of the left-hand side's jump (`natOf (ρ.getD 0 d)`: `natOf`), when that
function is a definition by pattern matching (more than one equation lemma; never a projection
such as `HSub.hSub`, whose unfolding would change every walk's normal form). -/
def readers (eqn : Name) : MetaM (Array Name) := do
  forallTelescopeReducing (← getConstInfo eqn).type fun _ body => do
    let some (_, lhs, rhs) := body.eq? | return #[]
    let lhs ← instantiateMVars lhs
    let some cut := lhs.getAppArgs.back? | return #[]
    let reads (a : Expr) : Bool :=
      a.isApp && a.getAppArgs.any fun b => b.isFVar && cut.containsFVar b.fvarId!
    let found ← IO.mkRef (#[] : Array Name)
    Meta.forEachExpr (← instantiateMVars rhs) fun e => do
      let some c := e.getAppFn.constName? | return
      unless e.isApp && e.getAppArgs.any reads && !(← found.get).contains c do return
      unless (← getProjectionFnInfo? c).isNone do return
      if let some es ← getEqnsFor? c then
        if es.size > 1 then found.modify (·.push c)
    found.get

/-- **The helpers that an equation of a measure applies to the variables of its jump themselves**
(`D ρ 3 4`, a function of the arguments defined beside the measure): definitions of the current
module, never projections. The walk does not unfold them (its goals keep them, as the proofs after
the walk state them), but they are made irreducible with the measure: left reducible, the solvers'
`rfl` unfolds them against a jump's arguments at every decrease that the walk leaves. -/
def helpers (eqn : Name) : MetaM (Array Name) := do
  forallTelescopeReducing (← getConstInfo eqn).type fun _ body => do
    let some (_, lhs, rhs) := body.eq? | return #[]
    let lhs ← instantiateMVars lhs
    let some cut := lhs.getAppArgs.back? | return #[]
    let found ← IO.mkRef (#[] : Array Name)
    Meta.forEachExpr (← instantiateMVars rhs) fun e => do
      let some c := e.getAppFn.constName? | return
      unless e.isApp && !(← found.get).contains c do return
      unless e.getAppArgs.any (fun b => b.isFVar && cut.containsFVar b.fvarId!) do return
      unless ((← getEnv).getModuleIdxFor? c).isNone do return
      unless (← getProjectionFnInfo? c).isNone do return
      if (← getConstInfo c).isDefinition then found.modify (·.push c)
    found.get

initialize registerBuiltinAttribute {
  name := `lvcgen_measure
  descr := "a loop measure: `lvcgen` rewrites it by its equations, irreducible elsewhere"
  -- after compilation, as `simp`'s: the equation lemmas are realized then
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let (rs, hs) ← MetaM.run' do
      let some eqns ← getEqnsFor? decl
        | throwError "@[lvcgen_measure]: `{decl}` has no equation lemmas (define it by matching \
            on the jump)"
      let mut rs : Array Name := #[]
      let mut hs : Array Name := #[]
      for e in eqns do
        for r in ← readers e do
          unless rs.contains r || r == decl do rs := rs.push r
        for h in ← helpers e do
          unless hs.contains h || h == decl do hs := hs.push h
      return (rs, hs.filter (!rs.contains ·))
    measureExt.add (decl, rs) kind
    Attribute.add decl `irreducible stx kind
    -- the readers and helpers too, so that a decrease the walk leaves (a read of arguments it did
    -- not make literal) fails at once in the solvers' `rfl` and `assumption`, as `μ` itself would;
    -- one whose status cannot change (another module's, under a global attribute) stays
    for r in rs ++ hs do
      unless (← getReducibilityStatus r) matches .irreducible do
        try Attribute.add r `irreducible stx kind catch _ => pure () }

/-- **The names a walk unfolds for the measures in scope**: each measure and its readers, and the
reads of a literal array; empty with no measure. -/
def measureNames : CoreM (Array Name) := do
  let ms := measureExt.getState (← getEnv)
  if ms.isEmpty then return #[]
  let mut out : Array Name := #[``getD_toArray_cons_zero, ``getD_toArray_cons_succ]
  for (m, rs) in ms.toList do
    out := out.push m
    for r in rs do
      unless out.contains r do out := out.push r
  return out

end FVM.Memory.VCGen
