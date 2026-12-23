import Lean

/-!
# Kernel evaluation, and why it failed

What a prover gets here: `eval_decide`, which closes a decidable goal by kernel evaluation
(`decide +kernel`) and, when that fails, says which of these happened:

* **the claim is false**: the kernel reduced it to `false` (at these inputs, this claim is wrong);
* **the kernel is stuck**: the innermost term it cannot reduce, the constant at its head and why
  the kernel cannot unfold that constant (an `opaque` or `@[extern]` constant, the body of a
  `partial def`, an axiom, a free variable, a well-founded recursion whose accessibility proof does
  not reduce), with the chain of eliminators that waited on it;
* **the kernel failed** (an error or a resource limit), with its message.

The diagnosis asks the kernel itself (`Lean.Kernel.whnf`), not the elaborator's `whnf`: it sees what
`decide +kernel` saw. The elaborator's message ("failed to reduce to `true`/`false`") is the same
for a false claim and for a stuck kernel, and names the elaborator's stuck point, which is not the
kernel's.

`kernelVerdict` and `explainVerdict` are the functions behind it, for other evaluation tactics
(LLVMKit's `llvm_eval`). `kernel_rfl` is the same kernel evaluation for an equation under free
variables, which `decide` refuses.
-/

namespace ProofKit.Eval

open Lean Meta Elab Tactic

/-- The kernel's weak head normal form of `e`, in the current environment and local context. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

/-- The kernel's verdict on a Boolean term. -/
inductive Verdict where
  /-- The term reduced to `true`. -/
  | isTrue
  /-- The term reduced to `false`. -/
  | isFalse
  /-- The kernel got stuck. `path` holds the terms it was reducing, outermost first: each one an
  eliminator (recursor, quotient lift, projection) waiting on the next; the last is the innermost
  term the kernel cannot reduce. -/
  | stuck (path : Array Expr)
  /-- The kernel failed (an error or a resource limit), with its message. -/
  | error (msg : MessageData)

/-- The position of the argument that an application of `c` waits for, when `c` is a recursor or a
quotient eliminator (`Quot.lift`: its sixth argument; `Quot.ind`: its fifth). -/
def majorIdx? (env : Environment) (c : Name) : Option Nat :=
  match env.find? c with
  | some (.recInfo r) => some (r.numParams + r.numMotives + r.numMinors + r.numIndices)
  | some (.quotInfo q) =>
    match q.kind with
    | .lift => some 5
    | .ind => some 4
    | _ => none
  | _ => none

/-- From a term in kernel normal form, the path down to the innermost term the kernel waits for,
at most `depth` steps: each step takes the kernel's whnf, then descends into the major premise of
an eliminator at the head, or into the structure of a projection. -/
partial def stuckPath (e : Expr) (depth : Nat := 4096) : MetaM (Array Expr) :=
  go e depth #[]
where
  /-- One step of `stuckPath`. -/
  go (e : Expr) (depth : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
    let e ← kernelWhnf e
    let acc := acc.push e
    if depth = 0 then return acc
    -- a projection, possibly applied (`(f x).1 y`), waits on its structure
    match e.consumeMData.getAppFn.consumeMData with
    | .proj _ _ s => go s (depth - 1) acc
    | .const c _ =>
      let some i := majorIdx? (← getEnv) c | return acc
      let args := e.consumeMData.getAppArgs
      if h : i < args.size then go args[i] (depth - 1) acc else return acc
    | _ => return acc

/-- The kernel's verdict on the Boolean term `b`. -/
def kernelVerdict (b : Expr) : MetaM Verdict := do
  try
    let r ← kernelWhnf b
    if r.isConstOf ``Bool.true then return .isTrue
    if r.isConstOf ``Bool.false then return .isFalse
    return .stuck (← stuckPath r)
  catch ex => return .error ex.toMessageData

/-- Why the kernel cannot reduce a term with `e`'s head. -/
def describeHead (e : Expr) : MetaM MessageData := do
  match e.getAppFn.consumeMData with
  | .const c _ =>
    let n := MessageData.ofConstName c
    match (← getEnv).find? c with
    | some (.opaqueInfo _) =>
      return m!"`{n}` is an opaque constant (`opaque`, `@[extern]`, or a `partial def`): the \
        kernel never unfolds it"
    | some (.axiomInfo _) => return m!"`{n}` is an axiom: it has no definition to unfold"
    | some (.thmInfo _) => return m!"`{n}` is a theorem: a proof, not a value to compute with"
    | some (.recInfo _) | some (.quotInfo _) =>
      return m!"`{n}` is an eliminator applied to too few arguments"
    | some (.ctorInfo _) => return m!"`{n}` is a constructor: the term is a value"
    | some (.defnInfo _) => return m!"`{n}` is a definition the kernel did not unfold"
    | _ => return m!"`{n}` is not in the environment"
  | .fvar f =>
    return m!"the free variable `{Expr.fvar f}`: the claim is not closed, evaluation needs \
      concrete values"
  | .mvar _ => return m!"a metavariable: the claim is not fully elaborated"
  | .lam .. => return m!"a function"
  | .lit _ => return m!"a literal"
  | h => return m!"`{h}`"

/-- The eliminators of a stuck path (their head constants), outermost first, without repeats in a
row. -/
def pathHeads (path : Array Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for e in path do
    if let .const c _ := e.consumeMData.getAppFn then
      if out.back? != some c then out := out.push c
  return out

/-- A bounded rendering of a (possibly huge) term: shallow subterms elided, cut at 800
characters. -/
def ppShort (e : Expr) : MetaM Format := do
  let f ← withOptions (fun o => (o.setBool `pp.deepTerms false).set `pp.deepTerms.threshold (6 : Nat)
      |>.setBool `pp.proofs false) (ppExpr e)
  let s := toString f
  return if s.length ≤ 800 then f else s!"{s.take 800} …"

/-- The message for a failed evaluation of `claim` with verdict `v`. -/
def explainVerdict (claim : MessageData) (v : Verdict) : MetaM MessageData := do
  match v with
  | .isTrue =>
    return m!"the kernel reduces {claim} to `true`, yet the check failed (a resource limit?)"
  | .isFalse =>
    return m!"the claim is false: the kernel reduces {claim} to `false`"
  | .error msg => return m!"the kernel failed while reducing {claim}:{indentD msg}"
  | .stuck path =>
    let inner := path.back?.getD (mkConst ``Bool.false)
    let why ← describeHead inner
    let heads := pathHeads path
    let wf := heads.any (fun c => c == ``Acc.rec || c == ``WellFounded.fix)
    let tail := (heads.extract (heads.size - min heads.size 12) heads.size).toList
    let chain := MessageData.joinSep (tail.map fun c => m!"`{MessageData.ofConstName c}`") " ← "
    let wfNote := if wf then m!"\nThe path crosses well-founded recursion (`Acc.rec`): the kernel \
      reduces it only when the accessibility proof reduces to `Acc.intro`; a structural or fuelled \
      restatement proved equal avoids it." else m!""
    return m!"the kernel is stuck on {claim}: {why}.\nInnermost stuck term:{indentD (← ppShort inner)}\
      \nWaiting on it (last {tail.length} eliminators, innermost last): {chain}{wfNote}"

/-- `eval_decide` closes a decidable goal by kernel evaluation (`decide +kernel`). When that fails
it reports the kernel's verdict instead of `decide`'s message: the claim is false, or the kernel is
stuck (on which constant, and why it cannot unfold it), or the kernel failed. -/
syntax (name := evalDecideTac) "eval_decide" : tactic

@[tactic evalDecideTac, inherit_doc evalDecideTac]
def evalEvalDecide : Tactic := fun _ => do
  let g ← getMainGoal
  let saved ← saveState
  try
    evalTactic (← `(tactic| decide +kernel))
  catch _ =>
    saved.restore
    g.withContext do
      let p ← instantiateMVars (← g.getType)
      let v ← kernelVerdict (← mkDecide p)
      throwError (← explainVerdict m!"the goal" v)

/-- `kernel_rfl` closes `lhs = rhs` by the kernel alone, under the goal's free variables: an
auxiliary theorem `∀ xs, lhs = rhs := fun xs => Eq.refl lhs` (`mkAuxTheorem`), which only the
kernel checks. It is `decide +kernel` for an equation whose sides compute without inspecting the
free variables (a run whose memory contents and internal oracle are variables it never reads):
`decide` refuses free variables, and the elaborator's `rfl` re-reduces unshared terms
(`LLVM2Lean/Tests/CaseStudies/F5/SpinC.lean` needed 4000000 heartbeats for its lasso). When the kernel cannot
reduce the sides to a common form, the error is the kernel's. -/
syntax (name := kernelRflTac) "kernel_rfl" : tactic

@[tactic kernelRflTac, inherit_doc kernelRflTac]
def evalKernelRfl : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, lhs, _) := ty.eq? | throwError "kernel_rfl: the goal is not an equation"
    g.assign (← mkAuxTheorem ty (← mkEqRefl lhs) (zetaDelta := true))
    replaceMainGoal []

end ProofKit.Eval
