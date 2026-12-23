import Lean

/-!
# Profiling a proof's term and the kernel's work on it

Two commands for a declaration that is slow to check, or that the kernel rejects with
`(kernel) deep recursion detected`:

* `#term_stats d` logs the size of `d`'s proof term: distinct subterms (the term as a DAG), nodes
  of the term written out as a tree, depth, and the most frequent head constants.
* `#kernel_conversions d` (or `#kernel_conversions d 50`) walks `d`'s term as the kernel does and,
  at every application whose argument's type is not syntactically the binder's type, asks the
  kernel whether the two are definitionally equal, one conversion at a time. It logs each one that
  fails or takes longer than the threshold (default 200 ms), with the place in the term and the
  first subterms where the two types differ. That names the conversion behind a deep recursion.

A declaration the kernel rejects is not in the environment; elaborate it once more under
`set_option debug.skipKernelTC true in` (a diagnostic only: such a declaration proves nothing) and
run the commands on that copy. Both commands wait for the declaration's asynchronous elaboration.

Each conversion is checked in the local context of its binders, so a whole proof costs as much as
the kernel's check of it, and a failing conversion as long as the kernel took to fail. The walk runs
without a heartbeat limit (a 60,000-subterm block outlasts the default).
-/

namespace ProofKit.Perf

open Lean Meta Elab Command

/-- Tree size and depth of `e`, memoised per subterm (so linear in the term's DAG). -/
partial def sizeDepth (e : Expr) : StateM (Std.HashMap Expr (Nat × Nat)) (Nat × Nat) := do
  if let some r := (← get)[e]? then return r
  let kids : List Expr := match e with
    | .app f a => [f, a]
    | .lam _ t b _ | .forallE _ t b _ => [t, b]
    | .letE _ t v b _ => [t, v, b]
    | .mdata _ b | .proj _ _ b => [b]
    | _ => []
  let mut tree := 1
  let mut depth := 0
  for k in kids do
    let (t, d) ← sizeDepth k
    tree := tree + t
    depth := max depth d
  let r := (tree, depth + 1)
  modify (·.insert e r)
  return r

/-- Size statistics of a term. -/
structure TermStats where
  /-- Distinct subterms: the term's size as a DAG. -/
  dag : Nat
  /-- Nodes of the term written out as a tree. -/
  tree : Nat
  /-- Nesting depth. -/
  depth : Nat
  /-- Head constants of the DAG's applications, most frequent first (at most 25). -/
  heads : List (Name × Nat)

/-- The size statistics of `e`. -/
def termStats (e : Expr) : TermStats :=
  let ((tree, depth), m) := (sizeDepth e).run {}
  let counts := m.fold (init := ({} : Std.HashMap Name Nat)) fun acc k _ =>
    match k.getAppFn with
    | .const n _ => if k.isApp then acc.insert n (acc.getD n 0 + 1) else acc
    | _ => acc
  { dag := m.size, tree, depth,
    heads := (counts.toArray.qsort (fun a b => a.2 > b.2)).toList.take 25 }

/-- The value of declaration `n`, once its (possibly asynchronous) elaboration has finished. -/
def declValue (n : Name) : CoreM Expr := do
  let some aci := (← getEnv).findAsync? n | throwError "unknown declaration {n}"
  let some v := aci.toConstantInfo.value? (allowOpaque := true) | throwError "{n} has no value"
  return v

/-- The first pair of subterms where `a` and `b` differ, descending while both are applications of
the same function to as many arguments, or binders of the same kind. -/
partial def firstDiff (a b : Expr) : Option (Expr × Expr) :=
  if a == b then none else
  match a, b with
  | .app .., .app .. =>
    let fa := a.getAppFn
    let fb := b.getAppFn
    let xs := a.getAppArgs
    let ys := b.getAppArgs
    if fa == fb && xs.size == ys.size then
      match (xs.zip ys).findSome? fun (x, y) => firstDiff x y with
      | some d => some d
      | none => some (a, b)
    else some (a, b)
  | .lam _ t b' _, .lam _ t' b'' _ | .forallE _ t b' _, .forallE _ t' b'' _ =>
    if t == t' then firstDiff b' b'' else firstDiff t t'
  | .mdata _ x, _ => firstDiff x b
  | _, .mdata _ y => firstDiff a y
  | _, _ => some (a, b)

/-- Walk `e` as the kernel does and check, with the kernel, each conversion at an application
(argument type against binder domain, when not syntactically equal). Logs the failing ones and
those slower than `minMs` milliseconds; `path` is the list of `head#argument` positions above the
current subterm (innermost first); `count` accumulates the number of conversions. -/
partial def kernelConversions (e : Expr) (minMs : Nat) (count : IO.Ref Nat)
    (path : List String := []) : MetaM Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let fname := match f with | .const c _ => c.toString | _ => "?"
    kernelConversions f minMs count path
    let mut fty ← inferType f
    for h : k in [0:args.size] do
      let a := args[k]
      let here := s!"{fname}#{k}"
      kernelConversions a minMs count (here :: path)
      fty ← whnf fty
      match fty with
      | .forallE _ d b _ =>
        let aty ← instantiateMVars (← inferType a)
        if aty != d then
          count.modify (· + 1)
          let t0 ← IO.monoMsNow
          let r := Kernel.isDefEq (← getEnv) (← getLCtx) aty d
          let ms := (← IO.monoMsNow) - t0
          let verdict := match r with
            | .ok true => none
            | .ok false => some "not defeq"
            | .error _ => some "kernel exception (deep recursion, or out of fuel)"
          if verdict.isSome || ms ≥ minMs then
            let diff := match firstDiff aty d with
              | some (x, y) => m!"\nfirst difference:\n  {x}\nvs\n  {y}"
              | none => m!""
            logInfo m!"conversion at {here}: {ms} ms{(verdict.map (", " ++ ·)).getD ""}; \
              path {path.take 10}{diff}"
        fty := b.instantiate1 a
      | _ => throwError "{here}: the function's type is not a Π-type"
  | .lam nm t b bi | .forallE nm t b bi =>
    withLocalDecl nm bi t fun x => kernelConversions (b.instantiate1 x) minMs count path
  | .letE nm t v b _ =>
    kernelConversions v minMs count path
    withLetDecl nm t v fun x => kernelConversions (b.instantiate1 x) minMs count path
  | .mdata _ b | .proj _ _ b => kernelConversions b minMs count path
  | _ => pure ()

/-- `#term_stats d`: the size of declaration `d`'s value (DAG, tree, depth, frequent heads). -/
syntax (name := termStatsCmd) "#term_stats " ident : command

/-- `#kernel_conversions d [ms]`: the kernel's conversions in `d`'s value that fail or take at
least `ms` milliseconds (default 200), each with its place and first difference. -/
syntax (name := kernelConversionsCmd) "#kernel_conversions " ident (ppSpace num)? : command

@[inherit_doc termStatsCmd, command_elab termStatsCmd]
def elabTermStats : CommandElab
  | `(#term_stats $d:ident) => liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo d
    let s := termStats (← declValue n)
    logInfo m!"{n}: DAG {s.dag} subterms, tree {s.tree} nodes, depth {s.depth}\nheads: {s.heads}"
  | _ => throwUnsupportedSyntax

@[inherit_doc kernelConversionsCmd, command_elab kernelConversionsCmd]
def elabKernelConversions : CommandElab
  | `(#kernel_conversions $d:ident $[$ms:num]?) => liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo d
    let v ← declValue n
    let count ← IO.mkRef 0
    let t0 ← IO.monoMsNow
    -- The walk's own `inferType`/`whnf` on a large term outlasts the default heartbeats.
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
      kernelConversions v ((ms.map (·.getNat)).getD 200) count
    logInfo m!"{n}: {← count.get} conversions checked in {(← IO.monoMsNow) - t0} ms"
  | _ => throwUnsupportedSyntax

end ProofKit.Perf
