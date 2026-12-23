import Lean
import Std.Data.HashMap

/-!
# The lint of a runner's imports

Provisional: the kit may change in any release, without a deprecated alias.

A compiled executable computes, when it starts, the value of every definition without arguments of
every module it imports, but an `IO` action and a value that the compiler lays out as static data,
such as one built of constructors and literals. A closed term that the compiler lifted out of a
definition (a constant named `…._closed_<n>`) is not computed then but at its first read, once; a
definition without arguments that reads one computes it when the executable starts. A runner whose
imports hold a heavy definition, a long run for instance, pays for it at every start, whatever
cases it runs (docs: test kit, "What a runner imports").

Whether a computation is heavy cannot be decided. `#check_light_init` decides instead whether it is
*light*: its compiled code applies no closure and calls no recursive function, directly or through
the functions it calls or the closed terms it reads, so that its time is bounded by the size of the
code it reaches. A primitive, an `@[extern]` function, counts as light, but for those of
`closureRunners`, which apply a closure: that is the lint's first deviation, since a primitive's
time depends on its arguments' values (`Array.replicate n` on `n`), which a literal fixes. The
second: the action of an `initialize` declaration runs when the executable starts, and the lint
does not look at it. The lint reads the compiled code, which is what the executable runs: a
definition of type `IO α`, a function of the world, is not computed at start.

A definition without arguments that calls a function is reported, light or not; one that is light
in fact is marked `@[light_init]` after a look at what it computes, and the fix of a heavy one is an
argument, as a function of its fuel or of `Unit`.
-/

open Lean Elab Command

namespace FVM.TestKit

/-- `@[light_init]`: this definition without arguments calls a function when an executable starts,
and its author checked that the call is cheap; `#check_light_init` accepts it. -/
initialize lightInitAttr : TagAttribute ←
  registerTagAttribute `light_init
    "a definition without arguments that calls a function when an executable starts, checked cheap"

/-- The primitives that apply a closure they are given: a thunk's force and a task's start, map
and bind. A call of one is not light, though it is an `@[extern]` function. -/
def closureRunners : List Name :=
  [``Thunk.get, ``Task.spawn, ``Task.map, ``Task.bind, ``BaseIO.asTask, ``BaseIO.mapTask,
    ``BaseIO.bindTask]

/-- Whether the compiled declaration `n` is a closed term that the compiler lifted out of a
definition, `…._closed_<k>`: computed at its first read, not when the executable starts. The
compiler records them in an extension that imports do not see, so the lint reads the name. -/
def isClosedTerm : Name → Bool
  | .str p s => s.startsWith "_closed_" || isClosedTerm p
  | .num p _ => isClosedTerm p
  | .anonymous => false

/-- What the lint knows of the compiled functions it has looked at: whether each is light. -/
abbrev LightCache := Std.HashMap Name Bool

mutual
/-- Whether a call of the compiled function `f` is light: `f` is a primitive (an `@[extern]`
declaration) other than those of `closureRunners`, or its body is light (`lightBody`) and calls `f`
again neither directly nor through the functions it calls. `path` holds the calls being looked at,
so a function met again on it is recursive, a loop, and not light; so is a function with no
compiled code, or one more than 32 calls deep. -/
partial def lightCall (env : Environment) (path : List Name) (f : Name) :
    StateM LightCache Bool := do
  if let some v := (← get)[f]? then return v
  if path.contains f || path.length ≥ 32 then return false
  let v ← match IR.findEnvDecl env f with
    | some (.fdecl _ _ _ b _) => lightBody env (f :: path) b
    | some (.extern ..) => pure !closureRunners.contains f
    | none => pure false
  modify (·.insert f v)
  return v

/-- Whether the compiled expression `e` is light: a constructor, a literal, a projection, a closure
(`pap`, which runs nothing), the read of a constant, or a light call (`lightCall`); not the
application of a closure, whose code is unknown. The read of a closed term computes it, the first
time, so it is light when the term's code is; another constant is computed where it is defined. -/
partial def lightExpr (env : Environment) (path : List Name) : IR.Expr → StateM LightCache Bool
  | .fap f ys =>
    if !ys.isEmpty || isClosedTerm f then lightCall env path f else pure true
  | .ap .. => pure false
  | _ => pure true

/-- Whether the compiled body `b` evaluates only light expressions (`lightExpr`), on every
branch. -/
partial def lightBody (env : Environment) (path : List Name) (b : IR.FnBody) :
    StateM LightCache Bool :=
  match b with
  | .vdecl _ _ e k => do return (← lightExpr env path e) && (← lightBody env path k)
  | .jdecl _ _ v k => do return (← lightBody env path v) && (← lightBody env path k)
  | .case _ _ _ alts => alts.allM (lightBody env path ·.body)
  | _ => if b.isTerminal then pure true else lightBody env path b.body
end

/-- The declaration of the kernel's environment that the compiled declaration `n` comes from: `n`
itself, or the longest prefix of `n` that names a constant (`heavy` for the lifted closed term
`heavy._closed_1`). -/
def ownerOf (env : Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if env.contains n then n else ownerOf env p
  | .anonymous => .anonymous

/-- The definitions without arguments of module `idx` of `env` that compute when an executable
starts: each compiled declaration without parameters, but the closed terms (`isClosedTerm`),
whose body is not light (`lightBody`), by the declaration it comes from (`ownerOf`), unless that
one is marked `@[light_init]`. -/
def heavyInits (env : Environment) (idx : ModuleIdx) : StateM LightCache (Array Name) := do
  let decls := IR.declMapExt.getModuleEntries env idx ++ IR.declMapExt.getModuleIREntries env idx
  let mut out := #[]
  for d in decls do
    if let .fdecl f xs _ b _ := d then
      let owner := match ownerOf env f with
        | .anonymous => f
        | o => o
      let skip := isClosedTerm f || lightInitAttr.hasTag env owner || out.contains owner
      if xs.isEmpty && !skip then
        unless ← lightBody env [] b do out := out.push owner
  return out.qsort (·.toString < ·.toString)

/-- `#check_light_init P₁ … Pₙ`: every module that the current module imports and whose name has
one of the prefixes `Pᵢ` holds no definition without arguments that computes when an executable
starts (`heavyInits`); an error names each, with its module. A runner's root module runs it on the
prefixes of its package's modules. -/
syntax (name := checkLightInit) "#check_light_init" (ppSpace ident)+ : command

@[inherit_doc checkLightInit, command_elab checkLightInit]
def elabCheckLightInit : CommandElab
  | `(#check_light_init $ps*) => do
    let env ← getEnv
    let prefixes := ps.map (·.getId)
    let mut found := #[]
    let mut cache : LightCache := {}
    for h : i in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if prefixes.any (·.isPrefixOf m) then
        let (ns, c) := (heavyInits env i).run cache
        cache := c
        for n in ns do
          found := found.push m!"{n} (module {m})"
    unless found.isEmpty do
      let list := MessageData.joinSep found.toList Format.line
      throwError m!"definitions without arguments that compute when an executable starts:\
        {indentD list}\ngive each an argument, or mark it @[light_init] if it is cheap"
  | _ => throwUnsupportedSyntax

end FVM.TestKit
