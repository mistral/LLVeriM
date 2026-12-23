import Lean
import VellvmDriver.RocqRepr

/-!
# `deriving RocqRepr`

`deriving instance RocqRepr for T₁, T₂, …` generates, for each inductive type (and the other types
of its mutual block), a printer and a decoder in the format of Vellvm's `ReprAST.v`, and the
instance `RocqRepr (T params)` (with `[RocqRepr α]` for each type parameter `α`).

By default a constructor `C` with arguments `a₁ … aₙ` is printed `(C a₁ … aₙ)`, and without
parentheses when it has no argument. `ReprAST.v` departs from this in places; a *template* states
how one constructor is printed, as `ReprAST.v` writes it — string pieces and arguments, by name or
position, each optionally with a codec:

```
rocq_repr typ.TYPE_Array => "(TYPE_Array (" sz ") (" t "))"
rocq_repr exp.EXP_Asm => "(EXP_Asm " sideffect " " alignstack " " inteldialect " " unwind " "
  template:raw " " operand_constraints:raw ")"
rocq_repr cconv.CC_Cc => "CC_Cc cc"                 -- the argument is not printed
rocq_repr_prefix Decimal.uint "Decimal."            -- print `Decimal.D1`, not `D1`
```

Codecs (see `VellvmDriver.Codec`): `raw` (a string in quotes, not escaped), `text` (a string as
is), `show` (the `RocqShow` instance), `optional` (`none` printed as nothing). Templates must come
before the `deriving` command.

The printer follows the template exactly, so the output is `ReprAST`'s byte for byte. The decoder
reads the identifiers and commas of the template in order, and the arguments with their decoders;
parentheses and spaces do not matter to it (see `VellvmDriver.RocqRepr`). The first identifier of
a template names the constructor; a constructor is also accepted under its own name.

The generated functions are `partial`: the driver is not part of the port.
-/

namespace VellvmDriver.DeriveRocqRepr

open Lean Elab Command Term Meta
open Lean.Elab.Deriving

/-- A piece of a printing template: literal text, or an argument (its position among the
constructor's arguments) with a codec (`default`, `raw`, `text`, `show`, `optional`). -/
inductive Piece where
  | lit (s : String)
  | field (i : Nat) (codec : Name)
  deriving Inhabited, Repr, BEq

initialize templateExt :
    SimplePersistentEnvExtension (Name × Array Piece) (NameMap (Array Piece)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, ps) => m.insert n ps
    addImportedFn := fun arrs =>
      arrs.foldl (init := {}) fun m arr => arr.foldl (init := m) fun m (n, ps) => m.insert n ps
  }

initialize prefixExt : SimplePersistentEnvExtension (Name × String) (NameMap String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, p) => m.insert n p
    addImportedFn := fun arrs =>
      arrs.foldl (init := {}) fun m arr => arr.foldl (init := m) fun m (n, p) => m.insert n p
  }

/-- Lean term syntax (`Term` is `VellvmDriver.Term` here). -/
abbrev Stx := TSyntax `term

def codecs : List Name := [`default, `raw, `text, `show, `optional]

declare_syntax_cat rocqReprCodec
syntax ident : rocqReprCodec
syntax "show" : rocqReprCodec

declare_syntax_cat rocqReprPiece
syntax str : rocqReprPiece
syntax ident (":" rocqReprCodec)? : rocqReprPiece
syntax num (":" rocqReprCodec)? : rocqReprPiece

/-- `rocq_repr C => pieces`: print the constructor `C` as the template says (see the module
documentation). -/
syntax (name := rocqReprCmd) "rocq_repr " ident " => " rocqReprPiece* : command

/-- `rocq_repr_prefix T "M."`: print the constructors of `T` qualified, as `M.C`. -/
syntax (name := rocqReprPrefixCmd) "rocq_repr_prefix " ident ppSpace str : command

/-- The names of the arguments of a constructor (after the parameters of its type). -/
def ctorFieldNames (ctor : ConstructorVal) : MetaM (Array Name) :=
  forallTelescopeReducing ctor.type fun xs _ =>
    (xs.extract ctor.numParams xs.size).mapM fun x => return (← x.fvarId!.getDecl).userName

@[command_elab rocqReprCmd] def elabRocqRepr : CommandElab := fun stx => do
  let `(rocq_repr $c:ident => $pieces*) := stx | throwUnsupportedSyntax
  let ctorName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let ctor ← getConstInfoCtor ctorName
  let names ← liftTermElabM <| ctorFieldNames ctor
  let codecOf (codec? : Option (TSyntax `rocqReprCodec)) : CommandElabM Name := do
    match codec? with
    | none => return `default
    | some k =>
      let n ← match k with
        | `(rocqReprCodec| show) => pure `show
        | `(rocqReprCodec| $k:ident) => pure k.getId
        | _ => throwUnsupportedSyntax
      unless codecs.contains n do throwErrorAt k "unknown codec {n}: one of {codecs}"
      return n
  let mut out : Array Piece := #[]
  let mut used : Array Nat := #[]
  for p in pieces do
    match p with
    | `(rocqReprPiece| $s:str) => out := out.push (.lit s.getString)
    | `(rocqReprPiece| $f:ident $[: $k]?) =>
      let some i := names.findIdx? (· == f.getId)
        | throwErrorAt f "{ctorName} has no argument {f.getId}; its arguments: {names}"
      if used.contains i then throwErrorAt f "argument {f.getId} printed twice"
      used := used.push i
      out := out.push (.field i (← codecOf k))
    | `(rocqReprPiece| $n:num $[: $k]?) =>
      let i := n.getNat
      unless i < names.size do throwErrorAt n "{ctorName} has {names.size} arguments"
      if used.contains i then throwErrorAt n "argument {i} printed twice"
      used := used.push i
      out := out.push (.field i (← codecOf k))
    | _ => throwUnsupportedSyntax
  modifyEnv (templateExt.addEntry · (ctorName, out))

@[command_elab rocqReprPrefixCmd] def elabRocqReprPrefix : CommandElab := fun stx => do
  let `(rocq_repr_prefix $t:ident $p:str) := stx | throwUnsupportedSyntax
  let tyName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  discard <| getConstInfoInduct tyName
  modifyEnv (prefixExt.addEntry · (tyName, p.getString))

/-! ### Templates -/

/-- The name under which a constructor is printed by default. -/
def printedName (env : Environment) (indName ctorName : Name) : String :=
  (prefixExt.getState env |>.find? indName |>.getD "") ++ ctorName.getString!

/-- The template of a constructor: the registered one, or `(C a₁ … aₙ)`, or `C`. -/
def templateOf (env : Environment) (indName : Name) (ctor : ConstructorVal) : Array Piece :=
  match templateExt.getState env |>.find? ctor.name with
  | some ps => ps
  | none =>
    let p := printedName env indName ctor.name
    if ctor.numFields == 0 then #[.lit p]
    else Id.run do
      let mut ps := #[Piece.lit s!"({p} "]
      for i in [0:ctor.numFields] do
        if i > 0 then ps := ps.push (.lit " ")
        ps := ps.push (.field i `default)
      return ps.push (.lit ")")

/-- What the decoder reads: an identifier, a comma, or an argument. -/
inductive Step where
  | ident (s : String)
  | comma
  | field (i : Nat) (codec : Name)

/-- The steps of a template: the identifiers and commas of its text (parentheses and spaces do
not matter to the decoder) and its arguments. -/
def steps (ps : Array Piece) : Except String (Array Step) := do
  let mut out : Array Step := #[]
  for p in ps do
    match p with
    | .field i k => out := out.push (.field i k)
    | .lit s =>
      let mut cur := ""
      for c in s.toList do
        if c.isAlphanum || c == '_' || c == '.' || c == '\'' then
          cur := cur.push c
        else
          if !cur.isEmpty then out := out.push (.ident cur); cur := ""
          if c == ',' then out := out.push .comma
          else if c == '(' || c == ')' || c.isWhitespace then pure ()
          else throw s!"unsupported character {repr c} in a template"
      if !cur.isEmpty then out := out.push (.ident cur)
  return out

/-! ### The generated code -/

def codecFns : Name → Name × Name
  | `raw => (``VellvmDriver.Codec.emitRaw, ``VellvmDriver.Codec.decodeRaw)
  | `text => (``VellvmDriver.Codec.emitText, ``VellvmDriver.Codec.decodeText)
  | `show => (``VellvmDriver.Codec.emitShow, ``VellvmDriver.Codec.decodeShow)
  | `optional => (``VellvmDriver.Codec.emitOptional, ``VellvmDriver.Codec.decodeOptional)
  | _ => (``VellvmDriver.RocqRepr.emit, ``VellvmDriver.RocqRepr.decode)

/-- The names of the generated functions and instance of one type of the block. -/
structure Names where
  ind : InductiveVal
  inst : Name
  emit : Name
  decode : Name

/-- A fresh instance name: Lean's default, made unique. -/
def mkUniqueInstName (indName : Name) (taken : Array Name) : TermElabM Name := do
  let base ← mkInstName ``RocqRepr indName
  let env ← getEnv
  let mut n := base
  let mut k := 1
  while env.contains n || taken.contains n do
    n := base.appendIndexAfter k
    k := k + 1
  return n

/-- `{params} [RocqRepr α]…`, for each type parameter `α`. -/
def mkBinders (ind : InductiveVal) (argNames : Array Name) :
    TermElabM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  let imp := (← mkImplicitBinders argNames).map fun b => (⟨b.raw⟩ : TSyntax ``Parser.Term.bracketedBinder)
  let inst := (← mkInstImplicitBinders ``RocqRepr ind argNames).map fun b => (⟨b⟩ : TSyntax ``Parser.Term.bracketedBinder)
  return imp ++ inst

/-- `let localinst : RocqRepr (Tⱼ params) := ⟨emitⱼ, decodeⱼ⟩` for each type of the block, so that
the occurrences of these types inside others (`List typ`) use the functions being defined. -/
def localInstances (names : Array Names) (argNames : Array Name) :
    TermElabM (Array (TSyntax ``Parser.Term.letDecl)) :=
  names.mapM fun n => do
    let ty ← mkInductiveApp n.ind argNames
    let inst := mkIdent (← mkFreshUserName `localinst)
    `(Parser.Term.letDecl| $inst:ident : VellvmDriver.RocqRepr $ty :=
        ⟨$(mkIdent n.emit), fun s => $(mkIdent n.decode) s⟩)

/-- The printer of one type: `partial def emit params [RocqRepr α…] (x : T params) (o : Out) : Out`. -/
def mkEmit (n : Names) (all : Array Names) (argNames : Array Name) : TermElabM Command := do
  let env ← getEnv
  let ind := n.ind
  let x := mkIdent `x
  let o := mkIdent `o
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for ctorName in ind.ctors do
    let ctor ← getConstInfoCtor ctorName
    let args := (Array.range ctor.numFields).map fun i => mkIdent (Name.mkSimple s!"a{i}")
    let hole : Stx ← `(_)
    let params := (Array.range ctor.numParams).map fun _ => hole
    let pat ← `(@$(mkCIdent ctorName):ident $params* $args*)
    let mut body : Stx := o
    for p in (templateOf env ind.name ctor).reverse do
      match p with
      | .lit s => body ← `(let $o:ident := VellvmDriver.Out.str $o $(quote s); $body)
      | .field i k =>
        let fn := mkCIdent (codecFns k).1
        body ← `(let $o:ident := $fn $(args[i]!) $o; $body)
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat:term => $body))
  let mut body ← `(match $x:ident with $alts:matchAlt*)
  for l in (← localInstances all argNames).reverse do
    body ← `(let $l:letDecl; $body)
  let binders ← mkBinders ind argNames
  let ty ← mkInductiveApp ind argNames
  `(partial def $(mkIdent n.emit):ident $binders:bracketedBinder*
      ($x : $ty) ($o : VellvmDriver.Out) : VellvmDriver.Out := $body)

/-- The decoder of one type: `partial def decode params [RocqRepr α…] (s : DState) : Except String
(T params × DState)`, by `Decode.ctor` and one decoder of the arguments for each constructor. -/
def mkDecode (n : Names) (all : Array Names) (argNames : Array Name) : TermElabM Command := do
  let env ← getEnv
  let ind := n.ind
  let ty ← mkInductiveApp ind argNames
  -- the decoder of each constructor's arguments, and the names it is printed under
  let mut keys : Array (String × Array Nat) := #[]   -- name ↦ constructors, in order
  let mut decs : Array Stx := #[]
  for k in [0:ind.ctors.length] do
    let ctorName := ind.ctors[k]!
    let ctor ← getConstInfoCtor ctorName
    let ss ← match steps (templateOf env ind.name ctor) with
      | .ok ss => pure ss
      | .error e => throwError "template of {ctorName}: {e}"
    let some (Step.ident head) := ss[0]? | throwError "the template of {ctorName} must start with a name"
    let args := (Array.range ctor.numFields).map fun i => mkIdent (Name.mkSimple s!"a{i}")
    let hole : Stx ← `(_)
    let params := (Array.range ctor.numParams).map fun _ => hole
    let mut present : Array Nat := #[]
    for s in ss[1:] do
      if let .field i _ := s then present := present.push i
    let missing := (Array.range ctor.numFields).filter (!present.contains ·)
    let mut body ←
      if missing.isEmpty then `(pure (@$(mkCIdent ctorName):ident $params* $args*))
      else
        let fieldNames ← ctorFieldNames ctor
        let lost := ", ".intercalate (missing.map (toString fieldNames[·]!)).toList
        let msg := s!"the dump lacks the argument `{lost}` of `{ctorName.getString!}`: \
          ReprAST does not print it"
        `(throw $(quote msg))
    for s in ss[1:].toArray.reverse do
      match s with
      | .ident t => body ← `(do VellvmDriver.Decode.expectIdent $(quote t); $body:term)
      | .comma => body ← `(do VellvmDriver.Decode.expectComma; $body:term)
      | .field i k =>
        let fn := mkCIdent (codecFns k).2
        body ← `(do let $(args[i]!):ident ← $fn:ident; $body:term)
    decs := decs.push (← `(($body : VellvmDriver.DecodeM $ty)))
    for key in [head, ctorName.getString!] do
      match keys.findIdx? (·.1 == key) with
      | some j => unless keys[j]!.2.contains k do keys := keys.modify j fun (s, ks) => (s, ks.push k)
      | none => keys := keys.push (key, #[k])
  -- `if name == "C" then #[decoders of the constructors printed `C`] else …`
  let name := mkIdent `name
  let mut chain ← `(#[])
  for (key, ks) in keys.reverse do
    let ds := ks.map (decs[·]!)
    chain ← `(if $name == $(quote key) then #[$ds,*] else $chain)
  let tyStr := quote ind.name.getString!
  let st := mkIdent `s
  let mut body ← `(StateT.run (VellvmDriver.Decode.ctor $tyStr (fun $name:ident => $chain) false) $st)
  for l in (← localInstances all argNames).reverse do
    body ← `(let $l:letDecl; $body)
  let binders ← mkBinders ind argNames
  `(partial def $(mkIdent n.decode):ident $binders:bracketedBinder*
      ($st : VellvmDriver.DState) : Except String ($ty × VellvmDriver.DState) := $body)

/-- The commands for the mutual block of `indVal`: a `mutual` block with the printers and
decoders of all its types, and their instances. -/
def mkCmds (indVal : InductiveVal) : TermElabM (Array Command) := do
  let mut names : Array Names := #[]
  for t in indVal.all do
    let ind ← getConstInfoInduct t
    if ind.numIndices != 0 then throwError "deriving RocqRepr: {t} has indices"
    let inst ← mkUniqueInstName t (names.map (·.inst))
    names := names.push { ind, inst, emit := inst ++ `emit, decode := inst ++ `decode }
  let argNames ← mkInductArgNames indVal
  let mut defs : Array Command := #[]
  for n in names do
    defs := defs.push (← mkEmit n names argNames)
    defs := defs.push (← mkDecode n names argNames)
  let block ← `(mutual $defs:command* end)
  let mut cmds := #[block]
  for n in names do
    let binders ← mkBinders n.ind argNames
    let ty ← mkInductiveApp n.ind argNames
    cmds := cmds.push (← `(instance $(mkIdent n.inst):ident $binders:bracketedBinder* :
        VellvmDriver.RocqRepr $ty :=
          ⟨$(mkIdent n.emit), fun s => $(mkIdent n.decode) s⟩))
  return cmds

def mkRocqReprHandler (declNames : Array Name) : CommandElabM Bool := do
  unless ← declNames.allM isInductive do return false
  let mut done : NameSet := {}
  for declName in declNames do
    let indVal ← getConstInfoInduct declName
    let key := indVal.all.head!
    if done.contains key then continue
    done := done.insert key
    let cmds ← liftTermElabM <| mkCmds indVal
    for cmd in cmds do
      trace[Elab.Deriving.rocqRepr] "{cmd}"
      elabCommand cmd
  return true

initialize
  registerDerivingHandler ``VellvmDriver.RocqRepr mkRocqReprHandler
  registerTraceClass `Elab.Deriving.rocqRepr

end VellvmDriver.DeriveRocqRepr
