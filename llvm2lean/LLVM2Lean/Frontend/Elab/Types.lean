import LLVM2Lean.Frontend.Raw
import LLVM2Lean.IR.Target
import LLVM2Lean.Frontend.Elab.DefaultLayout

/-!
# Elaboration of types

(docs: types and values, "Types and poison granularity"; reading a module, "Elaboration")

Raw types as written (`Raw.Ty`) to the semantic types `IR.Ty`:

* named struct types `%T` are replaced by their definition (`IR.Ty` is structural); an undefined
  name or a cyclic definition is an error, and so is an opaque type, which has no layout: invalid
  IR where a size or a value is needed, `unsupported` where LLVM accepts a type without a size
  (`elabTyUnsized`);
* `ptr addrspace(N)` is `IR.Ty.ptr N` when the module's target supports space `N`
  (`IR.Target.supports`; x86-64: space 0 only); any other space is rejected;
* the floating-point types are kept as formats (`IR.Ty.fp`): their values are bits (docs: floating
  point, "Values are their bits"); `ppc_fp128`, PowerPC's double-double, is rejected (the semantics
  fixes x86-64 Linux);
* the byte type `bN` (LLVM 23) is `IR.Ty.byte N` when `N` is a multiple of 8; other widths and
  vectors of byte types are rejected;
* scalable vectors, `x86_amx`, `token`, `label`, `metadata` and function types are not
  first-class types of the fragment and are rejected with their spelling.

Elaboration is a function into `Except String`: the elaborator is untrusted (the checker
`Module.wf` gates its output, docs: reading a module, "Elaboration"), but every rejection names the
construct.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean

/-- The rejection of `ppc_fp128`. -/
def ppcFp128Unsupported : String :=
  "unsupported type ppc_fp128: ppc_fp128 is PowerPC's; the semantics fixes x86-64 Linux"

/-- Elaboration results: a value or the first error, as a message for the user. -/
abbrev M := Except String

/-- The spelling of a raw name with its sigil (`%x`, `%1`, `@f`), for messages. -/
def showName (sigil : String) : Raw.Name → String
  | .named s => sigil ++ s
  | .num n => sigil ++ toString n

/-- A short spelling of a raw type, for messages. -/
partial def showTy : Raw.Ty → String
  | .void => "void"
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .fp f => match f with
    | .half => "half" | .bfloat => "bfloat" | .float => "float" | .double => "double"
    | .x86_fp80 => "x86_fp80" | .fp128 => "fp128"
  | .ptr 0 => "ptr"
  | .ptr a => s!"ptr addrspace({a})"
  | .vec sc n t => s!"<{if sc then "vscale x " else ""}{n} x {showTy t}>"
  | .arr n t => s!"[{n} x {showTy t}]"
  | .struct p fs =>
    let body := "{ " ++ ", ".intercalate (fs.map showTy) ++ " }"
    if p then "<" ++ body ++ ">" else body
  | .named n => showName "%" n
  | .fn r ps va =>
    s!"{showTy r} ({", ".intercalate (ps.map showTy ++ if va then ["..."] else [])})"
  | .label => "label"
  | .metadata => "metadata"
  | .token => "token"
  | .x86_amx => "x86_amx"
  | .ppc_fp128 => "ppc_fp128"

/-- The spelling of an elaborated type, for messages. -/
partial def showIRTy : IR.Ty → String
  | .void => "void"
  | .int w => s!"i{w}"
  | .byte w => s!"b{w}"
  | .fp f => showTy (.fp f)
  | .ptr 0 => "ptr"
  | .ptr a => s!"ptr addrspace({a})"
  | .vec n t => s!"<{n} x {showIRTy t}>"
  | .arr n t => s!"[{n} x {showIRTy t}]"
  | .struct p fs =>
    let body := "{ " ++ ", ".intercalate (fs.map showIRTy) ++ " }"
    if p then "<" ++ body ++ ">" else body

/-- The text of a name without its sigil: what `IR` keeps, for messages and to recognise library
functions by name (`IR.Decl.builtin?`, `IR.Decl.isStdLib`); `@0` and `@"0"` have the same text. -/
def nameStr : Raw.Name → String
  | .named s => s
  | .num n => toString n

/-- What type elaboration needs from the module: the named type definitions, for resolution,
the widest integer type the module's data layout lays out as the semantics does (`none`: all
of them), and the target, whose address spaces the pointer types may use. Under the x86-64 layout of LLVM < 18 (`Elab.legacyDataLayout`), which has no `i128:128`
spec, an integer wider than 64 bits takes the largest spec, `i64:64`, so it is 8-aligned where the
semantics (`IR.intAlign`) makes it 16-aligned: such a type is rejected, never laid out silently
differently. -/
structure TypeDefs where
  named : List (Raw.Name × Raw.TypeDef) := []
  maxIntWidth : Option Nat := none
  /-- The module's target, which fixes the address spaces a pointer type may have. -/
  target : IR.Target := .x86
  /-- The module states no data layout and targets x86-64: LangRef's default specifications lay
  it out (`Elab.defaultLayout`). The front end has rejected it if a type it lays out in memory
  depends on that (`Elab.checkDefaultLayout`); what is left is the ABI alignment a `load` or
  `store` without `align` takes (`TypeDefs.abiAlign`). -/
  defaultSpecs : Bool := false

/-- The ABI alignment of `t` under the module's layout: LangRef's default specifications' under
`defaultSpecs` (`i64` 4-aligned, `LangRef c46feed:3721`), else x86-64's (`IR.Ty.abiAlign`). An
omitted `align` on a `load` or `store` means "the ABI alignment for the target"
(`LangRef c46feed:12413-12414`, `:12553-12554`), as `LLParser` fills it in from the module's
layout. -/
def TypeDefs.abiAlign (defs : TypeDefs) (t : IR.Ty) : Nat :=
  if defs.defaultSpecs then (defaultLayout t).align else t.abiAlign

mutual
/-- Elaborate a type. `fuel` bounds the depth of named-type unfoldings, so that a cyclic
definition (`%T = type { %T }`, which LLVM rejects) ends in an error instead of looping; the
number of definitions plus one suffices for any acyclic set. `unsized`: the type is at a position
where LLVM accepts a type without a size (`elabTyUnsized`), kept through arrays and structs; an
opaque type there is valid IR the semantics cannot lay out (`unsupported`), elsewhere invalid IR
(llvm-as rejects it). -/
def elabTyF (defs : TypeDefs) (unsized : Bool) : Nat → Raw.Ty → M IR.Ty
  | _, .void => pure .void
  | _, .int w =>
    if w = 0 then throw "type i0 is invalid"
    else if defs.maxIntWidth.any (· < w) then
      if defs.target == .nvptx then
        throw s!"unsupported type i{w} on nvptx64: its data layout (i256:256) aligns it to 32 \
          bytes, the semantics to 16"
      else
        throw s!"unsupported type i{w} under the data layout without i128:128 (LLVM < 18): it is \
          8-aligned there and 16-aligned in the semantics"
    else pure (.int w)
  | _, .fp f =>
    if f == .x86_fp80 && defs.target != .x86 then
      throw s!"unsupported type x86_fp80 on {defs.target.name}: it is x86's"
    else pure (.fp f)
  | _, t@(.ptr a) =>
    if defs.target.supports a then pure (.ptr a)
    else throw s!"unsupported type {showTy t}: only the address spaces of the target \
      ({defs.target.name}) are supported"
  | fuel, v@(.vec false n t) => do
    if n = 0 then throw "vector type with zero elements"
    let e ← elabTyF defs false fuel t
    if e matches .byte _ then
      throw s!"unsupported type {showTy v}: vectors of byte types are out of scope"
    return .vec n e
  | _, t@(.vec true ..) => throw s!"unsupported type {showTy t}: scalable vectors are out of scope"
  | fuel, .arr n t => return .arr n (← elabTyF defs unsized fuel t)
  | fuel, .struct p fs => return .struct p (← elabTysF defs unsized fuel fs)
  | 0, .named n => throw s!"named type {showName "%" n} has a cyclic definition"
  | fuel + 1, .named n => match ((defs.named.find? (·.1 == n)).map (·.2) : Option Raw.TypeDef) with
    | some (.ty t) => elabTyF defs unsized fuel t
    | some .opaque =>
      if unsized then
        throw s!"unsupported opaque type {showName "%" n}: it has no layout, which the semantics \
          needs here"
      else throw s!"opaque type {showName "%" n} has no layout"
    | none => throw s!"undefined type {showName "%" n}"
  | _, t@(.byte w) =>
    -- A value of a byte type is its memory bytes (`IR.Val.byte`): other widths are out of the
    -- fragment (docs: types and values, "Byte types at whole bytes only").
    if w % 8 == 0 then pure (.byte w)
    else throw s!"unsupported type {showTy t}: byte types whose width is not a multiple of 8"
  | _, .x86_amx => throw "unsupported type x86_amx"
  | _, .ppc_fp128 => throw ppcFp128Unsupported
  | _, .token => throw "unsupported type token"
  | _, .label => throw "type label is not a value type"
  | _, .metadata => throw "type metadata is not a value type"
  | _, t@(.fn ..) => throw s!"function type {showTy t} is not a value type"
def elabTysF (defs : TypeDefs) (unsized : Bool) : Nat → List Raw.Ty → M (List IR.Ty)
  | _, [] => pure []
  | fuel, t :: ts => return (← elabTyF defs unsized fuel t) :: (← elabTysF defs unsized fuel ts)
end

/-- Elaborate a type of module `m`. -/
def elabTy (defs : TypeDefs) (t : Raw.Ty) : M IR.Ty := elabTyF defs false (defs.named.length + 1) t

/-- Elaborate a type at a position where LLVM accepts a type without a size: the value type of an
external global, a function's result, the type of `sret` (llvm-as accepts an opaque type there,
and rejects it in a `load`, an `alloca`, a `getelementptr`, an argument or a constant). An opaque
type there is `unsupported` (`elabTyF`). -/
def elabTyUnsized (defs : TypeDefs) (t : Raw.Ty) : M IR.Ty :=
  elabTyF defs true (defs.named.length + 1) t

/-- A type as LLVM holds it: a named type whose definition is not a struct is that definition
(`LLParser::parseNamedType`: `%A = type [8 x i8]` names no type of its own), at any depth; a
named struct stays named (it is not the literal struct of its fields). -/
partial def aliasFreeTy (named : List (Raw.Name × Raw.TypeDef)) : Raw.Ty → Raw.Ty :=
  go (named.length + 1)
where
  go : Nat → Raw.Ty → Raw.Ty
    | k + 1, .named n => match named.lookup n with
      | some (.ty (.struct ..)) => .named n
      | some (.ty t) => go k t
      | _ => .named n
    | k, .vec sc n t => .vec sc n (go k t)
    | k, .arr n t => .arr n (go k t)
    | k, .struct p fs => .struct p (fs.map (go k))
    | k, .fn r ps va => .fn (go k r) (ps.map (go k)) va
    | _, t => t

/-- Elaboration options. The default is the elaborator.

* `pending`: produce the constructs the syntax carries but whose semantics (`IR/Sem`) does not
  check exactly yet; none today. (`norecurse`, the empty `range`, `Intrinsic.assumeAlign`,
  `initializes` and `inrange` were pending; the semantics now checks them, the last two with
  "based on" roots.)
* `assumeUnmodelled` is **unsound** and exists only to measure coverage ("what else would be
  rejected if the syntax carried these facts"): it drops the callee guarantees on definitions
  (`allocsize`, `allockind`, `norecurse`, …) instead of rejecting them, and implies `pending`
  for the other constructs.

The next two are **proof modes**: they only reject more, and a module they accept elaborates as
by default.

* `requireTarget`: the module must state its target, `target datalayout` and `target triple`,
  and the triple must be x86-64 Linux with the GNU environment (`Elab.strictTripleOk`). By default
  a module without a triple is read as x86-64 Linux (docs: modules and global values, "Modules
  without a data layout or triple"), and one without a layout with LangRef's default specifications
  (LangRef c46feed:3708-3729: `i64:32:64`), as LLVM reads it: a `load` or `store` without `align`
  takes their ABI alignment (`TypeDefs.abiAlign`), and a module whose memory layout would depend on
  them is refused (`checkDefaultLayout`); the triple test (`Elab.tripleError?`) admits every triple
  LLVM reads as x86-64 Linux with the same layout, so also the C libraries `-musl`, `-android`,
  `-ohos`. `ll_def` and `ll_module%` elaborate in this mode (`IR.llOptions`).
* `noAliasMd`: the module must carry no alias metadata (`Frontend.aliasMdAllKinds`), which the
  elaborator would drop (`Frontend.strip`, `llvm2lean-run --require-no-alias-md`).

The last one widens the fragment:

* `gpu`: admit the GPU target `nvptx64` (`IR.Target.nvptx`, triple `nvptx64-<vendor>-<os>`, with
  the data layout Clang writes for it, `Elab.nvptxDataLayout`): its address spaces, and its GPU
  constructs, which are elaborated and recorded but not run (`IR/Syntax/Gpu.lean`: kernels and
  their launch annotations, the GPU intrinsics, `convergent`, the globals whose object the launch
  gives). The launch that runs a kernel is a later stage. -/
structure Options where
  assumeUnmodelled : Bool := false
  pending : Bool := false
  requireTarget : Bool := false
  noAliasMd : Bool := false
  gpu : Bool := false

/-- Whether the constructs awaiting their semantics are produced (`Options.pending`). -/
def Options.allowPending (o : Options) : Bool := o.pending || o.assumeUnmodelled

/-- Prefix an error message with its context (`in function @f: …`). -/
def withCtx {α : Type} (ctx : String) (x : M α) : M α :=
  match x with
  | .ok a => .ok a
  | .error e => .error s!"{ctx}: {e}"

end LLVM2Lean.Frontend.Elab
