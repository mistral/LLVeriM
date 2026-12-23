import LLVM2Lean.Frontend.Elab.Verify
import LLVM2Lean.Frontend.Elab.Asm
import LLVM2Lean.Frontend.Elab.DefaultLayout
import LLVM2Lean.Frontend.Strip
import LLVM2Lean.IR.Syntax.StdLib

/-!
# Elaboration of modules (docs: reading a module, "Elaboration")

Index assignment, then elaboration of every entity:

* global variables, in source order, are `GlobalId`s; defined functions `FnId`s; declared
  functions other than `llvm.*` `DeclId`s; `llvm.*` declarations are intrinsics (`Elab.Intrinsics`),
  no-ops whose calls are dropped (`llvm.dbg.*`, `llvm.donothing`), or names that are rejected
  where used;
* an alias of a global name (`@a = alias T, ptr @g`) denotes that name; other aliases, ifuncs,
  aliases with an interposable linkage, and `unnamed_addr` aliases of a name whose address is
  observable are rejected where used;
* every defined function's blocks are numbered first (reverse post-order, `Elab.Cfg`), so that
  `blockaddress` constants anywhere in the module resolve to labels; an unreachable block whose
  address is taken gets a label after the reachable ones, with an address and no code
  (`IR.Func.deadLabels`);
* the unreachable blocks, which the module does not keep, are checked last, against the
  elaborated module (`Elab.Dead`): LLVM rejects an invalid instruction wherever it is; so are the
  constants in metadata and in aliases, which no definition uses (`checkUnusedConsts`);
* before all this, the rules of LLVM's verifier on attributes, calling conventions, aliases and
  linkages are checked on the raw module (`Elab.Verify`), and every declared intrinsic of the
  fragment has a signature its name allows, used or not (`Verifier::visitFunction`,
  `Intrinsic::isSignatureValid`).

**Proof modes** (`Options`, `checkProofMode`), checked first: `requireTarget` rejects a module
that does not state its data layout and triple, or whose triple is not x86-64 Linux GNU
(`strictTripleOk`), or `nvptx64-nvidia-cuda` under `gpu`; `noAliasMd` rejects one that carries alias
metadata (`Frontend.strip`).

**The target** (`targetOf`): x86-64 Linux by default (`tripleError?`); with `Options.gpu`, also
`nvptx64` (`IR.Target.nvptx`), with its data layout (`nvptxDataLayout`). The target fixes which
address spaces the types, globals and accesses may use (`TypeDefs.target`, `elabGlobal`): a space
the target does not have, an external global in a space other than 0 (but dynamic shared memory),
and a `nvptx64` integer wider than 128 bits (its layout aligns `i256` to 32 bytes) are
refused. A global of a read-only space is read-only (`IR.Global.isConst`).

**The GPU constructs** (`nvptx64`, `IR/Syntax/Gpu.lean`), elaborated and not run (the launch is a
later stage): kernels, the definitions of convention `ptx_kernel`, with their launch annotations
(`IR.Module.kernels`, `Elab.launchBounds`); the GPU intrinsics (`Elab.gpuIntrinsicOf?`);
`convergent` on definitions, on calls to definitions and on calls of GPU intrinsics
(`IR.FnAttrs.convergent`); the globals whose object the launch gives, with their kind
(`IR.GlobalKind`: `externally_initialized` globals, CUDA's built-in variables, dynamic shared
memory). The legacy `!nvvm.annotations` are refused.

**Rejected at module level** (never dropped): a definition of an `llvm.*` function (LLVM's
verifier rejects it), module-level inline assembly, a target other than x86-64 Linux and, under
`Options.gpu`, `nvptx64` (the data layout is fixed; the triple test is
`tripleError?`; docs: modules and global values, "The two targets"), `thread_local` globals,
`externally_initialized` globals outside the GPU mode, address spaces the target does not have,
global constructors/destructors (`llvm.global_ctors`/`dtors`: code that runs before or after
`main`), interposable linkages (`weak`, `linkonce`, `common`, `extern_weak` but for CUDA's built-in
variables in the GPU mode, `available_externally`: the definition the program runs may not be this
one), `appending` linkage but for `@llvm.used` and `@llvm.compiler.used` (the program's array may
hold other modules' elements, `checkSymbol`), a definition other than `linkonce_odr`/`weak_odr`
or local in a comdat the linker may deduplicate (`checkComdats`), and,
under the module flag `"thread-model"="single"`, an `nvptx64` module or a declaration of
`pthread_create` (`checkThreadModel`). `!callback` on a definition is rejected (`checkDefinitionMd`).

**Rejected where the semantics cannot be exact** (docs: reading a module, "Refused where the
semantics cannot be exact"; coverage, "Where the semantics answers unsupported"): `!absolute_symbol`
on a global (`checkAbsoluteSymbol`), a `syncscope("singlethread")` access in a module that may run
more than one thread (`checkSingleThreadScope`), a definition under the name and prototype of a
library function LLVM recognises (`checkLibcDefinitions`; `malloc`, `calloc`, `strdup` and
`strndup`, `allocLibName`, are left to `checkEmittedCalls`), a zeroed variant
(`"alloc-variant-zeroed"`) that the module defines (`checkZeroedVariants`), a module that
defines a replaceable C++ allocation function where LLVM's own calls may reach it, that defines
`calloc`, `malloc` or `strdup` where a call LLVM writes may reach it (`X1` to `X3`), that defines
one of those four names at a prototype that LLVM's passes may make the library's (`X7`), or has
an alias under a library function's name (`checkEmittedCalls`), and a module
without a data layout that lays out in memory a type whose layout LangRef's default
specifications and x86-64's differ on (`checkDefaultLayout`).

Kept: a global's `align`, whether its linkage is `linkonce_odr`/`weak_odr` (`IR.Global.odr`) and
whether it has a section (`IR.Global.inSection`), which decide its alignment
(`IR.Global.blockAlign`), and, for a definition, whether LLVM infers attributes from it
(`IR.FnAttrs.noInfer`: not under `linkonce_odr`, `weak_odr`, or without `dso_local` under the
`SemanticInterposition` module flag). Dropped: linker and code-generation properties (section
names, comdats, partitions, visibility, DLL storage, code models,
function alignment hints, `llvm.used`/`llvm.compiler.used`), module-level metadata, and the
attachments of functions and globals (`!dbg`, `!prof`, `!type`, a declaration's `!callback`, …),
except `!callback` on a definition and `!absolute_symbol`. The link-level facts a proof takes from the other modules
(`odr` definitions, declarations' sections, aliases, definitions interposable under the
`SemanticInterposition` module flag, which are run as written) are listed by
`llvm2lean-run --assumptions`.
-/

namespace LLVM2Lean.Frontend.Elab

open LLVM2Lean FVM

/-- The data layout of the fixed target (docs: modules and global values, "The data layout"), as
Clang 23 writes it. -/
def targetDataLayout : String :=
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

/-- The x86-64 Linux data layout Clang wrote before LLVM 18: `targetDataLayout` without the
`i128:128` spec. The two lay out every type alike except the integers wider than 64 bits (8-aligned
here, after the largest spec `i64:64`, `DataLayout::getIntegerAlignment`), so a module with this
layout is accepted and any such integer type in it is rejected (`TypeDefs.maxIntWidth`). -/
def legacyDataLayout : String :=
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"

/-- The data layout Clang 23 writes for `nvptx64-nvidia-cuda`. With the default specifications it
fills in (`LangRef c46feed:3708-3729`), it lays out every type of the fragment as
`targetDataLayout` does, except the integers wider than 128 bits (`i256:256`), which are rejected
(`TypeDefs.maxIntWidth`), and `x86_fp80`, which is x86's: every pointer of the supported spaces
is 64 bits (`p6:32:32` is tensor memory, space 6, out of `IR.Target.nvptx`'s table). -/
def nvptxDataLayout : String := "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"

/-- Special globals the linker reads and the program does not: dropped. -/
def linkerGlobals : List String := ["llvm.used", "llvm.compiler.used"]

/-- Linkages whose definition may be replaced at link time by another one. -/
def interposable : Raw.Linkage → Option String
  | .weak => some "weak"
  | .linkonce => some "linkonce"
  | .common => some "common"
  | .extern_weak => some "extern_weak"
  | .available_externally => some "available_externally"
  | _ => none

/-- The rejections of a symbol's linkage and storage: an interposable linkage (`interposable`),
`appending`, `thread_local`. "When two global variables with appending linkage are linked
together, the two global arrays are appended together" (`LangRef c46feed:272-281`), in an order the
link decides, so the program's array may hold other modules' elements, before this module's: its
contents and size are not this module's. LangRef adds that the linkage "can only be used for
variables like `llvm.global_ctors` which llvm interprets specially", and the special variables are
handled before (`@llvm.used` and `@llvm.compiler.used` dropped, `linkerGlobals`;
`@llvm.global_ctors` and `@llvm.global_dtors` rejected, `elabModuleFull`). -/
def checkSymbol (what : String) (s : Raw.Symbol) : M Unit := do
  if let some l := s.linkage then
    if let some l := interposable l then
      throw s!"unsupported {l} linkage of {what}: the definition may be replaced at link time"
    if l == .appending then
      throw s!"unsupported appending linkage of {what}: the linker appends the arrays of every \
        module that defines it, so the program's array may hold other modules' elements"
  if s.threadLocal.isSome then throw s!"unsupported thread_local {what}"

/-- **A definition in a comdat the linker may deduplicate is refused**, unless its linkage is
`linkonce_odr` or `weak_odr`, or local (`private`, `internal`). "For selection kinds other than
`nodeduplicate`, only one of the duplicate comdats may be retained by the linker and the members of
the remaining comdats must be discarded" (`LangRef c46feed:1180-1182`): another module's comdat of
the same name may be kept and this module's members discarded, so a definition of the program may
be another module's, whatever its own linkage (an `external` one included). An `odr` member's
replacement is equivalent (the `odr` reading, `IR.Global.odr`); any other member's is not known.

A member with local linkage is this module's own. Another module cannot define it: a local symbol
binds only within its object file. If the linker discards this module's comdat, a reference to the
member from outside the comdat cannot link, and the references from inside come from members this
check judges [recalled: ld.bfd and lld reject a relocation against a discarded section]. LLVM
23.1.6's verifier accepts a private comdat member except on COFF (`Verifier.cpp:1775-1782`, under
`TT.isOSBinFormatCOFF()`), where "non-`nodeduplicate` selection kinds need a non-local linkage
COMDAT symbol" (`LangRef c46feed:1200-1204`). The front end reads only ELF targets
(`tripleError?`), so the case does not arise. Comdats are dropped otherwise (code generation). -/
def checkComdats (rm : Raw.Module) : M Unit := do
  let dedup (own : String) : Option Raw.ComdatRef → Bool
    | none => false
    | some c =>
      let n := match c with | .self => own | .named s => s
      (rm.comdats.lookup n).any (· != .nodeduplicate)
  let kept (l : Option Raw.Linkage) : Bool :=
    l == some .linkonce_odr || l == some .weak_odr || l == some .«private» || l == some .internal
  for g in rm.globals do
    if g.init.isSome && dedup (nameStr g.name) g.comdat && !kept g.sym.linkage then
      throw s!"unsupported global {showName "@" g.name} in a comdat the linker may deduplicate: \
        another module's comdat of the same name may replace it"
  for f in rm.functions do
    if f.body.isSome && dedup (nameStr f.name) f.comdat && !kept f.sym.linkage then
      throw s!"unsupported function {showName "@" f.name} in a comdat the linker may deduplicate: \
        another module's comdat of the same name may replace it"

/-- The symbol table: indices of globals, definitions, declarations; intrinsic names (with the
GPU intrinsics under `gpu`, `intrinsicSym?`). -/
def buildSyms (rm : Raw.Module) (gpu : Bool := false) : M (Std.HashMap Raw.Name Sym) := do
  let mut syms : Std.HashMap Raw.Name Sym := {}
  let mut g := 0
  for gv in rm.globals do
    match gv.name with
    | .named n =>
      if linkerGlobals.contains n then
        syms := syms.insert gv.name (.unsupported s!"@{n} is a linker-only global")
        continue
    | _ => pure ()
    syms := syms.insert gv.name (.global g)
    g := g + 1
  let mut f := 0
  let mut d := 0
  for fn in rm.functions do
    let name := nameStr fn.name
    if fn.body.isSome then
      -- LLVM's verifier: "llvm intrinsics cannot be defined!" (`Verifier.cpp:3215-3217` at
      -- `llvmorg-23.1.3`; a name starting with `llvm.` is an intrinsic, `Function::isIntrinsic`).
      -- Accepting the definition would run it where the intrinsic is meant.
      if name.startsWith "llvm." then throw s!"llvm intrinsics cannot be defined: @{name}"
      syms := syms.insert fn.name (.func f)
      f := f + 1
    else match Asm.syscallNamed? name, intrinsicSym? name gpu with
      -- The declaration `Asm.recognise` adds for a recognised `syscall` template: an intrinsic
      -- without an `llvm.` name (`Asm.syscallName`), under which it refuses any other symbol.
      | some (n, mem), _ => syms := syms.insert fn.name (.intrinsic (.syscall n mem))
      | none, some s => syms := syms.insert fn.name s
      | none, none =>
        syms := syms.insert fn.name (.decl d)
        d := d + 1
  -- The blocks whose address is not observable (`IR.Global.unnamedAddr` constants and
  -- `IR.Module.unnamedFns`, `IR.initModule`), by symbol.
  let unnamedGlobals := rm.globals.filterMap fun gv =>
    if gv.isConstant && gv.sym.unnamedAddr.isSome then some gv.name else none
  let unnamedFns := (rm.functions.filter (·.body.isSome)).filterMap fun fn =>
    if fn.sym.unnamedAddr.isSome then some fn.name else none
  let mut unnamed : Std.HashSet Raw.Name := (unnamedGlobals ++ unnamedFns).foldl (·.insert ·) {}
  for a in rm.aliases do
    let what := if a.ifunc then "ifunc" else "alias"
    let name := showName "@" a.name
    let s : Sym := match a.aliasee with
      | .global n =>
        if a.ifunc then .unsupported s!"unsupported {what} {name}"
        -- LangRef c46feed:1131-1134: an alias that may be replaced at link time cannot be
        -- replaced by its aliasee; as for a definition (`checkSymbol`), the one that runs may
        -- not be this one.
        else if let some l := a.sym.linkage.bind interposable then
          .unsupported s!"unsupported {l} linkage of alias {name}: the definition may be \
            replaced at link time"
        else match syms.get? n with
          | none => .unsupported s!"unsupported {what} {name}"
          | some s =>
            -- An `unnamed_addr` alias is "only guaranteed to point to the same content"
            -- (LangRef c46feed:1109-1111): it may have another address than its aliasee, which
            -- the semantics cannot give it, unless the aliasee's address is not observable
            -- either.
            if a.sym.unnamedAddr.isSome && !unnamed.contains n then
              .unsupported s!"unsupported {what} {name} with unnamed_addr of {showName "@" n}, \
                whose address is observable: the alias may have another address"
            else s
      | _ => .unsupported s!"unsupported {what} {name}"
    if unnamed.contains (match a.aliasee with | .global n => n | _ => a.name) then
      unnamed := unnamed.insert a.name
    syms := syms.insert a.name s
  return syms

/-- **The symbols the environment cannot name** (`IR.Module.localGlobals`, `IR.Module.localFns`;
read by `IR.Module.namedBlocks`; docs: calls, "Blocks the environment can name"):
the globals and the definitions of `internal` or `private` linkage (LangRef
c46feed:216-227: "only directly accessible by objects in the current module"; `internal`
"corresponds to the notion of the `static` keyword in C"), except those code outside the module
can still reach by name:
* every global value the aliasee constant of an alias or ifunc of another linkage refers to (a
  plain alias, a `getelementptr` or cast of one, `dso_local_equivalent`, `no_cfi`, an ifunc's
  resolver, whatever the alias's own linkage: weak and linkonce ones too), through chains of
  aliases in any order of the file;
* every global value `@llvm.used` or `@llvm.compiler.used` lists ("potentially accessible from
  outside the module", `:879-884`; to be treated as referenced by something the compiler cannot
  see, `:10420-10426`), through casts, `getelementptr`s and aliases. -/
def localSyms (rm : Raw.Module) (syms : Std.HashMap Raw.Name Sym) :
    List IR.GlobalId × List IR.FnId := Id.run do
  let isLocal (l : Option Raw.Linkage) : Bool := l == some .internal || l == some .private
  let leafNames (v : Raw.Value) : List Raw.Name :=
    (valueLeaves v).filterMap fun
      | .global n | .dsoLocalEquivalent n | .noCfi n | .blockAddress n _ => some n
      | _ => none
  let used := rm.globals.filter fun gv =>
    gv.name matches .named "llvm.used" | .named "llvm.compiler.used"
  let roots := ((rm.aliases.filter (!isLocal ·.sym.linkage)).map (·.aliasee) ++
    used.flatMap (·.init.toList)).flatMap leafNames
  let mut named : Std.HashSet Raw.Name := roots.foldl (·.insert ·) {}
  -- Alias chains: a named alias names what its aliasee refers to (a fixpoint, one round per alias).
  for _ in [0:rm.aliases.length] do
    for a in rm.aliases do
      if named.contains a.name then
        named := (leafNames a.aliasee).foldl (·.insert ·) named
  return (rm.globals.filterMap fun gv => match syms.get? gv.name with
      | some (.global g) => if isLocal gv.sym.linkage && !named.contains gv.name then some g else none
      | _ => none,
    rm.functions.filterMap fun fn => match syms.get? fn.name with
      | some (.func f) => if isLocal fn.sym.linkage && !named.contains fn.name then some f else none
      | _ => none)

/-- **The attachments of a definition** (`define … !k !N`), which are otherwise dropped with
those of declarations and globals (module docstring). `!callback` (LangRef c46feed:7954-7968)
restricts the broker, the annotated function: it may not inspect or modify the arguments it
passes through to the callback, even when it does not call it, and LLVM optimises callers and
callees on it (the Attributor). On a declaration that restricts the environment, so dropping it
leaves the environment more behaviours (docs: calls, "External calls are environment frames"); on a
definition it restricts the module's own code, which the semantics does not check: rejected. -/
def checkDefinitionMd (fn : Raw.Function) : M Unit := do
  if fn.md.any (·.1 == "callback") then
    throw "unsupported !callback on a definition: the broker may not inspect or modify its \
      pass-through arguments, which the semantics does not check (a violation is UB)"

/-- The initialiser is all zeros: `Constant::isNullValue`, also of an array or a structure of
zeros, which `LLParser` makes a `zeroinitializer` (`ConstantArray::get`, `ConstantStruct::get`). -/
partial def zeroInit : IR.Const → Bool
  | .arr _ cs | .struct _ cs => cs.all zeroInit
  | c => isNullValue c

/-- The initialiser of a global of a space the target does not initialise (`ASInfo.staticInit`:
NVPTX's shared and local memory). `llc` drops an all-zero initialiser, so the object starts
uninitialised: it is read as `undef`, which the semantics reads as poison (every value the
uninitialised memory may hold, and more). `llc` rejects any other initialiser ("initial value of
… is not allowed in addrspace(N)"), and so does the front end (refused, the IR being valid);
`undef` and `poison` are kept. -/
def staticInitOf (target : IR.Target) (space : IR.AddrSpace) (t : IR.Ty) :
    Option IR.Const → M (Option IR.Const)
  | none => pure none
  | some c =>
    if target.staticInit space || c matches .undef _ | .poison _ then pure (some c)
    else if zeroInit c then pure (some (.undef t))
    else throw s!"unsupported initialiser of a global in address space {space}: {target.name} \
      does not initialise that space, and llc rejects an initialiser other than zero, undef or \
      poison there"

/-- CUDA's built-in variables (`IR.GlobalKind.builtinVar`, `__clang_cuda_builtin_vars.h:104-109`
at `llvmorg-23.1.3`). -/
def cudaBuiltinVars : List String := ["threadIdx", "blockIdx", "blockDim", "gridDim"]

/-- **A CUDA built-in variable as Clang declares it** (`IR.GlobalKind.builtinVar`), in the GPU
mode: `@<v> = extern_weak … addrspace(1) global %struct.__cuda_builtin_<v>_t`, without
initialiser, for `v` one of `cudaBuiltinVars`. Only this declaration escapes the rejection of
`extern_weak` (`checkSymbol`). -/
def builtinVar? (mc : ModCtx) (gv : Raw.GlobalVar) : Bool :=
  mc.gpu && gv.sym.linkage == some .extern_weak && gv.init.isNone && gv.addrSpace == some 1 &&
    !gv.externallyInitialized && match gv.name, gv.ty with
    | .named v, .named (.named t) => cudaBuiltinVars.contains v && t == s!"struct.__cuda_builtin_{v}_t"
    | _, _ => false

/-- Elaborate a global variable. In the GPU mode (`ModCtx.gpu`), three kinds of global whose
object the launch gives are kept with their kind (`IR.GlobalKind`): a CUDA built-in variable
(`builtinVar?`), dynamic shared memory (an external global of type `[0 x T]` in space 3) and an
`externally_initialized` global, whose initialiser is kept but is not its initial value. Without
the GPU mode the last is refused (its initial value is unknown), and the others cannot occur
(an `extern_weak` linkage and a space other than 0 are rejected). Any other external global in a
space other than 0 is refused: its object is another module's. -/
def elabGlobal (mc : ModCtx) (gv : Raw.GlobalVar) : M IR.Global := do
  let builtin := builtinVar? mc gv
  if builtin then
    if gv.sym.threadLocal.isSome then throw "unsupported thread_local global"
  else checkSymbol "global" gv.sym
  let target := mc.types.target
  let space := gv.addrSpace.getD 0
  unless target.supports space do
    throw s!"unsupported global in address space {space}: only the address spaces of the target \
      ({target.name}) are supported"
  let dyn := mc.gpu && space == 3 && gv.init.isNone && !gv.externallyInitialized &&
    (gv.ty matches .arr 0 _)
  if space != 0 && gv.init.isNone && !builtin && !dyn then
    throw s!"unsupported external global in address space {space}: its object is another \
      module's (dynamic shared memory is an external [0 x T] in space 3)"
  if gv.externallyInitialized && !mc.gpu then
    throw "unsupported externally_initialized global: its initial value is unknown"
  -- An external global's value type may have no size (`elabTyUnsized`).
  let t ← if gv.init.isNone then elabTyUnsized mc.types gv.ty else mc.ty gv.ty
  let kind : IR.GlobalKind :=
    if builtin then .builtinVar else if dyn then .dynShared
    else if gv.externallyInitialized then .externInit else .plain
  let init ← staticInitOf target space t (← gv.init.mapM (elabConst mc t))
  return { name := nameStr gv.name, ty := t, isConst := gv.isConstant || target.readOnly space,
           init, align := gv.align, unnamedAddr := gv.sym.unnamedAddr.isSome
           odr := gv.sym.linkage == some .linkonce_odr || gv.sym.linkage == some .weak_odr, space,
           inSection := gv.«section».isSome, kind }

/-- A stand-in body for a definition that failed to elaborate (coverage reports only): one block
that is `unreachable`, so the rest of the module keeps its indices and can still be checked. -/
def stubFunc (d : IR.Decl) : IR.Func :=
  { d with blocks := #[{ idom := none, inherit := 0, params := d.ty.params, insts := [],
                         term := .unreachable }] }

/-- The typed values of a metadata tree (`!{i32 7}`, a debug record's operand), through nested
trees; a reference `!N` is not followed (the numbered nodes are walked themselves). -/
partial def mdTypedValues : Raw.Md → List Raw.TValue
  | .tuple _ es => es.flatMap mdTypedValues
  | .node _ _ fs => fs.flatMap fun f => match f.val with
    | .md m => mdTypedValues m
    | .list ms => ms.flatMap mdTypedValues
    | _ => []
  | .value ⟨_, .md m⟩ => mdTypedValues m
  | .value v => [v]
  | _ => []

/-- **The constants that elaboration does not otherwise reach**: in metadata (named and numbered
nodes, attachments, debug records, `metadata` operands) and the aliasees of aliases (an alias is
elaborated only where used). `LLParser` types each one and the verifier checks the constant
expressions among them, so each is elaborated at its written type and checked (`Const.wf`), the
result discarded. An aliasee must still be a global value or a constant expression once `LLParser`
has folded it (`Verifier::visitGlobalAlias`: `inttoptr (i64 0 to ptr)` is `null`, neither), which
`Elab.Verify` can only check on its spelling. Only invalid IR rejects (`ErrKind`): an unsupported
constant is not used. Not elaborated: a global value alone (metadata may name an intrinsic, whose
address no instruction may take), and a constant with a `blockaddress` (its block may have no
label). -/
def checkUnusedConsts (mc : ModCtx) (rm : Raw.Module) (m : IR.Module) : M Unit := do
  let check (w : String) (t : Raw.Ty) (v : Raw.Value) : M IR.Const := withCtx w do
    let c ← elabConst mc (← mc.ty t) v
    unless c.wf m do
      throw s!"ill-formed {valueKind v} (`Const.wf`; LLVM: invalid getelementptr indices, or \
        another error on the constant)"
    return c
  for (w, md) in moduleMds rm do
    for tv in (mdTypedValues md).eraseDups do
      match tv.ty, tv.val with
      | .metadata, _ | _, .global _ => pure ()
      | _, v =>
        -- `blockaddress` here may name a block no instruction takes the address of, which has no
        -- label (`Elab.Cfg.addrLabels`).
        if (valueLeaves v).all fun l => !(l matches .local _ | .blockAddress ..) then
          let _ ← orSkip (check w tv.ty v)
  for a in rm.aliases do
    unless a.ifunc || a.aliasee matches .global _ do
      let w := s!"alias {showName "@" a.name}"
      let _ ← orSkip do
        let c ← check w (a.aliaseeTy.getD (.ptr 0)) a.aliasee
        unless c matches .global _ | .func _ | .extern _ | .cast .. | .bin .. | .gep .. do
          throw s!"{w}: its aliasee folds to a constant that is neither a global value nor a \
            constant expression (LLVM: Aliasee should be either GlobalValue or ConstantExpr)"

/-- The components of a module's target triple as LLVM reads them, `(arch, vendor, os, env)`: by
position, the environment and object format being the rest of the string (`Triple::Triple`).
LLVM does not normalise a module's triple: `llvm-as | llvm-dis` keeps `x86_64-linux-gnu`, whose
OS is then `gnu`, and `llc` compiles it as no known OS (its stack guard is the global
`__stack_chk_guard`, not Linux's `%fs:40`); only the Clang driver and `-mtriple` normalise it, to
`x86_64-unknown-linux-gnu`. `none` with fewer than three components: no OS. -/
def tripleParts (t : String) : Option (String × String × String × String) :=
  match t.splitOn "-" with
  | arch :: vendor :: os :: env => some (arch, vendor, os, "-".intercalate env)
  | _ => none

/-- **The default triple test** (docs: modules and global values, "The two targets"): the error for
a triple that LLVM 23.1.3 does not read as x86-64 Linux with the layout `targetDataLayout`, or
`none`. It needs

* the architecture `x86_64`, or `x86_64h` (to LLVM `x86_64` too; the `h` picks a default CPU);
* the OS, the third component, `linux…` (LLVM matches the prefix: a version may follow);
* not an x32 environment, `gnux32…` or `muslx32…`: ILP32, 32-bit pointers (`p:32:32`);
* not a Mach-O or COFF object format, `…macho` (the layout's mangling is then `m:o`) or `…coff`
  (`llc` refuses x86 Linux COFF and XCOFF).

So it admits every vendor and the other LP64 environments, whose layout is the same: none,
`-musl`, `-android`, `-ohos`, `-gnu-elf`. Their C libraries are not glibc, the one the built-ins
model (`IR/Sem/Libc.lean`), so `Options.requireTarget` excludes them (`strictTripleOk`). A triple
of another architecture keeps the short message, which the corpus expectations pin. What `llc`
makes of each probed triple: `LLVM2Lean/Tests/Frontend/Elab/ProofMode.lean`. -/
def tripleError? (t : String) : Option String :=
  let base := s!"unsupported target triple {t}: the semantics fixes x86-64 Linux"
  match tripleParts t with
  | none => some s!"{base}; LLVM reads no operating system in it"
  | some (arch, _, os, env) =>
    if arch != "x86_64" && arch != "x86_64h" then some base
    else if !os.startsWith "linux" then
      some s!"{base}; LLVM reads the operating system {os}, the third component"
    else if env.startsWith "gnux32" || env.startsWith "muslx32" then
      some s!"{base}; the environment {env} is x32, with 32-bit pointers"
    else if env.endsWith "macho" || env.endsWith "coff" then
      some s!"{base}; LLVM reads the object format of {env}, not ELF"
    else none

/-- The triples the default admits (`tripleError?`). -/
def tripleOk (t : String) : Bool := (tripleError? t).isNone

/-- The architecture of a triple is `nvptx64` (the 32-bit `nvptx`, with 32-bit pointers, is not). -/
def nvptxTriple (t : String) : Bool := (t.splitOn "-").head? == some "nvptx64"

/-- **The target of a triple**: `nvptx64` under `Options.gpu` (`IR.Target.nvptx`); `amdgcn` is
refused with its reason; otherwise x86-64 Linux, or the error of `tripleError?`. -/
def targetOf (opts : Options) (t : String) : M IR.Target :=
  if nvptxTriple t then
    if opts.gpu then pure .nvptx
    else throw s!"unsupported target triple {t}: the GPU target nvptx64 needs the GPU mode \
      (Elab.Options.gpu, llvm2lean-run --gpu)"
  else if (t.splitOn "-").head? == some "amdgcn" then
    throw s!"unsupported target triple {t}: AMDGPU's address spaces (32-bit spaces 3 and 5, spaces \
      1 and 4 aliasing) are not in the semantics; the GPU target is nvptx64 (Elab.Options.gpu)"
  else match tripleError? t with
    | some e => throw e
    | none => pure .x86

/-- **The triples of `Options.requireTarget`**: those Clang 23 writes for x86-64 Linux with glibc,
`x86_64-<vendor>-linux-gnu` (`x86_64-unknown-linux-gnu`, `x86_64-pc-linux-gnu`). Of the triples
the default admits (`tripleOk`), this excludes the other C libraries (`-musl`, `-android`,
`-ohos`), a missing environment, `x86_64h`, an OS version and an explicit object format; and
the vendorless `x86_64-linux-gnu` is not Linux to LLVM (`tripleParts`). -/
def strictTripleOk (t : String) : Bool :=
  match tripleParts t with
  | some (arch, vendor, os, env) =>
    arch == "x86_64" && !vendor.isEmpty && os == "linux" && env == "gnu"
  | none => false

/-- The proof modes of `Options` (`requireTarget`, `noAliasMd`): reject a module that does not
state its target, or states another, or carries alias metadata. -/
def checkProofMode (rm : Raw.Module) (opts : Options) : M Unit := do
  if opts.requireTarget then
    if rm.dataLayout.isNone then
      -- Without a triple, LLVM's tools use the default layout (LangRef c46feed:3708-3729); with
      -- one, `opt` and `llc` derive the layout from the triple, which may not be the one the
      -- elaborator assumes (`tripleError?` admits triples whose layout it does not check).
      throw (if rm.triple.isNone then
        "unsupported module without a target datalayout: LLVM would read it with its default \
          layout, not x86-64's (--require-target)"
      else
        "unsupported module without a target datalayout: a proof states the layout it assumes; \
          LLVM's tools would derive one from the triple (--require-target)")
    let some t := rm.triple
      | throw "unsupported module without a target triple (--require-target)"
    unless strictTripleOk t || (opts.gpu && t == "nvptx64-nvidia-cuda") do
      let gpu := if opts.gpu then ", or nvptx64-nvidia-cuda" else ""
      throw s!"unsupported target triple {t}: proofs require x86-64 Linux GNU, \
        x86_64-<vendor>-linux-gnu (--require-target){gpu}"
  if opts.noAliasMd then
    let c := (aliasMdCensus rm).present
    unless c.isEmpty do
      throw s!"unsupported alias metadata ({c.describe}): the semantics drops it, so a proof \
        holds for the module without it (--require-no-alias-md; llvm2lean-run --emit-verified \
        writes that module)"

/-- **A module that may run a second thread under `"thread-model"="single"` is refused.** The
module flag says that "the module runs in a known single-threaded environment, so atomic
operations may be lowered to their non-atomic equivalents" (`LangRef c46feed:9714-9742`). A second
thread breaks that assumption, and LangRef gives such a run no meaning. Two kinds of module may run
one:
* a GPU module (an `nvptx64` triple, `nvptxTriple`), by its target: its kernel runs on every
  thread of the launch the host configures (`IR/Concurrency/Launch.lean`), with no call of
  `pthread_create`, so a launch of more than one thread breaks the flag;
* a module that declares `pthread_create`, at any prototype, the only function that makes a thread
  on the CPU (`Module.spawns`, `IR/Concurrency/ThreadLib.lean`).

Each is a static over-approximation: it also rejects a GPU module launched on one thread, and a
module that never calls `pthread_create`. A module without the flag, or with `"posix"`, is
unaffected. Clang 23.1.5 does not emit the flag, even under `-mthread-model single`. -/
def checkThreadModel (rm : Raw.Module) : M Unit := do
  let single := (moduleFlags rm).any fun (k, v) => k == "thread-model" && v.string? == some "single"
  if single && rm.triple.any nvptxTriple then
    throw "unsupported GPU module (nvptx64) under the module flag \"thread-model\" = \"single\": \
      its kernel runs on every thread of a launch, and LLVM may lower its atomics to non-atomic \
      accesses"
  if single && rm.functions.any (·.name == .named "pthread_create") then
    throw "unsupported declaration of pthread_create under the module flag \"thread-model\" = \
      \"single\": the module asserts it runs on one thread, and LLVM may lower its atomics to \
      non-atomic accesses"

/-! ## Where the semantics cannot be exact

(docs: reading a module, "Refused where the semantics cannot be exact"; coverage, "Where the
semantics answers unsupported") -/

/-- **`!absolute_symbol` is refused.** On a global declaration it "expresses the possible
ranges that the global variable's *address* (not its value) is in" (`LangRef c46feed:7917-7922`):
where the linked environment puts the object. The semantics places a global's block wherever a
layout allows, and safety quantifies over the layouts (docs: pointers, "Block addresses as internal
choices"), so dropping the ranges would report the UB of a path that runs only when the address is
outside them, which no run of the linked program takes.
Constraining the placement to the ranges is the exact form. Refused on any global value that
carries it, a function's included: its address is placed the same way. -/
def checkAbsoluteSymbol (rm : Raw.Module) : M Unit := do
  let names := (rm.globals.filter (·.md.any (·.1 == "absolute_symbol"))).map (·.name) ++
    (rm.functions.filter (·.md.any (·.1 == "absolute_symbol"))).map (·.name)
  if let some n := names.head? then
    throw s!"unsupported !absolute_symbol on {showName "@" n}: it bounds the address the linked \
      environment gives the symbol, which the semantics does not constrain (LangRef \
      c46feed:7917-7922)"

/-- **The functions that start threads**, by name: POSIX's `pthread_create`, which the
semantics runs (the pool, docs: threads and GPU launches, "The thread library"); and the ones it
does not run, which the standard-library guard answers `unsupported` when called (`Decl.isStdLib`):
C11's `thrd_create`, Linux's `clone`, `__clone` and `clone3`, C++'s `std::thread` runtime
(`_ZNSt6thread…`), and the OpenMP runtimes, LLVM's (`__kmpc_…`, whose `__kmpc_fork_call` runs a
parallel region) and libgomp's (`GOMP_…`), with the OpenMP API (`omp_…`). Code outside the module
that starts threads in some other way and calls the module's functions from them is outside the
semantics, which runs every callback on the calling thread: a named assumption (docs: threads and
GPU launches, "Threads started outside the module"). -/
def threadStarter (name : String) : Bool :=
  ["pthread_create", "thrd_create", "clone", "__clone", "clone3"].contains name ||
    ["_ZNSt6thread", "__kmpc_", "GOMP_", "omp_"].any (fun (p : String) => name.startsWith p)

/-- The module may run more than one thread: it declares or defines a thread starter
(`threadStarter`, by name, as `checkThreadModel` reads `pthread_create`: a static
over-approximation of a spawn), or targets `nvptx64`, whose kernels run as launched threads. -/
def mayRunThreads (rm : Raw.Module) (m : IR.Module) : Bool :=
  m.target == .nvptx || rm.functions.any (threadStarter <| nameStr ·.name)

/-- Instruction `i` is an atomic access (`load atomic`, `store atomic`, `cmpxchg`, `atomicrmw`) at
`syncscope("singlethread")`. A fence is not an access. -/
def instSingleThread : IR.Inst → Bool
  | .load _ _ _ _ _ (some a) _ | .store _ _ _ _ _ (some a) _ | .atomicrmw _ _ _ _ _ _ a _ =>
    a.scope == .singleThread
  | .cmpxchg _ _ _ _ _ _ _ _ _ s _ => s == .singleThread
  | _ => false

/-- **A `singlethread` access in a module that may run more than one thread is refused.**
Such an access "only *synchronizes with* other operations running in the same thread"
(`LangRef c46feed:4294-4298`), and two accesses of different threads form a data race when "at
least one of them specifies a `syncscope` and the accesses do not satisfy the target-specific
requirements for that `syncscope`" (`:4138-4146`): whether a `singlethread` access races with
another thread's is the target's, which the semantics does not have (the models read it as a plain
access across threads, `AccMode.across`). On one thread program order orders every access, so a
module that runs one thread keeps them. A `singlethread` fence synchronises with nothing across
threads, which is what the models read: kept. The refusal is wider than the case the text leaves
open, a pair of conflicting accesses of two threads unordered by happens-before, one of them
`singlethread`: the narrower boundary is the race rule's, answering `unsupported` for such a race
candidate (docs: memory model and atomic orderings, "singlethread accesses in threaded modules"). -/
def checkSingleThreadScope (rm : Raw.Module) (m : IR.Module) : M Unit := do
  if mayRunThreads rm m && m.funcs.any (·.blocks.any (·.insts.any instSingleThread)) then
    throw "unsupported syncscope(\"singlethread\") access in a module that may run more than one \
      thread: whether it races with another thread's access is target-specific (LangRef \
      c46feed:4138-4146, :4294-4298)"

/-- **A declaration under the name and prototype of a library function LLVM recognises**: one of
TargetLibraryInfo's at a prototype it accepts (`StdLib.tliRecognises`), other than a replaceable
C++ allocation function (`StdLib.cxxReplaceable`), which a C++ program may replace (C++
[replacement.functions]: the module's definition is the replacement, run under the named target
fact `cxx-replacement`; a built-in defers to the module's replacement of a function its default
definition calls or whose blocks it may be handed, `Module.replaces?`). A built-in outside that
table (`toupper`, `strchrnul`, `rawmemchr`, `__errno_location`) is not one: LLVM does not
recognise its name, and a definition under it is a function of the module, which a call enters
(`Elab.callee`: `.defined`), while a built-in runs only for a declaration (`IR.Code.isBuiltin`,
`IR.envStep`). -/
def libraryProto (d : IR.Decl) : Bool :=
  IR.StdLib.tliRecognises d.name d.ty && !IR.StdLib.cxxReplaceable d.name

/-- The attribute `name` (`builtin`, `nobuiltin`, `alwaysinline`) is among `attrs`. -/
def hasEnumAttr (attrs : List Raw.Attr) (name : String) : Bool := attrs.contains (.enum name)

/-- The call sites of a module (`call`, `invoke`, `callbr`), each with the function that makes
it. -/
def callSites (rm : Raw.Module) : List (Raw.Function × Raw.Call) :=
  rm.functions.flatMap fun fn => (fn.body.getD []).flatMap fun b =>
    (b.insts.flatMap fun s => match s.op with | .call _ _ c => [(fn, c)] | _ => []) ++
      match b.term.op with
      | .invoke c .. | .callBr c .. => [(fn, c)]
      | _ => []

/-- The direct calls of a module: the callee's name, the call site's function attributes and the
calling function. -/
def directCalls (rm : Raw.Module) : List (Raw.Name × List Raw.Attr × Raw.Function) :=
  (callSites rm).filterMap fun (fn, c) => match c.callee with
    | .global n => some (n, c.fnAttrs, fn)
    | _ => none

/-- **The calls in `fn` stay in a function with its `"no-builtins"` and `"no-builtin-<name>"`**
under LLVM's inliner. A call is inlined into a caller whose set is narrower only when it is
`alwaysinline`, as the callee's attribute or the call site's (`getAttributeBasedInliningDecision`,
`InlineCost.cpp:3207-3222` at `llvmorg-23.1.6`); otherwise the caller's set must contain the
callee's (`functionsHaveCompatibleAttributes`, `:3083-3094`; `TargetLibraryInfo.h:313-320`). So
they stay unless `fn` is `alwaysinline` or an `alwaysinline` call site may reach it: a direct one,
or an indirect one, which LLVM may make direct. -/
def callsStayIn (rm : Raw.Module) (fn : Raw.Function) : Bool :=
  !hasEnumAttr fn.fnAttrs "alwaysinline" && !(callSites rm).any fun (_, c) =>
    hasEnumAttr c.fnAttrs "alwaysinline" &&
      match c.callee with | .global n => n == fn.name | _ => true

/-- The global names the module uses other than as a direct callee: a function whose address an
indirect call may reach. -/
def addressUses (rm : Raw.Module) : Std.HashSet Raw.Name :=
  let callVals (c : Raw.Call) : List Raw.Value :=
    (match c.callee with | .global _ => [] | v => [v]) ++ c.args.map (·.val) ++
      c.bundles.flatMap (·.inputs.map (·.val))
  let inst : Raw.Inst → List Raw.Value := fun
    | .call _ _ c => callVals c
    | i => instValues i
  let term : Raw.Term → List Raw.Value := fun
    | .invoke c .. | .callBr c .. => callVals c
    | t => termValues t
  let vals := rm.globals.flatMap (·.init.toList) ++ rm.aliases.map (·.aliasee) ++
    rm.functions.flatMap fun f => f.personality.toList.map (·.val) ++
      (f.body.getD []).flatMap fun b => b.insts.flatMap (inst ·.op) ++ term b.term.op
  (vals.flatMap valueLeaves).foldl (init := {}) fun s v => match v with
    | .global n => s.insert n
    | _ => s

/-- **A product or a sum `contract` may fuse reaches another instruction through memory or a
call** (`FnCtx.crossProduct`, `FnCtx.crossSum`; docs: floating point, "Floating-point contraction
across passes"). A product is an `fmul` with `contract`, or an `fdiv` with `contract` by a
literal whose inverse is exact and normal (`recipLit?`), which InstCombine turns into one (`.1`);
a sum is an `fadd` or `fsub` with a floating-point literal operand, the distributive form's
(`.2`). It crosses when its result, through any number of the steps the contraction search reads
(`fneg`, `fsub`, `fmul`, `fpext`, `select`, phi), is an operand of an instruction other
than a floating-point operation, a comparison, a conversion other than `bitcast` or a call of an
intrinsic: a store, a call, a `ret`, an aggregate or a vector. Once a middle-end pass has forwarded
it (GVN, EarlyCSE and InstCombine forward a stored value to its load; the inliner joins a callee
and its caller), DAGCombiner reads it as an operand of a `contract` instruction and may fuse them
(`visitFADDForFMACombine`, `DAGCombiner.cpp:18458-18500` at `llvmorg-23.1.6`). The test is per
module and reads no type but the format of an `fdiv`'s literal: where it holds, every such operand
read from memory, a call or a parameter is refused (`Elab.opaqueLeaf`), more than LLVM may fuse. -/
def contractCrosses (rm : Raw.Module) : Bool × Bool :=
  let step : Raw.Inst → Bool
    | .fneg .. | .fbin .fsub .. | .fbin .fmul .. | .cast .fpext .. | .select .. | .phi .. => true
    | _ => false
  let contained : Raw.Inst → Bool
    | .fbin .. | .fneg .. | .fcmp .. | .select .. | .phi .. => true
    | .cast op .. => op != .bitcast
    | .call _ _ c => match c.callee with
      | .global g => (nameStr g).startsWith "llvm."
      | _ => false
    | _ => false
  let crosses (seed : Raw.Inst → Bool) (body : List Raw.Block) : Bool :=
    let stmts := body.flatMap (·.insts)
    let has (c : Std.HashSet Raw.Name) : Raw.Value → Bool
      | .local n => c.contains n
      | _ => false
    let grow (c : Std.HashSet Raw.Name) : Std.HashSet Raw.Name :=
      stmts.foldl (init := c) fun c st => match st.result with
        | some n =>
          if !c.contains n && (seed st.op || (step st.op && (instValues st.op).any (has c)))
          then c.insert n else c
        | none => c
    -- Each round but the last adds a local: `stmts.length + 1` rounds reach the fixed point.
    let rec fix : Nat → Std.HashSet Raw.Name → Std.HashSet Raw.Name
      | 0, c => c
      | k + 1, c => let c' := grow c; if c'.size == c.size then c else fix k c'
    let carried := fix (stmts.length + 1) {}
    stmts.any (fun st => !contained st.op && (instValues st.op).any (has carried)) ||
      body.any fun b => (termValues b.term.op).any (has carried)
  let lit : Raw.Value → Bool
    | .float _ => true
    | _ => false
  let product : Raw.Inst → Bool
    | .fbin .fmul fmf .. => fmf.contract || fmf.fast
    | .fbin .fdiv fmf (.fp f) _ y => (fmf.contract || fmf.fast) && (recipLit? f y).isSome
    | _ => false
  let sum : Raw.Inst → Bool
    | .fbin .fadd _ _ u v | .fbin .fsub _ _ u v => lit u || lit v
    | _ => false
  let bodies := rm.functions.filterMap (·.body)
  (bodies.any (crosses product), bodies.any (crosses sum))

/-- The name a global name denotes once the aliases are followed (`@a = alias T, ptr @g` denotes
`@g`, through chains): LLVM looks through an alias to its function when it tests a call. -/
def resolveAliasName (rm : Raw.Module) (n : String) : String := Id.run do
  let mut s := n
  for _ in [0:rm.aliases.length] do
    match rm.aliases.find? (fun a => nameStr a.name == s) with
    | some a =>
      match a.aliasee with
      | .global t => s := nameStr t
      | _ => break
    | none => break
  return s

/-- The function named `name` is declared or defined `nobuiltin`. -/
def declNoBuiltin (rm : Raw.Module) (name : String) : Bool :=
  rm.functions.any fun r => nameStr r.name == name && hasEnumAttr r.fnAttrs "nobuiltin"

/-- **The C allocation names with exact forms**: `malloc`, `calloc`, `strdup` and `strndup`, the C
names of LLVM's allocation tables. C17 7.1.3 makes a program that defines one of them (an
identifier reserved with external linkage) undefined, and LLVM writes calls to them that the
source does not contain (dead-store elimination turns `malloc` and a zeroing `memset` into
`calloc`, InstCombine `realloc(NULL, n)` into `malloc(n)` and `strndup` of a short constant string
into `strdup`), recognises the module's own calls of them, makes a local definition's prototype
theirs and renames an aliasee to an alias's name. `checkLibcDefinitions` does not refuse these
definitions: a call that LLVM does not recognise runs the body, exactly, and each route LLVM has
to the definition is refused (`X1` to `X3`, `X7`) or has an exact form (docs: library functions,
"Functions defined under a C library name"). The replaceable C++ allocation functions are not
among them: C++ lets a program replace them, and their routes are `X5`, `X6`, `X7` and `X9`. -/
def allocLibName (name : String) : Bool :=
  ["malloc", "calloc", "strdup", "strndup"].contains name

/-- The module defines `f` with a body and local linkage (`internal` or `private`): its name and
prototype are the module's to change, as GlobalOpt's rename and DeadArgElim's rewrite do. -/
def localDef (rm : Raw.Module) (f : String) : Bool :=
  rm.functions.any fun r => nameStr r.name == f && r.body.isSome &&
    (r.sym.linkage == some .internal || r.sym.linkage == some .«private»)

/-- **The names of `allocLibName` that the function `f` may have once GlobalOpt has run**: its
own, and the name of an alias that resolves to it, when `f` is a local definition. GlobalOpt
replaces a module-local alias by a local aliasee and renames the aliasee to the alias's name
(`GlobalOpt.cpp:2245-2273`, `:2286-2339` at `llvmorg-23.1.6`), so a call of `f` is then a call of
the function under that name, and every route of that name reaches `f`. An alias whose aliasee is
a declaration, or a function of another linkage, gives no name: LLVM keeps the call through the
alias, and nothing acts on it. The test over-approximates GlobalOpt's (it reads neither the
alias's visibility nor its other uses). -/
def effectiveNames (rm : Raw.Module) (f : String) : List String :=
  let viaAlias := if localDef rm f then
    (rm.aliases.filter fun a =>
      allocLibName (nameStr a.name) && resolveAliasName rm (nameStr a.name) == f).map
        (nameStr ·.name)
    else []
  (f :: viaAlias).eraseDups

/-- **Whether a use of the global `callee` is a use of the function that has the name `n`** once
the aliases are followed and GlobalOpt has renamed (`effectiveNames`). -/
def refersTo (rm : Raw.Module) (n callee : String) : Bool :=
  (effectiveNames rm (resolveAliasName rm callee)).contains n

/-- **The functions that make a direct call LLVM may recognise as the library function `name`**:
the call is not `nobuiltin` (the call site or the function, unless the call site is `builtin`),
and the calling function does not carry `"no-builtins"` or `"no-builtin-<name>"`, or the call may
leave it (`unrecognisedLibCall?`, `callsStayIn`). A call through an alias counts as a call
to the aliasee's name, and a call of a function that GlobalOpt may rename to `name` as a call of
`name` (`refersTo`). -/
def recognisedCallers (rm : Raw.Module) (name : String) : List Raw.Function :=
  let nb := declNoBuiltin rm name
  (directCalls rm).filterMap fun (n, as, caller) =>
    if refersTo rm name (nameStr n) &&
        (hasEnumAttr as "builtin" || (!nb && !hasEnumAttr as "nobuiltin")) &&
        ((unrecognisedLibCall? caller.fnAttrs false [] name).isNone || !callsStayIn rm caller)
    then some caller else none

/-- **A definition under the name and prototype of a library function is refused when LLVM
may recognise a call to it.** LLVM "treats calls to some functions with names and arguments that
match the standard C99 library as being the C99 library functions", so "undefined behavior in C
standard library functions recognized by LLVM is also undefined behavior at the IR level"
(`LangRef c46feed:14373-14377`), and the rule excepts no function the module defines. Running the
module's body instead would drop the function's C17 UB (`memcpy` of overlapping ranges, `strlen`
of an unterminated string, `qsort` with an inconsistent comparator) wherever the body defines the
case. The functions LLVM recognises are TargetLibraryInfo's, at the prototypes it accepts
(`libraryProto`: the table of `StdLib.tliRecognises`, whatever library the name is from,
`std::terminate` and the C++ runtime's `__cxa_*` among them; not a replaceable C++ allocation
function, which a program may define). A call is not recognised when its
call site is `nobuiltin`, or the function is declared or defined `nobuiltin`, unless the call site
is `builtin` (`:2401-2406`), or when the calling function is `"no-builtins"` or
`"no-builtin-<name>"` (`unrecognisedLibCall?`: TargetLibraryInfo is built per calling function,
`TargetLibraryInfo.h:280-300` at `llvmorg-23.1.6`) and the call stays in such a function
(`callsStayIn`): such calls run the body, exactly. So the definition is refused when a direct call
to it is recognised, or when its address is used otherwise (an indirect call may reach it, and
LLVM may make it direct) and it is not `nobuiltin`. An alias under such a name and
prototype is refused too: a call through it runs the aliasee's body. The exact form would check
the library's preconditions on entry and then run the body, under a named assumption that the body
implements the function on its domain (docs: library functions, "Functions defined under a C library
name"). Not refused: `malloc`, `calloc`, `strdup` and `strndup` (`allocLibName`). A call LLVM
recognises as `malloc` or `calloc` runs the module's body, exactly: LLVM acts on these names only
where one of its passes writes a call or a library attribute, and those routes are refused or have
an exact form in `checkEmittedCalls`. A recognised call of `strdup` or `strndup` runs the body too,
under the named assumption `libc-replacement` (`strdupRecognised`): the facts LLVM takes from the
name (it erases an unused call, and reads the result as a fresh block of the string's size) have
no form in the semantics yet.
A definition under a library name LLVM does not recognise, or at another prototype, is not
the library function for LLVM: its body runs, exactly. That holds for a built-in's name outside
TargetLibraryInfo too (`toupper`, `strchrnul`): the built-in runs only for a declaration, so a
call to the definition runs its body, and nothing else in the semantics takes the name for the
built-in's. -/
def checkLibcDefinitions (rm : Raw.Module) (m : IR.Module) : M Unit := do
  let taken := addressUses rm
  let msg (what : String) := s!"unsupported {what} at the prototype of a library function LLVM \
    recognises: LLVM treats its calls as the library function's, whose undefined behaviour \
    running the module's body would not have (LangRef c46feed:14373-14377)"
  for f in m.funcs do
    if libraryProto f.toDecl && !allocLibName f.name then
      let nb := declNoBuiltin rm f.name
      let recognised := !(recognisedCallers rm f.name).isEmpty
      if recognised || (!nb && taken.contains (.named f.name)) then
        throw (msg s!"definition of @{f.name}")
  for a in rm.aliases do
    let n := nameStr a.name
    if let .global t := a.aliasee then
      if let some f := m.funcs.find? (·.name == nameStr t) then
        if libraryProto { f.toDecl with name := n } && !allocLibName n then
          throw (msg s!"alias {showName "@" a.name} of @{f.name}")

/-! ### The zeroed variant of an allocator

`"alloc-variant-zeroed"="V"` on a function or a call site names `V`, which LangRef states is
equivalent to the allocator but returns zeroed memory (`LangRef c46feed:2168-2171`). LLVM's
dead-store elimination may replace a direct call that carries it, as a call-site or a callee
attribute, of a function other than the C library's `malloc`, followed by a `memset` of zeros of as
many bytes as the call's first argument (in the same block, or where the result is not null), with
a call of `V` on the same arguments and calling convention (`tryFoldIntoCalloc`,
`DeadStoreElimination.cpp:2267-2352` at `llvmorg-23.1.6`). The semantics runs the call and the
`memset`, which agree with `V` under the named assumption `alloc-variant-zeroed`
(`llvm2lean-run --assumptions`): `V` behaves as the callee followed by zeroing what it returns, as
Rust's `GlobalAlloc::alloc_zeroed`, the attribute's main producer, "behaves like `alloc`, but also
ensures that the contents are set to zero before being returned". LLVM finds `V` by name among all
the module's global values (`Module::getOrInsertFunction`, `Module.cpp:211-226`), so a module that
defines it (a function body, an alias, an ifunc) or names a variable so would have LLVM's output
run the module's own code there, which the semantics does not check against the callee: such a
module is refused. LLVM's verifier rules on a variant the module declares are checked before
(`checkZeroedVariant`). -/

/-- The zeroed variants a module names (`"alloc-variant-zeroed"` with a value, on a function or a
call site), each once. -/
def zeroedVariants (rm : Raw.Module) : List String :=
  let named (as : List Raw.Attr) : List String := as.filterMap fun
    | .str "alloc-variant-zeroed" (some v) => if v.isEmpty then none else some v
    | _ => none
  (rm.functions.flatMap (named ·.fnAttrs) ++
    (callSites rm).flatMap fun (_, c) => named c.fnAttrs).eraseDups

/-- **Refuse a zeroed variant the module defines** (section doc): a function body, an alias, an
ifunc or a variable under the name. -/
def checkZeroedVariants (rm : Raw.Module) : M Unit := do
  for v in zeroedVariants rm do
    if rm.functions.any (fun f => nameStr f.name == v && f.body.isSome) ||
        rm.aliases.any (nameStr ·.name == v) || rm.globals.any (nameStr ·.name == v) then
      throw s!"unsupported \"alloc-variant-zeroed\"=\"{v}\": the module defines @{v}, which \
        LLVM may call in place of a call and a zeroing memset, and the semantics does not check \
        it against them"

/-- The replaceable C++ allocation functions TargetLibraryInfo knows: the names whose local
definition at another prototype `X7` refuses. -/
def cxxAllocName (name : String) : Bool :=
  IR.StdLib.cxxReplaceable name && (IR.StdLib.tliProto? name).isSome

/-- **Whether the address of the function that has the name `n` is used**, other than as a direct
callee (`addressUses`), through aliases and GlobalOpt's renames (`refersTo`). An alias's own
reference to its aliasee is not a use. -/
def addressTaken (rm : Raw.Module) (n : String) : Bool :=
  (addressUses { rm with aliases := [] }).toList.any fun
    | .named s => refersTo rm n s
    | _ => false

/-- The module's definitions with a body that may have the name `n` (`effectiveNames`) at the
prototype of the library function of that name. -/
def definesAtProto (rm : Raw.Module) (m : IR.Module) (n : String) : Bool :=
  m.funcs.any fun f => (effectiveNames rm f.name).contains n &&
    IR.StdLib.tliRecognises n f.toDecl.ty && rm.functions.any (nameStr ·.name == f.name)

/-- **The definitions in whose library-call info `name` is** (`unrecognisedLibCall?`): the function
carries neither `"no-builtins"` nor `"no-builtin-<name>"`, or its calls may leave it
(`callsStayIn`). -/
def hasLibInfo (rm : Raw.Module) (g : Raw.Function) (name : String) : Bool :=
  (unrecognisedLibCall? g.fnAttrs false [] name).isNone || !callsStayIn rm g

/-- **The definitions that may call `malloc` where dead-store elimination may turn the call into a
call of `calloc`** (`tryFoldIntoCalloc`, `DeadStoreElimination.cpp:2267-2369` at
`llvmorg-23.1.6`): a function with `malloc` and `calloc` in its library-call info that calls
`malloc`, declared or defined, whatever the call's `nobuiltin`, or any such function when
`malloc`'s address is used (an indirect call may be made direct). The function is not `calloc`
itself. The test over-approximates LLVM's: it reads neither the sanitizers nor the shape of the
store that follows. -/
def mallocCallers (rm : Raw.Module) : List Raw.Function :=
  let both (g : Raw.Function) :=
    hasLibInfo rm g "malloc" && hasLibInfo rm g "calloc" && nameStr g.name != "calloc"
  let direct := (directCalls rm).filterMap fun (n, _, g) =>
    if refersTo rm "malloc" (nameStr n) && both g then some g else none
  direct ++ if addressTaken rm "malloc" then rm.functions.filter (fun g => g.body.isSome && both g)
    else []

/-- **Whether `calloc` is a name LLVM can emit a call to**: no global variable or alias holds it,
and a function under it is at the library's prototype, declaration or definition
(`isLibFuncEmittable`, `BuildLibCalls.cpp:1584-1599` at `llvmorg-23.1.6`). An alias whose aliasee
GlobalOpt renames to `calloc` counts as that function. -/
def callocEmittable (rm : Raw.Module) (m : IR.Module) : Bool :=
  !rm.globals.any (nameStr ·.name == "calloc") &&
  (rm.aliases.all fun a => nameStr a.name != "calloc" || definesAtProto rm m "calloc") &&
  (m.decls.all fun d => d.name != "calloc" || libraryProto d) &&
  (m.funcs.all fun f => f.name != "calloc" || libraryProto f.toDecl)

/-- **Whether the swap of `malloc` for the C library's `calloc` may reach the module's `malloc`**
(`libc-replacement`, docs: library functions, "Functions defined under a C library name"): the
module defines `malloc` at the library's prototype, `calloc` is a name LLVM can emit
(`callocEmittable`), and a function other than `calloc` may call `malloc` (`mallocCallers`).
Dead-store elimination then replaces the call of the module's `malloc` and a zeroing `memset` with
a call of the library's `calloc`, whatever the call's `nobuiltin`, so the module's body does not
run where the semantics runs it. -/
def mallocSwapLive (rm : Raw.Module) (m : IR.Module) : Bool :=
  definesAtProto rm m "malloc" && callocEmittable rm m && !(mallocCallers rm).isEmpty

/-- Whether the parameter types `ts` hold, in order, the library's parameter kinds `ks`
(`StdLib.tliTyMatches`), where a pointer may stand for any kind: argument promotion turns a pointer
parameter into the value loaded through it, and dead-argument elimination removes the others. -/
def protoFits : List String → List IR.Ty → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k :: ks, t :: ts =>
    ((IR.StdLib.tliTyMatches k t || (match t with | .ptr _ => true | _ => false)) &&
      protoFits ks ts) || protoFits (k :: ks) ts

/-- **Whether a pass may make a function of type `ty` the prototype of the library function
`name`**: DeadArgElim, ArgPromotion and return-value removal change a local function's prototype,
and never add a parameter or widen one (`i32` to `i64`), so the function must return the library's
type and have its parameters, in order, among its own (a subsequence, `protoFits`). "At least as
many parameters" is wrong: `define private ptr @malloc(i32 %p)` has as many as `malloc` and no
pass makes it `malloc(i64)`, while `define internal ptr @malloc(i32 %dead, i64 %n)` has the
library's parameter second and may become `malloc`. -/
def mayBecomeProto (name : String) (ty : IR.FnTy) : Bool :=
  match IR.StdLib.tliProto? name with
  | some (r :: ks) => !ty.varargs && IR.StdLib.tliTyMatches r ty.ret && protoFits ks ty.params
  | _ => false

/-- **A module whose definition under a C allocation name or a replaceable C++ allocation function
LLVM may itself call, or that has an alias under a library function's name, is refused** (`X1` to
`X3`, `X5` to `X7`, `X9`, `X10`; `X8` is a run-time answer below). LLVM's passes emit calls to
library functions that the source never wrote, recognise calls once other passes have made them
direct or given them the callee's type, and write library attributes onto the callee; where the
module defines the callee under the library name (even `nobuiltin`, which stops only the
recognition of a source call), the emitted or recognised call does not run the body the semantics
runs. A call counts whether it is a `call` or an `invoke` (an `invoke` of a `nounwind` callee
becomes a `call`), and a use of the function's address other than as a direct callee counts as a
possible call.

The C allocation names (`allocLibName`) are named by the function's effective name
(`effectiveNames`: the name of the alias GlobalOpt may rename a local aliasee to). Refused:
- **`X1`**: the module defines `calloc` at its prototype, and a function with `malloc` and
  `calloc` in its library-call info calls `malloc` (`mallocCallers`). Dead-store elimination turns
  `malloc` followed by a zeroing `memset` into a call of `calloc`, whatever the call's `nobuiltin`
  (`tryFoldIntoCalloc`, `DeadStoreElimination.cpp` at `llvmorg-23.1.6`), and writes onto the callee
  it emits, the module's `calloc`, the library's `memory`, `allockind`, `allocsize` and `noalias`,
  which bind every call of it. Whether it does depends on a fold that comes after other passes,
  which no run decides.
- **`X2`**: the module defines `malloc` at its prototype, and a call of `realloc` is recognised or
  its address is used. InstCombine turns `realloc(NULL, n)` into `malloc(n)`
  (`LibCallSimplifier::optimizeRealloc`, `SimplifyLibCalls.cpp:1728-1732`) and writes the library's
  attributes onto the module's `malloc`; the null may become a literal only after other passes, so
  every recognised call is refused.
- **`X3`**: the module defines `strdup` at its prototype, and a call of `strndup` is recognised or
  its address is used. LLVM turns `strndup(s, C)` into `strdup(s)` for a constant string of at most
  `C + 1` bytes (`SimplifyLibCalls.cpp:702-712`) and writes the library's attributes onto the
  module's `strdup`.
- **`X5`**: the module defines a replaceable C++ delete (`StdLib.cxxReplaceable`, at a prototype
  TargetLibraryInfo accepts), and a call of it is recognised. DeadArgElim passes `poison` for a
  pointer the body ignores, and InstCombine's `visitFree` makes a delete of `poison` unreachable.
  `checkLibcDefinitions` exempts these definitions, which a C++ program may replace.
- **`X9`**: the same for a replaceable C++ new: LLVM erases an unused recognised call, whatever the
  body does.
- **`X6`**: a definition of such a function at the prototype the table has, whose address is used,
  unless it is `nobuiltin` and no indirect call site is `builtin`: DeadArgElim or SROA may make an
  indirect call direct, and LLVM then recognises it (`nobuiltin` on the callee survives). For the
  C allocation names it is no refusal: an address use gives no route that a recognised call or
  `X1` to `X3` do not have.
- **`X7`**: a definition of local linkage under such a name (`cxxAllocName`) at another
  prototype. Only a local function's prototype changes (dead-argument elimination), and the
  function then matches the table. The same for a C allocation name, where the prototype is one
  that a pass may make the library's (`mayBecomeProto`): it returns the library's type and has
  its parameters, in order, among its own (a subsequence). Counting parameters ("at least as many")
  is wrong: `define private ptr @malloc(i32 %p)` has as many as `malloc` and is none, since no
  pass widens `i32` to `i64`, and `define internal ptr @malloc(i64 %n, i32 %dead)` is X7.
- **`X10`**: an alias under a library-table name (`tliProto?`), the C++ allocation names
  included, but for the C allocation names. GlobalOpt renames a local aliasee to the alias's name,
  and LLVM then recognises calls of it (`GlobalOpt.cpp:2245-2339`); `checkLibcDefinitions` refuses
  an alias only at the library function's prototype, and skips the replaceable C++ names. A call
  through an alias counts as a call of the aliasee's name in every recognition test
  (`resolveAliasName`). An alias under a C allocation name has the effective name: its aliasee is a
  definition under that name when local, and the routes above read it so; when the aliasee is
  external, LLVM keeps the call through the alias and no pass acts on it, which runs exactly.
- **`X8`**, a direct call at a type other than its callee's, is not a refusal here: the
  call becomes an indirect one, which the semantics answers `unsupported` (`Elab.callee`, the
  comment on `FnTy.knrCallOk`), and the K&R shapes it keeps direct are counted by name. -/
def checkEmittedCalls (rm : Raw.Module) (m : IR.Module) : M Unit := do
  let taken (n : String) := (addressUses rm).contains (.named n)
  let names (fs : List Raw.Function) :=
    ", ".intercalate (fs.map (showName "@" ·.name)).eraseDups
  let atTable (f : IR.Func) := IR.StdLib.tliRecognises f.name f.toDecl.ty
  let cxxDef (f : IR.Func) := IR.StdLib.cxxReplaceable f.name && atTable f
  -- `X10`: an alias under a library-table name, which GlobalOpt may turn into the function of that
  -- name (it renames a local aliasee to the alias's name), where LLVM then recognises it. Under a
  -- C allocation name the effective name carries it (`effectiveNames`).
  for a in rm.aliases do
    let n := nameStr a.name
    if (IR.StdLib.tliProto? n).isSome && !allocLibName n then
      throw s!"unsupported X10: the alias {showName "@" a.name} has the name of a library \
        function; LLVM's GlobalOpt may rename the aliasee to that name, and LLVM then recognises \
        calls of it, whatever the call site says of the aliasee"
  -- `X1` to `X3`: LLVM writes a call of a C allocation name that the module defines, and the
  -- library's attributes onto the definition.
  if definesAtProto rm m "calloc" then
    let gs := mallocCallers rm
    unless gs.isEmpty do
      throw s!"unsupported X1: the module defines @calloc at its prototype and {names gs} may \
        call @malloc; LLVM's dead-store elimination may replace a call of malloc followed by a \
        zeroing memset with a call of calloc, which runs the module's definition and gives it the \
        library's attributes, which bind every call of it"
  let hasProto (n : String) :=
    m.decls.any (fun d => d.name == n && libraryProto d) || definesAtProto rm m n
  if definesAtProto rm m "malloc" && hasProto "realloc" then
    let gs := recognisedCallers rm "realloc"
    if !gs.isEmpty || addressTaken rm "realloc" then
      throw s!"unsupported X2: the module defines @malloc at its prototype and {names gs} call \
        @realloc, or takes its address; LLVM's InstCombine may replace realloc(null, n) with a \
        call of malloc, which runs the module's definition and gives it the library's \
        attributes, which bind every call of it"
  if definesAtProto rm m "strdup" && hasProto "strndup" then
    let gs := recognisedCallers rm "strndup"
    if !gs.isEmpty || addressTaken rm "strndup" then
      throw s!"unsupported X3: the module defines @strdup at its prototype and {names gs} call \
        @strndup, or takes its address; LLVM may replace strndup of a short constant string with \
        a call of strdup, which runs the module's definition and gives it the library's \
        attributes, which bind every call of it"
  for f in m.funcs do
    if cxxDef f then
      let gs := recognisedCallers rm f.name
      unless gs.isEmpty do
        let del := ["_Zd", "??3@", "??_V@"].any (f.name.startsWith ·)
        let (route, what) := if del then ("X5", "delete") else ("X9", "new")
        throw s!"unsupported {route}: the module defines @{f.name}, a replaceable C++ {what}, \
          and {names gs} call it; LLVM treats the call as the library function's, whatever the \
          body does (DeadArgElim passes poison for an argument the body ignores, InstCombine \
          makes a delete of poison unreachable, an unused new is erased)"
  let indirectBuiltin := (callSites rm).any fun (_, c) =>
    (match c.callee with | .global _ => false | _ => true) && hasEnumAttr c.fnAttrs "builtin"
  for f in m.funcs do
    if cxxDef f && taken f.name && !(declNoBuiltin rm f.name && !indirectBuiltin) then
      throw s!"unsupported X6: the definition of @{f.name} at the prototype of a library \
        function LLVM recognises has its address used; LLVM may make an indirect call direct and \
        then recognise it as the library function's, which the body does not have"
    let local' := localDef rm f.name
    if local' && cxxAllocName f.name && !atTable f then
      throw s!"unsupported X7: the local definition of @{f.name} is at another prototype than \
        the library function's; LLVM may change a local function's prototype, after which it \
        recognises the function as the library function's"
    if local' then
      for n in effectiveNames rm f.name do
        if allocLibName n && !IR.StdLib.tliRecognises n f.toDecl.ty &&
            mayBecomeProto n f.toDecl.ty then
          throw s!"unsupported X7: the local definition of @{f.name}, under the name @{n}, is at \
            another prototype than the library function's, which LLVM may make it by removing or \
            promoting parameters, after which it recognises the function as the library \
            function's and calls and annotates it as such"

/-! ### Calls LLVM writes to library functions -/

/-- **What leads LLVM to write a call of a library function that the source does not call**
(`emitRoutes`, `runtimeRoutes`). -/
inductive EmitSource where
  /-- A call of the library function `name` that LLVM recognises (`recognisedCallers`), or a use
  of its address (a call through it may be made direct): the library-call simplifier rewrites the
  call into one of another function, `printf("hi\n")` into `puts("hi")`. -/
  | call (name : String)
  /-- A loop, which LoopIdiomRecognize may replace with a call of `strlen` or `wcslen`. -/
  | loop
  /-- Any function's code: the back end lowers `llvm.memcpy`, `llvm.memmove` and `llvm.memset` to
  calls of `memcpy`, `memmove` and `memset`, the middle end writes these intrinsics in place of
  loops, stores and library calls, and MergeICmps writes `memcmp` for chains of comparisons. -/
  | code
  /-- An `frem`, which the back end lowers to a call of `fmod`, `fmodf` or `fmodl`. -/
  | frem
  /-- A call of an intrinsic whose name starts with `pre` (`llvm.floor.`), which the back end
  lowers to a call of the library function on x86-64 without SSE4.1 or FMA. -/
  | intrinsic (pre : String)
  /-- A division or remainder of integers wider than 64 bits (`__udivti3`). -/
  | wideDiv
  /-- A conversion between floating point and an integer wider than 64 bits (`__fixdfti`). -/
  | wideConv
  /-- An operation on `half`, which x86-64 without F16C converts by calls (`__extendhfsf2`). -/
  | half
  /-- An atomic access, which AtomicExpand turns into a call (`__atomic_load`) when it is too
  wide or misaligned. -/
  | atomic
  deriving BEq, Repr

/-- The routes of the float function `g ++ "f"` and its kin: the middle end shrinks `g((double)x)`
to `gf(x)` (`SimplifyLibCalls.cpp:1978-2036` at `llvmorg-23.1.6`). -/
def shrinkRoutes : List (String × List EmitSource × List EmitSource) :=
  ["acos", "acosh", "asin", "asinh", "atan", "atanh", "atan2", "cbrt", "ceil", "copysign", "cos",
    "cosh", "exp", "exp10", "exp2", "expm1", "fabs", "floor", "fmax", "fmin", "fmod", "log",
    "log10", "log1p", "log2", "logb", "nearbyint", "pow", "rint", "round", "roundeven", "sin",
    "sinh", "sqrt", "tan", "tanh", "trunc"].map fun g => (g ++ "f", [.call g], [])

/-- The routes of the functions the back end calls for an intrinsic, an `frem` or a pair of `sin`
and `cos` (`TargetLoweringBase.cpp:1148-1160`, `:1214-1216`, `:1303`, `X86ISelLowering.cpp:391-394`,
`:834-835`, `:967-970`, `SelectionDAGBuilder.cpp:9854` at `llvmorg-23.1.6`), each with its `f` and
`l` forms. A recognised call becomes the intrinsic in the middle end. -/
def lowerRoutes : List (String × List EmitSource × List EmitSource) :=
  let kin (g : String) := ["", "f", "l"].map (g ++ ·)
  (["floor", "ceil", "trunc", "rint", "nearbyint", "roundeven", "round", "ldexp", "frexp", "fma",
    "pow", "exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "lround",
    "llround"].flatMap fun g =>
      (kin g).map fun n => (n, [], .intrinsic s!"llvm.{g}." :: (kin g).map .call)) ++
  (kin "fmod").map (·, [], .frem :: (kin "fmod").map .call) ++
  (kin "sincos").map (·, [], [.intrinsic "llvm.sin.", .intrinsic "llvm.cos.",
    .intrinsic "llvm.sincos."] ++ (kin "sin" ++ kin "cos").map .call)

/-- **The C library functions LLVM 23.1.6 writes calls to that the source does not make**, on
x86-64 Linux: the name, the sources of the middle end's routes and those of the back end's
(`SimplifyLibCalls.cpp`, `LoopIdiomRecognize.cpp:1958-1980`, `MergeICmps.cpp:724`, the back end's
lowering of `SelectionDAG.cpp:9993-10330`). The middle end writes a call
only where the emitting function's library-call info has the name, and the module's function of
that name, if any, is at TargetLibraryInfo's prototype (`isLibFuncEmittable`,
`BuildLibCalls.cpp:1584-1599`); it then gives that function the library's attributes, a definition
included (`emitLibCall`, `inferNonMandatoryLibFuncAttrs`, `:328-345`, `:1654-1671`). The back end
calls the name whatever the attributes and the prototype, and binds the call to an `internal`
definition too (`Mangler.cpp:125-129`). Names TargetLibraryInfo marks unavailable on Linux
(`memset_pattern16`, `iprintf`, `__sincospi_stret`) are not listed; the module's own `malloc`, `calloc`,
`strdup` and `strndup` (`allocLibName`) are `checkEmittedCalls`'s. -/
def emitRoutes : List (String × List EmitSource × List EmitSource) :=
  let chk (n : String) := (n, [EmitSource.call s!"__{n}_chk"], ([] : List EmitSource))
  [("puts", [.call "printf"], []),
   ("putchar", [.call "printf", .call "puts"], []),
   ("fputc", [.call "fprintf", .call "fwrite"], []),
   ("fputs", [.call "fprintf"], []),
   ("fwrite", [.call "fprintf", .call "fputs"], []),
   ("strcpy", [.call "sprintf", .call "stpcpy", .call "__strcpy_chk", .call "__stpcpy_chk"], []),
   ("stpcpy", [.call "sprintf", .call "__stpcpy_chk"], []),
   ("strlen", [.loop] ++ (["sprintf", "strcat", "strncat", "strchr", "strrchr", "strcpy",
      "stpcpy", "strlcpy", "strncpy", "strpbrk", "strcspn", "strstr", "__strcpy_chk",
      "__stpcpy_chk", "__strcat_chk", "__strncat_chk", "__strlcpy_chk", "__strlcat_chk",
      "__sprintf_chk"].map .call), []),
   ("wcslen", [.loop], []),
   ("memchr", [.call "strchr", .call "strrchr"], []),
   ("memrchr", [.call "strrchr"], []),
   ("strchr", [.call "strrchr", .call "strpbrk", .call "strstr"], []),
   ("strncmp", [.call "strstr"], []),
   ("memcmp", [.code, .call "strcmp", .call "strncmp"], []),
   ("bcmp", [.call "memcmp"], []),
   ("memcpy", [], [.code]),
   ("memmove", [], [.code]),
   ("memset", [], [.code]),
   ("__memcpy_chk", [.call "__mempcpy_chk"], [])] ++
  (["mempcpy", "strncpy", "stpncpy", "memccpy", "snprintf", "sprintf", "strcat", "strlcat",
    "strncat", "strlcpy", "vsnprintf", "vsprintf"].map chk) ++
  (["", "f", "l"].flatMap fun k =>
    [(s!"exp2{k}", [.call s!"pow{k}"], []), (s!"exp{k}", [.call s!"pow{k}"], []),
     (s!"sqrt{k}", [.call s!"pow{k}"], []),
     (s!"ldexp{k}", [.call s!"pow{k}", .call s!"exp2{k}"], [])]) ++
  shrinkRoutes ++ lowerRoutes

/-- **The runtime functions the back end calls** (libgcc's or compiler-rt's, libatomic's;
`RuntimeLibcalls.td`, `AtomicExpandPass.cpp:268-289` at `llvmorg-23.1.6`), with their sources: none
is a C library function, so no assumption covers a definition under such a name.
`__stack_chk_fail` is not one: it runs only once a stack canary is overwritten, after undefined
behaviour. -/
def runtimeRoute? (name : String) : Option (List EmitSource) :=
  if ["__udivti3", "__divti3", "__umodti3", "__modti3"].contains name then some [.wideDiv]
  else if name == "__muloti4" then some [.intrinsic "llvm.smul.with.overflow.i128"]
  else if (name.startsWith "__fix" && name.endsWith "ti") || name.startsWith "__floatti" ||
    name.startsWith "__floatunti" then some [.wideConv]
  else if name.startsWith "__extendhf" || (name.startsWith "__trunc" && name.endsWith "hf2") then
    some [.half]
  else if ["__powisf2", "__powidf2", "__powixf2"].contains name then some [.intrinsic "llvm.powi."]
  else if name.startsWith "__atomic_" then some [.atomic]
  else none

/-- The routes of `name`: the sources of the middle end's and of the back end's. -/
def emitRoute? (name : String) : Option (List EmitSource × List EmitSource) :=
  match emitRoutes.filter (·.1 == name), runtimeRoute? name with
  | [], none => none
  | rs, rt => some (rs.flatMap (·.2.1), rs.flatMap (·.2.2) ++ rt.getD [])

/-- **The sources of the middle end's routes to `name`, through chains of rewrites**: a call of
`printf` may become one of `puts`, and that one of `putchar`. -/
def emitSources (name : String) : List EmitSource := Id.run do
  let mut srcs := (emitRoute? name).elim [] (·.1)
  -- Each round but the last adds a source: `emitRoutes.length` rounds reach the fixed point.
  for _ in emitRoutes do
    let next := (srcs ++ srcs.flatMap fun
      | .call n => (emitRoute? n).elim [] (·.1)
      | _ => []).eraseDups
    if next.length == srcs.length then break
    srcs := next
  return srcs

/-- The blocks a terminator may branch to. -/
def termTargets : Raw.Term → List Raw.Name
  | .br t => [t]
  | .condBr _ t f => [t, f]
  | .switch _ d cs => d :: cs.map (·.2)
  | .indirectBr _ ds => ds
  | .invoke _ n u => [n, u]
  | .callBr _ d is => d :: is
  | _ => []

/-- The function `g` may hold a loop: a branch to its own block or an earlier one, which every
cycle has in any order of the blocks. -/
def mayLoop (g : Raw.Function) : Bool :=
  let bs := (g.body.getD []).zipIdx
  let idx : Std.HashMap Raw.Name Nat := bs.foldl (init := {}) fun s (b, i) => s.insert b.label i
  bs.any fun (b, i) => (termTargets b.term.op).any fun t => (idx.get? t).any (· ≤ i)

/-- The instruction `i` is a source of the kind `s` (`wideDiv`, `wideConv`, `half`, `atomic`,
`frem`). -/
def emitInst (s : EmitSource) (i : Raw.Inst) : Bool :=
  let wide : Raw.Ty → Bool
    | .int w => 64 < w
    | _ => false
  let half (t : Raw.Ty) := t == .fp .half
  match s, i with
  | .frem, .fbin .frem .. => true
  | .wideDiv, .bin op _ t _ _ => [.udiv, .sdiv, .urem, .srem].contains op && wide t
  | .wideConv, .cast op _ _ v t =>
    ([.fptosi, .fptoui].contains op && wide t) || ([.sitofp, .uitofp].contains op && wide v.ty)
  | .half, .cast _ _ _ v t => half v.ty || half t
  | .half, .fbin _ _ t _ _ | .half, .fcmp _ _ t _ _ => half t
  | .atomic, .load _ _ _ a _ | .atomic, .store _ _ _ a _ => a.isSome
  | .atomic, .cmpxchg .. | .atomic, .atomicrmw .. => true
  | _, _ => false

/-- **The functions of the module that hold the source `s`** among `defs`, its definitions;
`taken` is the module's `addressUses`. A library function whose address is used may be called
from any of them. -/
def emitHolders (rm : Raw.Module) (taken : Std.HashSet Raw.Name) (defs : List Raw.Function) :
    EmitSource → List Raw.Function
  | .call n => if taken.contains (.named n) then defs else recognisedCallers rm n
  | .loop => defs.filter mayLoop
  | .code => defs
  | .intrinsic pre =>
    let fs := (callSites rm).filterMap fun (fn, c) => match c.callee with
      | .global n => if (nameStr n).startsWith pre then some fn.name else none
      | _ => none
    defs.filter (fs.contains ·.name)
  | s => defs.filter fun g => (g.body.getD []).any (·.insts.any (emitInst s ·.op))

/-- **Whether a call LLVM writes may reach the module's function named `name` of type `ty`**,
through the middle end (`.1`) or the back end (`.2`), on the conditions LLVM reads
(`emitRoutes`, `runtimeRoute?`). The middle end's route needs the function at
TargetLibraryInfo's prototype, and a function holding a source whose library-call info has the
name: no `"no-builtins"` or `"no-builtin-<name>"`, or its calls may leave it (`callsStayIn`). -/
def emittedRoutes (rm : Raw.Module) (name : String) (ty : IR.FnTy) : Bool × Bool :=
  match emitRoute? name with
  | none => (false, false)
  | some (_, back) =>
    let taken := addressUses rm
    let defs := rm.functions.filter (·.body.isSome)
    let mid := IR.StdLib.tliRecognises name ty && (emitSources name).any fun s =>
      (emitHolders rm taken defs s).any fun g =>
        (unrecognisedLibCall? g.fnAttrs false [] name).isNone || !callsStayIn rm g
    (mid, back.any fun s => !(emitHolders rm taken defs s).isEmpty)

/-- **The definitions of C library functions that a call LLVM writes may reach**
(`emittedRoutes`), which `checkLibcEmitted` accepts under the named assumption
`libc-replacement`. -/
def libcEmitted (rm : Raw.Module) (m : IR.Module) : List String :=
  (m.funcs.toList.filter fun f => !allocLibName f.name && (runtimeRoute? f.name).isNone &&
    let (mid, back) := emittedRoutes rm f.name f.toDecl.ty
    mid || back).map (·.name)

/-- **The module's own `strdup` and `strndup` that a call LLVM recognises may reach**: the module
defines the name at the library's prototype (`definesAtProto`), and a call of it is recognised
(`recognisedCallers`) or its address is used (an indirect call may be made direct, unless the
definition is `nobuiltin` and no indirect call site is `builtin`, as in `X6`). LLVM's
MemoryBuiltins table treats both as allocators: it erases an unused call and reads the result as a
fresh block of the string's size. The semantics has no form for that, so the body runs under the
named assumption `libc-replacement`. -/
def strdupRecognised (rm : Raw.Module) (m : IR.Module) : List String :=
  let indirectBuiltin := (callSites rm).any fun (_, c) =>
    (match c.callee with | .global _ => false | _ => true) && hasEnumAttr c.fnAttrs "builtin"
  ["strdup", "strndup"].filter fun n =>
    definesAtProto rm m n && (!(recognisedCallers rm n).isEmpty ||
      (addressTaken rm n && !(declNoBuiltin rm n && !indirectBuiltin)))

/-- **The definitions `libc-replacement` covers**, which `--assumptions` lists under
`libc_replacements`: `malloc` where the swap for the C library's `calloc` may reach the module's
(`mallocSwapLive`), the module's own `strdup` and `strndup` where a call LLVM recognises may reach
them (`strdupRecognised`), and the definitions a call LLVM writes may reach (`libcEmitted`). The
module's `calloc` and the other routes to `malloc` and `strdup` are exact or refused
(`checkEmittedCalls`: `X1` to `X3`, `X7`), and are no longer in the assumption. -/
def libcReplacements (rm : Raw.Module) (m : IR.Module) : List String :=
  ((if mallocSwapLive rm m then ["malloc"] else []) ++ strdupRecognised rm m ++
    libcEmitted rm m).eraseDups

/-- **A definition a call LLVM writes may reach is refused where running its body would not be
exact.** LLVM writes calls the source does not make (`emitRoutes`): the library-call simplifier
turns `printf("hi\n")` into `puts("hi")` and `fprintf` into `fwrite`, `fputs` or `fputc`;
LoopIdiomRecognize and MemCpyOpt turn loops and stores into `llvm.memset` or `llvm.memcpy`, which
the back end lowers to calls of `memset` and `memcpy`; the back end lowers `frem` to `fmod`. Where
the module defines the function, that call runs the module's body, where the semantics runs the
source's own construct (the built-in `printf`, the loop), with its own undefined behaviour. That
is exact under the named assumption `libc-replacement`, that the definition behaves as the
library function on every call LLVM writes, which it writes only where the library function is
defined (`libcEmitted`). Refused:
- a definition the middle end may call (`emittedRoutes`) that the module calls or whose address
  it uses: LLVM then gives it the library function's attributes (`memory`, `nocapture`,
  `noundef`, `willreturn`), which bind the module's own calls, where the semantics runs the body
  and would lose the library's undefined behaviour;
- a definition the back end may call at a prototype other than the one TargetLibraryInfo knows:
  the back end passes the library function's arguments;
- a definition or alias under a runtime function's name the back end may call
  (`runtimeRoute?`, `__udivti3` for a division of `i128`): no assumption covers it;
- a `"modular-format"` attribute naming a function the module defines: InstCombine may redirect
  a call to that function (`InstCombineCalls.cpp:4613` at `llvmorg-23.1.6`), whatever the
  library-call info says. -/
def checkLibcEmitted (rm : Raw.Module) (m : IR.Module) : M Unit := do
  let taken := addressUses rm
  let called := (directCalls rm).map fun (n, _, _) => resolveAliasName rm (nameStr n)
  let defs := rm.functions.filter (·.body.isSome)
  for f in m.funcs do
    unless allocLibName f.name do
      let ty := f.toDecl.ty
      let (mid, back) := emittedRoutes rm f.name ty
      if mid && (called.contains f.name || taken.contains (.named f.name)) then
        throw s!"unsupported definition of @{f.name} that the module calls, and that LLVM may \
          call in place of another library call or a loop: LLVM then gives it the library \
          function's attributes, which bind the module's own calls, where the body runs"
      if back && ((runtimeRoute? f.name).isSome || ((IR.StdLib.tliProto? f.name).isSome &&
          !IR.StdLib.tliRecognises f.name ty)) then
        throw s!"unsupported definition of @{f.name}, which LLVM's back end may call as the \
          library or runtime function of that name, at a prototype or with a behaviour the \
          semantics does not give it"
  for a in rm.aliases do
    if let some srcs := runtimeRoute? (nameStr a.name) then
      if srcs.any fun s => !(emitHolders rm taken defs s).isEmpty then
        throw s!"unsupported definition of {showName "@" a.name}, which LLVM's back end may \
          call as the library or runtime function of that name, at a prototype or with a \
          behaviour the semantics does not give it"
  let fmt := (rm.functions.flatMap (·.fnAttrs) ++ (callSites rm).flatMap (·.2.fnAttrs)).flatMap
    fun | .str "modular-format" v => (v.getD "").splitOn "," | _ => []
  if let some n := fmt.find? fun n => m.funcs.any (·.name == n) then
    throw s!"unsupported \"modular-format\" naming @{n}, which the module defines: LLVM may \
      redirect a formatted-output call to it"

/-! ### A module without a data layout

LangRef reads a module without `target datalayout` with its default specifications
(`LangRef c46feed:3708-3729`; "If you don't specify the string, the default specifications will be
used", `:3752-3756`), not x86-64's (`targetDataLayout`), which the semantics lays out
(`IR/Memory/DataLayout.lean`); the two differ only on the integers wider than 32 bits
(`Frontend/Elab/DefaultLayout.lean`).

The module means the same under both layouts as long as no type it lays out in memory depends on
the difference: its sizes, field offsets and preferred alignment agree (`layoutAgrees`), and so
does its ABI alignment where the semantics reads it (`abiAgrees`); otherwise it is refused
(`checkDefaultLayout`). A `load` or `store` without `align` reads the type's ABI alignment from
the layout (`LangRef c46feed:12413-12414`, `:12553-12554`): the elaborator fills in the default
specifications' (`TypeDefs.abiAlign`). -/

/-- How the semantics reads a type it lays out in memory. -/
inductive MemUse where
  /-- The bytes a `load`, `store`, `cmpxchg` or `atomicrmw` reads or writes: their number and,
  for an aggregate, its fields' offsets. Its alignment is the instruction's (module doc). -/
  | access
  /-- An object's: its allocation size and preferred alignment too (`alloca`, a global, a `byval`
  copy, an `sret` destination, the strides and offsets of a `getelementptr`). -/
  | object
  /-- An object's, whose ABI alignment the semantics reads too: a global without `align` whose
  object the linker chooses, an `sret` destination without `align`, a `va_arg`. -/
  | objectAbi
  /-- An object's, whose ABI alignment the semantics reads where it exceeds `a`: a global whose
  `align a` it raises to its type's ABI alignment (`IR.Global.blockAlign`). -/
  | objectAbiOver (a : Nat)

/-- The type means the same under LangRef's default specifications and x86-64's for this use: the
bytes of an access (`accessAgrees`), also the allocation of an object (`layoutAgrees`), also the
ABI alignment where it is read (`abiAgrees`). -/
def MemUse.agrees (u : MemUse) (t : IR.Ty) : Bool :=
  match u with
  | .access => accessAgrees t
  | .object => layoutAgrees t
  | .objectAbi => layoutAgrees t && abiAgrees t
  | .objectAbiOver a =>
    layoutAgrees t && (abiAgrees t || max a (defaultLayout t).align == max a t.abiAlign)

/-- The types of `sret` and `byval` among `attrs` (the front end rejects the other type
attributes), with how the semantics reads them: an `sret` destination without `align` is checked
at the type's ABI alignment (`IR.abiCheck`); a `byval` without `align` is `unsupported` when the
call runs. -/
def memAttrTys (attrs : List Raw.Attr) : List (Raw.Ty × MemUse) :=
  let noAlign := !attrs.any (· matches .align _)
  attrs.filterMap fun
    | .type "sret" t => some (t, if noAlign then .objectAbi else .object)
    | .type "byval" t => some (t, .object)
    | _ => none

/-- The source element types of the `getelementptr` constant expressions in a value. -/
partial def valueGepTys : Raw.Value → List Raw.Ty
  | .struct _ es | .array es | .vector es => es.flatMap (valueGepTys ·.val)
  | .splat a | .cast _ a _ => valueGepTys a.val
  | .bin _ _ a b | .extractelement a b => valueGepTys a.val ++ valueGepTys b.val
  | .gep _ _ t b is => t :: (b :: is).flatMap (valueGepTys ·.val)
  | .insertelement a b c | .shufflevector a b c => [a, b, c].flatMap (valueGepTys ·.val)
  | _ => []

/-- The types an instruction lays out in memory, with how the semantics reads each (`MemUse`). -/
def instMemTys : Raw.Inst → List (Raw.Ty × MemUse)
  | .alloca _ _ t .. | .gep _ t .. => [(t, .object)]
  | .load _ t .. => [(t, .access)]
  | .store _ v .. | .cmpxchg _ _ _ v .. | .atomicrmw _ _ _ _ v .. => [(v.ty, .access)]
  | .vaArg _ t => [(t, .objectAbi)]
  | .call _ _ c => c.args.flatMap (memAttrTys ·.attrs)
  | _ => []

/-- The types a module lays out in memory (`instMemTys`, parameters' attributes, globals, the
constant `getelementptr`s anywhere), each with what it is, for the message, and how the semantics
reads it. A global without `align` takes its type's ABI alignment when the linker may choose its
object: a declaration, or an `odr` definition; one with an `align` takes it where it exceeds the
`align`, for a definition of the module outside a section (`IR.Global.blockAlign`). -/
def moduleMemTys (rm : Raw.Module) : List (String × Raw.Ty × MemUse) :=
  let globals := rm.globals.map fun gv =>
    let odr := gv.sym.linkage == some .linkonce_odr || gv.sym.linkage == some .weak_odr
    (s!"global {showName "@" gv.name}", gv.ty,
      match gv.align with
      | none => if gv.init.isNone || odr then MemUse.objectAbi else .object
      | some a =>
        if gv.init.isSome && !odr && gv.«section».isNone then .objectAbiOver a else .object)
  let fns := rm.functions.flatMap fun fn =>
    let w := s!"function {showName "@" fn.name}"
    let body := fn.body.getD []
    let tys := fn.params.flatMap (memAttrTys ·.attrs) ++
      body.flatMap fun b => b.insts.flatMap (instMemTys ·.op) ++ (match b.term.op with
        | .invoke c .. | .callBr c .. => c.args.flatMap (memAttrTys ·.attrs)
        | _ => [])
    let vals := body.flatMap fun b => b.insts.flatMap (instValues ·.op) ++ termValues b.term.op
    (tys ++ (vals.flatMap valueGepTys).map (·, MemUse.object)).map fun (t, u) => (w, t, u)
  let consts := (rm.globals.flatMap (·.init.toList) ++ rm.aliases.map (·.aliasee)).flatMap
    valueGepTys
  globals ++ fns ++ consts.map ("a constant getelementptr", ·, .object)

/-- **A module without a data layout whose meaning depends on the layout is refused** (the
section's doc): a type it lays out in memory has, for the way the semantics reads it (`MemUse`),
another size, field offset or preferred alignment under LangRef's default specifications than
under x86-64's (`layoutAgrees`), or another ABI alignment where that is read (`abiAgrees`). Laid
out as x86-64's, such a module would have UB the default layout does not give it, or lack UB it
gives. A type that does not elaborate fails the module elsewhere. -/
def checkDefaultLayout (mc : ModCtx) (rm : Raw.Module) : M Unit := do
  for (w, t, u) in moduleMemTys rm do
    if let .ok it := mc.ty t then
      unless u.agrees it do
        throw s!"unsupported module without a target datalayout: {w} lays out a type with an \
          integer wider than 32 bits, whose alignment LangRef's default layout (i64:32:64) and \
          x86-64's differ on (LangRef c46feed:3708-3729)"

/-- Instruction `i` is a volatile `load`, `store`, `cmpxchg` or `atomicrmw`, or a call of
`llvm.memcpy`, `llvm.memcpy.inline`, `llvm.memmove` or `llvm.memset` whose `isvolatile` operand is
not the literal false (`IR.volatileBulk`; the semantics' own test is `IR.Inst.isVolatile`,
`IR/Concurrency/Safety.lean`). -/
def instVolatile : IR.Inst → Bool
  | .load _ _ _ vol .. | .store _ _ _ _ vol .. | .cmpxchg _ _ _ _ _ _ vol .. => vol
  | .atomicrmw _ _ _ _ _ vol _ _ => vol
  | .call { callee := .intrinsic i, args := [_, _, _, v], .. } =>
    (i matches .memcpy | .memcpyInline | .memmove | .memset) &&
      match v.val with
      | .const (.int _ k) => k.toNat != 0
      | _ => true
  | _ => false

/-- **A module that targets `nvptx64` has no volatile access.** Its kernels run as launched
threads, and the semantics does not model a volatile access in a launch, so such a module is
rejected. A module that may spawn threads on the CPU (it declares `pthread_create`) keeps its
volatile accesses: a racing volatile read reads a value LangRef leaves to the target ("If R is
volatile, the result is target-dependent", `LangRef c46feed:4150-4154`), which the threaded
judgement reads as poison, giving no UB verdict (`Module.noVolatile`,
`IR/Concurrency/Safety.lean`), and which the interpreter's `--race-rule` answers `unsupported`
(`pAccess`, `IR/Concurrency/Bind/RuleRun.lean`). -/
def checkVolatileThreads (m : IR.Module) : M Unit := do
  if m.target == .nvptx && m.funcs.any (·.blocks.any (·.insts.any instVolatile)) then
    throw "unsupported volatile access in a module that may run more than one thread (nvptx64): \
      a volatile read that races with another thread's write reads a target-dependent value \
      (LangRef c46feed:4150-4154), and volatile accesses in a launch are not modelled"

/-- Whether the body of `fn` calls `llvm.va_start` or `llvm.va_copy` (`ends`: or `llvm.va_end`). -/
def callsVa (fn : IR.Func) (ends : Bool) : Bool :=
  fn.blocks.any fun b => b.insts.any fun i =>
    match i with
    | .call c => (c.callee matches .intrinsic .vaStart | .intrinsic .vaCopy) ||
        (ends && c.callee matches .intrinsic .vaEnd)
    | _ => false

/-- Whether a definition of the module calls `llvm.va_start` or `llvm.va_copy`. -/
def startsVaList (m : IR.Module) : Bool :=
  m.funcs.any (callsVa · false)

/-- **The `va_list` of the System V convention only.** A variadic definition's areas and tag, and
the `va_*` intrinsics, are the x86-64 System V ABI's (`IR/Sem/VaList.lean`); LLVM lays them out by
the function's convention (`LowerVASTART`, `LowerVACOPY`: a `win64cc` function's `va_list` is one
pointer, `va_copy` copies 8 bytes; `preserve_nonecc`, `x86_regcallcc` and others pass the fixed
arguments in other registers). So a variadic definition, or a function calling `llvm.va_start`,
`llvm.va_copy` or `llvm.va_end`, of a convention other than C or `x86_64_sysvcc` (78) is rejected:
a static refusal of the module, which makes no claim on it. -/
def checkVaConv (m : IR.Module) : M Unit := do
  for fn in m.funcs do
    if (fn.ty.varargs || callsVa fn true) && !(fn.cc == none || fn.cc == some 78) then
      throw s!"unsupported {if fn.ty.varargs then "variadic definition" else "va_list intrinsic \
        call in a function"} of calling convention cc {fn.cc.getD 0}: the variable argument \
        areas and the va_list are the x86-64 System V convention's"

/-- **A module that may run more than one thread initialises no `va_list`.** `llvm.va_start` or
`llvm.va_copy` onto a `va_list` initialised and not yet ended is UB (C17 7.16.1.4p3, 7.16.1.2p2);
the semantics finds the live ones in the running thread's activations (`IR/Sem/VaList.lean`), not
in another thread's, which a second thread could reach through a shared pointer. So a module that
may run more than one thread (it declares `pthread_create`, read as a spawn as in
`checkThreadModel`) and calls either intrinsic is rejected: a static refusal of the whole module,
which makes no claim on it, its single-threaded runs included, and also rejects a module whose
threads never share a `va_list`. A GPU module defines no variadic function (`Elab/Func.lean`). -/
def checkVaThreads (rm : Raw.Module) (m : IR.Module) : M Unit := do
  if rm.functions.any (·.name == .named "pthread_create") && startsVaList m then
    throw "unsupported llvm.va_start or llvm.va_copy in a module that may run more than one \
      thread (it declares pthread_create): the semantics would not detect the initialisation of a \
      va_list live in another thread (C17 7.16.1.2p2, 7.16.1.4p3)"

/-- Elaborate a module, after the calls of recognised inline assembly are rewritten into direct
calls (`Asm.recognise`). With `report`, a definition that fails is replaced by `stubFunc` and its
error collected instead of failing the module (for coverage measurement; module-level errors
still fail). With `withAA`, also the module's alias table (`Elab.aliasTable`), without the
definitions replaced by stubs; otherwise the empty table. The alias metadata is checked as LLVM's
verifier checks it either way (`Elab.verifyAliasMd`). -/
def elabModuleFull (rm : Raw.Module) (opts : Options := {}) (report : Bool := false)
    (withAA : Bool := false) : M (IR.Module × IR.AATable × Array (String × String)) := do
  let rm ← Asm.recognise rm
  checkProofMode rm opts
  unless rm.asm.isEmpty do throw "unsupported module-level inline assembly"
  checkThreadModel rm
  checkAbsoluteSymbol rm
  let target ← match rm.triple with
    | some t => targetOf opts t
    | none => pure .x86
  let maxIntWidth ← match target, rm.dataLayout with
    | .x86, none => pure none
    | .x86, some dl =>
      if dl == targetDataLayout then pure none
      else if dl == legacyDataLayout then pure (some 64)
      else throw s!"unsupported data layout \"{dl}\": the semantics fixes x86-64 Linux"
    | .nvptx, some dl =>
      if dl == nvptxDataLayout then pure (some 128)
      else throw s!"unsupported data layout \"{dl}\" for nvptx64: the semantics reads \
        \"{nvptxDataLayout}\""
    | .nvptx, none =>
      throw "unsupported nvptx64 module without a target datalayout: LLVM would read it with \
        its default layout"
  for gv in rm.globals do
    if gv.name == .named "llvm.global_ctors" || gv.name == .named "llvm.global_dtors" then
      throw s!"unsupported {showName "@" gv.name}: code that runs before or after main"
  verifyModule rm { named := rm.types, maxIntWidth, target }
  checkComdats rm
  if target == .nvptx && rm.namedMd.any (·.1 == "nvvm.annotations") then
    throw "unsupported !nvvm.annotations: the legacy kernel and launch annotations, which LLVM 23 \
      upgrades to the ptx_kernel calling convention and \"nvvm.*\" attributes \
      (AutoUpgrade.cpp:6131-6227 at llvmorg-23.1.3) and the elaborator does not"
  let syms ← buildSyms rm (target == .nvptx)
  let mut ccs : Std.HashMap Raw.Name IR.CallConv := {}
  for fn in rm.functions do
    if let some cc ← withCtx s!"function {showName "@" fn.name}" (elabCC fn.cc) then
      ccs := ccs.insert fn.name cc
  -- Number the blocks of every definition first: `blockaddress` may refer to any of them, and to
  -- an unreachable one, which gets a label after the reachable ones.
  let taken := blockAddrsTaken rm
  let mut cfgs : Array Cfg := #[]
  let mut labels : Std.HashMap Raw.Name (Std.HashMap Raw.Name IR.Label) := {}
  for fn in rm.functions do
    if let some body := fn.body then
      let g ← withCtx s!"function {showName "@" fn.name}" (bodyCfg body)
      cfgs := cfgs.push g
      labels := labels.insert fn.name (Cfg.addrLabels g body fun l => taken.contains (fn.name, l))
  let defaultSpecs := target == .x86 && rm.dataLayout.isNone
  let mc0 : ModCtx := { types := { named := rm.types, maxIntWidth, target, defaultSpecs }, syms,
                        labels, ccs, opts }
  if defaultSpecs then checkDefaultLayout mc0 rm
  let mut fnTys := #[]
  let mut declTys := #[]
  for fn in rm.functions do
    match syms.get? fn.name with
    | some (.func _) => fnTys := fnTys.push (← withCtx s!"function {showName "@" fn.name}" (fnTy mc0 fn))
    | some (.decl _) => declTys := declTys.push (← withCtx s!"declaration {showName "@" fn.name}" (fnTy mc0 fn))
    | _ => pure ()
  -- LLVM checks the signature of every declared intrinsic, used or not (`Verifier.cpp:3285-3299`
  -- at `llvmorg-23.1.3`), after upgrading the old forms (`Intrinsic.upgradedSig`), and LLVM's
  -- signatures the semantics does not model are valid here (`Intrinsic.unmodelledSig`). Each
  -- declared type is kept: a call is checked against it (`checkIntrinsicCall`) and against its
  -- own type (`IR.Call.shapeOk`). The metadata operand of `experimental.noalias.scope.decl`, which
  -- `elabCall` drops from the call, is dropped from the declaration too.
  let mut intrinsicDecls : Std.HashMap Raw.Name (Except String IR.FnTy) := {}
  for fn in rm.functions do
    if let some (.intrinsic i) := syms.get? fn.name then
      let fn' := if i matches .noaliasScopeDecl then
        { fn with params := fn.params.filter fun a => !(a.ty matches .metadata) } else fn
      let t := fnTy mc0 fn'
      intrinsicDecls := intrinsicDecls.insert fn.name t
      if let .ok t := t then
        unless i.sigOk t || i.upgradedSig t || i.unmodelledSig t do
          throw s!"declaration {showName "@" fn.name}: a type its intrinsic does not have \
            (LLVM: Intrinsic has incorrect argument type!, or another signature error)"
  let mc : ModCtx := { mc0 with fnTys, declTys, intrinsicDecls }
  let ix := rm.mdIndex
  (verifyAliasMd rm ix).run' {}
  let mut globals := #[]
  for gv in rm.globals do
    if let some (.global _) := syms.get? gv.name then
      globals := globals.push (← withCtx s!"global {showName "@" gv.name}" (elabGlobal mc gv))
  let mut decls := #[]
  let mut funcs : Array IR.Func := #[]
  let mut unnamedFns : List IR.FnId := []
  let mut failed : Array (String × String) := #[]
  -- The definitions with unreachable blocks: index, raw function, body, reachable locals' types.
  let mut deadWork : Array (Nat × Raw.Function × List Raw.Block × Std.HashMap Raw.Name IR.Ty) :=
    #[]
  -- The elaborated definitions, for the module's rule on vectorize hints (`checkFpHints`).
  let mut defs : Array (Nat × Raw.Function × List Raw.Block) := #[]
  -- The alias attachments of each elaborated definition's statements (`elabFuncAA`).
  let mut aaRecs : Array (IR.FnId × List AARaw) := #[]
  -- The definitions replaced by a stub after their elaboration (report mode), whose flagged
  -- latches are dropped with their body.
  let mut stubbed : Std.HashSet Nat := {}
  let cross := contractCrosses rm
  for fn in rm.functions do
    match syms.get? fn.name, fn.body with
    | some (.decl _), _ =>
      decls := decls.push (← withCtx s!"declaration {showName "@" fn.name}" do
        checkSymbol "function" fn.sym
        elabDecl mc .env fn)
    | some (.func _), some body =>
      if fn.sym.unnamedAddr.isSome then unnamedFns := funcs.size :: unnamedFns
      let r := withCtx s!"function {showName "@" fn.name}" do
        checkSymbol "function" fn.sym
        checkDefinitionMd fn
        elabFuncAA mc ix fn body cfgs[funcs.size]! cross
      match r, report with
      | .ok (f, tys, aa), _ =>
        let g := cfgs[funcs.size]!
        if g.order.size < body.length then deadWork := deadWork.push (funcs.size, fn, body, tys)
        let deadLabels := ((mc.labels.get? fn.name).map (·.size)).getD 0 - g.order.size
        defs := defs.push (funcs.size, fn, body)
        unless aa.isEmpty do aaRecs := aaRecs.push (funcs.size, aa)
        -- LLVM infers nothing from a definition that is not exact (`IR.FnAttrs.noInfer`).
        let inexact := fn.sym.linkage == some .linkonce_odr || fn.sym.linkage == some .weak_odr ||
          (semanticInterposition rm && !symDsoLocal fn.sym)
        funcs := funcs.push { f with deadLabels,
                                     attrs := { f.attrs with noInfer := f.attrs.noInfer || inexact } }
      | .error e, false => throw e
      | .error e, true =>
        failed := failed.push (nameStr fn.name, e)
        let d ← (elabDecl mc .env fn).toOption.getDM
          (pure { name := nameStr fn.name, ty := ← fnTy mc fn })
        funcs := funcs.push (stubFunc d)
    | _, _ => pure ()
  let fpMath := funcs.any (·.blocks.any (·.insts.any instFpMath))
  for (k, fn, body) in defs do
    match withCtx s!"function {showName "@" fn.name}" (checkFpHints ix fpMath body), report with
    | .ok (), _ => pure ()
    | .error e, false => throw e
    | .error e, true =>
      failed := failed.push (nameStr fn.name, e)
      funcs := funcs.set! k (stubFunc funcs[k]!.toDecl)
      stubbed := stubbed.insert k
  -- The kernels (`IR.Module.kernels`): the definitions of convention `ptx_kernel`, with their
  -- launch annotations (`launchBounds`, already validated by `elabDecl`).
  let mut kernels : List IR.Kernel := []
  for (k, fn, _) in defs do
    if funcs[k]!.cc == some IR.ptxKernelCC then
      kernels := { fn := k, launch := ← withCtx s!"function {showName "@" fn.name}"
                    (launchBounds fn.fnAttrs true) } :: kernels
  -- The flagged latches (`IR.Module.mpLatches`), by definition.
  let mpLatches := defs.toList.flatMap fun (k, _, body) =>
    if stubbed.contains k then [] else (mpLatchLabels ix body cfgs[k]!).map (k, ·)
  -- The headers of those loops whose loop identifier LLVM does not find (`IR.Module.mpOpen`).
  let mpOpen := defs.toList.flatMap fun (k, _, body) =>
    if stubbed.contains k then [] else (openLoopHeaders ix body cfgs[k]! funcs[k]!).map (k, ·)
  let (localGlobals, localFns) := localSyms rm syms
  let m : IR.Module := { globals, decls, funcs, unnamedFns := unnamedFns.reverse, target,
                         kernels := kernels.reverse, mpLatches, mpOpen, localGlobals, localFns }
  checkVolatileThreads m
  checkSingleThreadScope rm m
  checkLibcDefinitions rm m
  checkZeroedVariants rm
  checkEmittedCalls rm m
  checkLibcEmitted rm m
  checkUnusedConsts mc rm m
  checkVaThreads rm m
  checkVaConv m
  for (k, fn, body, tys) in deadWork do
    let r := withCtx s!"function {showName "@" fn.name}"
      (checkDeadBlocks mc ix m fn body cfgs[k]! tys)
    match r, report with
    | .ok (), _ => pure ()
    | .error e, false => throw e
    | .error e, true =>
      failed := failed.push (nameStr fn.name, e)
      funcs := funcs.set! k (stubFunc funcs[k]!.toDecl)
      stubbed := stubbed.insert k
  let m := { m with funcs, mpLatches := m.mpLatches.filter fun (k, _) => !stubbed.contains k,
                     mpOpen := m.mpOpen.filter fun (k, _) => !stubbed.contains k }
  let aa ← if withAA then
      (aliasTable rm ix m (aaRecs.toList.filter fun (k, _) => !stubbed.contains k)).run' {}
    else pure {}
  return (m, aa, failed)

/-- `elabModuleFull` without the alias table. -/
def elabModuleReport (rm : Raw.Module) (opts : Options := {}) (report : Bool := false) :
    M (IR.Module × Array (String × String)) := do
  let (m, _, failed) ← elabModuleFull rm opts report
  return (m, failed)

/-- Elaborate a module. -/
def elabModule (rm : Raw.Module) (opts : Options := {}) : M IR.Module :=
  (·.1) <$> elabModuleReport rm opts

/-- **Elaborate a module with its alias table** (`IR.AATable`, docs: metadata, "Alias metadata"):
the module is `elabModule`'s, and the table holds the alias metadata `Frontend.strip` removes, so
`elabModuleAA (strip M)` is `elabModule M` with the empty table (`LLVM2Lean/Tests/Frontend/Strip.lean`). -/
def elabModuleAA (rm : Raw.Module) (opts : Options := {}) : M (IR.Module × IR.AATable) := do
  let (m, aa, _) ← elabModuleFull rm opts (withAA := true)
  return (m, aa)

end LLVM2Lean.Frontend.Elab
