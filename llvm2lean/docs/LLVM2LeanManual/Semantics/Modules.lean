import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Modules and global values" =>
%%%
tag := "modules"
%%%

LangRef describes a module as a translation unit of a program: its functions, global variables
and symbol table entries (LangRef c46feed, "Module Structure"), and the machine it is compiled
for. A linker joins it with other modules, and a loader places the result in memory. Linkage,
aliases and comdats decide which definition of a name the program runs; the data layout and the
target triple decide how values sit in memory; special globals run code before `main`. A
semantics of one module has to know each of these facts, or refuse the module.

LLVM2Lean reads a module as closed code in an open environment. The semantics runs the module's own
definitions as written; the rest of the program, the other modules and the C library, is the
environment, which answers the module's external calls ({ref "semantics-oracles"}[Runs and the
machine, "Oracles"]). A link-time fact that could change which code runs is refused, unless the
semantics can assume the change away: that a replacement is equivalent, or does not happen. Those
assumptions, and the facts that only constrain the rest of the program, are named assumptions that
the interpreter reports.

A program's target is x86-64 Linux, or nvptx64 in the GPU mode (section "The two targets"). Before
the first instruction, each global variable
and each function becomes a _block_, an object of the semantics' memory
({ref "memory-blocks"}[Memory, "Blocks"]), at an address that the run draws, an input over which
a proof quantifies
({ref "pointers-block-addresses-as-internal-choices"}[Pointers, "Block addresses as internal
choices"]). From there on, a module is its blocks and its code.

# A module
%%%
tag := "modules-a-module"
%%%

After the front end, a module is a value of {name LLVM2Lean.IR.Module}`Module`: three arrays, of
global variables, of external function declarations and of defined functions; the module's
target; and side tables that the next sections introduce, such as the local symbols. It has no
field for a visibility, a section's name or a comdat: the semantics runs one module, so it keeps
of a global value what can change a run of it, and the front end checks the rest, then drops it.
The front end builds the value from the text
({ref "front-end-the-core-syntax"}[Reading a module, "The core syntax"]).

The statuses of this chapter's constructs are those of {ref "semantics-runs-and-outcomes"}[Runs and
the machine, "Runs and outcomes"]; the _front end_, which parses, elaborates and checks the text, is
what refuses or drops a construct, before any run. The _checker_ is a Lean function that every
elaborated module must pass, the gate that proofs rely on ({ref "front-end-the-checker"}[Reading a
module, "The checker"]).

The _GPU mode_, an option of the front end (`llvm2lean-run --gpu`), also accepts modules for
nvptx64, NVIDIA's PTX, whose kernels a launch of many threads runs
({ref "threads-gpu-kernels-in-the-front-end"}[Threads, "GPU kernels in the front end"]). The
chapter names its exceptions where they arise.

A call to a definition enters its basic blocks, which the semantics runs. A call to a declaration
leaves the module: the environment runs it
({ref "semantics-environment-answers-and-their-positions"}[Runs and the machine, "Environment
answers and their positions"]), unless the declaration is a built-in, a C library function that the
semantics runs itself ({ref "library"}[Library functions]). A declaration named `llvm.*` is an
intrinsic ({ref "intrinsics"}[Intrinsic functions]).

Module-level inline assembly, machine code handed to the target's assembler (LangRef c46feed,
"Module-Level Inline Assembly"), is refused: it may define any symbol the module declares, in code
that the semantics does not read.

# Linkage and preemption
%%%
tag := "modules-linkage-and-preemption"
%%%

Every global value has a linkage, which tells the linker what to do when several modules define
the same name, and whether other modules may name it at all (LangRef c46feed, "Linkage Types").
The semantics keeps three facts of it: whether the definition that runs may be another module's,
whether LLVM may infer attributes from the definition, and whether code outside the module can
name the symbol.

Five linkages say that the definition that runs may not be this one: with `weak`, `linkonce` and
`common` the linker may keep another module's; an `extern_weak` symbol may resolve to none; an
`available_externally` definition is never emitted, and stands for one "known to be somewhere
outside the module" (LangRef c46feed, "Linkage Types"), which LangRef does not say it equals. A
run of this body would prove nothing about the program, so the front end refuses all five, on
global variables and functions, and on an alias where the module uses it. The GPU mode excepts
CUDA's built-in variables, such as `threadIdx`, which the launch gives. `appending` is refused
too, except on `llvm.used` and `llvm.compiler.used`, which are dropped: the program's array holds
the elements of every module that defines it.

`linkonce_odr` and `weak_odr` may be replaced only by an equivalent definition, so they are accepted
under a named assumption (section "`odr` definitions"). A `dso_preemptable` definition may be
replaced when the program is loaded, a `dso_local` one may not (LangRef c46feed, "Runtime Preemption
Specifiers"). LLVM assumes no such replacement unless the module flag `SemanticInterposition` is
set, and so does the semantics: it drops the specifiers and, under the flag, assumes the replacement
away (section "Link-level assumptions"). Of a function that another definition may replace, the
front end keeps one fact: LLVM infers no attribute from it, and neither does the semantics
({ref "progress-violations-of-mustprogress-and-willreturn"}[Termination and progress, "Violations of
`mustprogress` and `willreturn`"]). Visibility styles and DLL storage classes, which say how the
linker exports a name, are dropped, but a `hidden` or `protected` symbol counts as `dso_local`, as
in LLVM.

The third fact, locality, limits what an external call can touch. The environment reaches a block
by naming its symbol, or through a pointer the module gave it, which has then _escaped_
({ref "calls-escape-what-the-environment-can-reach"}[Calls, "Escape: what the environment can
reach"]). `internal` and `private` make a symbol local, "only directly accessible by objects in
the current module" (LangRef c46feed, "Linkage Types"); `internal` is C's `static`. The front end
lists the local globals and definitions in two side tables, leaving out those that code outside
can still name, through an alias of another linkage or `llvm.used`. The environment reaches a
local block only once it has escaped
({ref "calls-blocks-the-environment-can-name"}[Calls, "Blocks the environment can name"]), so
across a call that the environment answers, a proof keeps its facts about a `static` variable
whose address has not escaped.

## `odr` definitions
%%%
tag := "modules-odr-definitions"
%%%

`linkonce_odr` and `weak_odr` mark a definition that other modules may contain too, all
equivalent by the One Definition Rule, C++'s rule that every definition of an inline function or
a template in a program means the same (ISO/IEC 14882:2020, `[basic.def.odr]`); the linker keeps
any one. The front end accepts the linkage, so a call runs this module's definition, exactly as
long as the others are equivalent, a named assumption (next section). It also keeps that LLVM
infers no attribute from the definition and, for a global variable, one bit,
{name LLVM2Lean.IR.Global.odr}`Global.odr`, which lowers its alignment when it has no `align` or
one below its type's ABI alignment.

The refinement library has the linker's choice, to prove that an optimiser may replace an `odr` body
by an equivalent one: a call whose definition is an internal choice among several bodies, read by a
decoder ({ref "choice-layer-decoders" (remote := "fvm")}[FVM's manual, "Decoders"]), is refined by
any one of them that is relocatable ({name LLVM2Lean.IR.refines_odrCall}`refines_odrCall`;
{ref "choice-layer-refinement" (remote := "fvm")}[FVM's manual, "Refinement"]). This theorem does
not discharge the assumption, and the semantics of a module, {name LLVM2Lean.IR.sem}`sem`, makes no
such choice: each name has one definition.

## Link-level assumptions
%%%
tag := "modules-link-level-assumptions"
%%%

Some facts about the other modules cannot be checked in one module. The semantics takes them as
named assumptions: a proof about the module holds of the program where they hold, and no run tests
them, since a run sees one module. The interpreter lists them for a person to check
({ref "limits-assumptions-about-the-environment"}[Limits, "Assumptions about the environment"]).
`llvm2lean-run --assumptions` prints those of this chapter under `link`:

- the other modules' definitions of an `odr` name are equivalent to this module's;
- under the module flag `SemanticInterposition`
  ({ref "metadata-module-flags"}[Metadata, "Module flags"]), no definition that is not
  `dso_local` is replaced when the program is loaded;
- an alias denotes its aliasee (section "Aliases, ifuncs and comdats");
- a declaration placed in a section resolves, as any declaration does, to a definition that the
  environment stands for, whatever the section holds.

A global declaration adds one more. The semantics gives it a block of its declared type's
allocation size, aligned to its `align` or else to the type's ABI alignment, and assumes that the
definition it resolves to is at least as large and as aligned: LangRef makes a smaller or less
aligned definition UB (LangRef c46feed, "Global Variables"). The same report lists each global
declaration under `globals`, with that size and alignment.

# Calling conventions
%%%
tag := "modules-calling-conventions"
%%%

A calling convention says how a call passes its arguments and result, in registers or on the
stack (LangRef c46feed, "Calling Conventions"). The semantics works at a
level where an argument is a value bound to a parameter, so `fastcc`, `coldcc` and the numbered
conventions run as the C convention does. It keeps the convention, as LLVM's number
({name LLVM2Lean.IR.CallConv}`CallConv`), for LangRef's one rule: a call whose convention is not
its callee's is UB (LangRef c46feed, "`call` Instruction").

The front end refuses a direct call whose convention differs from its callee's, and the checker
requires the match. Indirect calls are made at the C convention, and the address of a function of
another cannot be taken, so a mismatch at run time comes only from a pointer the environment gave,
and is UB once the pointer designates the callee. A variadic definition, or one that calls
`llvm.va_start`, `llvm.va_copy` or `llvm.va_end`, at a convention other than C's or
`x86_64_sysvcc` is refused, since the semantics lays out variable arguments as the x86-64
System V convention does ({ref "calls-variable-arguments"}[Calls, "Variable arguments"]). The
convention also decides which calls at another type are allowed
({ref "calls-calls-at-another-type"}[Calls, "Calls at another type"]) and which definitions are
GPU kernels.

# Named structure types
%%%
tag := "modules-named-structure-types"
%%%

LangRef lets a module name struct types: `%T = type { i32, ptr }` defines an identified type,
distinct from every other type of the same body (LangRef c46feed, "Structure Types"). The
semantics' types ({name LLVM2Lean.IR.Ty}`Ty`) are structural: the front end replaces each
identified type by its body, so `%T` and the literal type `{ i32, ptr }` are one type to the
semantics. With opaque pointers, the name of a struct never decides what a run does; only its
layout does, and the layout is the body's.

`%T = type opaque` declares a struct whose body is not known; it has no layout, so the front end
refuses it wherever the module uses it, on one of two grounds. Where a size or a value is needed,
in a `load`, an `alloca`, a `getelementptr`, a parameter, a constant, a vector's element or
`byval`, the module is invalid IR, which `llvm-as` rejects too. Where LLVM accepts a type without a
size, the value type of an external global (also inside an array or a structure), a function's
result and the type of `sret`, it is valid IR whose memory the semantics cannot lay out, and the
refusal says `unsupported`. A definition that contains itself, `%T = type { %T }`, is
refused as cyclic, and the packed flag is kept, since it changes the layout.

# Global variables
%%%
tag := "modules-global-variables"
%%%

A global variable becomes one block of its type's allocation size (section "The data layout"),
allocated before the first instruction (section "Globals, functions and labels as blocks"). The
block's fixed fields ({ref "memory-blocks"}[Memory, "Blocks"]) are set when it is allocated and
never change, as FVM's {ref "memory-layer-memory-models" (remote := "fvm")}[rely] requires. Besides
its size and alignment, three come from the global:

- its kind is constant for a `constant` or a global of a read-only address space: a store to it is
  UB;
- `unnamed`, for an `unnamed_addr` constant (next paragraph);
- its _home_ address space, the one it is allocated in.

`unnamed_addr` says that the address is not significant: LLVM may merge the constant with an
equal one, or duplicate it (LangRef c46feed, "Global Variables"). A run that observes the address
is then `unsupported`
({ref "pointers-addresses-a-program-cannot-observe"}[Pointers, "Addresses a program cannot
observe"]). `local_unnamed_addr`, insignificant to LangRef only within the module, is read the
same way. A global that is not a constant keeps an observable block, since only constants are
merged.

A declaration, a global without an initialiser, still gets a block (section "Link-level
assumptions"). Its contents are those of the module that defines it (LangRef c46feed, "Global
Variables"), which this module does not hold, so the environment gives them: one environment
answer per byte, read as data when the module is initialised
({name LLVM2Lean.IR.Val.ofEnv}`Val.ofEnv`), then held in memory like any other byte. Two loads with
no store between them read the same value, and the zero oracle gives zero bytes. A pointer loaded
from them has no provenance, so an access through it is `unsupported`, and UB at address 0
({ref "pointers-accesses-through-an-address-without-provenance"}[Pointers, "Accesses through an
address without provenance"]). From the first environment step on, the block is under the rule
of every block another file can name: it escapes, and the step may write it where the callee may
write other memory
({ref "calls-what-an-external-call-does-to-memory"}[Calls, "What an external call does to
memory"]); a declared `constant` is read-only and keeps its bytes. The C library's standard
streams and `environ` are the exception: the start link gives them (section "The start link").
`section`,
`partition`, `comdat` (once checked, section "Aliases, ifuncs and comdats") and the code model,
which place the object in the file, are dropped, but for whether a global has a section, on which
its alignment depends.

LangRef gives a global with `align` "exactly that alignment", but forbids over-aligning it only in
a section (LangRef c46feed, "Global Variables"); outside one, LLVM raises an `align` below the
type's ABI alignment to it (`DataLayout::getPreferredAlign`). So does the semantics, for a
definition no other module's can replace
({name LLVM2Lean.IR.Global.blockAlign}`Global.blockAlign`): an `i32` defined `align 1` takes an
`align 4` load. A declaration or an `odr` definition keeps its `align`: the object that runs may be
another module's.

Four properties of a global are refused, each for its reason:

- `thread_local`, in every model of thread-local storage (LangRef c46feed, "Thread Local Storage
  Models"): it makes one object per thread, where a block is one object for the run;
- `externally_initialized`: the initial value is not the initialiser, and nothing says what it is;
  the GPU mode accepts it for the variables the host writes before a launch
  ({ref "threads-a-launch"}[Threads, "A launch"]);
- `!absolute_symbol`, which bounds the address the linker gives the symbol, where the semantics
  draws every address without regard to such ranges;
- in the GPU mode, a declaration in an address space other than 0, except CUDA's built-in
  variables and dynamic shared memory, whose objects the launch gives.

## Alignment of a global without `align`
%%%
tag := "modules-alignment-of-a-global-without-align"
%%%

LangRef leaves the alignment of a global that states none to the target, "whatever it feels
convenient" (LangRef c46feed, "Global Variables"). LLVM's optimiser relies on the target's choice:
GlobalOpt, its pass that rewrites global variables, and `infer-alignment`, the pass that raises an
access's alignment to what it can prove, give a global's accesses the alignment LLVM knows it has.
So the semantics gives the block that alignment,
{name LLVM2Lean.IR.Global.blockAlign}`Global.blockAlign`:

- a definition that no other module's can replace gets LLVM's preferred alignment for its type
  (section "The data layout"), raised to 16 bytes when the type is wider than 128 bits
  ({name LLVM2Lean.IR.Ty.globalAlign}`Ty.globalAlign`, after LLVM's
  `DataLayout::getPreferredAlign`);
- a declaration, or a `linkonce_odr` or `weak_odr` definition, gets its type's ABI alignment only,
  since the definition that runs may be another module's, which guarantees no more. LangRef's rule
  on declarations lists the replaceable definitions without the `odr` linkages; the semantics
  follows LLVM, which counts them.

Too small an alignment would make UB of the `align 16` accesses that the optimiser introduces; too
large a one would hide UB in the `odr` case. *Example.* A 152-byte buffer, the shape of GCC's
C torture test `20071120-1`, has a preferred alignment of 1, but its 1,216 bits are more than 128,
so its block is 16-aligned. The same buffer `linkonce_odr` is 1-aligned, and an `align 16` load of
it is UB wherever the drawn address is not a multiple of 16:

```lean
/-- The alignment of the block of the first global of a module, if the module elaborates. -/
def firstGlobalAlign (src : String) : Option Nat :=
  match LLVM2Lean.Frontend.elaborateText src with
  | .ok m => m.globals[0]?.map (·.blockAlign)
  | .error _ => none

#guard firstGlobalAlign "@buf = global [152 x i8] zeroinitializer" == some 16
#guard firstGlobalAlign "@buf = linkonce_odr global [152 x i8] zeroinitializer" == some 1
```

# Functions
%%%
tag := "modules-functions"
%%%

A function definition is its declaration, the contract that its attributes state
({ref "attributes"}[Attributes and operand bundles]), with its basic blocks; a declaration is the
contract alone. The address of a function is a code block, of size zero and read-only
({ref "calls-function-pointers-and-code-blocks"}[Calls, "Function pointers and code blocks"]),
which is `unnamed` when the definition is `unnamed_addr`, since LLVM may then merge identical
functions (LangRef c46feed, "Functions"). Four properties of a function are refused here:

- a garbage-collector strategy (`gc`), which makes the compiler support a collector (LangRef
  c46feed, "Garbage Collector Strategy Names") that the semantics does not have;
- prefix and prologue data, bytes placed before the function's entry or at its start (LangRef
  c46feed, "Prefix Data", "Prologue Data"), which code may read or run but the IR does not
  describe;
- a function in an address space other than 0;
- a definition of an `llvm.*` name, which is invalid IR: it would run where the intrinsic is
  meant.

The personality function, which drives the unwinding of an exception through a frame, may only be
the Itanium C++ one, `__gxx_personality_v0` ({ref "calls-exceptions"}[Calls, "Exceptions"]).
`section`, `align`, `prefalign` and, once checked (next section), `comdat` are dropped: they place
the code in the file.

# Aliases, ifuncs and comdats
%%%
tag := "modules-aliases-ifuncs-and-comdats"
%%%

An alias gives a second name to a global value, or to a constant expression over one (LangRef
c46feed, "Aliases"). An alias of a global name, `@a = alias i32, ptr @g`, denotes that name: the
front end resolves `@a` to `@g`, so the alias has `@g`'s block. That an alias denotes its aliasee
in every module of the program is a named assumption (section "Link-level assumptions").

The front end refuses the other aliases where the module uses one, in a global's initialiser or in
an instruction of a reachable basic block:

- an alias of any other constant, such as a `getelementptr` into `@g`;
- an alias with one of the five linkages refused in section "Linkage and preemption": LangRef
  forbids replacing its uses by its aliasee, since the definition that runs may be another's;
- an `unnamed_addr` alias of a global whose address is observable: LangRef guarantees only that
  the alias points to the same content, so it may have another address, which one block cannot
  give it.

An ifunc names a function that a resolver, a function of the module, picks when the program is
loaded (LangRef c46feed, "IFuncs"); the front end refuses it where the module uses it, since the
resolver runs at load time, outside any run. A module that only defines such an alias or ifunc is
accepted, and runs exactly.

A comdat groups sections that the linker keeps or discards together: of the groups of one key in
several modules it keeps one, unless the comdat is `nodeduplicate` (LangRef c46feed, "Comdats").
Another module's group may then replace any member that is not local, an `external` one included.
So the front end refuses a definition in a comdat other than `nodeduplicate` (`checkComdats`)
unless it is `linkonce_odr` or `weak_odr`, whose replacement is equivalent by assumption (section
"`odr` definitions"), or local, `private` or `internal`: a local symbol binds only within its
object file, so no other module defines it. LLVM's verifier rejects a `private` member only on COFF
targets, which the front end does not accept. Comdats are then dropped, once the front end has
checked, as LLVM's parser does, that each comdat a global names is defined.

# The data layout
%%%
tag := "modules-the-data-layout"
%%%

A module's data layout says how its target lays values out in memory (LangRef c46feed, "Data
Layout"). In LLVM2Lean every quantity that the memory reads derives from two facts per type, its
size in bits and its ABI alignment, together a {name LLVM2Lean.IR.Layout}`Layout`:

- the _store size_, the size in bits rounded up to whole bytes, is the number of bytes that a
  load or a store of the type reads or writes;
- the _allocation size_, the store size rounded up to the alignment, is the distance between two
  elements of an array, the step of `getelementptr`, and what `alloca` reserves;
- a struct's fields each start at the next multiple of their alignment, and the struct is padded
  at its end to its own alignment, the largest of its fields'; a packed struct has alignment 1
  and no padding.

The _preferred alignment_, which LLVM gives an `alloca` or a global without `align`, is the ABI
alignment but for structs and arrays of them, at least 8-aligned by LLVM's default rule for
aggregates; the raise to
16 bytes of section "Alignment of a global without `align`" is for globals only.

The layout is a function, {name LLVM2Lean.IR.Ty.layout}`Ty.layout`, transcribed from LLVM's
`DataLayout.cpp` for the string that Clang 23 writes for x86-64 Linux; it is not a parser of layout
strings. The front end compares the module's `target datalayout`, as text, with the strings that
mean this function: Clang 23's x86-64 string; the one Clang wrote before LLVM 18, without
`i128:128`, under which the integers wider than 64 bits are refused; and, in the GPU mode,
nvptx64's, under which the integers wider than 128 bits and `x86_fp80` are refused.

Any other string is refused, so the non-integral pointers of LangRef's `ni` specification (LangRef
c46feed, "Non-Integral Pointer Type") never reach the semantics. The spaces 270 to 272 that
x86-64's string describes do not either, since x86-64's table of address spaces has space 0 alone
(section "Address spaces of a target").

*Example.* In `{ i8, i64, i8 }`, the `i64` waits for the next multiple of 8, so the fields lie at
0, 8 and 16, and the struct, 8-aligned, takes 24 bytes. In `.struct false fs`, `false` says that
the struct is not packed:

```lean
/-- The struct type `{ i8, i64, i8 }`. -/
def threeFields : LLVM2Lean.IR.Ty := .struct false [.int 8, .int 64, .int 8]

#guard LLVM2Lean.IR.Ty.fieldOffsets false [.int 8, .int 64, .int 8] == [0, 8, 16]
#guard threeFields.allocSize == 24 && threeFields.abiAlign == 8
```

## Modules without a data layout or triple
%%%
tag := "modules-modules-without-a-data-layout-or-triple"
%%%

Without a triple, a module is read as x86-64 Linux. Without a layout, LangRef reads it with its
default specifications (LangRef c46feed, "Data Layout"), not x86-64's, and so does the semantics,
with a triple or without, though `opt` and `llc` derive a layout from a triple. An nvptx64 module
without a layout is refused.

The two layouts differ only on the integers wider than 32 bits. In a specification `iN:abi:pref`,
alignments in bits, the default's widest, `i64:32:64`, aligns them to 4 bytes, where x86-64 aligns
them to 8, or 16 over 64 bits. `x86_fp80`, without a default specification, is 16-aligned under
both, as LLVM gives it.

The memory and its laws are written over one layout function, x86-64's, so the front end refuses
a module without a layout where a type it lays out in memory depends on the
difference ({name LLVM2Lean.Frontend.Elab.checkDefaultLayout}`checkDefaultLayout`): the bytes an
access reads or writes; the size, field offsets and preferred alignment of an object; and the ABI
alignment where the semantics reads it, as for a global whose definition may be another module's.
Laid out as x86-64's, such a module would gain or lose UB.

A `load` or `store` without `align` is given the ABI alignment of its type under the default
layout, which the front end writes on the instruction. So a module that passes means, under the
semantics' layout, what it means under LangRef's defaults. The proof mode
{name LLVM2Lean.Frontend.Elab.Options.requireTarget}`requireTarget` refuses a module that does
not state both ({ref "front-end-modules-in-proofs"}[Reading a module, "Modules in proofs"]).

*Example.* Under the defaults, `{ i8, i64, i8 }` has its fields at 0, 4 and 12, and takes 16
bytes (the last argument of `defaultOffsetsFrom` is the first field's offset). A module without a
layout that allocates it is refused; with x86-64's layout stated, it is accepted:

```lean
#guard LLVM2Lean.Frontend.Elab.defaultOffsetsFrom false [.int 8, .int 64, .int 8] 0 == [0, 4, 12]
#guard (LLVM2Lean.Frontend.Elab.defaultLayout threeFields).allocSize == 16

/-- The front end refuses the module's text. -/
def refused (src : String) : Bool :=
  match LLVM2Lean.Frontend.elaborateText src with
  | .ok _ => false
  | .error _ => true

/-- A function that allocates `{ i8, i64, i8 }`. -/
def allocates : String := "define void @f() {\n  %p = alloca { i8, i64, i8 }\n  ret void\n}\n"

#guard refused allocates
#guard !refused
  ("target datalayout = \"" ++ LLVM2Lean.Frontend.Elab.targetDataLayout ++ "\"\n" ++ allocates)
```

The `i64`, 4-aligned under the defaults, starts at 4 instead of 8, so the last field starts at 12
and the struct takes 16 bytes.

# Targets and address spaces
%%%
tag := "modules-targets-and-address-spaces"
%%%

The target triple names the machine a module is compiled for (LangRef c46feed, "Target Triple"); in
LLVM2Lean it picks one of two targets ({name LLVM2Lean.IR.Target}`Target`), x86-64 Linux, by
default, or nvptx64, NVIDIA's 64-bit PTX, in the GPU mode. A target is chiefly a table of _address
spaces_, the separate kinds of memory that a pointer type may name; rather than read the table, the
memory follows three fixed rules that agree with the table of both targets.

## The two targets
%%%
tag := "modules-the-one-supported-target"
%%%

x86-64 Linux is the target by default; nvptx64 is accepted only in the GPU mode, for GPU kernels.
The default triple test admits what LLVM 23 reads as x86-64 Linux with an LP64 layout (64-bit `long`
and pointers): the architecture `x86_64` or `x86_64h`, any vendor, an operating system, the third
component, that starts with `linux`, and any environment but the x32 ones (`gnux32`, `muslx32`, with
32-bit pointers), with an object format other than Mach-O or COFF. So `-gnu`, `-musl`, `-android`
and `-ohos` pass. LLVM reads a module's triple by position, without normalising it:
`x86_64-linux-gnu` has the operating system `gnu`, and is refused.

The proof mode `requireTarget` narrows the test to `x86_64-<vendor>-linux-gnu`
({ref "front-end-modules-in-proofs"}[Reading a module, "Modules in proofs"]): the other
environments' C libraries are not glibc, the one the built-ins model. In the GPU mode the
architecture `nvptx64` picks the GPU target. `amdgcn` is refused with its reason: AMD's GPUs have
32-bit address spaces and spaces that alias, outside the rules of the next section.

## Address spaces of a target
%%%
tag := "modules-address-spaces-of-a-target"
%%%

{name LLVM2Lean.IR.Target.table}`Target.table` gives each space that the target supports: its
pointer size; its _index width_, at which `getelementptr` computes; its null pointer's bits;
whether it is read-only, and whether its globals are initialised; and whether the generic space 0
_reaches_ it, that is, whether a pointer of space 0 may designate its objects. x86-64 has space 0
alone, nvptx64 five (generic 0, global 1, shared 3, read-only constant 4, local 5). The checker
admits only the spaces of the module's target; the memory reads three fixed rules instead:

- an access or a cast through space 0 reaches every block; through a space `s` other than 0, only
  the blocks allocated in `s`;
- a pointer is 8 bytes, with an index width of 64 bits, in every space, and the null pointer of
  every space is the _null block_, at address 0, which holds no object: an access through it is
  UB in space 0 and `unsupported` in the others (section "`addrspacecast` and accesses through a
  space");
-  addresses are observed through space 0 only: the checker admits `ptrtoint`, `ptrtoaddr` and
  pointer comparisons on space 0 alone, and an integer or floating-point load of the bytes of a
  pointer stored at another space is `unsupported`, unless a poison bit, or for an integer an excess
  bit, makes it poison ({ref "memory-pointer-bytes-read-as-an-integer"}[Memory, "Pointer bytes read
  as an integer"]).

{name LLVM2Lean.IR.Target.uniform}`Target.uniform` says that a table agrees with these rules, and
`decide` proves it of both targets. x86-64 collapses: a well-formed x86-64 module has only
pointers of space 0, accesses through it and no `addrspacecast` (theorems of the module
`LLVM2Lean.IR.Syntax.Sound`), so every proof about its accesses is one about space 0.

NVPTX does not initialise shared and local memory: `llc` drops an initialiser of zeros there,
accepts `undef` and `poison`, and rejects any other, so the front end reads zeros as `undef`, poison
in every byte, and refuses any other initialiser.

## `addrspacecast` and accesses through a space
%%%
tag := "modules-addrspacecast-and-accesses-through-a-space"
%%%

The memory has one namespace of blocks. A block has a home space, the one it was allocated in; a
pointer is a block and an offset, and records no space; the static space of an access travels on
the instruction, in an {name LLVM2Lean.IR.AccSpace}`AccSpace`.

An `addrspacecast`, an instruction or a constant expression, to a space that reaches the
pointer's block keeps the block and the offset: LangRef says that the result, when it is
dereferenceable, refers to the same location (LangRef c46feed, "`addrspacecast .. to`
Instruction"). For three kinds of operand LangRef leaves the result to the target: a pointer into
a block that the space does not reach, the null pointer of space 0, and an address without
provenance. A run that casts one of them is `unsupported`
({ref "conversions-bitcast-and-addrspacecast"}[Conversion and other operations, "`bitcast` and
`addrspacecast`"]), since LangRef does not fix the result.

An access through a space that does not reach its block is UB. Through the null pointer of a space
other than 0, it is `unsupported`: LangRef assumes the null pointer non-dereferenceable in space 0
only, and an object may sit at address 0 of another space.

`!noalias.addrspace` on an access lists ranges of address spaces that the accessed object is not
in (LangRef c46feed, "`noalias.addrspace` Metadata"). On a `load`, a `store`, an `atomicrmw` or
a `cmpxchg`, the semantics keeps the ranges in the access's `AccSpace`, and makes the access UB
when its block's home lies in one of them, inside the operation for the last two, after its own
UB; the checker refuses an empty or full range, as LangRef does for `!range`. On a call, where
LangRef allows it too, the front end refuses it.

# Initialisation, constructors and destructors
%%%
tag := "modules-initialisation-constructors-and-destructors"
%%%

A run calls one function of the module, the _entry function_: for `llvm2lean-run`, the start
function of the linked module, which calls `main` (section "The start link"; with `--launch`, a
kernel: {ref "threads-a-launch"}[Threads, "A launch"]); for a proof or a test, any definition
({name LLVM2Lean.IR.run}`run` takes it as an argument). It first initialises the module (next
section), then calls the entry function above the start frame, which stands for the C runtime's code
around `main` and runs the exit handlers registered with `__cxa_atexit` when the entry function
returns ({ref "semantics-the-llvm-frame"}[Runs and the machine, "The LLVM frame"];
{ref "library-allocation-and-the-ends-of-the-program"}[Library functions, "Allocation and the ends
of the program"]).

`llvm.global_ctors` and `llvm.global_dtors` list functions to run when the module is loaded and
when it is unloaded: for a program, before `main` and after it (LangRef c46feed, "Intrinsic Global
Variables"). A run from the entry function would not run them, and running them around it in
their priority order is not part of the semantics, so the front end refuses a module that defines
either: a C++ translation unit with a global that needs a constructor at start-up among them.

`llvm.used` and `llvm.compiler.used`, which keep the symbols they list from being discarded, are
dropped, and a use of either as a value is refused; the symbols they list stay nameable from
outside the module (section "Linkage and preemption").

## The start link
%%%
tag := "modules-the-start-link"
%%%

A program is `main` linked with the C library: its start file (`crt1.o`), which calls `main` with
the process's arguments, and its data, such as `stdout` and `environ`. The semantics makes that
link a transformation of the module, {name LLVM2Lean.IR.Start.link}`Start.link`, and
{name LLVM2Lean.IR.runProgram}`runProgram` runs the linked module from its start function.
`llvm2lean-run` runs every program so. A proof or a test may still call any definition of a
module, linked or not.

The link keeps every index of the module. It does five things:
- a declared standard stream (`stdin`, `stdout`, `stderr`) points to its `FILE` object, glibc's
  `_IO_2_1_stdout_` and its siblings, which the link adds when the module does not declare it. The
  object's 216 bytes are poison, also when the module declares it: the semantics does not model
  the library's streams;
- a declared `environ` (or `__environ`) is null until the start function stores the environment in
  it. A module that calls `getenv` without declaring either gets the library's object all the
  same, a local global `__llvm2lean.environ`, and may not define `environ` itself;
- a declared `__libc_single_threaded`, glibc's `char`, is `1`, the process being single-threaded
  at startup. The first `pthread_create` writes `0` in a step of its own, before the step that
  starts the thread, so the new thread reads `0` without a race. libstdc++'s `shared_ptr` reads
  the flag before each count update. A module may not define the flag;
- any other declared global under a name of the C library's data refuses the link, so the run is
  `unsupported`: its value is the library's, which the semantics does not model, and the
  environment's bytes of another declaration could give it a value the library never holds;
- the start function, `__llvm2lean.start`, local to the module, calls `main` with the arguments its
  type takes and returns its result.

`int main(int, char **)` gets `argc` and `argv`, and `int main(int, char **, char **)` gets `envp`
as well, from three _start built-ins_. Each reads the process's start state as environment
answers: a count, the lengths of the strings, then their bytes, none of them NUL. The strings of a
vector share one block, as the kernel lays them out, and a second block holds the pointers and a
final null. Both blocks live to the end of the run, and no deallocator accepts them. `argv`'s
strings and both pointer arrays are writable (C17 5.1.2.2.1p2). `envp`'s strings are read-only,
so a store into one is undefined behaviour: they are the strings `getenv` returns, which the
program shall not modify (C17 7.22.4.6p4). A start state beyond 2 MiB, Linux's default `ARG_MAX`, is
`unsupported`. `int main(void)` gets nothing, and another parameter list gets zero values.

`llvm2lean-run` gives the reference interpreter's start state: `argv = {"FILE", NULL}` and an
empty environment. Those answers come first, after the declarations' contents, which take the
chosen mode's first answers; the mode's other answers follow, unchanged
({ref "fidelity"}[Fidelity]). The link's own blocks are placed at the answer `0` and read none of
the mode's internal answers, so each of the program's internal choices reads the answer it read
before the link.

Without the link, `stdout` would be a declaration like any other, holding the environment's
bytes (section "Global variables"). After the link it is the address of its object, and a call
such as `fputs(s, stdout)` is `unsupported`, as every call of a guarded library function is.

## Globals, functions and labels as blocks
%%%
tag := "modules-globals-functions-and-labels-as-blocks"
%%%

{name LLVM2Lean.IR.initModule}`initModule` builds the memory that a run starts from, in two
passes. The first allocates the blocks:

-  per global variable, a block of its type's allocation size, with the alignment and the fixed
  fields of section "Global variables";
- per function, defined or declared, a code block of size zero;
- per basic block of a definition, a _label block_, whose address only an `indirectbr` or a
  comparison with null may use; an unreachable basic block, which the front end removes, keeps its
  label block if `blockaddress` takes its address.

Each block lies at an address drawn from the internal oracle
({ref "effects-layer-internal-choices-and-environment-answers" (remote := "fvm")}[FVM's manual,
"Internal choices and environment answers"]). `initModule` records every block in the _address
table_, which maps each global, function and label to its block and marks those the environment can
name. The second pass writes the initialisers, after the first since an initialiser may hold the
address of any block, its own included. Padding and the bytes past the store size are written as
{ref "memory-encoding-values-as-bytes"}[Memory, "Encoding values as bytes"] says: zero, or poison
for an initialiser that is `undef` or `poison` in every byte. In a declaration's block, the same
pass writes the environment's bytes (section "Global variables"), in the order of the globals: the
first environment answers of the run.

The addresses are drawn because a safety theorem holds at every value of the oracle, so a proof
never depends on where a global lies. Each allocation and each write is an operation of FVM's
generic memory layer
({ref "memory-layer-operations-and-the-handler" (remote := "fvm")}[FVM's manual, "Operations and
the handler"]), as {name LLVM2Lean.IR.MemInst.initModule_eq}`initModule_eq` states, so the memory's
laws hold from the first step.

A module that only a GPU launch can start, one with a kernel or with a global whose object the
launch gives, is `unsupported` here ({ref "threads-a-launch"}[Threads, "A launch"]).

*Example.* A module with a variable, a private string constant and `main`; per global, its block's
size, alignment, whether its kind is constant (read-only) and its `unnamed` flag, then the globals
the environment cannot name:

```lean
/-- The text of a small module. -/
def small : String :=
  "@g = global i32 7\n" ++
  "@s = private unnamed_addr constant [3 x i8] c\"hi\\00\"\n" ++
  "define i32 @main() {\n  ret i32 0\n}\n"

/-- For each global of a module, the block `initModule` allocates: size, alignment, read-only,
`unnamed`; then the globals the environment cannot name. -/
def globalBlocks (src : String) : Option (List (Nat × Nat × Bool × Bool) × List Nat) :=
  match LLVM2Lean.Frontend.elaborateText src with
  | .ok m => some (m.globals.toList.map (fun g =>
      (g.ty.allocSize, g.blockAlign, g.isConst, g.isConst && g.unnamedAddr)), m.localGlobals)
  | .error _ => none

#guard globalBlocks small == some ([(4, 4, false, false), (3, 1, true, true)], [1])
```

Notice `@s`: read-only, `unnamed`, and, being private, among the globals the environment cannot
name (index 1). `@main` gets a code block of size zero.

# Coverage and readings
%%%
tag := "modules-coverage-and-readings"
%%%

Each construct's status ({ref "semantics-runs-and-outcomes"}[Runs and the machine, "Runs and
outcomes"]), with the section that gives its reason:

:::table +header
*
  * construct
  * status
  * section
*
  * `target datalayout`: Clang 23's x86-64 string, the one before LLVM 18, nvptx64's (GPU mode)
  * modelled; integers wider than 64 bits (before LLVM 18) or 128 bits (nvptx64), and `x86_fp80` on
    nvptx64, refused
  * The data layout
*
  * any other layout string, the `ni` specification
  * refused
  * The data layout
*
  * no layout
  * LangRef's defaults; refused where a type laid out in memory depends on them
  * Modules without a data layout or triple
*
  * triple of x86-64 Linux, LP64, ELF; no triple
  * modelled (no triple: x86-64 Linux)
  * The two targets
*
  * `nvptx64`
  * modelled in the GPU mode, refused otherwise
  * The two targets
*
  * other triples, `amdgcn` included
  * refused
  * The two targets
*
  * linkages `external`, `internal`, `private`, `linkonce_odr`, `weak_odr`
  * modelled: locality kept; for `odr`, a named assumption, and no inferred attribute
  * Linkage and preemption
*
  * linkages `weak`, `linkonce`, `common`, `extern_weak`, `available_externally`
  * refused (CUDA's built-in variables excepted, GPU mode)
  * Linkage and preemption
*
  * linkage `appending`
  * refused: other modules' elements join the array; dropped on `llvm.used`, `llvm.compiler.used`
  * Linkage and preemption
*
  * `dso_local`, `dso_preemptable`, visibility, DLL storage
  * dropped; under `SemanticInterposition`, a named assumption, and no inferred attribute for a
    definition that is not `dso_local` (local, `hidden` and `protected` symbols are)
  * Linkage and preemption
*
  * calling conventions
  * modelled as the rule that a call's convention is its callee's; refused: the address of a
    function of another convention than C's, a variadic definition at another convention; of the
    kernel conventions, only `ptx_kernel`, in the GPU mode
  * Calling conventions
*
  * identified, literal and packed structure types
  * modelled; opaque types refused
  * Named structure types
*
  * global variables, `constant`, `unnamed_addr`, `align`
  * modelled
  * Global variables
*
  * `thread_local`, `externally_initialized` (outside the GPU mode), `!absolute_symbol`
  * refused
  * Global variables
*
  * observing the address of an `unnamed_addr` constant or function
  * `unsupported`
  * Global variables
*
  * `section`, `partition`, code models; a function's `align` and `prefalign`
  * dropped, but whether a global has a section
  * Global variables, Functions
*
  * `gc`, prefix and prologue data, a function in a space other than 0, a definition of an
    `llvm.*` name
  * refused
  * Functions
*
  * personality functions
  * modelled: `__gxx_personality_v0` only, others refused
  * Functions
*
  * alias of a global name
  * modelled
  * Aliases, ifuncs and comdats
*
  * ifuncs, other aliases
  * refused where used
  * Aliases, ifuncs and comdats
*
  * comdats
  * dropped; refused: a definition other than `linkonce_odr`, `weak_odr` or local in a comdat
    that is not `nodeduplicate`
  * Aliases, ifuncs and comdats
*
  * module-level inline assembly
  * refused
  * A module
*
  * address spaces other than the target's
  * refused
  * Address spaces of a target
*
  * an `addrspacecast` whose result LangRef leaves to the target; an access through the null
    pointer of a space other than 0
  * `unsupported`
  * `addrspacecast` and accesses through a space
*
  * `llvm.used`, `llvm.compiler.used`
  * dropped; a use as a value refused
  * Initialisation, constructors and destructors
*
  * `llvm.global_ctors`, `llvm.global_dtors`
  * refused
  * Initialisation, constructors and destructors
*
  * a module that only a GPU launch can start
  * `unsupported`
  * Globals, functions and labels as blocks
:::

The readings, where LangRef is unclear, each explained in the section linked:

- a global declaration's contents are the environment's bytes, read as data, so a pointer
  loaded from them has no provenance, and `local_unnamed_addr` is read as `unnamed_addr`
  ({ref "modules-global-variables"}[Global variables]);
- the `odr` linkages count as replaceable for the alignment of a global without `align`
  ({ref "modules-alignment-of-a-global-without-align"}[Alignment of a global without `align`]);
- outside a section, a definition's `align` below the ABI alignment is raised, as LLVM does
  ({ref "modules-global-variables"}[Global variables]);
- an initialiser of zeros in NVPTX's shared or local memory is `undef`, as `llc` drops it
  ({ref "modules-address-spaces-of-a-target"}[Address spaces of a target]);
- a module without a layout is read with LangRef's defaults, and refused where they differ from
  x86-64's on a type it lays out in memory; `x86_fp80`, without a default specification, is
  16-aligned there; a module without a triple is x86-64 Linux
  ({ref "modules-modules-without-a-data-layout-or-triple"}[Modules without a data layout or
  triple]);
- an `addrspacecast` whose result is the target's is `unsupported`, not poison, and the null
  pointer of a space other than 0 may designate an object
  ({ref "modules-addrspacecast-and-accesses-through-a-space"}[`addrspacecast` and accesses
  through a space]).
