import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Credits" =>
%%%
tag := "credits"
%%%

This chapter credits the earlier work that LLVM2Lean takes its ideas from. The first two sections
hold ideas taken from LLVM's own code and its interpreter
{ref "fidelity-llubi-as-the-reference-oracle"}[llubi], where LangRef leaves a detail to the
implementation; the next four, grouped by the part of LLVM2Lean that takes them, hold the rest,
mostly from the semantics of LLVM and of CompCert, the C++ runtime's ABI and testing practice. An
entry's title links to the section that explains the idea; the entry names the code, the
*Source*, and what LLVM2Lean *Changed*. {ref "credits-original-to-llvm2lean"}[Original to
LLVM2Lean] lists the ideas for which no earlier source was found.

The specifications, LangRef, C17 and POSIX, are cited by the chapters that follow them. The ideas
taken through {ref "fvm" (remote := "fvm")}[FVM], the formal virtual machine the semantics is built
on, are credited in {ref "credits" (remote := "fvm")}[FVM's Credits chapter]; material copied from
other projects is listed in `THIRD-PARTY.md`. The {ref "credits-references"}[References] give each
work in full.

# LLVM's implementation
%%%
tag := "credits-llvms-implementation"
number := false
htmlSplit := .never
%%%

{ref "front-end"}[*The lexer and the parser*]. *Source:* the grammar that LLVM's `LLLexer.cpp`
and `LLParser.cpp` implement, transcribed into Lean without copying their code
(`LLVM2Lean.Frontend.Lexer`, `LLVM2Lean.Frontend.Parser`). *Changed:* the whole file is lexed
first, so that the parser can backtrack; every other difference from `LLLexer` is conservative:
an unexpected word is a parse error, never skipped.

{ref "front-end-checking-the-parser-by-round-trip"}[*The printer*]. *Source:* LLVM's
`AsmWriter.cpp` and `printEscapedString`, for quoting names and escaping strings
(`LLVM2Lean.Frontend.Printer`). *Changed:* attribute groups are printed inline at each use, since
the parser has resolved them.

{ref "intrinsics"}[*Intrinsic names*]. *Source:* LLVM's `Intrinsic::getName` and
`Intrinsic::lookupIntrinsicID`: the suffix mangled from an overloaded intrinsic's types, and the
longest base name that a name starts with (`intrinsicOf?`). *Changed:* nothing.

{ref "library-the-names-llvm-recognises"}[*Library names*]. *Source:* LLVM's
`TargetLibraryInfo.td`, the library functions that LLVM's passes recognise, with their prototypes
({name LLVM2Lean.IR.StdLib.tliRecognises}`StdLib.tliRecognises`). *Changed:* nothing in the
table. The front end refuses a definition under such a name and prototype when LLVM may recognise
a call to it
({ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
name]): LLVM may treat the call as the library's and rely on the library's undefined behaviour,
which running the body would lose.

{ref "library-the-heap-and-allocator-families"}[*Allocator families*]. *Source:* LLVM's
`MemoryBuiltins.cpp`, which sorts the allocation and deallocation functions into families; here
each heap block records its family ({name LLVM2Lean.IR.Fam}`Fam`). *Changed:* releasing a block
through another family is {ref "semantics-undefined-behaviour-is-an-outcome"}[undefined
behaviour] where C++ forbids the pair and `unsupported` where C++ leaves it open, stricter than
llubi and Alive2.

# llubi
%%%
tag := "credits-llubi"
number := false
htmlSplit := .never
%%%

{ref "fidelity-seeded-runs-of-the-interpreter"}[*The zero oracle*]. *Source:* llubi's
`--deterministic` mode, which the interpreter's default mode, `det`, follows by answering both of
FVM's oracles, the {ref "glossary-i" (remote := "fvm")}[internal oracle] and the environment's,
with zeros: from the first, `freeze` gives zero bits (`FreezeChoice`) and each block the first of
its {ref "pointers-admissible-layouts-and-address-reuse"}[admissible addresses], a bump pointer
like llubi's; from the second, the environment writes nothing
({ref "credits-original-to-llvm2lean"}[below]). *Changed:* each address is
rounded up to the largest alignment, as real allocators do; and the theorems quantify over every
oracle.

{ref "library-built-in-c-library-functions"}[*The built-in C library*]. *Source:* llubi's twelve
library functions (`Library.cpp`) and its conventions: a poison argument is undefined behaviour,
`calloc` returns null when its size overflows, and `main` receives llubi's `argc` and `argv`.
*Changed:* `LLVM2Lean.IR.Sem.Libc` adds `realloc`, the sized deletes, `putchar`, the `mem*`
functions, `strlen`, `__assert_fail`, ten `<math.h>` functions, the string readers and writers, the
environment's searches, the fortified `__*_chk` names, `strtok` and `strerror`, and the POSIX
entries with `syscall()` (the full list: `LLVM2Lean/IR/Sem/Libc.lean`).

{ref "floating-point-nans"}[*The NaN of a floating-point result*]. *Source:* two
implementations each pick one of the NaNs LangRef allows: LLVM's `APFloat`, which its constant
folder uses, and llubi in its `--deterministic` mode, whose positive quiet NaN with a zero payload
is also Lean core's `packedNaN` and WebAssembly's deterministic profile's. Each is a policy of
{name LLVM2Lean.IR.NanDefault}`NanDefault`, `propagate` and `preferred` (the default), and the
{ref "fidelity-the-value-tables"}[value tables] check LLVM2Lean's results against both.
*Changed:* the whole set stays an internal choice and a policy only orders it, so it changes what
a run at the zero oracle returns, never what the theorems cover.

{ref "attributes-where-attributes-are-checked"}[*Attribute checks at the boundary*]. *Source:*
llubi's checks of attributes on arguments and on returned values:
{name LLVM2Lean.IR.checkAttrs}`checkAttrs` makes a value poison when it violates `nonnull`,
`align`, `range` or `nofpclass`, then undefined behaviour if it is poison under `noundef`.
*Changed:* a function's return attributes are checked at its own `ret`, the entry function's
included, where llubi checks a callee's in its caller.

# Syntax and values
%%%
tag := "credits-syntax-and-values"
number := false
htmlSplit := .never
%%%

{ref "front-end-phis-as-block-parameters"}[*Phis as block parameters*]. *Source:* SSA form read
as functional programs (Appel, 1998): a block is a function, and its phis are its parameters
(`LLVM2Lean.IR.Syntax.Ast`). *Changed:* nothing; a jump carries the target's phi values, evaluated
in the value environment of the basic block it leaves, so phis copy in parallel by construction.

{ref "front-end-dominator-scoped-environments"}[*Dominator-scoped environments*]. *Source:* the
same paper's nesting of each block inside its immediate dominator, and de Bruijn's nameless
variables (de Bruijn, 1972). *Changed:* the nesting is flattened into one value environment per
basic block, the values its dominators defined (`inherit` of them), then its parameters and results,
where an operand is a level counted from the bottom, so pushing never renumbers one. FVM's front-end
toolkit computes the dominators ({ref "credits-the-front-end-toolkit" (remote := "fvm")}[its
chapter]).

{ref "types-and-values-freeze"}[*`freeze`, one choice per scalar*]. *Source:* llubi's
`Context::freeze`, one choice per scalar leaf of a value. *Changed:* the choices come from the
internal oracle, one position per leaf (`Val.leaves`), so that a statement at every oracle covers
every value a `freeze` may give.

{ref "types-and-values-refinement-of-values"}[*Refinement of a step*]. *Source:* Alive2's
refinement (Lopes et al., 2021, §5.1, Figure 4): the source step is undefined behaviour, or the
target step is not and its result refines the source's
({name LLVM2Lean.IR.IBinOp.ubDec_or_refines}`ubDec_or_refines`). *Changed:* Alive2 checks the
condition for each transformation with an SMT solver; here it is a theorem for the integer
operations, comparisons and conversions, `select` and branch conditions
(`LLVM2Lean/IR/Value/Refine.lean`), proved from the monotonicity of the operations
({name LLVM2Lean.IR.PVal.lift2_mono}`lift2_mono`); other operations, floating point, pointer
arithmetic and calls among them, have none
({ref "limits-unproved-obligations"}[Unproved obligations]).

# Memory and pointers
%%%
tag := "credits-memory-and-pointers"
number := false
htmlSplit := .never
%%%

{ref "memory-blocks"}[*Blocks and offsets*]. *Source:* the memory models of CompCert (Leroy and
Blazy, 2008) and of Alive2 (Lee et al., 2021): a pointer is a block and an offset, and an access
goes by both (`Mem`). *Changed:* unlike CompCert's, every block also has a base address, which
`ptrtoint` and pointer comparison read, and accesses never do.

{ref "memory-frame-ownership-in-one-record"}[*Memory frames and their blocks*]. *Source:* CompCert's
Clight (`blocks_of_env`), Vellvm and llubi: an `alloca` registers its block in the innermost memory
frame, and popping the memory frame ends those blocks (`Mem.popFrame`). *Changed:* an ended block is
dead, not freed, as LangRef says of an object outside its lifetime: loads read poison and stores are
undefined behaviour, where CompCert frees the blocks.

{ref "memory-access-one-alignment-rule-over-every-layout"}[*One alignment rule over every
layout*]. *Source:* Alive2's `Pointer::isAligned`, which, when the block's alignment and
the offset are constants, takes a pointer as aligned when they guarantee it, whatever base address
the block has, a test stricter than reading the address. *Changed:* that test (`Mem.alignedAt`)
judges every alignment whose breach is UB, beside the anchor of `llvm.ptrmask`, which reads no
address either, so that a fact proved once holds over every layout; the `align` attribute and
`!align` metadata, whose breach gives poison, are tested on this run's address (`Mem.alignedRun`),
as Alive2 reads the pointer's address.

{ref "pointers-inttoptr-an-address-without-provenance"}[*`inttoptr` without provenance*].
*Source:* Alive2's `Memory::int2ptr`, which gives an address with no block
({name LLVM2Lean.IR.PVal.toPtr}`PVal.toPtr`). *Changed:* past the UB its address decides alone, an
access through such a pointer is UB where only unexposed blocks hold its address; it reaches a
block exposed before the cast that holds its address when that block is a global's, a constant's or
a function's, or when every definition of the module is `optnone`
({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
integer]); elsewhere it is `unsupported`, since LangRef bases it on pointers the model does not
track.

{ref "pointers-resolving-a-pointer-made-from-an-integer"}[*Provenance by exposure*]. *Source:*
the PNVI models of C pointer provenance (Memarian et al., 2019), which give a pointer made from an
integer the provenance of the object at its address, among them a variant restricted to objects
whose address escaped; ISO/IEC TS 6010:2025 adopts such a variant, PNVI-ae-udi: a pointer made from
an integer may take the provenance of a block whose address was exposed before the cast.
*Changed:* LLVM's alias analysis reads LLVM IR so, though its passes move casts across exposures;
the semantics applies the reading at each use of the pointer, past the UB its address decides
alone, and answers `unsupported` where a pass may have moved the cast: into a stack or heap block,
in a module with a definition that is not `optnone`.

{ref "pointers-roots-what-a-pointer-is-based-on"}[*Roots*]. *Source:* Alive2's pointer attribute
bits (`IsArg`, `NoRead`, `NoWrite`, `NoCapture`), which mark a pointer based on an argument.
Here a pointer carries roots (`Root`), tags naming what it is based on: an argument of an
activation (`bindRoots`), an `inrange` window or the environment, against which `readonly`,
`readnone` and `noalias` are checked. *Changed:* a root names the parameter and its
{ref "glossary-a" (remote := "fvm")}[activation], so that each `noalias` parameter is judged
against the pointers based on it alone.

{ref "memory-the-stack-budget"}[*The stack budget*]. *Source:* Quantitative CompCert (Carbonneaux
et al., 2014): the bytes charged and their high-water mark (`Mem.used`, `Mem.peak`). The budget
itself is FVM's, credited in {ref "credits" (remote := "fvm")}[its chapter]. *Changed:* an
`alloca`, the back end's frame of each call and a call's `byval` copies are charged.

# Calls, the environment and exceptions
%%%
tag := "credits-calls-the-environment-and-exceptions"
number := false
htmlSplit := .never
%%%

{ref "calls-values-the-environment-hands-back"}[*The environment cannot forge provenance*].
*Source:* CompCert's `ec_mem_inject` and Alive2's axiom A2 (Lee et al., 2021, §2.1): a pointer
byte that the environment, the code outside the module, writes points only into a block that
escaped to it or that a live environment frame holds (`Mem.envFrag`). *Changed:* the held blocks,
since LangRef lets a callee store a pointer whose provenance it does not capture; the
environment's writes are answers, one per byte ({ref "credits-original-to-llvm2lean"}[below]).

{ref "calls-exceptions"}[*C++ exceptions*]. *Source:* the exception handling of the Itanium C++
ABI and of libc++abi: the exception header, the stack of caught exceptions, and the pointer a
handler binds, after libsupc++'s `get_adjusted_ptr` (`LLVM2Lean.IR.Sem.Eh`). *Changed:* the
runtimes look for a handler first and terminate without cleanups if none is found; here unwinding
runs each cleanup on its way up, and an uncaught exception then ends the run with
{ref "semantics-runs-and-outcomes"}[`trap`]. C++ allows both; the outcome differs only when a
cleanup exits, diverges or does not resume, and otherwise the cleanups' events are extra.

{ref "library-allocation-and-the-ends-of-the-program"}[*Exit handlers*]. *Source:* the Itanium
C++ ABI, §3.3.6: the handlers that `__cxa_atexit` registers run latest first
(`LLVM2Lean.IR.Sem.Eh`). *Changed:* nothing.

# Refinement, progress and testing
%%%
tag := "credits-refinement-progress-and-testing"
number := false
htmlSplit := .never
%%%

{ref "refinement-block-injections"}[*Block injections*]. *Source:* CompCert's memory injections
(Leroy and Blazy, 2008, §5.4; `meminj`, `Mem.inject`), here `Inj` and
{name LLVM2Lean.IR.MemRel}`MemRel`. *Changed:* no offset shift, and mapped blocks have equal
metadata, base address included, so that `ptrtoint` agrees on both sides.

{ref "progress-the-detector"}[*The cycle detector*]. *Source:* FVM's detector of silent cycles,
after Brent (1980), credited in {ref "credits" (remote := "fvm")}[its chapter]. *Changed:* a cycle
inside one loop is checked against the loop's `llvm.loop.mustprogress`
({name LLVM2Lean.IR.detectLoopMP_sound}`detectLoopMP_sound`), and the interpreter searches only
after a timeout.

{ref "fidelity-the-differential-test"}[*Differential testing against llubi*]. *Source:*
differential testing (McKeeman, 1998) against llubi
(`scripts/difftest/compare.py`); and from VeIR, whose LLVM interpreter in Lean is also tested
against llubi, the rule that a read of uninitialised memory may differ, poison here and a value
for llubi, which the {ref "fidelity-the-reviewed-allowlist"}[reviewed allowlist] records.
*Changed:* llubi's results are recorded with its version, so that the repository's checks need no
LLVM tool.

{ref "fidelity-litmus-suites-and-threaded-c-programs"}[*Litmus suites as LLVM programs*].
*Source:* FVM's litmus suites, among them Dat3M's C11 tests and herdtools7's `diycross7`
families. *Changed:* each test becomes a C program with POSIX threads
(`scripts/litmus/to_c.py`), which Clang compiles and the interpreter runs with its threads
interleaved (sequential consistency, SC): the outcomes sampled must be exactly the test's SC
outcomes, which checks the interpreter's threads, atomics and fences. The memory models are
credited in {ref "credits-graph-models" (remote := "fvm")}[FVM's chapter].

# Original to LLVM2Lean
%%%
tag := "credits-original-to-llvm2lean"
number := false
htmlSplit := .never
%%%

No earlier source was found for the following ideas; FVM's own are listed in
{ref "credits-original-to-fvm" (remote := "fvm")}[its chapter].

- {ref "calls-what-an-external-call-does-to-memory"}[*The environment's writes as answers*]: one
  oracle answer for each byte the environment may write, where 0 keeps the byte, so that the zero
  oracle is the environment that writes nothing (`Mem.envApply`); Alive2's calls
  (`Memory::mkCallState`) give each block a call may write fresh contents, with no answer that
  keeps them.
- {ref "attributes-noreturn-nounwind-and-norecurse"}[*`norecurse` on the live stack*]: entering
  a function that is already active is undefined behaviour when any function on the cycle it
  closes is `norecurse`, since LLVM's optimiser may turn a global that only a `norecurse` function
  accesses into its local ({name LLVM2Lean.IR.enterActive}`enterActive`).
- {ref "fidelity-the-verdict-table"}[*The verdict table*], which judges each llubi run against
  LLVM2Lean's run of the same file and mode, telling a gap on either side, ours or llubi's, from
  a disagreement.

# References
%%%
tag := "credits-references"
number := false
htmlSplit := .never
%%%

The list is in alphabetical order of first author, or of name for software. Software is given
with the revision whose code was read, where one was pinned.

- Alive2: see N. P. Lopes et al. (2021).
- A. W. Appel. "SSA is Functional Programming". ACM SIGPLAN Notices 33(4):17–20, 1998.
  [doi:10.1145/278283.278285](https://doi.org/10.1145/278283.278285).
- R. P. Brent. "An Improved Monte Carlo Factorization Algorithm". BIT 20(2):176–184, 1980.
  [doi:10.1007/BF01933190](https://doi.org/10.1007/BF01933190).
- N. G. de Bruijn. "Lambda Calculus Notation with Nameless Dummies, a Tool for Automatic Formula
  Manipulation, with Application to the Church-Rosser Theorem". Indagationes Mathematicae
  (Proceedings) 75(5):381–392, 1972.
  [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258%2872%2990034-0).
- Q. Carbonneaux, J. Hoffmann, T. Ramananandro, Z. Shao. "End-to-End Verification of Stack-Space
  Bounds for C Programs". PLDI 2014, pp. 270–281.
  [doi:10.1145/2594291.2594301](https://doi.org/10.1145/2594291.2594301). Quantitative CompCert.
- CompCert. [AbsInt/CompCert](https://github.com/AbsInt/CompCert), revision `e276a3f8` (after
  version 3.18): `blocks_of_env` in `cfrontend/Clight.v`, the memory injections `meminj` in
  `common/Values.v` and `Mem.inject` in `common/Memory.v`, and `ec_mem_inject` in
  `common/Events.v`.
- Dat3M. [hernanponcedeleon/Dat3M](https://github.com/hernanponcedeleon/Dat3M), revision
  `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8`: its C11 litmus tests, under `litmus/C11/`.
- herdtools7. [herd/herdtools7](https://github.com/herd/herdtools7), version 7.58: `diycross7`.
- ISO/IEC TS 6010:2025. Programming languages — C — A provenance-aware memory object model for C.
- Itanium C++ ABI. The Itanium C++ ABI, §3.3.6, "DSO Object Destruction API" (`__cxa_atexit`), at
  [itanium-cxx-abi.github.io/cxx-abi/abi.html](https://itanium-cxx-abi.github.io/cxx-abi/abi.html),
  and its "Exception Handling" document, at
  [cxx-abi/abi-eh.html](https://itanium-cxx-abi.github.io/cxx-abi/abi-eh.html), which give no
  revision number.
- Lean. [leanprover/lean4](https://github.com/leanprover/lean4), version 4.35.0: `packedNaN`, the
  NaN of the model of binary floating point.
- J. Lee, D. Kim, C.-K. Hur, N. P. Lopes. "An SMT Encoding of LLVM's Memory Model for Bounded
  Translation Validation". CAV 2021, LNCS 12760, pp. 752–776.
  [doi:10.1007/978-3-030-81688-9\_35](https://doi.org/10.1007/978-3-030-81688-9_35).
- X. Leroy, S. Blazy. "Formal Verification of a C-like Memory Model and Its Uses for Verifying
  Program Transformations". J. Autom. Reasoning 41(1):1–31, 2008.
  [doi:10.1007/s10817-008-9099-0](https://doi.org/10.1007/s10817-008-9099-0).
- libc++abi and libsupc++. The C++ runtimes of LLVM (`libcxxabi/` in
  [llvm/llvm-project](https://github.com/llvm/llvm-project)) and of GCC:
  `__cxa_allocate_exception`, `__pointer_type_info::can_catch` and `get_adjusted_ptr`. No revision
  was pinned.
- LLVM. [llvm/llvm-project](https://github.com/llvm/llvm-project), whose code was read at tag
  `llvmorg-23.1.3` and at tag `llvmorg-23.1.6`: the readings ledger
  (`corpus/llvm-readings/README.md`) settles its readings at 23.1.6, and the tests run release
  23.1.6. Where a source comment cites lines at 23.1.3, it records them as unchanged at 23.1.6, in
  `IR/Memory/Mem.lean`, `IR/Sem/Step.lean`, `IR/Progress/Violation.lean` and
  `IR/Syntax/Builtin.lean`. Read: `llvm/lib/AsmParser/LLLexer.cpp` and `LLParser.cpp`;
  `llvm/lib/IR/AsmWriter.cpp` and `printEscapedString` in `llvm/lib/Support/StringExtras.cpp`;
  `Intrinsic::getName` and `Intrinsic::lookupIntrinsicID` in `llvm/lib/IR/Intrinsics.cpp`;
  `llvm/lib/Support/APFloat.cpp`; `llvm/lib/Analysis/MemoryBuiltins.cpp`; and llubi, in
  `llvm/tools/llubi`: `llubi.cpp` and its `--deterministic` mode, `lib/Library.cpp`,
  `lib/Context.cpp` and `lib/Interpreter.cpp`. At revision `c46feed91da4`:
  `llvm/include/llvm/Analysis/TargetLibraryInfo.td`.
- N. P. Lopes, J. Lee, C.-K. Hur, Z. Liu, J. Regehr. "Alive2: Bounded Translation Validation for
  LLVM". PLDI 2021, pp. 65–79.
  [doi:10.1145/3453483.3454030](https://doi.org/10.1145/3453483.3454030). Alive2; code:
  [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2), revision `defe4a4`:
  `check_refinement` in `tools/transform.cpp`; `Pointer::isAligned` and the pointer attribute
  bits in `ir/pointer.cpp`; `Memory::int2ptr` and the bytes the environment writes in
  `ir/memory.cpp`.
- W. M. McKeeman. "Differential Testing for Software". Digital Technical Journal
  10(1):100–107, 1998.
- K. Memarian, V. B. F. Gomes, B. Davis, S. Kell, A. Richardson, R. N. M. Watson, P. Sewell.
  "Exploring C Semantics and Pointer Provenance". Proc. ACM Program. Lang. 3 (POPL), 2019.
  [doi:10.1145/3290380](https://doi.org/10.1145/3290380).
- Quantitative CompCert: see Q. Carbonneaux et al. (2014).
- VeIR. [opencompl/veir](https://github.com/opencompl/veir), revision `a714c9ef`: its checks
  against llubi, and `LLUBI_CHECK` (`Test/lit.cfg`) for the tests where llubi differs, such as
  `Test/Interpreter/LLVM/load_poison.mlir`.
- Vellvm: see Y. Zakowski et al. (2021).
- WebAssembly. The WebAssembly core specification, release 3.0
  ([WebAssembly/spec](https://github.com/WebAssembly/spec), tag `wg-3.0`): its deterministic
  profile (appendix "Profiles").
- Y. Zakowski, C. Beck, I. Yoon, I. Zaichuk, V. Zaliva, S. Zdancewic. "Modular, Compositional, and
  Executable Formal Semantics for LLVM IR". Proc. ACM Program. Lang. 5 (ICFP), 2021.
  [doi:10.1145/3473572](https://doi.org/10.1145/3473572). Vellvm; code:
  [vellvm/vellvm](https://github.com/vellvm/vellvm), revision `8f8ca5ed`, under `src/rocq/`.
