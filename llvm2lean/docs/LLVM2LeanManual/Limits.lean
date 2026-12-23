import VersoManual
import LLVM2Lean

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Limits" =>
%%%
tag := "limits"
%%%

This chapter gathers the limits of a theorem about an LLVM module, each with a link to its
reason. The theorems are about the IR, not Clang's translation of C or C++.

Limits are of two kinds. Some can make a proved theorem false of the program a processor runs:

- a link of the trusted base that does not hold, such as a known gap or a known wrong answer of
  the semantics, or a named assumption the program breaks;
- an undischarged _stated hypothesis_, a premise the theorem states;
- for a refinement, or a claim that a run has UB, a named deviation that adds undefined behaviour
  (UB): a source run that LangRef defines has UB here and admits every target
  ({ref "refinement-what-a-refinement-preserves"}[What a refinement preserves]), and a run LangRef
  defines can be proved to have UB.

The others only stop a proof, which then fails rather than claim something false: the front end
_refuses_ a module, a run ends in `unsupported` ({ref "semantics-runs-and-outcomes"}[Runs and
outcomes]), or a named deviation adds UB to a safety claim
({ref "coverage-exact-or-unsupported"}[Exact or `unsupported`]). One condition applies to a
deviation that gives poison, `undef` read as poison or the `initializes` rule: its safety proof is
sound only where each operation the run reaches respects the order of values. That is proved for
integer arithmetic, integer comparisons and integer conversions, `select`, branch conditions, and
loads and stores at scalar types, `free`, `memcpy` and `memset`, and not proved for the other
operations, floating point, pointer arithmetic and calls among them
({ref "limits-unproved-obligations"}[Unproved obligations]).

To trust one theorem, a user checks:

- its axioms ({ref "limits-compiler-trusting-tactics-and-the-axiom-gate"}[The axiom gate]);
- its named assumptions against the deployment
  ({ref "limits-assumptions-about-the-environment"}[Assumptions]);
- that the binary was built by `llc`, or by a `clang` that cannot contract and is given the target
  and options of {name LLVM2Lean.Frontend.buildRecipe}`buildRecipe`, from the verified text, or from
  the whole text if the theorem states the alias judgement
  ({ref "limits-the-trusted-base"}[The trusted base]);
- its stated hypotheses ({ref "limits-unproved-obligations"}[Unproved obligations]);
- if its runs depend on `undef` read as poison, memory never written included, or on the
  `initializes` rule, that they reach only operations proved to respect the order of values
  ({ref "limits-unproved-obligations"}[Unproved obligations]);
- that the module meets no known gap ({ref "limits-known-gaps-pinned-by-tests"}[Known gaps]), no
  known wrong answer of this release ({ref "limits-known-wrong-answers"}[Known wrong answers]), nor
  the exposure reading of a pointer made from an integer
  ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]), and which rules its runs use that are reviewed rather than tested
  ({ref "limits-what-the-validation-does-not-cover"}[Validation]);
- for a refinement, that no source run reaches a named deviation
  ({ref "limits-valid-programs-the-semantics-rejects"}[Valid programs rejected]).

# The trusted base
%%%
tag := "limits-the-trusted-base"
%%%

Five links that no proof covers stand between a theorem and the program a processor runs:

- *Lean's kernel*, which the axiom gate applies to every constant: `scripts/axioms.sh` in the
  repository's _gate_, `scripts/check.sh`, when run with `--build` (next section), and FVM's axiom
  gate on the package's modules (`sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .`),
  which the maintainers' CI ran at this release in place of the gate;
  and Lean's compiler when the axioms list a `bv_decide` certificate.
- *The front end* reads the text as LLVM's tools do: its parser, name resolution and elaboration
  are tested, not proved ({ref "front-end-checking-the-parser-by-round-trip"}[Round trip];
  {ref "fidelity-the-negative-corpus"}[The negative corpus]), and it accepts some invalid text, of
  classes that do not change a run ({ref "readings-invalid-ir-the-front-end-accepts"}[Invalid IR
  accepted]). Its checker is proved sound under two stated hypotheses (below).
- *The semantics agrees with LLVM*, both LangRef and LLVM's optimiser: validated, not proved
  ({ref "fidelity"}[Fidelity]), weakest where rules are reviewed rather than tested
  ({ref "limits-what-the-validation-does-not-cover"}[Validation]), and short of LLVM at the known
  gaps, the known wrong answers of this release and the named deviations
  ({ref "limits-known-gaps-pinned-by-tests"}[Known gaps];
  {ref "limits-known-wrong-answers"}[Known wrong answers];
  {ref "limits-valid-programs-the-semantics-rejects"}[Valid programs rejected]).
- *The build*: the binary is built from the _verified text_, the module's text without its alias
  metadata, unless the theorem states the alias judgement (`SafeCall`).
  {name LLVM2Lean.Frontend.verifiedDigest}`verifiedDigest` names that text, and a `#guard` in the
  proof file compares it with the digest the build recorded; that the binary was built from that
  text, and LLVM's code generation, are trusted ({ref "front-end-the-verified-text"}[The verified
  text]). `llc`, even at `-O2`, runs no pass of LLVM's optimiser, though its code generation fuses
  `contract` operations, as the semantics reads them but in the known wrong answers'
  cases ({ref "limits-known-wrong-answers"}[Known wrong answers]); a `clang` at `-O1` or more, as
  `--emit-verified` also prints, may fuse floating-point operations into results the semantics does
  not give, unless it cannot contract
  ({ref "floating-point-floating-point-contraction-across-passes"}[Contraction]).
- *The named assumptions* hold of the program's environment
  ({ref "limits-assumptions-about-the-environment"}[Assumptions about the environment]).

A theorem's stated hypotheses are not links: the theorem states them.

The checker's theorem, that no run of a module the front end accepts ends in `illFormed`
({ref "front-end-the-checker-is-sound"}[The checker is sound]), spares a proof from ruling it out. A
theorem that uses it carries two stated hypotheses, proved only for a module whose only
declarations are intrinsics: the built-in library functions keep its invariant
({name LLVM2Lean.IR.Sound.LibcExecOk}`LibcExecOk`), and so does an unknown external function's
step ({name LLVM2Lean.IR.Sound.EnvActOk}`EnvActOk`). The first is false for a module that declares
a built-in that can set `errno`, such as `malloc` or `printf`, so a proof about such a module rules
out `illFormed` itself.

A bound on the machine's stack takes the back end's frame sizes as a stated hypothesis
({ref "progress-ir-stack-bounds-and-the-machine-stack"}[Machine stack]).

## Compiler-trusting tactics and the axiom gate
%%%
tag := "limits-compiler-trusting-tactics-and-the-axiom-gate"
%%%

The library, its tests and its _kits_, the tactic libraries for proofs about modules
({ref "kits"}[The proof kits]), are kernel-only. The axiom gate, `scripts/axioms.sh`, which the gate
runs with `--build`, replays every constant of the package through the kernel and accepts Lean's
three standard axioms only: a `sorry`, a `native_decide` or a declared `axiom` fails it. It sees
constants, so a `native_decide` inside an `example`, which leaves none, escapes it, as do the
property tests, a package of their own ({ref "fidelity-the-property-tests"}[The property tests]).

The bench proofs and the case studies, the repository's proofs about real programs, may also use
`bv_decide`, which checks a SAT solver's certificate with a checker that Lean compiles; the axiom
gate admits a certificate from a reviewed list only, and checks it again. Such a theorem trusts
Lean's compiler too, and `#print axioms` lists the certificate's axiom beside the standard three
({ref "how-to-verify-what-the-theorem-says-and-rests-on"}[How to verify]). The axiom gate accepts
no certificate in the kits, and no kit tactic emits `bv_decide`.

## Assumptions about the environment
%%%
tag := "limits-assumptions-about-the-environment"
%%%

A module runs inside a program, over a C library and a C++ runtime, beside code the semantics
never sees. A _named assumption_ is a fact about that outside which the semantics
takes as given rather than checks. Unlike a stated hypothesis, it is built into the semantics,
which has no run that breaks it, save the one it watches, so the user checks that the real program
keeps it.

One is watched as the run goes: a callback from external code beyond what the call's attributes
allow ends the run in {name LLVM2Lean.IR.Outcome.cut}`Outcome.cut`. A _cut_ run is not one of the
program's, and no safety claim counts it. The cut is FVM's, the verification framework the semantics
is built on ({ref "machine-layer-budgets-and-cuts" (remote := "fvm")}[FVM's manual, "Budgets and
cuts"]).

`llvm2lean-run --assumptions FILE` lists, without a run, the named assumptions a proof about the
file relies on. Its verdict on a module the front end accepts is `ok`, or
`volatile` when a volatile access also assumes that nothing else writes its memory
({ref "memory-volatile-accesses"}[Volatile accesses]).

:::table +header
*
  * family
  * what each label or field asks of the program
  * reason
*
  * target
  * `triple_defaulted`, `proof_target`: the binary is built for the triple and data layout the
    module states, or the defaults; `address_bound`: the process's addresses stay under `2^47`
  * {ref "front-end-modules-in-proofs"}[Modules in proofs],
    {ref "pointers-the-address-bound-247"}[The address bound]
*
  * link
  * `odr_definitions`, `declaration_sections`, `aliases`, `interposable_definitions`: the modules
    linked with this one keep its link-level facts (an `odr` replacement is equivalent, an alias
    denotes its aliasee); `global_alignment`: a global without `align` is placed at LLVM's
    preferred alignment of its type; `libc_definitions`: LLVM recognises no call to a definition
    under a C library name as the library's, and writes no call to it; `libc-replacement`: the
    module's `malloc` that DSE's swap for the library's `calloc` may reach, and its definitions
    that only calls LLVM writes reach (`puts` for `printf`, `memset` for `llvm.memset`), all in
    `libc_replacements`, behave as the C library's functions, their undefined behaviour included,
    on those calls
  * {ref "modules-link-level-assumptions"}[Link-level assumptions],
    {ref "library-functions-defined-under-a-c-library-name"}[Functions defined under a C library
    name]
*
  * C library calls
  * `format-signedness`: a `printf` integer has the C type its conversion reads;
    `string-subobject`: a string ends within its C sub-object; `fp-default-env`: the
    floating-point environment is the default one when the module's floating-point operations and
    math built-ins run; `printf-pointer-form`: `%p` prints glibc's form; `realloc-zero-frees`:
    `realloc(p, 0)` frees and returns null;
    `cxx-deallocation`: `operator delete` gets what the matching `operator new` made;
    `roundeven-c23`: C23's `roundeven`; `ctype-signed-char` (opt-in, `--ctype-signed-char`): a
    `<ctype.h>` argument may be a `signed char` value, glibc's tables; `start-not-secure`: the
    process is not set-user-ID, so `secure_getenv` is `getenv`; `strerror-glibc-text`:
    `strerror`'s messages are glibc's; `c-locale`: the program runs in the
    C locale, for the string comparisons, `strxfrm` and the conversions
  * {ref "library-built-in-calls-and-their-c-types"}[Built-in calls and their C types],
    {ref "library-character-classes"}[Character classes],
    {ref "library-conversions"}[Conversions],
    {ref "floating-point-the-default-environment"}[The default environment]
*
  * environment
  * `stack-size`: the stack never runs out; `errno-on-failure-only`: a built-in sets `errno` only on
    the failures modelled; `library-linked`: a function under a C library name is the library's;
    `no-nonlocal-jump`: external code never jumps past the module's frames;
    `callbacks-within-attributes`, `cxx-main-not-called`: external code calls back only as the
    call's attributes allow, and never calls a `norecurse` `main`; `alloc-variant-zeroed`: a
    function that `"alloc-variant-zeroed"` names behaves as the callee followed by zeroing its
    result
  * {ref "memory-the-stack-budget"}[The stack budget],
    {ref "library-functions-linked-under-a-c-library-name"}[Functions linked under a C library
    name], {ref "calls-no-non-local-jumps-from-the-environment"}[No non-local jumps],
    {ref "calls-callbacks-within-the-declared-attributes"}[Callbacks],
    {ref "attributes-the-zeroed-variant-of-an-allocator"}[The zeroed variant of an allocator]
*
  * non-local jumps
  * `setjmp-context`: `setjmp` stands where C17 allows it; `setjmp-vm-scope`: no jump returns into
    a variably modified scope left since; `setjmp-locals`: a changed non-volatile local is not read
    after the jump; `cxx-longjmp-destructors`: a jump skips no non-trivial destructor
  * {ref "jumps-running-and-reporting"}[Running and reporting a module that jumps]
*
  * C++ runtime
  * `cxx-runtime-effects`: the runtime's functions touch what the Itanium C++ ABI says;
    `cxx-replacement`: a replaced `operator new` or `delete` behaves as C++ requires
  * {ref "calls-the-c-exception-runtime"}[The C++ runtime]
*
  * threads
  * `external-threads`: external code starts no thread that runs the module's code or touches
    memory the module can reach (escaped or passed) outside an environment step;
    `sync-zero-initialiser`: an all-zero mutex or condition variable that no call initialised was
    initialised statically if its first call uses it, and not if its first call initialises it
  * {ref "threads-threads-started-outside-the-module"}[Threads started outside the module],
    {ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes]
*
  * system calls
  * `os-start-r8`: the process starts with descriptors 0, 1 and 2 open on outside streams 0, 1
    and 2 and no other, and only the main thread makes system calls; `posix-buffer-r2`: a
    buffer passed to `read`, `write`, `fstat`, `clock_gettime` or `getrandom` is valid for the
    whole length the call declares; `output-off-main-thread`: output on another thread goes to
    stream 1 or 2 whatever the descriptor table holds; `asm-template:syscall`: the recognised
    `syscall` instruction does what the raw entry does
  * {ref "library-the-start"}[The start],
    {ref "library-the-posix-entry"}[The POSIX entry],
    {ref "library-only-the-main-thread-calls-the-kernel"}[Only the main thread calls the kernel],
    {ref "types-and-values-inline-assembler-expressions"}[Inline assembler expressions]
:::

# What the semantics does not model
%%%
tag := "limits-what-the-semantics-does-not-model"
%%%

The semantics stops short of LangRef by refusals
({ref "front-end-what-the-front-end-refuses"}[What the front end refuses]), `unsupported` ends
({ref "coverage-where-the-semantics-answers-unsupported"}[Where `unsupported`]) and named
deviations ({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations]).

`unsupported` is a bad outcome, as UB is ({name LLVM2Lean.IR.Outcome.isBad}`Outcome.isBad`), so
every safety claim excludes it ({ref "progress-the-safety-claims"}[The safety claims]) and a proof
about a function whose run can reach one fails. It says nothing about the program
({ref "memory-layer-error-kinds-in-triples" (remote := "fvm")}[FVM's manual, "Error kinds in
triples"]).

Two consequences reach further:

- A failing `operator new` would throw `std::bad_alloc`, which is not modelled, so the call is
  `unsupported`; an allocation fails at some _oracle_, the source of the semantics' internal choices
  ({ref "semantics-oracles"}[Oracles]). A safety claim, which holds at every oracle, thus holds of
  no program that calls the library's `operator new` or `operator new[]`; a replacement runs its
  own body ({ref "library-allocations-that-may-fail"}[Allocations that may fail]).
- A _refinement_, the theorem that every behaviour of a target module is one of a source module's,
  does not by itself show an LLVM optimisation correct
  ({ref "refinement-what-a-refinement-preserves"}[What a refinement preserves]); its map between
  blocks is fixed for the run, which excludes a transformation that needs it to grow
  ({ref "refinement-the-state-relation"}[The state relation]).

## Constructs out of scope
%%%
tag := "limits-constructs-out-of-scope"
%%%

LangRef defines these constructs and the semantics does not model them; the status of every
construct is in {ref "coverage-the-table"}[the coverage table].

Refused by the front end, most of them only in a reachable block:

- inline assembly other than an empty barrier or a recognised template called by `call`,
  module-level assembly, `callbr`
  ({ref "types-and-values-inline-assembler-expressions"}[Inline assembly]);
- `va_arg`, and a `musttail` call that forwards `...` ({ref "calls-variable-arguments"}[Variable
  arguments]);
- funclet-based exception handling (`catchswitch`, `catchpad`, `cleanuppad`, `catchret`,
  `cleanupret`) and a landing pad's `filter` clauses ({ref "calls-exceptions"}[Exceptions]);
- floating-point arithmetic, comparisons and conversions on vectors and on `x86_fp80`
  ({ref "floating-point-formats"}[Formats]);
- scalable vectors, `x86_amx` and target extension types
  ({ref "types-and-values-coverage-and-readings"}[Types and values]);
- `thread_local` globals ({ref "modules-global-variables"}[Global variables]);
- targets other than x86-64 Linux and, for GPU kernels, NVPTX, and address spaces other than the
  target's ({ref "modules-the-one-supported-target"}[The two targets]);
- a garbage-collection strategy, and a use of an intrinsic outside the modelled set, GC statepoints
  among them ({ref "intrinsics-coverage-and-readings"}[Intrinsics]);
- a call to an `ifunc` or a use of its address
  ({ref "modules-aliases-ifuncs-and-comdats"}[Aliases]);
- `appending` linkage but on `llvm.used` and `llvm.compiler.used`
  ({ref "modules-linkage-and-preemption"}[Linkage]), and a comdat member the linker may replace,
  unless `linkonce_odr`, `weak_odr` or of local linkage
  ({ref "modules-aliases-ifuncs-and-comdats"}[Comdats]).

`unsupported` at run time:

- a call to a `returns_twice` declaration that is not a jump primitive, and a jump primitive in a
  module that starts a thread ({ref "jumps-threads"}[Threads]);
- a `setjmp` call LLVM gives no second return (an `invoke`, a `tail` call, a call through a
  pointer), a `setjmp` with a `byval` argument, a buffer without provenance, a jump primitive
  called at a type other than its declaration's, and a jump through a call the environment made
  ({ref "jumps-the-primitives"}[The primitives],
  {ref "jumps-frames-the-jump-passes"}[Frames the jump passes]);
- a jump that leaves the scope of a variable-length array entered since its `setjmp`, and
  `va_start` in a variadic function whose `setjmp` took a stack save point before it
  ({ref "jumps-memory-at-the-landing"}[Memory at the landing]);
- a standard library function without a built-in
  ({ref "library-built-in-or-environment"}[Built-in or environment]);
- a thread started otherwise than by `pthread_create`, such as by `thrd_create`
  ({ref "threads-threads-started-outside-the-module"}[Threads started outside the module]);
- `__cxa_rethrow` and a `catch` that needs the class hierarchy or a pointer conversion
  ({ref "calls-the-c-exception-runtime"}[The C++ runtime]);
- `__cxa_thread_atexit` and `__cxa_finalize`
  ({ref "library-allocation-and-the-ends-of-the-program"}[Allocation and the ends of the
  program]).

## Valid programs the semantics rejects
%%%
tag := "limits-valid-programs-the-semantics-rejects"
%%%

The named deviations depart from LLVM's code
({ref "readings-deviations-that-add-undefined-behaviour"}[Deviations];
{ref "fidelity-the-reviewed-allowlist"}[The reviewed allowlist]). Three give UB or poison where
neither LangRef nor LLVM's code has it:

- a read of `undef`, and so of uninitialised memory, gives poison
  ({ref "readings-undef-read-as-poison"}[`undef`]);
- an access is aligned only if aligned wherever the target may place its block, or where an
  `llvm.ptrmask` anchor aligns it ({ref "readings-alignment-checked-over-every-layout"}[Alignment]);
- under `initializes`, a module store through a pointer the environment produced that may or may
  not be based on the argument marks nothing, so the byte becomes poison at the return; an external
  call's own such store is `unsupported`
  ({ref "attributes-the-initializes-attribute"}[`initializes`]).

Two answer `unsupported` where LangRef gives a meaning:

- a pointer read from pointer fragments mixed with other bytes, misordered or of several pointers,
  where LangRef gives a pointer without provenance, when it is a leaf of an aggregate or a vector
  or a fragment is of a pointer based on a parameter; a scalar pointer load of other such fragments
  gives that pointer, and a poison bit among the bytes makes it poison
  ({ref "memory-pointer-bytes-read-as-an-integer"}[Pointer bytes]);
- a volatile access other than a load or store of a scalar of 1, 2, 4 or 8 whole bytes, at an
  alignment its size divides or, on x86-64, at any alignment
  ({ref "memory-volatile-accesses"}[Volatile accesses]).

Other valid programs end in `unsupported` or are refused too:

- an access through a pointer made from an integer at an address no block of the module holds,
  memory the environment may have mapped, and the few uses where exposure cannot name the block,
  such as one outside the block that holds the cast's address
  ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]);
- a use through a pointer made from an integer that exposure resolves into a stack or heap block,
  in a module with a definition that is not `optnone`: LLVM's passes read `inttoptr` and
  `ptrtoint` as pure, merging, hoisting or sinking them across the exposure, deleting an unused
  exposing `ptrtoint` or giving a cast an older equal integer, after which the alias analysis
  reads the cast as not reaching the block (cases `c104` and `c108` of the readings ledger,
  `corpus/llvm-readings/README.md`). The refusal also covers the runs no
  pass would change, such as an integer stored to memory and loaded back, returned by a call or
  merged by a `phi`, and keeps exposure's answer only for globals, constants, functions and
  modules whose every definition is `optnone`, which LLVM's function passes never touch, such as
  Clang's `-O0` output
  ({ref "pointers-resolving-a-pointer-made-from-an-integer"}[Resolving a pointer made from an
  integer]);
- a load or store of a zero-size type (`{}`, `[0 x T]`) into a block that a `tail` call of the
  running thread hides, a load of one from a dead block whose addresses an alive block took, and a
  store of one to a function, a label address or a global the IR leaves writable in a target's
  read-only address space, which LLVM's code reads as defined, since no pass
  can act on an access of no byte ({ref "readings-accesses-of-no-byte"}[Accesses of no byte]);
- a normal return whose `initializes` exit write a `memory(...)`, `readonly` or `readnone` of the
  thread's activations forbids, which LLVM's passes read two ways
  ({ref "readings-the-returning-activation-does-not-judge-its-own-exit-write"}[An exit write under
  the limits it meets]);
- a volatile access outside the module's memory, null included, which LangRef lets a volatile
  access use with the target's meaning ({ref "memory-volatile-accesses"}[Volatile accesses]);
- `free` of an `operator new` block, or `delete` of an `operator new[]` block, pairings C++
  leaves open ({ref "library-allocator-family-mismatches"}[Allocator families]);
- a non-null result returned under `noalias` by a defined function: a fresh heap block of an
  allocation function ({ref "readings-other-noalias-results"}[Other `noalias` results]), or a
  pointer into storage the caller knows, which LLVM exploits
  ({ref "readings-noalias-results-into-storage-the-caller-knows"}[Known storage]);
- turning an `unnamed_addr` address or a label address into bits, by `ptrtoint`, `ptrtoaddr`, a
  read of its bytes or `llvm.ptrmask`, though LangRef allows a label's `ptrtoint` whose bits are
  not inspected ({ref "pointers-addresses-a-program-cannot-observe"}[Unobservable addresses]);
- a `musttail` call whose prototype differs from its caller's, which LangRef allows under `tailcc`
  and `swifttailcc` ({ref "calls-tail-calls"}[Tail calls]);
- a read of a global's byte that the reader's live activation of a function wrote first, last
  written by another thread inside an activation of the same function, a GPU launch of a module
  with a writable global of address space 0 (`llvm.` ones aside), and, in the safety claim, a run
  whose graph has such a read: LangRef defines two activations at once on two threads, but
  GlobalOpt may make the global a local of the function, so that each thread reads its own store
  (`c76`, `c77`, `c109a`, `c109b`). The refusals also cover runs LLVM 23.1.6 compiles as written:
  a global another function also accesses, a foreign write of the value the reader wrote, an
  `atomicrmw` after the activation's own store, every writable global of space 0 in a launch, and,
  in the claim, a byte of a block that is not a global's. A global with an anchored counted use
  is exempt: a volatile access, an update at its address, or its address passed to a declared
  `pthread_*` function, on a path from `main`'s entry that no branch, no call that may not return
  and no undefined instruction interrupts, which GlobalOpt leaves alone. That assumes that no pass
  deletes such a use; a use merely reachable would not do (`c112a`-`c112c`)
  ({ref "threads-a-global-read-across-overlapping-activations"}[A global read across overlapping
  activations]);
- a mutex, condition-variable or guard call that may synchronise, made under `nosync` in a module
  that may run another thread, valid when no other thread uses the object
  ({ref "threads-mutexes-condition-variables-and-one-time-initialisation"}[Mutexes]);
- `!noalias.addrspace` on a call, refused though LangRef attaches it there
  ({ref "metadata-what-the-semantics-reads-of-metadata"}[Metadata]);
- an `fadd`, `fsub` or `fmul` with `contract` whose operand is loaded, returned by a call, a
  parameter, frozen, bit-cast or taken out of an aggregate or a vector, in a module where a product
  may reach memory, a call, an aggregate, a vector, a `freeze` or a `bitcast`: LLVM may fuse them
  once a pass has forwarded the product, and the semantics does not follow it there. The refusal
  also covers modules whose products are exact, where fusing changes no result, such as CUDA's
  `k07_local_const` ({ref "floating-point-floating-point-contraction-across-passes"}[Contraction
  across passes]);
- a scope domain in LangRef's format, whose `i1` operand declares its scopes disjoint: LangRef
  documents it, but LLVM 23.1.6's verifier rejects it, and the front end rejects it as invalid IR
  with the verifier's message, as `llvm-as` does ({ref "metadata-alias-metadata"}[Alias
  metadata]).

One known gap, outside the named deviations, adds UB that LLVM's code does not have: an access of no
byte that only a `memory(...)` right forbids, on which no pass can act and which llubi does not
judge. `zeroMemNone` in `LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean` pins it
({ref "readings-reads-under-a-memory-right-none"}[Reads under a `memory(...)` right `none`]).

The environment's reach is over-approximated in three places, which may reject a valid program: the
escape closure follows a copy of a live module activation's `captures(none)` or
`captures(address…)` parameter, whose block then escapes for good though LangRef forbids any use of
the copy once the call returns, and it follows a `captures(read_provenance)` copy, which LangRef
lets the environment read through but not write through
({ref "calls-escape-what-the-environment-can-reach"}[Escape]). And an access the environment makes
only through a pointer no legal environment holds, one stored in a block the step may not read,
kept and loaded back under an `inaccessiblemem` right `write`, or a copy whose `captures(none)`
call has returned, can end the run in `unsupported`
({ref "calls-the-environments-approximate-root-sets"}[Approximate root sets]).

The landing of a non-local jump poisons more than LLVM changes in four places, which may reject a
valid program: every pointer a defined function returns counts as an object; the arguments of
C-library declarations and the captures that do not come before the call do not count as captures;
a C `jmp_buf` inside a larger object is poisoned outside its 96 bytes; and a variadic function with
a `llvm.stackrestore` after the record is `unsupported` at `va_start`, as with an `alloca` after
the record ({ref "jumps-limits-and-costs"}[Limits and costs]).

{name LLVM2Lean.IR.StackBound}`StackBound`, which lifts an unbudgeted claim to a budgeted one,
bounds the stack's high-water mark from the run's start, while the budget charges only the stack in
use: after a deeper earlier call, a later call that fits has no such bound, though the budgeted
claim holds, which a function contract under the budget proves instead
({ref "progress-stack-budgets"}[Stack budgets]).

## No progress judgement for threads
%%%
tag := "limits-no-progress-judgement-for-threads"
%%%

The safety claim of a threaded run, {name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads`,
reads the finite prefixes of runs ({ref "memory-model-safety-of-a-threaded-run"}[Safety of a
threaded run]). A run that never ends breaks no rule there, so the UB of a function, call or loop
that owes progress, by `mustprogress`, `willreturn` or loop metadata, and never makes it would go
unseen ({ref "progress-what-counts-as-progress"}[What counts as progress]). The claim therefore
holds of no module where anything is so marked, rather than miss that UB. Clang marks C++ functions
`mustprogress` and many C11 loops `llvm.loop.mustprogress`, and from `-O1` LLVM marks many C
functions `mustprogress` and `willreturn`, as it does `safe_div`
({ref "how-to-verify-from-c-to-the-modules-text"}[How to verify]): no module compiled from C++ meets
the claim, and a C module only without these marks.

## System calls
%%%
tag := "limits-system-calls"
%%%

The OS state models one process's kernel state for x86-64 Linux's tier-1 calls
({ref "library-system-calls"}[System calls]). Beyond it:

- *the main thread only*: a system call on another thread or in a GPU launch is `unsupported`,
  since the OS state is not shared between threads in this release; output there ignores the
  descriptor table
  (`output-off-main-thread`);
- *the tier-1 calls only*: a number outside the kernel's table is `unsupported`, as is a raw
  `exit`, the end of one thread;
- *`syscall()`'s `int` arguments at 32-bit parameters only*: an `int` for a `size_t`, an `off_t` or
  a pointer is `unsupported`, since the register's upper half is unspecified;
- *answers from a file or a record*: `--stdin FILE` answers the reads of standard input only, every
  other question staying the oracle's; `--os-replay FILE` compares no pointer argument, neither the
  calls the record has left at the end nor how it ends, and takes the main thread's calls only; the
  contracts and the case studies hold at the environment oracle, so a run that takes its answers
  from a file or a record is outside them
  ({ref "library-where-the-answers-come-from"}[Where the answers come from]);
- *the start*: descriptors 0, 1 and 2 open on outside streams 0, 1 and 2, and no other
  (`os-start-r8`, {ref "library-the-start"}[The start]).

The contracts cover a part of the calls ({ref "ownership-system-calls"}[System calls]): `lseek`
from an origin past `SEEK_END` on a description with an offset has none; the raw entry's
`clock_gettime` is of a clock that may go back only; the raw entry's contracts take the resolution
of an address word as a hypothesis, which `RawResolves.of_expose` derives only where exposure
stands, so for a stack or heap block only when every definition is `optnone`; and the case studies
prove their calls, not `main`'s whole body.

## Known gaps pinned by tests
%%%
tag := "limits-known-gaps-pinned-by-tests"
%%%

In a few cases the semantics is defined where LangRef or POSIX has UB, or where it should answer
`unsupported`; a proof of a module that meets one may hold of a program
LLVM compiles wrongly. Only alias metadata is flagged, by `llvm2lean-run --assumptions`
(`alias_metadata_dropped`) and the interpreter's verdicts; no tool flags the others.
`LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean` pins each case of the list below at its current
verdict, defined except for the copy that outlives its call (`globCapture`, `unsupported`), so
that a fix fails the test. The pin then flips to the verdict the readings' rule gives
({ref "readings-how-a-reading-is-chosen"}[How a reading is chosen]): UB where the breach is UB,
`unsupported` where a run cannot tell, as for the capture cases. The file also pins the one gap
that adds UB, an access of no byte under `memory(...)`, at its UB
({ref "limits-valid-programs-the-semantics-rejects"}[Valid programs the semantics rejects]).
`LLVM2Lean/Tests/CaseStudies/RedTeam/Rows.lean`, a case study that tries to break the claims with
these cases, records which condition of a claim, if any, still rules out the capture cases. The
open cases:

- alias metadata (`!tbaa`, `!alias.scope`, `!noalias`, `llvm.loop.parallel_accesses`), which the
  semantics _drops_, reading it with no effect on runs; only `SafeCall` and its budgeted form
  judge it ({ref "metadata-the-alias-judgement"}[The alias judgement]);
- the exit write of `dead_on_*`, the poison over the bytes the call wrote through the argument:
  only the activations another thread enters after it judge it, never a live or ended one, so such
  a write that breaks the `noalias` rule of a call entered before it runs as defined (LangRef
  `c46feed:1523-1527`, `:1913-1934`; {ref "threads-what-cross-thread-checks-miss"}[Cross-thread
  checks]). The test `deadGap` in `LLVM2Lean/Tests/IR/Concurrency/xthread/Pinned.lean` pins it
  across threads. The `initializes` poison is judged as a store through the argument
  ({ref "readings-the-returning-activation-does-not-judge-its-own-exit-write"}[An exit write under
  the limits it meets]);
- an address that a parameter's `captures` attribute keeps private, read from the pointer's bytes
  in memory while the call runs by the old value of `atomicrmw` or `cmpxchg` on an integer, or by a
  C string's read, runs as defined, where an integer load of those bytes, a conversion, a bit
  extraction, a comparison that reads the address, or an `llvm.ptrmask` that reads it and records
  no anchor, is `unsupported`
  ({ref "pointers-address-capture-on-definitions"}[Address capture]); `rmwCapture` and
  `cmpxchgCapture` pin the two read-modify-writes, on a caller whose comparison InstCombine and
  `-O2` fold (`c106`);
- a copy of a pointer that outlives its call, whose parameter kept its provenance: once the call has
  ended, a read of its address or its comparison with any pointer but null is `unsupported`, where
  the exact answer is UB under `captures(none)` (InstCombine and `-O2` fold the caller's comparison,
  `c106`); under `captures(address)` and `captures(address_is_null)`, where it is defined, it is
  refused too, a cost. A parameter under `captures(provenance)` is not checked after its call: its
  address stays private, but no pass is known to act on that (MemCpyOpt's stack move gives up on any
  captured provenance), no test pins it and no witness is known; `captures(address_is_null,
  provenance)` keeps nothing private. A `ret` of the pointer, the other route out of the call, is UB unless its `ret:` list, or
  without one its clause, lets the address go.

The landing of a non-local jump may keep a value LLVM could change: an object reached at the record
only through memory, such as an allocation in a branch that does not dominate the record, and a
case that rests on a store of the pointer that dead-store elimination deletes. For a jump in
flight, the alias-metadata check ({name}`LLVM2Lean.IR.AAWrites.of`) does not see the landing's
poison writes ({ref "jumps-limits-and-costs"}[Limits and costs]).

Across threads, some checks of what an {ref "glossary-a" (remote := "fvm")}[activation], one run
of a function from call to return, forbids other code are lost
({ref "threads-what-cross-thread-checks-miss"}[Cross-thread checks]).

A global declaration used beyond the size of the definition it links to is not pinned: no single
module holds both ({ref "modules-link-level-assumptions"}[Link-level assumptions]).

An access to a `strerror` result after the calling thread's end runs as defined, where POSIX lets
it be invalid: the semantics keeps one last result per process, which only a later call frees
({ref "library-strings-and-memory"}[Strings and memory]). No test pins it.

The end of a thread other than the initial one releases its `errno` object unjudged by the other
threads' calls: one whose `nofreeobj` parameter points at the object does not see the release, so a
thread end that breaks that call's rule runs as defined. Those calls judge the end of the thread's
stack. No test pins it.

## Known wrong answers of this release
%%%
tag := "limits-known-wrong-answers"
%%%

Beyond the gaps above, this release is known to answer wrongly in the cases below. The list holds
the cases known when this release was made, not every case. Each entry names the case, then this
release's answer → the right answer. Every entry has a part where this release runs a module, or
gives a value or an outcome other than UB, where the right answer is UB, another value,
`unsupported` or a refusal: there, a proof that a run meeting the case is safe, or that its result
or output has a property, can be false of the program a processor runs. Some entries also have a
part that errs the other way: UB, or an outcome Linux never gives, where the program is defined, so
a claim that the run has UB, or a refinement whose source run meets the case, can be false; or a
refusal or `unsupported` where an answer exists, which only stops a proof.

Memory and allocation:

- a call site's `noalias` the declaration lacks, `dereferenceable` above `allocsize`, or a call
  site's `allocsize` not the declaration's: a non-null result → `unsupported`; a call-site `noalias`
  with neither `dereferenceable` nor `allocsize`, on a declaration with `noalias`: a non-null
  result or `unsupported` → a fresh block;
- a call site's `noalias` on a declaration with `noalias` and `dereferenceable` or `allocsize`,
  without `allockind` `zeroed`: a block whose bytes the environment chooses → a fresh block whose
  bytes are poison until written, so a branch on one is UB;
- an `fadd` or `fsub` with `contract` whose operand LLVM may rewrite into a `contract` product, or
  its negation, by removing or simplifying a step the contraction search does not look through:
  the separately rounded result alone → the fused and the separately rounded results, or
  `unsupported` where a frozen value is poison, as LLVM may remove or simplify the step, `llc`
  alone for most of these, and fuse the two. The steps, each with or without a `freeze`, a
  `bitcast` or a trip through a vector or an aggregate after it:
  - adding `-0.0` (or `0.0` under `nsz`);
  - subtracting `0.0`;
  - multiplying or dividing by `1.0`;
  - dividing by `-1.0`;
  - an `fptrunc` of an `fpext`;
  - the minimum, maximum or `copysign` of a value and itself;
  - a call of `llvm.fma` with `contract` whose addend is `-0.0`;
- an `fmul` with `contract` whose operand LLVM may rewrite by one of these steps into a sum or
  difference of a value and `1.0` or `-1.0`: the separately rounded result alone → the fused and
  the separately rounded results, or `unsupported` where a frozen value is poison, as LLVM may
  remove or simplify the step, `llc` alone for most of these, and fuse the two;
- a call of `llvm.fma` or `llvm.fmuladd` with `contract` that multiplies by `1.0` or `-1.0` a value
  LLVM may find to be a `contract` product, directly, through the steps above, or through memory
  or a call: the separately rounded result alone → the fused and the separately rounded results,
  as LLVM may turn the call into an addition, `llc` alone included, and fuse it with the product;
- a threaded run over the guessing heap whose `tail` call overflows the stack budget at its callee's
  frame, under a cost model that charges the back end's frames, after another thread stored into the
  caller's frame: a stack overflow → UB;
- a tagged load or store of `errno` whose tag aliases none of `!llvm.errno.tbaa`'s: defined →
  `unsupported`;
- a load or store through a module's first evaluated `inrange` constant `getelementptr`, outside
  its window: defined → UB;
- a `dereferenceable` result in a dead stack block: defined → UB where a `noalias` witness exists
  and for the return of a local, `noalias` function, else `unsupported`; a defined allocator's:
  refused at elaboration → the same; a dead `byval` copy: 0 → `unsupported`;
- a call, at a call site marked `noreturn`, of a declared allocation or free function the
  environment runs (one with `allockind`): the call ending without returning, defined → UB, as LLVM
  may remove the call; of a defined one: refused at elaboration → UB;
- a result that differs from the argument the callee's parameter marks `returned`, at an intrinsic,
  a library call, an `optnone` function, a `musttail` call or a definition LLVM may infer attributes
  from (not `linkonce`, `weak`, `available_externally` or interposable): UB → `unsupported`; a
  defined callee's poison result there: defined → `unsupported`;
- a call of a built-in allocation function (`malloc`, `calloc`, `realloc`, C++'s `operator new`)
  that LLVM may elide, its call and block removed, such as `malloc(1)` then `realloc(p, 0)` and
  `free`: the results with the call made → those and the results with it elided, which may skip the
  allocator's side effects or succeed where the call fails;
- an `icmp`, whatever the predicate, of two pointers into different objects at one address (a
  one-past pointer and the next block, a block that ended and a new one at its address, null and a
  pointer at address 0, a block and an `inttoptr` address not resolved to it alone): the equal
  addresses' answer → `unsupported`;
- outside a module whose functions are all `optnone`, a `ptrtoint` or `ptrtoaddr` of a stack, heap
  or environment address, or of a global's or function's address beyond one past its end, an
  integer, floating-point or byte-type read of such a pointer's bytes, or `memcmp`, `bcmp`,
  `strncmp` or `strncasecmp` over them: the integer → `unsupported`.

Threads and concurrency:

- under `--race-rule`, a `noalias`, `nofreeobj` or `nofree` bound ordering another thread's access
  only through a racing atomic read: defined → UB;
- a program access to a mutex's or condition variable's bytes racing with a library call on it (a
  free of its block included), reading a byte only a call wrote, or writing a byte that a later
  call other than an initialisation reads: defined → `unsupported`;
- a use or destruction of a never-initialised object whose modelled words are zero but another
  32-bit word of its extent, other than a mutex's kind word, is not: defined → UB;
- a guard call (`__cxa_guard_*`) on anything but the start of a global whose every use is one Clang
  makes, or an environment step changing a guard byte: defined → `unsupported`;
- a `dead_on_*` exit poison (a defined function's, or a call site's over the bytes its writable
  parameter stores back) breaking another thread's `noalias` call, live or ended unordered with
  it: defined → UB;
- a module that declares `pthread_create` and calls, directly or through a pointer, a declared
  function other than a C library one that has a `dead_on_return` parameter, not `byval`, and may
  return, or a `dead_on_return` or `dead_on_unwind` parameter and may unwind: runs → refused;
- a `mustprogress` spin on an external call whose `memory(...)` may write but not read and write
  inaccessible memory: no UB and a run that never ends → `unsupported`, or UB where LICM hoists the
  call;
- a call of `llvm.prefetch` whose address is poison under a call-site `noundef`, or null under
  `noundef nonnull` or under `dereferenceable(n)`: defined → UB; one with a call-site `noreturn`:
  refused → UB;
- a threaded program ordering another location only through a `free` and the `malloc` that reuses
  its block, judged over the guessing heap: race free → a race, UB where it decides a branch;
- a `pthread_join` of a constant id the program forged that names a live thread: joins it and
  returns 0 → UB;
- `pthread_self` and the ids `pthread_create` stores: 1 for `main` and small integers for its
  threads → the C library's, which are addresses, so a test of an id's value can differ.

Signals:

- standard-I/O output, then a call of a declared function this release does not model that aborts
  the process: the output, then the abort → `unsupported`, as the C library's buffer may still hold
  the output, which the abort loses.

System calls and the C library:

- printing before the first system call, under an OS start where descriptor 1 is closed, read-only
  or opened `O_PATH`: the output → no output, and `unsupported` for what follows it, exit's flush
  aside;
- `noalias` overlap in a built-in, `printf`'s `%n` into its format, or a broken declared
  `readonly`, `writeonly`, `readnone` or `nofree` on a runtime, thread or jump built-in: defined →
  UB;
- `captures(…, ret: address)` on `memcpy`'s result: defined → `unsupported`; an address capture
  outside the return that a `ret:`-split clause forbids (`%p`, `strtok`): defined → UB;
- `free`, `realloc` or `delete` of a live heap block that the function's `memory(...)`, a
  `readonly` or `readnone` parameter or an ended call's `captures` forbids writing: defined → UB;
  of one made since entry under `memory(...)`, or of 0 bytes: defined → `unsupported`;
- an `initializes` exit write into a constant, a stack block out of its lifetime, or past its
  block: defined → UB; into a freed block with an unmarked byte: defined → `unsupported`;
- `read`, `write` or `getrandom` of no byte, through the C library, `syscall()` or the raw entry, or
  a raw read at end of input: ending in `(2^47 - 4096, 2^56 - 4096]`, 0 → `unsupported`; ending past
  `2^56 - 4096`, or wrapping past `2^64`, 0 → `EFAULT`; a block ending in the last page under
  `2^47`: admissible → not;
- a raw `syscall` assembly that binds fewer argument registers than its row reads: defined, the
  missing argument read as 0 → `unsupported`;
- a thread-library `noalias` overlap in bytes the model does not track (a mutex, a condition
  variable): judged as without `noalias` → `unsupported`;
- a glibc-only function or object (`__*_chk`, `__isoc23_strto*`, `__strdup`, `rawmemchr`,
  `_IO_2_1_stdin_`, `__libc_single_threaded` …), used or not, with no target triple or a `-musl`
  one, and with no triple also a standard stream or `__ctype_tolower_loc`: its glibc answer →
  `unsupported` at link;
- under `-musl`, `realloc(p, 0)` of a non-null `p`, `tolower` below `EOF` under the
  ctype-signed-char fact, an assertion message over 80 bytes after a thread start, and bytes musl
  leaves in a synchronisation object: defined → `unsupported`;
- under `-musl`, `%p` of a null pointer, `strerror`'s text, an assertion's message, `strtok` and
  `strtok_r` past the last token, the character class tables, the size of `FILE` and the offset of a
  mutex's kind word: glibc's values → musl's;
- a worker thread's `strerror` call: defined → `unsupported`;
- a call of a declaration with a C library name and prototype at another calling convention than
  C's (`fastcc`, `coldcc`, `win64cc` …), or with `sret`, `byval`, `inreg`, `nest`, `swiftself`,
  `swiftasync` or `alignstack` on a parameter or the result: the built-in's answer →
  `unsupported`, as for a standard-library name without built-in semantics;
- standard-I/O output, then an end without exit's flush (`abort`, `__assert_fail`,
  `std::terminate`, `llvm.trap`, `_exit`, an exception out of `main`): the output, then the end →
  `unsupported`;
- standard-I/O output, then another event before exit's flush (a system call, an external call
  that may write, an exit handler's write to standard error): kept in program order →
  `unsupported`, since the native order differs (`putchar('a')` then `write(1, "b", 1)` prints
  `ba`);
- `puts`, `putchar` or `printf` answering other than success (`EOF` or a negative count, a death
  by `SIGPIPE` or `SIGXFSZ`, a block): that answer → `unsupported`;
- with glibc, `printf` of `%+p` or `% p`: no sign or space → glibc's `+` or space before the
  address;
- a worker thread's standard-I/O output, and the main thread's first standard-I/O output after
  `pthread_create`: printed → `unsupported`;
- `close(1)` after standard-I/O output, and standard-I/O output while descriptor 1 leads to a file
  or a pipe the program made, or after descriptor 1 changed: runs → `unsupported`;
- with glibc and a `main` that takes `argv`, `__assert_fail` where the call's `memory(...)` or a
  live activation bars reading other memory, where `argv[0]`'s string has no NUL left in its
  block, or in a run without the start link; under `int main(void)`, a name beyond 2 MiB: the
  message and `signaled 6` → `unsupported`;
- with glibc and a `main` that takes `argv`, a failed assertion's message: without a prefix →
  prefixed by the program's name, `argv[0]` after its last `/`, and a colon;
- `clock_gettime(CLOCK_THREAD_CPUTIME_ID)`, through the C library, `syscall()` or the raw entry: a
  reading → `unsupported`;
- `clock_gettime(CLOCK_PROCESS_CPUTIME_ID)`, through the C library, `syscall()` or the raw entry,
  once a timer, sleep or limit on the process's processor time has run (one set before the start,
  such as the shell's `ulimit -t`, one that external code sets, or another process's on it): a
  reading no lower than the last → one that may be lower, as Linux then reads the clock from that
  timer's count, which may run ahead of the threads' times it reads once the timer stops; the
  answer is FVM 0.6.0's, on which this release builds;
- a module that defines a replaceable `operator new`, or `strdup`, `strndup`, `__strdup` or
  `__strndup`, and calls it from functions under `"no-builtins"` or `"no-builtin-<name>"`; one
  that defines `atexit` or `__cxa_atexit` and calls it, or defines or declares one and uses its
  address; and a `nobuiltin` library definition whose address is used beside a built-in indirect
  call: runs the module's code → refused at elaboration, as LLVM's optimiser may delete such a call
  with its effects, or call the library's function instead;
- `lseek` of a regular file or a directory to an offset past the largest one its file system allows
  and at most `2^63 - 1`, through the C library, `syscall()` or the raw entry, in a claim or a
  contract from a state that holds such a description, which no run from the process's start
  holds: the new offset → `EINVAL`, as Linux fails such a seek on file systems with a smaller
  limit, such as ext4; the answer is FVM 0.6.0's, on which this release builds;
- a descriptor opened `O_PATH`, for its path only, as descriptor 0, 1 or 2 at the process's start,
  which this release never draws: `lseek` on it, `ESPIPE` or `EINVAL` → `EBADF`; in a claim or a
  contract from a state that holds one, whose flag no call tests: `read`, `write` and `lseek` run
  → `EBADF`, and `close` may fail → it succeeds, as Linux fails those three calls on such a
  descriptor and closes it without a flush; the second answer is FVM 0.6.0's, on which this
  release builds;
- a call of code outside the module, a declared function the environment runs, that opens,
  closes, duplicates or moves a descriptor natively: later calls on that descriptor may answer
  from this release's table of descriptors → from the one Linux then holds, as the semantics does
  not see what such code does to descriptors;
- a `main` with one `i32` parameter: 0 → the argument count the C library passes; a `main` whose
  parameters are not a prefix of `(i32, ptr, ptr)`, or a variadic one: zero values → refused, as the
  C library passes the count and pointers in their registers.

Contracts for declared functions:

- a returned argument made poison by a parameter attribute: UB → defined; a poisoned result that is
  not the argument: defined → UB where a pass relies on it, else `unsupported`.

Exceptions, jumps and landing pads:

- a `setjmp`'s second return, for globals GlobalOpt never localises: UB → defined; a landing after
  a write to a global that only some pipeline localises: defined → `unsupported`;
- a `setjmp`'s second return, outside `optnone`, after a call that LLVM may make write in place of a
  copy (MemCpyOpt's call slot) into a `byval` parameter, a `noalias` `writable` one (Clang's `sret`)
  or a `noalias` call's result such as `malloc`'s: the old value → poison;
- `__cxa_end_catch` after an environment step writing others' memory: freed → `unsupported`; an
  environment unwind raising its own type: `unsupported` → raises;
- a jump primitive whose `memory(...)` excludes a write glibc 2.39 makes, or a read under `none`:
  defined → UB; a read under `write`: defined → `unsupported`.

Module checks and targets:

- a string attribute that LLVM's passes or back end read and this release drops (such as
  `no-signed-zeros-fp-math`, which lets the back end change a zero's sign in a function using
  floating point, or `target-cpu`, `target-features` or `min-legal-vector-width` differing between a
  caller and a callee that pass a vector over 128 bits, which x86-64 can then pass in different
  registers), a module flag, named metadata or call name whose meaning to LLVM's passes or back end
  this release does not model, a library prototype an optimisation pass can change, or a module's
  own definition of a personality function or of a runtime function LLVM calls: accepted, with the
  IR's answer → refused, as the compiled program can compute another;
- `getelementptr inrange(S, E)` with `S = E`, or with `S < E` as written but `S ≥ E` once
  truncated to 64 bits: accepted → rejected; a load at +1 through `inrange(-2^64, 1)`: defined →
  UB;
- a `main` at another calling convention than C's: runs → refused; a call of `llvm.is.constant` with
  an argument or result attribute, or with an unknown or `noreturn` call attribute, and
  `nocreateundeforpoison` on an intrinsic call: defined → refused.

About 30 further answers err the other way: the release reports UB, or an outcome Linux never
gives, where the program is defined. A bug claim about such a run can be false, and so can a
refinement whose source run meets one, since UB in a source run admits every target and an extra
outcome admits more; a safety proof cannot. The entries above name the cases where a proof can be
false in full; these further answers are not listed one by one here, so a claim that a run has UB,
or a refinement, cannot be checked against them: confirm such a claim with a native run or with
llubi before relying on it. Some come from FVM 0.6.0, on which this release builds, such as these:
a failing `read`, `write`, `close`, `fstat` or `getrandom` may report an error number Linux never
returns there, such as any number from 512 on; a `getrandom` may return fewer bytes than asked,
where Linux fills a request of up to 4096 bytes whole; the RC11 and coherence-only memory models
lack C++20's fence rule (`[atomics.order]`, paragraph 4.2); and a thread's processor-time clock may
read below its own earlier reading, which Linux never gives, and the process's below a thread's
read before it, which Linux gives only while a timer or limit on the process's processor time runs.

# What the validation does not cover
%%%
tag := "limits-what-the-validation-does-not-cover"
%%%

The validation compares the semantics with LLVM's tools at fixed releases, which differ by source;
LLVM's answers are recorded, and the gate runs no LLVM tool
({ref "fidelity-recorded-results"}[Recorded results];
{ref "fidelity-stored-expectations-and-run-metrics"}[Stored expectations]).

Where the semantics and llubi, LLVM's interpreter that reports UB, disagree, the difference is a
reviewed rule of an allowlist, with its reason, not an agreement with LLVM, and some rules accept
any difference in their file ({ref "fidelity-the-reviewed-allowlist"}[The reviewed allowlist]). The
project's interpreter answers `unsupported` for a module that declares a thread-library function and
whose code carries alias metadata, at the default configuration, so such a module is not compared
there ({ref "fidelity-litmus-suites-and-threaded-c-programs"}[Litmus suites]).

The interpreter's own evidence has limits: its caps' harmlessness is argued and tested, not proved
({ref "fidelity-executable-runs-and-their-speed"}[Executable runs]), a replay is checked, not
proved ({ref "fidelity-seeded-runs-of-the-interpreter"}[Seeded runs]), no card or corpus file
runs a GPU launch, and the property tests' results are not committed
({ref "fidelity-the-property-tests"}[The property tests]).

## Features untestable on the LLVM release
%%%
tag := "limits-features-untestable-on-the-llvm-release"
%%%

The semantics follows LangRef at a pinned commit, newer than LLVM's newest release.
`corpus/untestable.tsv` lists the eight features of the pin that LLVM 23.1.6 does not parse or
gives no meaning, such as the `nofreeobj` attribute and `bitextract`. The differential test
reports a file that uses one as `untestable`, not as a failure, for an unparsed feature only while
llubi rejects the file ({ref "fidelity-recorded-results"}[Recorded results]). LangRef text that
changed while the IR parses alike, such as the memory model, cannot be told from a file, so no
file is marked `untestable` for it.

## What `llubi` does not check
%%%
tag := "limits-what-llubi-does-not-check"
%%%

llubi is the reference for single-threaded runs
({ref "fidelity-llubi-as-the-reference-oracle"}[llubi as the reference oracle]). Where it checks
nothing, the rule is tested otherwise:

- many attributes (`noreturn`, `memory`, `captures`, `nofree`, `noalias` and others) and parts of
  the C library (`printf`'s conversions, `realloc`, `putchar`, the `mem*` functions): UB/control
  pairs run in Lean ({ref "fidelity-llubi-as-the-reference-oracle"}[UB/control pairs]);
- alias metadata, which llubi ignores: the interpreter judges it, with UB for every pair of loads
  and stores on a common byte whose tags do not alias
  ({ref "metadata-the-interpreters-alias-verdicts"}[Alias verdicts]);
- exceptions: native runs;
- threads: native runs, sanitizers, the model checkers GenMC and Dartagnan
  ({ref "fidelity-the-validation-cards"}[The validation cards]) and litmus tests
  ({ref "fidelity-litmus-suites-and-threaded-c-programs"}[Litmus suites]);
- non-termination and `mustprogress` UB, which llubi sees only as a run over its step bound: the
  progress claims judge them ({ref "progress-what-counts-as-progress"}[What counts as progress]).

# Unproved obligations
%%%
tag := "limits-unproved-obligations"
%%%

These limits are of what is proved about the semantics: each is a stated hypothesis that a user's
theorem carries, or a theorem that does not exist. A named deviation that gives poison keeps a
safety proof sound only where each operation respects the order of values. For `undef` read as
poison that is proved for integer arithmetic, integer comparisons and integer conversions,
`select`, branch conditions, and loads and stores at scalar types, `free`, `memcpy` and `memset`;
for the integer intrinsics and a vector's lanes monotonicity alone is; the other operations,
floating point, pointer arithmetic and calls among them, have no such lemma
({ref "types-and-values-refinement-of-values"}[Refinement of values]).

## Unproved links for threaded programs
%%%
tag := "limits-unproved-links-for-threaded-programs"
%%%

No threaded program has a safety theorem that reaches its runs:
`LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean` states the chain to
{name LLVM2Lean.IR.Module.SafeThreads}`Module.SafeThreads` for the corpus's smallest threaded
program, one theorem per step, each missing link a hypothesis, and `EndToEndLinks.lean` beside it
proves two of the links, those across threads; the others stay open
({ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run]). What stays open:

- `Module.SafeThreads` is false, by construction, of a module whose code carries alias metadata,
  whose declarations carry attribute limits of their own, such as a parameter's `nofree` or, in a
  module that spawns, a thread-library function's `nofree`, or where anything owes progress
  ({ref "limits-no-progress-judgement-for-threads"}[No progress judgement]). Nor does it hold, at a
  model that accepts a run of one thread, of a module whose runs join the id a `pthread_create`
  call left without testing the call's result, as the five case studies with chain theorems do
  (Peterson's lock, the spinlock, `create_join`, the write-only race and the end-to-end test): where
  the call fails, the run joins the value the oracle left, UB where it names no thread. Nor does it
  hold of one whose runs reach what is `unsupported` over threaded runs' memory: `printf`, a C
  string's read (`strlen`), `realloc`, the poison `initializes` and `dead_on_*` leave, an
  environment step past its checks, every mutex and condition-variable call (a thread's part of the
  memory cannot tell whether another thread initialised it), an `unordered` access in a module that
  spawns, a load from a dead stack block, or from another thread's memory frame that a `tail` call
  hid where LLVM does not exploit the hide, a `tail` call of a declaration from a frame that holds a
  block or a `byval` parameter while another thread may run, a read of the address of a pointer
  based on another thread's parameter, whatever its `captures`, an access to another thread's stack
  block that only `memory(...)`'s exemption of allocas allows, a free of another thread's block that
  only a function's `nofree` forbids, a GPU launch's `byval` copy, an oversized block or a `2^64`-th
  block of a thread, and, on every memory, a `cmpxchg` comparison involving poison. So it holds of
  no module that locks a mutex.
- That a program proved free of races has only sequentially consistent runs (DRF-SC,
  {ref "bindings-drf-sc" (remote := "fvm")}[FVM's manual, "DRF-SC"];
  {ref "from-fvm-data-races-and-drf-sc"}[Data races and DRF-SC]) needs
  {name FVM.Memory.Binding.Realizes}`Realizes`, the stated hypothesis that its runs realize their
  sequentially consistent graphs ({ref "threads-the-pool-logic-on-llvm-threads"}[The pool logic]).
- The simulations are stated hypotheses: every threaded run over that memory that reports UB or
  ends `unsupported` has a run of the sequential program that does.
- Two links are proved only for modules whose text meets conditions that `decide` checks and,
  where two threads run a function, with a proof that no worker makes an armed read: that no run
  breaks a parameter's clause across threads, and that no localized run has a read that
  GlobalOpt's localization might answer differently, a read of a global with a counted use in live
  code aside, on the same assumption
  ({ref "threads-proving-the-cross-thread-links-of-a-module"}[Proving the cross-thread links of a
  module]). Peterson's lock, a spinlock, `create_join`, a write-only race and the end-to-end test
  meet them. A module with an instruction outside the conditions, such as `getelementptr` or
  `cmpxchg`, or with a rooted activation, takes both links as hypotheses; one that loads a
  pointer, or where two threads run a function, unless the main thread runs none of the workers'
  functions and a proof shows that no worker makes an armed read, takes only the second.
- A judgement over whole runs, which reads a run's accesses all at once, is not reduced to one over
  runs taken in order under the default memory model, which admits load buffering
  ({ref "memory-model-from-whole-runs-to-in-order-runs"}[Whole and in-order runs]).
- LLVM's DRF-SC statements ask every synchronising event to be sequentially consistent, which the
  allocator's release of a freed block and acquire on its reuse are not; they are not restated to
  admit them.
- No program logic covers weak atomics: the pool's logic interleaves the threads and reaches
  weaker models only through DRF-SC.

## Open gaps of the program logic
%%%
tag := "limits-open-gaps-of-the-program-logic"
%%%

A function contract keeps the caller's activations equal
({name LLVM2Lean.IR.St.GlobKept}`St.GlobKept`), so it holds only where no activation records the
callee's writes, as an activation of a function that may only write (`memory(write)`, a
`writeonly` parameter) does. A writing callee under such a caller has no rule, so the two calls
do not compose ({ref "program-logic-modifies-clauses"}[Modifies clauses]).

Three things lie beyond any modifies clause: a callee that frees or hides a block of its caller,
an external call's writes, whose set depends on the blocks escaped at the call, and facts beyond
the bytes and metadata of old blocks, such as the memory's well-formedness
({ref "program-logic-modifies-clauses"}[Modifies clauses]).
