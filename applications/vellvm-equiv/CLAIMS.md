# What vellvm-equiv proves

This file states what the theorems of this package say and what they do not. The theorems
themselves, stated in full in one file, are `.comparator/Challenge.lean`; `lake comparator` checks
that each is proved, with the same statement, from Lean's three standard axioms (README.md,
"Checking the main theorems").

## What is compared

Two Lean 4 semantics of LLVM IR run the same program:

- **LLVM2Lean** 0.4.1 (`../../llvm2lean/`), on FVM 0.6.0. Its run reads its nondeterministic
  choices (allocation addresses, library results, the value `freeze` gives poison) from an
  *oracle* (FVM's `Orc`), and is deterministic once the oracle is fixed. The theorems run it at
  the reference configuration `{}`. Its executable `llvm2lean-run` runs at `Opts.cfg` instead,
  which adds interpreter-only caps (on bulk operations, 4 MiB by default, and on the heap when
  asked for) and its floating-point and `noalias` options; LLVM2Lean argues, but does not prove,
  that the caps only select or remove behaviours of the run at `{}`
  (`../../llvm2lean/Interp.lean`, `Opts`).
- **Vellvm in Lean**, the libraries of this folder: a translation, definition by definition, of the
  executable semantics of [Vellvm](https://github.com/vellvm/vellvm) at commit `7f0610c`, run by
  its interpreter `TopLevel.interpreter`.

A program is read by both front ends: `p`, Vellvm's parsed program, and `m`, LLVM2Lean's module.
Every theorem but five supporting ones (`vcgen_sound`, `vcgen_complete`, `aggp_premises_of_agg`,
`runHypF4_eq_at`, `runHypF4Call_quiet`) assumes `CorrP p m`, directly or inside `Setting` or
`LegCtx`: `m` corresponds (`Corr`) to `lower p`, the program that Vellvm's interpreter runs after
its own linking and lowering of `p`, and the two have related prototypes (`ProtoRel`). `CorrP` is a
relation between the two terms, not a statement that one front end produced them.

An *observation* is the output written so far and how the run ends: a return value, undefined
behaviour, out of memory, stack overflow, a trap, an exit code, or divergence. Two observations
*agree* when their outputs are equal and their ends match: related return values (`ValRel`, through
a map of Vellvm's pointers to LLVM2Lean's), or both undefined behaviour, both out of memory, both
stack overflow, both a trap, the same exit code, or both diverging. A run that leaves either
semantics' scope (LLVM2Lean's `unsupported`, Vellvm's failure or an external call it does not
interpret) agrees with nothing, so a theorem about it is vacuous rather than false.

The notions of agreement, strongest first:

| notion | Vellvm's run agrees with LLVM2Lean's run at |
|---|---|
| `E1` | every oracle |
| `E1ok'` | every oracle under which LLVM2Lean's library calls succeed where the run makes them (`LibOk'`), a larger set than `LibOk`'s |
| `E1ok` | every `LibOk` oracle: one under which LLVM2Lean's library calls succeed (no internal answer is 1, every environment answer is 0) |
| `E2` | the oracle `Orc.zero` |
| `E3` | some oracle |
| at `oracleOf6` | the oracle that places each block at Vellvm's address for it (F6) |
| at `oracleOf6AA` | as `oracleOf6`, but a `malloc` block whose Vellvm address is 8 modulo 16 goes elsewhere (F6) |

## The fragments

A *fragment* is a set of programs, decided by a syntactic check of Vellvm's program
(`Equiv.Fragment`, `Equiv.FragmentX`). The fragments are cumulative:

| fragment | adds |
|---|---|
| F0 | integers, `select`, control flow, one function |
| F1 | several functions, direct calls and recursion |
| F2 | aggregates and integer vectors in registers |
| F3 | stack memory (`alloca`, `load`, `store`, `getelementptr`), addresses unobserved |
| F4 | globals, `malloc`/`free`, the memory intrinsics, `puts`/`putchar` |
| F5 | `float` and `double` |
| F6 | observed addresses: `ptrtoint`, pointer comparisons, pointers in memory, `inttoptr`; F6a is F6 without `inttoptr` |

The fragments F0fr to F6fr also allow `freeze`. Every fragment leaves out: `mustprogress` and
`willreturn`, parameter and return attributes, metadata, constant expressions, fast-math flags,
named types, packed structs, indirect calls, and everything the checks do not list, such as
threads, atomics and exceptions.

## The main theorems

The 51 theorems of `.comparator/Challenge.lean`, by family. Their full binders are in that file;
the table summarizes them. Whole-program equivalence theorems commonly take `CorrP p m` and
`FileOk file` (the file name is shorter than 2^32 bytes), while per-call and supporting theorems
have their own premises. Most whole-program equivalence theorems also take the run hypotheses below.

| theorems | fragment | notion | further premises |
|---|---|---|---|
| `equiv_F0`, `equiv_F1`, `equiv_F2` | F0, F1, F2 | `E1` | none |
| `equiv_F0fr`, `equiv_F1fr`, `equiv_F2fr` | F0fr, F1fr, F2fr | `E2` | none |
| `equiv_F3`, `equiv_F3fr` | F3, F3fr | `E1`, `E2` | `ArgcFileOk`, `scalarParamsD`, `RunHypF3` / `RunHypF3fr` |
| `equiv_F4`, `equiv_F4fr` | F4, F4fr | `E1ok`, `E2` | `ArgcFileOk`, `scalarParamsD`, `RunHypF4` / `RunHypF4fr` |
| `equiv_F4_E2` | F4 | `E2` at `Orc.zero` | as `equiv_F4` |
| `equiv_F4_E3` | F4 | `E3` at some oracle | as `equiv_F4` |
| `equiv_F4'` | F4 | `E1ok'`: every oracle but those under which a library call fails | as `equiv_F4` |
| `equiv_F5` | F5 | `E3` | `ArgcFileOk`, `scalarParamsD5`, `RunHypF4` |
| `equiv_F6a`, `equiv_F6F` | F6a, F6 | at `oracleOf6` | `ArgcFileOk`, `RunHypF6` |
| `equiv_F6a_noPtrGlob` | F6a | at `oracleOf6` | `NoPtrGlob6`, `CorrP`, `FileOk`, `ArgcFileOk`, `RunHypF6` |
| `equiv_F6F_aa` | F6 | at `oracleOf6AA`, which moves Vellvm's 8-modulo-16 `malloc` blocks | `ArgcFileOk`, `RunHypF6AA` |
| `equiv_F6F_noArgc` | F6 | at `oracleOf6` | `RunHypF6`; no `ArgcFileOk`, so any file name that `FileOk` admits |
| `prefixLock` | F4 | `startL`; at every `LibOk` oracle, every reachable `BadUB4` position ends in UB | `Setting`, `Kept`; no `RunHypF4` or `UBFreeL` |
| `equiv_F4_of_ubfree`, `equiv_F4E_of_ubfree`, `equiv_F4_of_ubfreeZ` | F4 | `E1ok` | `ArgcFileOk`, `scalarParamsD`; in place of the clauses of `RunHypF4` under which LLVM2Lean's run is undefined, that LLVM2Lean's run has no undefined behaviour at every `LibOk` oracle (`UBFreeL`), or, for `equiv_F4_of_ubfreeZ`, that it has no undefined behaviour and does not run out of memory at `Orc.zero` (`UBFreeZ`, `NoOomZ`) and that `p` has no `getelementptr` with `nusw` or `nuw` but without `inbounds` (`NoWrapGep`); the other clauses stay, as premises on Vellvm's run (`Kept`, or `KeptE` for `equiv_F4E_of_ubfree`) |
| `equiv_F4_of_vc` | F4 | `E1ok` | in place of the run hypotheses' undefined-behaviour conjuncts: the verification condition `VC` of LLVM2Lean's program logic, and the kept premises `Kept` |
| `vcgen_sound`, `vcgen_complete` | supporting | `VC m file` holds exactly when LLVM2Lean's run has no undefined behaviour (`UBFreeL m file`) | none |
| `equiv_F3_aggp`, `equiv_F3fr_aggp`, `equiv_F4_aggp`, `equiv_F4fr_aggp` | F3, F3fr, F4, F4fr | as the fragment's | aggregate and vector parameters (`aggParamsD`) |
| `aggp_premises_of_agg` | supporting | `scalarParamsD` and `ScalarParamsCall` imply `aggParamsD` and `ArgsCall` | those two premises; no fragment, `CorrP`, `FileOk`, or run hypothesis |
| `runHypF4_eq_at` | supporting | `RunHypF4 p = RunHypF4At (lower p) (Reach4 p)` | none |
| `runHypF4Call_quiet` | supporting | `RunHypF4Call p dt f a` | `quietD (lower p) = true` and `∀ F x, Reach4Call p dt f a F x → ¬ BadPutsByte F x` |
| `equiv_F1_call` … `equiv_F4_call_ptr_local_mem` (16) | F1 to F4 | per call: the calls agree at every `LibOk` oracle (`E1okCall`), or, for `_ptr_local`, at the oracle of `LegCtx`; with `_mem`, if both calls return, an extension of the map of pointers at the call relates the final memories and the returned values | the parameters' and result's types, related arguments, and the run hypotheses over the call (for F1 and F2, only `BadPutsByte`, with `x3OkP`); `_ptr_local` and `_ptr_local_mem` take instead `LegCtx` (`equiv_F4_of_ubfree`'s setting, `Kept`, an oracle and the start of `main`) and `UBFreeL`, for a call reached in `main`'s run |
| `startLink`, `e1okLinked` | F4 | `startLink`: the link succeeds and, at every `LibOk` oracle, the linked run (`Start.link`, `llvm2lean-run`'s start of `main`, at the configuration `{}`) has the observation of `startL`'s run at some `LibOk` oracle (`ObsSame`); `e1okLinked`: `E1ok`, as `equiv_F4` gives it, carries to the linked run (`E1okLinked`) | `equiv_F4`'s with `StartFileOk` in place of `FileOk`, and the start's own conditions (`NoWrapGep`, `reservedGD`, `noReservedDefs`, `noLibcSingleDef`); for `e1okLinked`, also `E1ok` |

`headlines.txt` lists 63 theorems of `Equiv` by name: the whole-program and per-call headlines,
some of their corollaries and supporting lemmas, and the start link. 49 of the 51 above are proved
by theorems it lists: `equiv_F4_of_vc` among them, by `UBFreeVC.equiv_F4_of_vc_of_ubfree`, which
takes the statements of `vcgen_sound` and `equiv_F4_of_ubfree` as premises. The other 2,
`vcgen_sound` and `vcgen_complete`, are not listed. Each depends on `propext`, `Classical.choice`
and `Quot.sound` or fewer, and FVM's axiom gate checks every module of the package to that
standard.

## The run hypotheses

From F3 on, the whole-program theorems assume run hypotheses (`RunHypF3` … `RunHypF6`): each says
that no position Vellvm's run of `p` reaches is bad in a named way. They are **premises, not
theorems**: a theorem says nothing about a program whose run breaks one. Most clauses exclude an
event on which the two semantics are known to differ (an entry of `DIFFERENCES.md`); the others
restrict the run to what the proofs cover. F4's are: accesses in range, in bounds and aligned,
bounded memory, no write to a constant, bounded `malloc`, defined `puts` bytes, intrinsic accesses
in range and a valid `free`. F6 adds: each new block's Vellvm address is one LLVM2Lean can place
(`AddrAdmissible`), in-range stores, no access through a pointer without provenance, no observed
address of an `unnamed_addr` global, no observed dangling pointer, no mix of provenances, and no
`inbounds` offset of a pointer without provenance.

The F4 theorems from the absence of undefined behaviour (`equiv_F4_of_ubfree` and its siblings)
replace the clauses of `RunHypF4` under which LLVM2Lean's run is undefined by `UBFreeL m file`, a
premise on LLVM2Lean's run alone. The clauses under which it is not stay as premises on Vellvm's
run (`Kept`): in-object `inbounds` offsets, bounded `alloca` and `malloc`, accesses and memory
intrinsics in range at 64 bits, and alignment. `Kept`'s last conjunct, `AllocEndVec`, is a
syntactic check: no `alloca` of an integer vector type with padding (`vecPad`).

## Proved instances

These instances are checked by the package's axiom gate, not by `lake comparator`; each applies a
result to a real LLVM IR program or rejects a mutated statement.

- [`Equiv.Whole.FnF4AggI64RunHyp.agree_h0_7`](Equiv/Whole/FnF4AggI64RunHyp.lean) applies the
  aggregate-return call theorem to the real memory-using `@h0(i64 7)` call in
  [fn_call_agg14.ll](data/fn-call/fn_call_agg14.ll), proving that for every oracle `o` with
  `LibOk i64M "" o`, some entry map makes LLVM2Lean's call agree with Vellvm's `{i64 -15}` result.
- [`Equiv.Whole.FnF4AggI64RunHyp.runHyp_h0_7`](Equiv/Whole/FnF4AggI64RunHyp.lean) proves
  `RunHypF4Call i64P s64 "h0" argsV7` outright for the real `@h0(i64 7)` call in
  [fn_call_agg14.ll](data/fn-call/fn_call_agg14.ll), discharging every reachable-position access,
  constant-write, `malloc`, `puts`, intrinsic and `free` condition required by the call theorem.
- [`Equiv.Whole.FnF4AggParamsProof.e1ok_h1`](Equiv/Whole/FnF4AggParamsProof.lean) takes
  `hrun : RunHypF4Call aggpP a4i16 "h1" argsV` and, for the real
  `@h1([4 x i16] [2, -32767, 3, 32051])` call in
  [fn_call_aggp.ll](data/fn-call/fn_call_aggp.ll), proves at every `LibOk` oracle that some entry
  map makes LLVM2Lean agree under `CallRet` with Vellvm's returned `[2, -32767, 16, 8]`.
- [`Equiv.Whole.FnF4AggParamsProof.mem_h1`](Equiv/Whole/FnF4AggParamsProof.lean) takes
  `hrun : RunHypF4Call aggpP a4i16 "h1" argsV`, an oracle `o` with `LibOk aggpM "" o`, a Vellvm
  `VEndsAt` proof `hV`, and an LLVM2Lean `runAt = .ret` proof `hL` for the real `@h1` call in
  [fn_call_aggp.ll](data/fn-call/fn_call_aggp.ll), and proves the existence of an entry map and an
  extension relating the final memories and returned values.
- [`Equiv.Whole.FnF4AggParamsProof.not_mutated_h1`](Equiv/Whole/FnF4AggParamsProof.lean) takes
  `hrun : RunHypF4Call aggpP a4i16 "h1" argsV` and proves both the unmutated every-`LibOk`-oracle
  agreement for the real `@h1` call in [fn_call_aggp.ll](data/fn-call/fn_call_aggp.ll) and the
  negation of that conclusion when result lane 3 changes from `8` to `9`, with all premises
  unchanged.
- [`Equiv.Whole.FnF4PtrLocalObs.not_conclusion_local_7`](Equiv/Whole/FnF4PtrLocalObs.lean) keeps
  the real `@main` call to `@wr9(%p)` in
  [fn_call_ptr_local.ll](data/fn-call/fn_call_ptr_local.ll) and all its premises fixed while
  rejecting the conclusion mutated from return `9` to return `7`, since no Vellvm observation
  agrees with an LLVM2Lean return of `7` for any output and Vellvm does not observe `7` itself.
- [`Equiv.Whole.FnF4PtrLocalRule6.kept_local'`](Equiv/Whole/FnF4PtrLocalRule6.lean) proves all
  seven `Kept localP` conjuncts outright for the real pointer-into-caller-alloca program
  [fn_call_ptr_local.ll](data/fn-call/fn_call_ptr_local.ll), rather than leaving any kept premise
  as a hypothesis.
- [`Equiv.Whole.FnF4PtrLocalRule6.legCtx_local'`](Equiv/Whole/FnF4PtrLocalRule6.lean)
  unconditionally proves the full `LegCtx` premise for
  [fn_call_ptr_local.ll](data/fn-call/fn_call_ptr_local.ll) at `Orc.zero`, including its setting,
  `Kept`, correspondence, start and `LibOk` components.
- [`Equiv.Whole.FnF4PtrLocalRule6Closed.conclusion_local`](Equiv/Whole/FnF4PtrLocalRule6Closed.lean)
  has no open hypotheses and, at the real `@main` call to `@wr9(%p)` in
  [fn_call_ptr_local.ll](data/fn-call/fn_call_ptr_local.ll), exhibits the pointer call site at
  `Orc.zero`, proves Vellvm returns `9`, and proves LLVM2Lean's call agrees with that observation
  under `CallRet μ i32`.
- [`Equiv.Whole.UBFreeF4Examples.not_ubfree_constwrite`](Equiv/Whole/UBFreeF4Examples.lean)
  rejects the mutated statement that [constwrite.ll](docs/hypotheses/ubfree/constwrite.ll) is
  UB-free, because its store to the `constant` global `@c` makes LLVM2Lean report undefined
  behaviour (`store to read-only memory`) at `Orc.zero`, a `LibOk` oracle.

- [`Equiv.Whole.ubfree_e1ok_local`](Equiv/Whole/UBFreeE1OkLocal.lean) takes only the pointer map
  `ι` and, for the real `@main` program
  [fn_call_ptr_local.ll](data/fn-call/fn_call_ptr_local.ll), discharges the imported setting,
  `UBFreeL`, and `Kept` premises to prove
  `E1ok ι FnF4PtrLocalExamples.localP FnF4PtrLocalExamples.localM "fn_call_ptr_local.ll"`:
  there are an LLVM2Lean `startL` result and a Vellvm observation such that, at every `LibOk`
  oracle, `Agree (RetRel ι)` relates that observation to the corresponding LLVM2Lean run.

## What the theorems do not say

- **Vellvm in Lean is a translation.** The theorems are about the Lean translation of Vellvm, not
  about Vellvm's Rocq development: that the translation follows the Rocq text was checked by
  running both on the same programs, not proved. The test of the translation is the `ocaml_check`
  column of the agreement table in [`evidence/README.md`](evidence/README.md) — Vellvm in Lean
  against the recorded Vellvm OCaml interpreter: of 2,998 corpus programs, 2,464 match, none
  mismatch, 532 have no comparison and 2 are labelled substitutions. The 2,464 matches are 870
  returns (output and printed value compared), 265 undefined-behaviour ends (output and failure
  kind compared) and 1,329 runs that both sides stop at the same `Failure` kind (only the output
  printed before it compared): 790 at a call Vellvm does not interpret, and 539 at another
  failure, 446 of them because the program has no `main`. Vellvm in Lean reads the AST that
  Vellvm's OCaml parser recorded, so the comparison covers the translated interpreter, not
  parsing. Its runs used the four `unsafeCast` runtime implementations of
  `evidence/scripts/runtime.py`, which are trusted for the measurements only. The LLVM2Lean
  agreement classes are a separate comparison: of the 2,998 programs, 821 were compared inside
  both semantics' scope and 722 of those agree (194 both undefined behaviour with equal output,
  528 returns compared only on low 8 bits, poison markers or the noninteger placeholder), 99
  differ (mapping to families of entries in `DIFFERENCES.md`); the 722 includes the 2
  substitutions, without which 819 are compared and 720 agree. 703 of the 722 print nothing, so
  they agree only on 8 bits of a returned integer, on a poison marker, on both ending in
  undefined behaviour without its kind, or only on returning, with no value compared; and 4 of
  the 722 are programs that LLVM rejects.
- **Both front ends are trusted.** The theorems hold for any `p` and `m` related by `CorrP`; no
  theorem says that LLVM2Lean's front end and Vellvm's parser read the same `.ll` file to such a
  pair. An instance reads its program through both, when its module elaborates (LLVM2Lean's
  `ll_file%` or `ll_def`, and the syntax tree that Vellvm's OCaml parser recorded, `.v.ast`), and
  then proves `CorrP` of the two terms; that check is per program, not a proof about the front ends.
- **The run hypotheses are assumed.** See above.
- **F5 and F6 hold at one oracle.** They say that one of LLVM2Lean's behaviours is Vellvm's (at
  some oracle for F5, since a NaN's payload is LLVM2Lean's choice; at Vellvm's addresses for F6),
  not that all of them are.
- **The start of `main`.** Except `startLink` and `e1okLinked`, the theorems start `main` as
  `Equiv`'s `startL` does, not as `llvm2lean-run`'s linked start (`Start.link`); `startLink`
  relates the two starts, and `e1okLinked` carries `equiv_F4`'s `E1ok` to the linked start, both
  at the configuration `{}`.
- **The fragments are small.** They leave out much of what compilers emit (named types, attributes,
  metadata, library calls beyond `malloc`, `free`, `puts` and `putchar`), so the theorems are not a
  claim about programs as Clang produces them.
- **Agreement is not fidelity to LLVM.** Where the two semantics agree, they may still both differ
  from LLVM; LLVM2Lean's own validation against LLVM is in `../../llvm2lean/`.
- **Four known wrong answers of LLVM2Lean 0.4.1 lie inside the fragments.** LLVM2Lean's manual
  lists them (Limits, "Known wrong answers of this release"): a comparison of two pointers into
  different objects at one address, and a `ptrtoint` of a stack, heap or environment address in a
  module whose functions are not all `optnone` (both in F6); a module that "defines a replaceable
  `operator new`, or `strdup`, `strndup`, `__strdup` or `__strndup`, and calls it from functions
  under `"no-builtins"` or `"no-builtin-<name>"`", with the entry's other cases (F6); and a
  string attribute outside LLVM2Lean's reviewed lists, such as `target-features` or
  `no-signed-zeros-fp-math`, which this release accepts and should refuse (every fragment: F0 and
  F1 admit string attributes too). On these programs Vellvm answers as LLVM2Lean does, so the
  theorems hold of them, but the shared answer can differ from what LLVM compiles: a proof in
  LLVM2Lean that such a program's run is safe, or that its result or output has a property, can be
  false of the program a processor runs.
- **The differences.** `DIFFERENCES.md` lists 58 entries, each a program or a single operation on
  which the two semantics disagree or one makes no claim, with each side's behaviour proved but for
  the exceptions it names; in 33 Vellvm departs from LLVM's Language Reference, in 3 LLVM2Lean
  does. It lists the differences found so far, and makes no claim to be complete.
