# vellvm-equiv

This package proves that two Lean 4 semantics of LLVM IR give the same observable behaviour on the
programs of the fragments F0 to F6, under the premises and at the oracles that each theorem states
(`CLAIMS.md`), and states each disagreement found so far as a theorem. The two
semantics are LLVM2Lean, built on FVM (`../../llvm2lean/`, `../../fvm/`), and Vellvm in Lean, a
translation of [Vellvm](https://github.com/vellvm/vellvm)'s executable semantics from Rocq, made
definition by definition. `CLAIMS.md` says what is proved, under which premises, and what it does
not say; `DIFFERENCES.md` lists the disagreements.

## What is proved

The theorems are in the `Equiv` library. A *fragment* is a set of LLVM IR programs, defined in
`Equiv/` by the instructions and types it allows. The fragments F0 to F6 are cumulative, from
integers and control flow in one function (F0) to programs that observe addresses (F6), and F0fr
to F6fr also allow `freeze`; `CLAIMS.md` ("The fragments") says what each adds and what every
fragment leaves out. A *headline* says that on a fragment's programs, under its premises, the two
runs agree: the same output, and ends that match (related return values, or both undefined
behaviour, both out of memory, both stack overflow, both trap, or the same exit code), or both
diverge with the same output. A run that leaves the semantics' scope agrees with nothing.

LLVM2Lean's run reads its nondeterministic choices, such as allocation addresses and library
results, from an *oracle* (FVM's `Orc`), and is deterministic once the oracle is fixed. Depending on
the theorem the agreement holds at every oracle, at every oracle under which the library calls the
run makes succeed (`LibOk'`, for `equiv_F4'`), at every `LibOk` oracle (one that answers no
internal choice with 1 and every environment question with 0, so that library calls such as `malloc`
succeed), at `Orc.zero`, at some oracle, or (F6) at an oracle built from Vellvm's run: `oracleOf6`,
or `oracleOf6AA`, which places some `malloc` blocks elsewhere (`equiv_F6F_aa`).

The premises (`CorrP`, `FileOk`/`ArgcFileOk`, the run hypotheses `RunHypF3`…`RunHypF6`,
`scalarParamsD`) are stated in each theorem; `CLAIMS.md` summarizes them by family, and
`.comparator/Challenge.lean` states each theorem in full.

- **Whole programs, fragments F0 to F5:** `Equiv.Whole.equiv_F0` to `equiv_F5`, with
  `equiv_F4_E2` (at `Orc.zero`) and `equiv_F4_E3` (at some oracle), and the variants that also
  allow `freeze`, `equiv_F0fr`, `equiv_F1fr`, `RelF2fr.equiv_F2fr`, `RelF3fr.equiv_F3fr` and
  `RelF4fr.equiv_F4fr`.
- **F6, the largest fragment** (F5 with observed addresses: `ptrtoint`, pointer `icmp` and
  `inttoptr`; F6a is F6 without `inttoptr`): `HeadlineF6.equiv_F6a`,
  `HeadlineF6.equiv_F6a_noPtrGlob`, `GlueF6FullParts.equiv_F6F`, `GlueF6AALeaves.equiv_F6F_aa` and
  `ArgvStrEq.equiv_F6F_noArgc`.
- **The start of a run:** the headlines start `main` as `Equiv`'s `startL` does.
  `StartLinkPieces.startLink` proves that, for an F4 program under `equiv_F4`'s premises with
  `StartFileOk` in place of `FileOk`, plus `NoWrapGep`, `reservedGD`, `noReservedDefs` and
  `noLibcSingleDef`, LLVM2Lean's linked run (`Start.link`) at every `LibOk` oracle is observed as
  that start at some `LibOk` oracle.
  `StartLinkE1Ok.e1okLinked` uses it to carry `equiv_F4`, at every `LibOk` oracle, to the linked
  run. Only that form is carried; the forms at `Orc.zero` and at some oracle (`equiv_F4_E2`,
  `equiv_F4_E3`), F5, F6 and the per-call theorems stay over `startL`.
- **F4 refinements:** the exact library premise (`LibOkExactF4Closed.equiv_F4'`); the
  every-`LibOk`-oracle form with the clauses of `RunHypF4` under which LLVM2Lean's run is undefined
  replaced by the absence of undefined behaviour in that run, and the other clauses kept
  (`PrefixLockClose.equiv_F4_of_ubfree`; also a form with weaker kept premises, a form from that
  absence and no out of memory at `Orc.zero` with no `getelementptr` that has `nusw` or `nuw` but
  not `inbounds`, and one from a verification condition); whole programs with aggregate parameters
  (`F3AggParams.equiv_F4_aggp` and three siblings); and the per-call theorems (`FnF4.equiv_F4_call`
  and the others of `FnLower`, `FnF4` and its glue modules) with their supporting lemmas.
  `headlines.txt` names them all.

`headlines.txt` lists 63 theorems by full name: the whole-program and per-call headlines, some of
their supporting lemmas, 2 checks that a mutated statement is rejected, and the 2 start-link
theorems. Each depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`, or on
fewer of them, and FVM's axiom gate checks every module of the package to the same standard
("Building and checking").

The disagreements are the entries D-NNNN of `DIFFERENCES.md`, proved mostly in `Equiv/Differences/`
and `Equiv/Sim/Examples/`; each entry's "Proved" line names its modules. An entry is a program, or a
single operation, on which the two semantics' observations differ (classed by which side departs
from LLVM's Language Reference at llvm-project commit `c46feed`, the version LLVM2Lean pins, or both
allowed), or on which one side makes no claim (class `scope`) or the front ends differ. Each side's
behaviour is proved in the kernel, but for the exceptions `DIFFERENCES.md` names. A difference is a
fact about the two semantics, not an error in either.

## The Vellvm libraries

`Coinductive/`, `ITree/`, `Corelib/`, `Stdlib/`, `ExtLib/`, `Flocq/` and `Vellvm/`, each with its
root file, are Vellvm in Lean: Vellvm's executable semantics, at Vellvm commit `7f0610c`, and the
parts of the Rocq developments it builds on (Rocq's `Corelib` and `Stdlib`, Flocq, coq-ext-lib,
InteractionTrees) that `Equiv` needs, translated definition by definition, over a vendored
coinductive library. `VellvmDriver/` reads Vellvm's parsed programs into Lean and runs the Lean
interpreter. They are libraries of this package, so that FVM's layer and axiom gates check every
module that a theorem here depends on.

Each translated file keeps the licence of its source, and a notice at its top says which
(`THIRD-PARTY.md`). `python3 -I licences.py` checks that every notice is there and names its
library's licence, and that every licence text `THIRD-PARTY.md` names is in `LICENSES/` with its
recorded sha256. It exits 1 if a check fails, so the folder cannot ship without a notice or a
licence text.

The libraries have `autoImplicit` and `relaxedAutoImplicit` off, as the package, but for
`Coinductive`, vendored code written with Lean's defaults:

```toml
[[lean_lib]]
name = "Coinductive"
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
```

The interpreter `vellvm-lean` runs the interaction tree from its definitions. Each unfold can
rebuild approximations from the root, so long runs can be slow. To try it after `lake build`, run
`bench/smoke.sh` from this folder. It passes the source of `ret1.ll` and its recorded Vellvm
syntax tree to the interpreter, which prints `Program terminated with: i32 1`.

The corpus comparison uses a **separate build**. Given a path `DIR` that does not exist,
`sh evidence/reproduce.sh --rerun DIR` uses [runtime.py](evidence/scripts/runtime.py) to build
a temporary copy. Its compiled implementations of `CoInd.fold`, `CoInd.unfold`,
`cofix` and `corecU` use `unsafeCast` to represent each node by a memoised thunk. We trust those
implementations for the measurements, not for the proofs. The axiom gate lists `@[implemented_by]`
as trusted compiled code; it would reject these implementations because `unsafeCast` depends on
`lcProof`. Neither the temporary sources nor their build products enter the proof libraries.

## Pins

| package | requirement |
|---|---|
| FVM | `https://github.com/mistral/LLVeriM.git`, `subDir = "fvm"`, `rev = "fvm-v0.6.0"` |
| LLVM2Lean | the same URL, `subDir = "llvm2lean"`, `rev = "llvm2lean-v0.4.1"` (version 0.4.1) |
| Lean | `lean-toolchain`, FVM's at `fvm-v0.6.0`: `leanprover/lean4:v4.35.0` |

LLVM2Lean is required at its release `llvm2lean-v0.4.1`, so that a later commit of LLVM2Lean cannot
change the definitions the proofs use; `lake-manifest.json` records the commits. LLVM2Lean itself
requires FVM at `fvm-v0.6.0`, the same URL and folder as this package's requirement, so Lake
resolves FVM once, to the release that both name. `lake comparator` accepts the 51 main theorems
against these pins ("Checking the main theorems").

**Moving to a newer LLVM2Lean or FVM is a repair of the proofs**, because a release may change the
definitions the proofs use: the package is built against the new `../../fvm` and
`../../llvm2lean` by path (`.lake/package-overrides.json`, below), the proofs are repaired, and the
requirements are then pinned again to the new tags.

## Building and checking

From this folder, with the toolchain of `lean-toolchain`:

```sh
lake build
python3 -I .lake/packages/fvm/fvm/scripts/layers.py --language layers.toml
sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .
python3 -I licences.py
```

`lake build` builds FVM, LLVM2Lean's library, the Vellvm libraries, `VellvmDriver`, `vellvm-lean`,
`Equiv` and `EquivHarness`. The layer gate checks that every module imports only the packages and
FVM libraries that `layers.toml` allows. The axiom gate first rejects proof escapes in the text,
such as `native_decide`, `bv_decide` and `debug.skipKernelTC`, then checks every module again in the
kernel and fails on any axiom beyond the three standard ones. The maintainers' CI runs these checks
before each release; `ci.toml` gives it the runner and the time they need.

To build against a local tree of the repository instead of the Git requirements, write
`.lake/package-overrides.json` with path entries for `fvm` and `llvm2lean`, as FVM's CONTRIBUTING
says ("Language packages"); the committed `lakefile.toml` stays as it is.

## Checking the main theorems

`lake comparator` checks the package's main theorems against statements that a reader can check
without reading the proofs. `.comparator/Challenge.lean` states 51 theorems, `Equiv.Main.equiv_F0`
to `Equiv.Main.e1okLinked`, each in full and proved by `sorry`. `.comparator/Solution.lean` is the
same text with each `sorry` replaced by the theorem of `Equiv` that the statement's docstring names.

The 51 are grouped by fragment or family: F0 to F5 and the fragments with `freeze`, F6, F4 under
fewer run hypotheses, aggregate parameters, one call of a function, and the start link. Each
statement is the type of its `Equiv` theorem with every `*_stmt` definition unfolded into the
binders, so that it can be read in one place.

49 of them are proved by theorems of `headlines.txt`. `equiv_F4_of_vc` is among them: it states the
body of `UBFreeVC.equiv_F4_of_vc_stmt` and is proved from `equiv_F4_of_vc_of_ubfree`. The other 2,
`vcgen_sound` and `vcgen_complete`, are not in `headlines.txt`.

The 14 theorems of `headlines.txt` that the challenge leaves out are:

- 7 supporting lemmas and instances of a per-call theorem;
- the 2 checks that a mutated statement is rejected;
- the 5 intentional statement duplicates, whose statements already have comparator entries:
  - `FnF4Glue.equiv_F4_call` has the same statement as `FnF4.equiv_F4_call`, and
    `FnF4Glue.equiv_F4_call_mem` as `FnF4.equiv_F4_call_mem`;
  - `FnF4PtrGlue.equiv_F4_call_ptr` has the same statement as `FnF4.equiv_F4_call_ptr`, and
    `FnF4PtrGlue.equiv_F4_call_ptr_mem` as `FnF4.equiv_F4_call_ptr_mem`;
  - `UBFreePrefixLockF4EIo.equiv_F4_of_ubfree` has the same statement as
    `PrefixLockClose.equiv_F4_of_ubfree`.

`comparator.json` names the two modules, the 51 theorems and the permitted axioms, `propext`,
`Quot.sound` and `Classical.choice`. From this folder, with `bwrap` installed:

```sh
lake comparator
```

`lake comparator` builds `Challenge` and `Solution`, then, in a `bwrap` sandbox, exports both and
accepts only if:

- each of the 51 names has in `Solution` the same statement as in `Challenge`, compared as a Lean
  expression, not up to definitional equality, with the same definitions under it;
- each proof uses no axiom beyond the three permitted ones;
- Lean's kernel accepts the solution.

The maintainers' CI runs `lake comparator` on this folder before each release, on the runner of
`ci.toml`, with `--inadvisably-no-sandbox`, as that runner refuses the mount namespace that `bwrap`
needs. The three checks above still decide the verdict; what the sandbox adds is that the code of
the build cannot reach the judge, and the check of language packages already builds this folder's
code without one. On a machine that allows `bwrap`, run it without the option to keep the
sandbox.

The *trusted base* is what a reader of `Challenge.lean` has to trust: the definitions the 51
statements use, closed under the definitions they unfold to. The counts below were measured before
this release, at an earlier commit, for the first 44 of the 51 statements, and have not been
measured again since: not after the other 7 were added, and not at this release. The 44's
statements read as they did then, but the definitions under them were not measured again. The 7
that the counts leave out are `equiv_F4_E2`, `equiv_F4_E3`, `equiv_F6a_noPtrGlob`, `prefixLock`,
`aggp_premises_of_agg`, `runHypF4_eq_at` and `runHypF4Call_quiet`; with them `Challenge` imports 3
more modules of `Equiv`, 10 in all. For those 44, `Challenge` imported 7 modules of `Equiv`, whose
import closure also held proofs, but whose statements reached none of them. The closure of their
constants, in that environment, was 15,345 constants in 454 modules:

- Lean (`Init`, `Std`), FVM, LLVM2Lean, and the Vellvm libraries, which the statements are written
  in;
- 1,661 constants of 103 modules of `Equiv`: the definitions of the fragments, of the
  correspondence `CorrP`, of the two runs and their observations, and of the run hypotheses.

In that closure, the `Equiv` part held definitions, inductive types and the proofs that
definitions carry, and no theorem, `opaque`, `@[extern]` or `@[implemented_by]` constant. The
closure stopped at a theorem's statement: a theorem that a definition used, from the other parts,
was trusted for what it stated, and its proof was not part of the trusted base.

The other parts also held such constants. Their theorems, 107 outside `Equiv`, were trusted for
what they stated. Their `@[extern]` and `@[implemented_by]` constants changed only compiled code:
the kernel used their definitions. Of the 11 `opaque` constants, 8 were in `Init` and 3 in
LLVM2Lean: the derived `Repr Ty`, `Repr Const` and the `BEq` of the raw `Ty`. Those 44 statements
reached these 3 only through error messages (`startL`, `Module.check`) and through a comparison
with an `.enum` attribute in `declFix`, so the meaning of no old statement depended on them.

## Terms used in the comments

- **Rule 6**: the rule the proofs were written under, that a statement have an instance, a program
  on which its premises are discharged, and a mutation, a changed program or premise on which its
  conclusion is shown to fail, so that it is not vacuous. A comment's "rule 6" names such an
  instance or mutation. No check enforces the rule, and this release does not claim that every
  statement meets it; `CLAIMS.md`, "Proved instances", lists some instances and mutations.
- **std-3**: depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Tap**: in the differential runs that test the theorems, a check that reads one premise (a
  fragment clause or a run hypothesis) on a run; a premise "as the tap reads it" is that check's
  reading.

## Differential evidence

`evidence/` holds the runs of both semantics on the same 2,998 programs, and the comparison of
Vellvm in Lean with Vellvm's own OCaml interpreter; `evidence/README.md` says what each file holds,
gives the counts and says how to check them. The runs use `harness/`, which holds the list of
programs (`harness/corpus.txt`) and the runner (`harness/run_cli.py`). The runner calls this
package's interpreter `vellvm-lean` and LLVM2Lean's own executable `llvm2lean-run`
(`harness/run_cli.py:29`), so the table's LLVM2Lean column comes from `llvm2lean-run` 0.4.1, at its
own configuration: a 4 MiB cap on bulk operations and the 256 MiB heap cap the runner passes
(`--max-mem`), where the theorems run LLVM2Lean at the reference configuration `{}`
(`CLAIMS.md`, "What is compared").
`EquivHarness/Interp.lean` is a copy of LLVM2Lean 0.4.1's interpreter that
`harness/gen_interp_copy.py` generates (and can check, with `--check`); it renames the copy's
namespace and root `main` so that Lean code can import it beside LLVM2Lean, but the runs do not
use it and only `EquivHarness.lean` imports it. The programs are LLVM2Lean's corpus and
benchmarks, read from LLVM2Lean's own folder, and Vellvm's 542 test programs under
`third_party/vellvm/tests/`.

## Data files

Some modules read a program while they elaborate, with `ll_file%`, `ll_raw%`, `#ll_refused`,
`vellvm_prog%` and `vellvm_ast%`, so the files they read are part of the build. Their paths are
relative to this folder:

- `data/`, `docs/`, `differences/` and `fixtures/`: LLVM IR programs written for this
  package, and Vellvm's parsed form of them and of the programs below.
- `third_party/vellvm/tests/`: Vellvm's test programs, at Vellvm commit `7f0610c`, and
  `SHA256SUMS`, this package's list of their SHA-256.
- `third_party/llvm2lean/`: 63 programs of LLVM2Lean's own corpus and benchmarks at
  `llvm2lean-v0.4.1`, and LLVM's licence text `corpus/stage1/LICENSE.TXT`. They are copied
  because a Git requirement puts LLVM2Lean under `.lake/packages/`, where a path relative to this
  folder cannot reach it. Each copy is byte-identical to its blob at `llvm2lean-v0.4.1`.

The comments also name programs that are not files here: test programs written while the proofs
were developed, cited by their file names then (`dfree.ll`, `data/runhyp/puts_defined.ll`), and
recordings of Vellvm's runs of them (`NAME.vellvm-i.json`). They are not part of this release. A
module that runs such a program holds its text (`ll_text%`) or reads Vellvm's parse of it
(`NAME.ll.v.ast`), and a comment that cites a recording states the result it records.

The LLVM2Lean files are, by folder of `llvm2lean/`:

- `bench/cases/f5/ll/`: `isqrt_newton_osc.{O0,O1,O2,O2nv}.ll`, `spin_c_cond.O0.ll`,
  `spin_cpp_nt.O0.ll`;
- `corpus/stage0/coverage/`: `bulk_cap_oob.ll`, `deref_ret_poison.ll`, `flags_poison.ll`,
  `select_vec.ll`;
- `corpus/stage0/fidelity/`: `divzero.ll`, `exitcall.ll`, `flags23.ll`, `fnan.ll`, `freeze.ll`,
  `freezepoison.ll`, `gepinb.ll`, `i2p.ll`, `mainargs.ll`, `noundef_site.ll`, `noundefarg.ll`,
  `phi2.ll`, `poison_br.ll`, `poison_ret.ll`, `printf.ll`, `ptr_agg_int.ll`, `ptraddr.ll`,
  `putscall.ll`, `recurse.ll`, `ret.ll`, `ret1.ll`, `returns_twice_call.ll`,
  `returns_twice_decl.ll`, `sdivmin.ll`, `selpoison.ll`, `shiftover.ll`, `udivpoison.ll`,
  `undef.ll`, `unreach.ll`, `useafterfree.ll`, `wrap_poison.ll`;
- `corpus/stage0/provenance/`: `prv_constexpr_global_init.ll`, `prv_gep_inbounds_oob.ll`,
  `prv_gep_inbounds_sole.ll`, `prv_memintrin.ll`, `prv_misaligned.ll`, `prv_oob_inside.ll`,
  `prv_roundtrip_offset.ll`, `prv_slice_ops.ll`, `prv_tagged.ll`, `prv_transitive.ll`,
  `prv_two_contrib.ll`;
- `corpus/stage1/expanded/`: `lib_double_free.ll`, `loadstore_misaligned.r0.ll`, `main.ll`,
  `main2.ll`, `poison.ll`;
- `corpus/stage1/upstream/`: `alloca_poison_count.ll`, `int_arith.ll`, `main.ll`, `main2.ll`,
  `poison.ll`, `struct.ll`.

## Licences

`Equiv/`, `VellvmDriver/`, the libraries' root files, `.comparator/`, `licences.py` and the
program files written for this package are under the repository's licence (`../../LICENSE`).
`THIRD-PARTY.md` gives the source and licence of every part of the folder that comes from another
project, and `LICENSES/` holds the licence texts it names. The differential evidence's own files,
`EquivHarness.lean`, `bench/`, the scripts and texts of `evidence/`, and `harness/` but
`harness/vast.py`, are under the repository's licence too. The Vellvm libraries translate Rocq
developments definition by definition, so each translated file keeps its source's licence: MIT for
Vellvm and InteractionTrees, LGPL-2.1 for Rocq's libraries and CompCert's numeric files, LGPL-3.0
for Flocq, BSD-2-Clause for coq-ext-lib and Apache-2.0 for the vendored coinductive library.
