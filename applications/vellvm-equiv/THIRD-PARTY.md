# Third-party material

This folder holds three kinds of file.

- **This repository's own**, under its licence (`../../LICENSE`): `Equiv/` and `Equiv.lean`,
  `EquivHarness.lean`, `harness/gen_interp_copy.py`, `VellvmDriver/` and `VellvmDriver.lean`, the
  root file of each library below (it only imports the library's modules), `.comparator/`,
  `licences.py`, and the program files that `Equiv`'s
  modules read under `data/`, `docs/`, `differences/` and `fixtures/` (programs written for
  this package, and the outputs of the tools it ran on them), apart from the programs listed in
  the first table.
- **Vellvm in Lean**, the 7 libraries `Coinductive/`, `ITree/`, `Corelib/`, `Stdlib/`, `ExtLib/`,
  `Flocq/` and `Vellvm/`: a Lean 4 translation of Vellvm's executable semantics and of the parts
  of the Rocq developments it builds on that the translation needs, made definition by
  definition. Each translated file keeps the licence of its source and says so in a notice at its
  top, with the year of the translation; `licences.py` checks every notice.
- **Vellvm front-end compatibility model**, `harness/vast.py`: a Python
  behavioral-compatibility model of the public Vellvm commit `7f0610c`
  lexer/parser, anonymous-identifier numbering, source-position metadata, and
  AST printer. It is not the Vellvm executable; its source and licence are
  listed in the first table.

| what | source | licence |
|---|---|---|
| `harness/vast.py` | Python behavioral-compatibility model of the public [Vellvm](https://github.com/vellvm/vellvm) commit `7f0610c` lexer/parser, anonymous-identifier numbering, source-position metadata, and AST printer; not the Vellvm executable | MIT, `LICENSES/Vellvm-MIT.md` |
| `third_party/vellvm/tests/**` but the three rows below and `SHA256SUMS`, and the parsed forms of 48 of them under `data/vellvm-ocaml/third_party/vellvm/tests/` | [Vellvm](https://github.com/vellvm/vellvm)'s test programs, commit `7f0610c` | MIT, `LICENSES/Vellvm-MIT.md` |
| `third_party/vellvm/tests/undef/alive2/**` (71 files), and the parsed forms of 2 of them under `data/vellvm-ocaml/third_party/vellvm/tests/undef/alive2/` | Copies of [Alive2](https://github.com/AliveToolkit/alive2)'s `tests/alive-tv/` programs as they stood in 2020, before Alive2 moved them to opaque pointers (3 under other names there), each followed by lines Vellvm appended (an `ASSERT` or `DISABLE` directive, or a comment saying why the test is disabled); they reached this package through Vellvm `7f0610c` | MIT, "Copyright (c) 2018-present The Alive2 Authors", `LICENSES/Alive2-MIT.txt` |
| `third_party/vellvm/tests/clang-bugs/shr-nop.ll` | Cut from LLVM's `llvm/test/Transforms/InstSimplify/shr-nop.ll`; it reached this package through Vellvm `7f0610c` | Apache-2.0 with LLVM exceptions, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `third_party/vellvm/tests/undef/parsing/rust_buildscript.ll` | LLVM IR (disassembled bitcode of a debug build) that rustc 1.65.0-nightly produced for the build script of the `enums` test of [c2rust](https://github.com/immunant/c2rust) (`tests/enums` then, `tests/unit/enums` now), with the instances of the generic and inline functions of Rust's `core`, `std` and `alloc` that it uses; it reached this package through Vellvm `7f0610c` | c2rust: BSD-3-Clause, `LICENSES/c2rust-BSD-3-Clause.txt`; the instances of Rust's library functions: MIT OR Apache-2.0 (`LICENSES/Apache-2.0.txt`) |
| `third_party/llvm2lean/{corpus,bench}/**`; their parsed forms under `data/vellvm-ocaml/third_party/llvm2lean/`, and the parsed forms there of 6 programs of LLVM2Lean's corpus that are not copied (`corpus/stage0/coverage/nofree_fn_free.ll`, `corpus/stage0/fidelity/extcall.ll`, `corpus/stage1/expanded/verify.r0.ll` and `verify.r1.ll`, `corpus/stage1/upstream/verify.ll`, `corpus/stage2/ll/ub_use_after_free.O1.ll`) | LLVM2Lean's corpus and benchmarks at `llvm2lean-v0.4.1` (`../../llvm2lean/`); some are LLVM's test programs | as in `../../llvm2lean/THIRD-PARTY.md`; LLVM's are Apache-2.0 with LLVM exceptions, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `differences/D-0003.ll` | Vellvm's `tests/memory/memcasts.ll`, commit `7f0610c`, byte for byte (as `third_party/vellvm/tests/memory/memcasts.ll`; sha256 `00f72cc4429b71e9638f6a654124d62ac7c423460fd7e42d06ec9944d49a4193`) | MIT, `LICENSES/Vellvm-MIT.md` |
| `differences/D-0019.ll` | Vellvm's `tests/io/puts_test3.ll`, commit `7f0610c`, byte for byte (as `third_party/vellvm/tests/io/puts_test3.ll`; sha256 `b998b2e29f142c72f168c9d53ced037360c807b3d1392da4e0f24af1406a4fe1`) | MIT, `LICENSES/Vellvm-MIT.md` |
| `differences/D-0014.ll` | LLVM's llubi test `byval_null.ll` (`llvm/test/tools/llubi`, `llvmorg-23.1.3`), byte for byte as `../../llvm2lean/corpus/stage1/upstream/byval_null.ll` (sha256 `110e03efe30dee0b2a6f86f3cda6bf0ca6515bb6b5d1db38ac92f6039b7e01ed`) | Apache-2.0 WITH LLVM-exception, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `differences/D-0016.ll` | LLVM's llubi test `load_noundef_ub_poison_padding.ll` (`llvm/test/tools/llubi`, `llvmorg-23.1.3`), byte for byte as `../../llvm2lean/corpus/stage1/upstream/load_noundef_ub_poison_padding.ll` (sha256 `46bcd8662a3bb51ee42f418f80bde4aec3ffe7ac559d4f5a07e78a74b1605006`) | Apache-2.0 WITH LLVM-exception, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `differences/D-0001.ll` | LLVM2Lean's expansion of LLVM's llubi test `loadstore_uaf.ll` (`llvmorg-23.1.3`), byte for byte as `../../llvm2lean/corpus/stage1/expanded/loadstore_uaf.r1.ll` (sha256 `745d34c15799f6aefbb3b65d7a0444bb8459cfe61c8dd472a674c081bdfeb83b`) | Apache-2.0 WITH LLVM-exception, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `differences/D-0024.ll` | LLVM2Lean's expansion of LLVM's llubi test `attribute_dereferenceable_ub_poison.ll` (`llvmorg-23.1.3`), byte for byte as `../../llvm2lean/corpus/stage1/expanded/attribute_dereferenceable_ub_poison.r1.ll` (sha256 `4d0bfb6f133914755fd009e787ce0bd4395fbff5bc671ca6b318da3578bd102d`) | Apache-2.0 WITH LLVM-exception, text in `third_party/llvm2lean/corpus/stage1/LICENSE.TXT` |
| `EquivHarness/Interp.lean` | LLVM2Lean's `Interp.lean` at `llvm2lean-v0.4.1` (`../../llvm2lean/Interp.lean`, or the identical Lake-pinned file) | Apache-2.0, the repository licence in `../../LICENSE` |

The translations, by library:

| source | licence | used in | licence text |
|---|---|---|---|
| [Vellvm](https://github.com/vellvm/vellvm), commit `7f0610c` | MIT | `Vellvm/**` but `Vellvm/Numeric/` | `LICENSES/Vellvm-MIT.md` |
| CompCert files inside Vellvm (`src/rocq/Numeric/{Integers,Floats,Zbits,Rocqlib,Archi,IEEE754_extra}.v`, © INRIA) | LGPL-2.1-or-later (also the INRIA Non-Commercial License); the translation is under LGPL-2.1-or-later | `Vellvm/Numeric/**` | `LICENSES/LGPL-2.1.txt` |
| [Rocq](https://rocq-prover.org) 9.1.1, `Corelib` and `Stdlib` | LGPL-2.1-only | `Corelib/**`, `Stdlib/**` | `LICENSES/LGPL-2.1.txt` |
| [Flocq](https://flocq.gitlabpages.inria.fr/) 4.2 | LGPL-3.0-or-later | `Flocq/**` | `LICENSES/LGPL-3.0.txt`, and `LICENSES/GPL-3.0.txt`, whose terms LGPL-3.0 incorporates |
| [coq-ext-lib](https://github.com/rocq-community/coq-ext-lib) 0.13 | BSD-2-Clause | `ExtLib/**` | `LICENSES/coq-ext-lib-BSD-2-Clause.txt` |
| [InteractionTrees](https://github.com/DeepSpec/InteractionTrees) 5.2.1 (the combinators' definitions and equations) | MIT | `ITree/**` | `LICENSES/InteractionTrees-MIT.txt` |
| [ISTA-PLV/coinductive](https://github.com/ISTA-PLV/coinductive), commit `80c6b70`, vendored and modified (the file's header lists the change) | Apache-2.0 | `Coinductive/CoInd.lean` | `Coinductive/LICENSE` (copied with the library), and the same file as `LICENSES/Apache-2.0.txt` |

The changes common to the translations: Rocq's definitions are written in Lean 4, under the same
names where Lean allows them; definitions that Lean's core library already has are Lean's
(each file's module docstring names them); only the definitions that `Equiv` needs, directly or
through the libraries, are translated. The package builds `vellvm-lean` from these definitions.
For the separate measurement build, see “Executable used for the agreement table” below.

## Recorded Vellvm OCaml data

These are historical Vellvm-only records, not new LLVM2Lean 0.4.1 differential
results. The normalized JSONL.GZ format, recording commands and caps, and
normalization are documented in `evidence/data/README.md`.

| what | source | licence | changes |
|---|---|---|---|
| `evidence/data/vellvm-ocaml.jsonl.gz` | Vellvm OCaml AST, parse and interpreter records for Vellvm `7f0610c` tests and LLVM2Lean corpus/benchmark inputs; recorded with OCaml 4.14.2 and Rocq 9.1.1 | Vellvm tests: MIT, `LICENSES/Vellvm-MIT.md`, except the three rows for `third_party/vellvm/tests/` above (Alive2's programs, `shr-nop.ll`, `rust_buildscript.ll`), which keep the licences given there; LLVM2Lean/LLVM inputs: the corpus/bench row above | Former directory README and the records of programs not in the package omitted; only the normalization below and JSONL/gzip packaging |
| `evidence/data/vellvm-ocaml-neg.jsonl.gz` | Vellvm OCaml AST, parse and interpreter records for LLVM2Lean's negative corpus; recorded with Vellvm `7f0610c`, OCaml 4.14.2 and Rocq 9.1.1 | As in the LLVM2Lean corpus/bench row above; LLVM tests are Apache-2.0 with LLVM exceptions | Only the normalization below and JSONL/gzip packaging |

For both archives, the only content transformations are the four ordered literal
replacements of path names and textual references described in
`evidence/data/README.md`: the LLVM2Lean and FVM source prefixes, then the
negative-data prefix, then the positive-data prefix. Every other byte of each
UTF-8 text file is preserved. `evidence/scripts/ocaml_data.py`,
`evidence/data/README.md`, and `evidence/data/SHA256SUMS` are package-written
checking and documentation files under `../../LICENSE`, as is
`third_party/vellvm/tests/SHA256SUMS`, this package's list of the SHA-256 of each of
Vellvm's test programs it copies.

## Executable used for the agreement table

`evidence/scripts/runtime.py` adds four runtime implementations to temporary copies of
`Coinductive/CoInd.lean` (ISTA-PLV/coinductive `80c6b70`, Apache-2.0) and `ITree/Hetero.lean`
(InteractionTrees 5.2.1, MIT). The licence texts are listed above. These additions by the port's
authors, under the respective files' licences, represent a node by a memoised thunk. They use
`unsafeCast` and are trusted for the measurements only. Neither the temporary sources nor their
build products form part of the libraries used by the proofs. `evidence/reproduce.sh` and
`evidence/scripts/verdicts.py` are original to this package, under `../../LICENSE`.

## Where the licence texts come from

Every file under `LICENSES/` is a byte-for-byte copy of an existing file. None was written by hand.

| file | copied from | sha256 |
|---|---|---|
| `LICENSES/Vellvm-MIT.md` | `LICENSE.md` of [vellvm/vellvm](https://github.com/vellvm/vellvm) at commit `7f0610c` | `fe0d6770de2c22c864e0f0bf7476427ac0cec3a15f3b46ae972c976a3787217b` |
| `LICENSES/Alive2-MIT.txt` | `LICENSE` of [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2/blob/6f298a474626ff2cb92782bf28aff257a49cd1d9/LICENSE) at commit `6f298a474626ff2cb92782bf28aff257a49cd1d9` (git blob `82e50dda93fcfb77e6ba072106019c323d015681`) | `0c50dbce222d0797d82c441f96b249bde0088622203efa72edbbffa5000649b5` |
| `LICENSES/c2rust-BSD-3-Clause.txt` | `LICENSE` of [immunant/c2rust](https://github.com/immunant/c2rust/blob/ebfc4ed609700ff271bcd1d4b5a3d8ffc93ccdca/LICENSE) at commit `ebfc4ed609700ff271bcd1d4b5a3d8ffc93ccdca` (git blob `3b5a6a1ab203c046e6c093e9cc8a417bb8586534`) | `7137e977b27d10b223f98e0693bdbc830584d6cf2dc4e7c3623a5b2dcad05e93` |
| `LICENSES/LGPL-2.1.txt` | `/usr/share/common-licenses/LGPL-2.1` (Ubuntu `base-files` 13ubuntu10.5) | `dc626520dcd53a22f727af3ee42c770e56c97a64fe3adb063799d8ab032fe551` |
| `LICENSES/LGPL-3.0.txt` | `/usr/share/common-licenses/LGPL-3` (Ubuntu `base-files` 13ubuntu10.5) | `e3a994d82e644b03a792a930f574002658412f62407f5fee083f2555c5f23118` |
| `LICENSES/GPL-3.0.txt` | `/usr/share/common-licenses/GPL-3` (Ubuntu `base-files` 13ubuntu10.5) | `3972dc9744f6499f0f9b2dbf76696f2ae7ad8af9b23dde66d6af86c9dfb36986` |
| `LICENSES/InteractionTrees-MIT.txt` | `LICENSE` of [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees/blob/5.2.1/LICENSE) at tag `5.2.1` (commit `7e831491c10e9313b7116d2243b2722373d91dae`) | `b7121724664bd6999881c054ba1cbca9e7c5f17ca7a2a02f86145515814ccc8d` |
| `LICENSES/coq-ext-lib-BSD-2-Clause.txt` | `LICENSE` of [rocq-community/coq-ext-lib](https://github.com/rocq-community/coq-ext-lib/blob/v0.13.0/LICENSE) at tag `v0.13.0` (commit `e844f30d3affa319201132f61259c983487cea55`; byte-identical at v0.13.1 and v0.13.2). Its trailing spaces are kept. | `0b29ddb1e8bcd044cc74aaa8f6de8502f687013ebbc9a7dc788d1c726fb9e5c6` |
| `LICENSES/Apache-2.0.txt` | `LICENSE` of [ISTA-PLV/coinductive](https://github.com/ISTA-PLV/coinductive) at commit `80c6b70` ("Copyright 2025 The coinductive contributors"), as `Coinductive/LICENSE` | `1a59229a9cda9bde8288a87096a4e7bc569cc5741bfb7db5789bc049ebbcf9df` |

## The generated LLVM2Lean interpreter

`EquivHarness/Interp.lean` is a validation-only copy of LLVM2Lean 0.4.1's interpreter root. Its
source SHA-256 is `8dd4e0669cd453df907064677cefad657a582b4442913a26f24d1d0e35446ddb`; the source
pin and hash are also recorded in the generated header. `harness/gen_interp_copy.py` regenerates
it deterministically with `python3 -I harness/gen_interp_copy.py`, using the checkout's path
override or the identical file in Lake's pinned package, without fetching another project.

The generator preserves every source line except these four entry-point/namespace lines and
the citation-namespace qualifications below:

- `namespace LLVM2Lean.Interp` and its matching `end` become `EquivHarness.Interp`;
- the final `open LLVM2Lean.Interp in` becomes `open EquivHarness.Interp in`;
- root `def main` becomes `def EquivHarness.Interp.cliMain`;
- each unqualified LLVM2Lean manual citation marker, written here as `docs` + `:` so this
  provenance file does not itself become a citation, becomes `llvm2lean docs` + `:` (26
  citations and 28 targets in the pinned source). This changes only the citation's package
  qualifier, leaving its chapter, heading, and all other content unchanged.

Thus the copy declares no new constant under `LLVM2Lean`, and no module of `Equiv` imports it.
The citation qualifications make the existing citation gate read LLVM2Lean's manual rather
than looking for a manual of this application; they do not alter executable code.
The copy retains the source's Apache-2.0 licence; the repository licence text is `../../LICENSE`.
The generator and `EquivHarness.lean` are original to this package and under that same licence.

## Longer Vellvm interpreter runs

`evidence/data/vellvm-i-long.jsonl` records the longer `vellvm -i` runs on inputs that reached
its first time limit. Vellvm and its tests are at `7f0610c` (MIT, `LICENSES/Vellvm-MIT.md`);
LLVM2Lean inputs retain the licences listed above. Each record gives the command, time limit,
status and output. Only the LLVM2Lean source prefix in the recorded paths was changed to
`llvm2lean/`. These are recorded observations of the OCaml interpreter, not runs of the Lean port.
