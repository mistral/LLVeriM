# Third-party material

FVM's code and text are this repository's own, under its licence (`../LICENSE`, Apache-2.0), but
for the material below, which comes from other projects and keeps its licence. Each file that
holds such material credits its source where the material is used. Paths are relative to this
folder, or to the folder of the path before them in the same row or paragraph; licence-file names,
to `LICENSES/`, but `../LICENSE`, the repository's licence.

## Code, models and tests from other projects

| what | source | licence | licence text | changes |
|---|---|---|---|---|
| `FVM/Core/Logic/Floyd.lean`: `iter_partial`; `iter_total` and the fixed-arity lemmas on `Variant.ofMeasure` | [Velvet](https://github.com/verse-lab/velvet), commit `f0519f0`, `forInLoop_partial` (`Velvet/Core/Loop/Gadgets.lean`); [Lean 4](https://github.com/leanprover/lean4) v4.35.0, `src/Std/WP/Triple/SpecLemmas.lean` (`Spec.repeatM`, `Variant.ofMeasure`), Copyright (c) 2025 Lean FRO LLC | Apache-2.0 | `../LICENSE` | The proofs adapted to FVM's iterator and contracts. |
| `FVM/Core/Logic/Admissible.lean`: `PartialWP`'s instances, `admissible_triple`, `admissible_triple_fun` | Velvet, commit `f0519f0`, `Velvet/Core/Partial/Defs.lean` and `Partial/Instances.lean` | Apache-2.0 | `../LICENSE` | Restated over FVM's `PartialWP`, with admissibility under the side condition `divOK`. |
| `FVM/Libraries/IEEEFloat/Arith.lean`, `Round.lean`: each operation's case structure, `round`, `normalize` | Lean 4 v4.35.0, `src/Init/Data/Float/Model/Unpacked/` (`Round.lean`, `Operations/`), Copyright (c) 2026 Lean FRO, LLC | Apache-2.0 | `../LICENSE` | Generalised from rounding to nearest to IEEE 754's five rounding modes, with flags, overflow and tininess. |
| `FVM/Tests/IEEEFloat/MinMax.lean` (namespace `Sail`) and `Riscv.lean` (the interface of RISC-V's floating-point operations) | [sail-riscv](https://github.com/riscv/sail-riscv), commit `a2ad4b5`: `model/extensions/FD/fext_insts.sail`, `zfa_insts.sail`, `model/core/softfloat_interface.sail`; Copyright (c) 2017-2025 the contributors its `LICENCE` names | BSD-2-Clause | `sail-riscv-BSD-2-Clause.txt` | The single-precision `fmin`, `fmax`, `fminm`, `fmaxm` and their helpers transcribed into Lean bit by bit on 32-bit operands, without the register accesses (their NaN-boxing, and Zfinx's integer registers); the interface restated. |
| `FVM/Tests/IEEEFloat/Riscv.lean`: RISC-V's choices (the canonical NaN, the saturated results of conversions, tininess after rounding) | [Berkeley SoftFloat](https://github.com/ucb-bar/berkeley-softfloat-3) release 3e, commit `0a5ad29`: `source/RISCV/specialize.h`, `source/s_roundPackToF32.c`, `source/s_mulAddF32.c`; Copyright 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018 The Regents of the University of California | BSD-3-Clause | `SoftFloat-BSD-3-Clause.txt` | The values and rules restated; none of SoftFloat's code. |
| `FVM/Libraries/Memory/WeakModels/RC11.lean`; `FVM/Libraries/Concurrency/Model/SC.lean` (`axs`, `hb`); `FVM/Validations/Memory/WeakModels/scripts/litmus/cat/rc11-cpp20.cat`; one quoted sentence in `FVM/Validations/Memory/WeakModels/scripts/litmus/dat3m.py`; the events of each access in `FVM/Validations/Memory/WeakModels/scripts/litmus/litmus_c.py` | [Dat3M](https://github.com/hernanponcedeleon/Dat3M), commit `b81ec6c`: `cat/rc11.cat`, `cat/sc.cat`, `dartagnan/.../solving/AssumeSolver.java`, the front end's `VisitorLitmusC.java` and `VisitorC11.java`; Copyright 2019 Hernan Ponce-de-Leon, Florian Furbach, Natalia Gavrilenko | MIT | `Dat3M-MIT.txt` | RC11 and SC restated in FVM's relation language (one event per update; SC with a causal axiom); `rc11-cpp20.cat` is `rc11.cat` with C++20's release sequence (only the definition of `rs` differs) and added comments that carry Dat3M's MIT notice and herdtools7's notice; `litmus_c.py` gives each access the events Dat3M's front end gives it, with its own parser and runner. |
| `FVM/Libraries/Memory/WeakModels/RC11.lean`; `FVM/Validations/Memory/WeakModels/scripts/litmus/cat/rc11-cpp20.cat` | [herdtools7](https://github.com/herd/herdtools7) 7.58, `herd/libdir/rc11.cat` (cat coding by Simon Colin), whose header and definitions Dat3M's `cat/rc11.cat` has, with its relations renamed; Copyright 2013-present Institut National de Recherche en Informatique et en Automatique and the authors (Jade Alglave, Luc Maranget) | CeCILL-B | `CeCILL-B.txt` | As in Dat3M's row; `rc11-cpp20.cat` names both notices. |
| `FVM/Libraries/Memory/WeakModels/Rvwmo.lean`, `Tso.lean` | [herdtools7](https://github.com/herd/herdtools7) 7.58: `herd/libdir/riscv.cat`, `riscv-defs.cat`, `riscv-tso.cat`, `riscv-tso-defs.cat`, `x86tso.cat`; Copyright 2013-present Institut National de Recherche en Informatique et en Automatique and the authors (Jade Alglave, Luc Maranget) | CeCILL-B | `CeCILL-B.txt` | Restated in FVM's relation language; RVWMO and TSO without RVWMO's rule 2, which `Rvwmo.lean` proves redundant for RVWMO (`acyclic_rule2`); for TSO the same argument holds (`rule2_sub`), but no theorem states it. |
| `FVM/Validations/Memory/WeakModels/scripts/mixed/tests/`: four tests, listed in its `NOTICE.md`; their renderings in `FVM/Validations/Memory/WeakModels/MixedSize/Catalogue.lean` | herdtools7, commit `1ae5954`, `catalogue/aarch64-mixed/tests/`; the same notice | CeCILL-B | `CeCILL-B.txt` | The four files unchanged; their Lean renderings written by hand. |
| `FVM/Validations/Memory/WeakModels/LitmusSuite/Dat3M0.lean`–`Dat3M2.lean` | Dat3M, commit `b81ec6c`, `litmus/C11/auto/` and `manual/`, under Dat3M's `litmus/LICENSE` | CeCILL-B | `CeCILL-B.txt` | 134 of the 137 tests translated into Lean by `FVM/Validations/Memory/WeakModels/scripts/litmus/c11_to_lean.py`; 3 skipped, with the reasons in `Dat3M0.lean`. |
| `FVM/Libraries/Concurrency/Model/Lift.lean`: the access lift | herdtools7, commit `1ae5954`, `herd/libdir/aarch64.cat` (`Exp-obs; sca-class?`), Copyright (C) 2016-present, Arm Ltd. | BSD-3-Clause | `herdtools7-aarch64-BSD-3-Clause.txt` | Made generic; the edges inside one access dropped. |
| `FVM/Tests/Memory/WeakModels/RvwmoSupport.lean`, `FVM/Tests/Memory/WeakModels/RvwmoLitmus/`, and the RISC-V shapes of `FVM/Tests/Memory/WeakModels/Tso.lean` | [litmus-tests-riscv](https://github.com/litmus-tests/litmus-tests-riscv), commit `08728ed`, `tests/non-mixed-size/`; Copyright (c) 2017-2019 Shaked Flur, Luc Maranget (Inria) | BSD-2-Clause | `litmus-tests-riscv-BSD-2-Clause.txt` | The shapes rendered as Lean graphs, with their recorded herd and Flat verdicts; the modules' own variants added. |
| `FVM/Validations/Memory/WeakModels/MixedSize/Catalogue.lean`: `rsw1`–`rsw3`; one quoted phrase in `FVM/Validations/Memory/WeakModels/MixedSize.lean` | [The RISC-V Instruction Set Manual](https://github.com/riscv/riscv-isa-manual), commit `3142f66`, `src/unpriv/mm-explanatory.adoc`, the mixed-size `RSW` examples; editors Andrew Waterman and Krste Asanović, RISC-V International; a derivative of earlier versions of Volume I, ©2010-2017 Andrew Waterman, Yunsup Lee, David Patterson, Krste Asanović, and of Volume II, ©2010-2017 Andrew Waterman, Yunsup Lee, Rimas Avižienis, David Patterson, Krste Asanović | CC-BY-4.0 | `riscv-isa-manual-CC-BY-4.0.txt` | The assembly examples rendered as threads over 4-byte words. |

## Facts, data and quotations

These hold no one's code; each is credited where it is used.

- **SHA-256** (`FVM/Libraries/FrontendKit/Sha256.lean`, `FVM/Tests/FrontendKit/Sha256.lean`,
  `scripts/package.sh`): the constants of FIPS 180-4 and messages and digests of NIST's examples,
  works of the U.S. government.
- **splitmix64** (`FVM/Libraries/Concurrency/Pool/Basic.lean`, `seedGolden`, `seedMix`): the
  constants of S. Vigna's `splitmix64.c` (2015), which its author dedicated to the public domain.
- **Test tables** (`FVM/Tests/FrontendKit/Table.lean`): the RISC-V integer registers by ABI name,
  from the RISC-V calling convention, and the chemical elements with their atomic numbers.
- **x86-64 Linux's interface** (`FVM/Libraries/OS/Linux/X86_64.lean`): system-call and error
  numbers, named argument values and the layouts of `stat` and `timespec`, which every program on
  x86-64 Linux uses. They are values, not text, and no text of their sources is copied: musl
  1.2.5's headers (MIT) give the same values but `MAX_CLOCKS`, `CLOCK_AUX` and `MAX_AUX_CLOCKS`,
  which only the kernel's headers for programs define; musl's source gives `MAX_ERRNO`; and the
  manual pages `read(2)` and `write(2)` give `MAX_RW_COUNT`.
- **Quotations**: short phrases of POSIX (IEEE Std 1003.1), of the C and C++ standards' drafts and
  of Rust's documentation, in `FVM/Libraries/SyncObjects/`,
  `FVM/Libraries/Memory/WeakModels/RC11.lean`, `FVM/Tests/SyncObjects/`, the manual's chapter on
  synchronisation objects and its credits, each with its source.

## Models of other software's behaviour

Two libraries and the tests of Wasm's linear memory model what other software does. They hold
none of its code: they are written in FVM's own terms, and cite the lines of the source that each
rule follows.

- **Linux** (`FVM/Libraries/OS/Linux/`): what x86-64 Linux v6.18.66's system calls answer, from
  their documented interface and from readings of the kernel's source at that tag, which the
  manual lists (docs: operating system, "Kernel readings"); a native probe on a running Linux
  6.18.63, near the tag, checked the system-call and error numbers, the record layouts and cases
  of eight of the nine readings (`FVM/Validations/OS/`). The recheck script that checks the
  readings at a new tag holds a hash of each line it looks for, not the line.
- **glibc** (`FVM/Libraries/SyncObjects/`): the mutex kind that follows glibc 2.35's adaptive
  mutex: the fields it uses beside the lock word and its answers, with the lines of glibc's `nptl/`
  that each follows, and its accesses in the order that Ubuntu 22.04's build runs them (`libc6`
  `2.35-0ubuntu3`, amd64). The manual lists its two deviations from glibc (docs: synchronisation
  objects, "Limits").
- **WebAssembly** (`FVM/Tests/Core/Memory/Wasm.lean`, `FVM/Tests/Core/Memory/Wasm/`): the rules
  of Wasm 3.0's linear memory (load, store, grow, fill, copy, page size), restated in FVM's terms
  from the WebAssembly specification ([WebAssembly/spec](https://github.com/WebAssembly/spec),
  commit `e22ec2272bfb`, `specification/wasm-3.0/` and `document/core/`, under the
  [W3C Software and Document License](https://www.w3.org/copyright/software-license/)), whose
  lines each rule cites.

## The repository's own tests and recordings

The C11 litmus tests in `FVM/Validations/Memory/WeakModels/scripts/litmus/tests/` are the
repository's own, of the classic shapes of the literature. Under
`FVM/Validations/Memory/WeakModels/`, the `diy` suites (`LitmusSuite/Diy*.lean`) are generated
here with herdtools7's `diycross7` 7.58 (`scripts/litmus/gen_diy.sh`), and the files under
`scripts/litmus/results/` and `scripts/mixed/herd7.txt` record runs of Dat3M, herd7 and FVM made
here.

## Where the licence texts come from

`CeCILL-B.txt` is Version 1.0 of the licence, the same text as herdtools7's `LICENSE.txt` (after
its notes) and Dat3M's `litmus/LICENSE`. The others are byte-for-byte copies of the upstream file
at the pinned commit, but `herdtools7-aarch64-BSD-3-Clause.txt`, which is lines 17–44 of the
header of `herd/libdir/aarch64.cat` with the comment's leading `*` removed.

| file | copied from | sha256 |
|---|---|---|
| `LICENSES/CeCILL-B.txt` | `litmus/LICENSE` of Dat3M at commit `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8` | `733d2ce442237034fd3db55bc7d952303272531c5591d91db3ad8c5381423b93` |
| `LICENSES/Dat3M-MIT.txt` | `LICENCE` of Dat3M at commit `b81ec6c55503e824bb0ddc4ebac6c6f0a63d56d8` | `f0a8e82a708ee8d2caa5a29fccb602029896827e23093c8a1a00529c6e64dbac` |
| `LICENSES/herdtools7-aarch64-BSD-3-Clause.txt` | `herd/libdir/aarch64.cat` of herdtools7 at commit `1ae595498c7af7d9d2f00e29aea328b36663104c`, lines 17–44 | `67d8892abf2bf35f05f171911c3254596f09d738a159690aa7713adfa353a393` |
| `LICENSES/litmus-tests-riscv-BSD-2-Clause.txt` | `LICENCE` of litmus-tests-riscv at commit `08728edcd99c7e1819d2d4c6789df6d5299ccb69` | `bd7ed1d2595b37ee844b95942f3d573b070aa5b74dc755c54f62333bbc309936` |
| `LICENSES/riscv-isa-manual-CC-BY-4.0.txt` | `LICENSE` of The RISC-V Instruction Set Manual at commit `3142f66fd71c7ea0326b3687072318aedab587f8` | `380a72cc58f5771de8cd849b928ceef1c48c737bf51d71ddbe063db141d93ef5` |
| `LICENSES/sail-riscv-BSD-2-Clause.txt` | `LICENCE` of sail-riscv at commit `a2ad4b5663c487de12260e9bc9e1bbbc5fcd4eb7` | `14cfdf5bfb57ba19f57f31c4a79b3712ede0fda06b1674cb40dec393f8694185` |
| `LICENSES/SoftFloat-BSD-3-Clause.txt` | `COPYING.txt` of Berkeley SoftFloat at commit `0a5ad290c6b287f6605bb99a35ad0842c1e61aa5` | `145ea96b4a4a04a1a7738d2a2bf9e830f861971e69606187b018d9e8fc0b95c7` |

The Apache-2.0 material's licence is the repository's `LICENSE`.
