# SV-Benchmarks validation corpus

Recorded `svcomp-check` verdicts for LP64 tasks from `sosy-lab/sv-benchmarks` pinned at commit
`386399a15f904ff08c4a2d61abb06f8440838dfa`.

## Pinned property specifications

At commit `386399a15f904ff08c4a2d61abb06f8440838dfa`:

- `c/properties/unreach-call.prp` (`CHECK( init(main()), LTL(G ! call(reach_error())) )`)
- `c/properties/valid-memsafety.prp` (`valid-free`, `valid-deref`, `valid-memtrack`)
- `c/properties/no-overflow.prp` (`CHECK( init(main()), LTL(G ! overflow) )`)
- `c/properties/termination.prp` (`CHECK( init(main()), LTL(F end) )`)

## Contents

- `verdicts.tsv`: one row per `(task, property)` pair, recording the expected verdict from the
  task's `.yml` file, the single concrete oracle (`seed=<n>` or `env=<n,...>`) and `--fuel` passed
  to `svcomp-check`, and the expected `(status, subproperty)` result.
- `ll/`: LLVM IR compiled from the pinned `sv-benchmarks` C sources with:

  ```sh
  clang --target=x86_64-unknown-linux-gnu -S -emit-llvm -O0 -fno-finite-loops -g0 <source> -o <out>
  ```

  The recorded files were compiled with Apple clang 21.0.0 (`clang-2100.1.1.101`), as each file's
  `llvm.ident` records; another clang records another `llvm.ident`, and may give other IR.

## Checking and regenerating

From `applications/svcomp/`:

- Compare recorded verdicts against `svcomp-check` without searching (also run by `lake test`):

  ```sh
  python3 -I scripts/check_verdicts.py
  ```

- Recompile `validation/ll/*.ll` from a local `sv-benchmarks` checkout at the pinned commit:

  ```sh
  python3 -I scripts/check_verdicts.py --compile /path/to/sv-benchmarks
  ```

## Third-party notices

The LLVM IR files under `ll/` are compiled from C benchmarks in `sosy-lab/sv-benchmarks`
(`386399a15f904ff08c4a2d61abb06f8440838dfa`):

- `linear-inequality-inv-d.ll` (`c/loop-invariants64/linear-inequality-inv-d.c`): Apache-2.0,
  2022 Dirk Beyer, Matthias Dangl, Daniel Dietsch, Matthias Heizmann, Thomas Lemberger, and Michael
  Tautschnig.
- `nondet_struct.ll`, `nondet_enum.ll` (`c/nondet-memory-examples/`): Apache-2.0, 2025 The
  SV-Benchmarks Community.
- `NonTermination1.ll`, `NonTermination3-1.ll`, `NonTermination3-2.ll`, `Madrid.ll`
  (`c/termination-crafted/`): BSD-2-Clause, University of Freiburg.
- `WhileDecr.ll`, `java_Break.ll`, `NO_00.ll` (`c/termination-restricted-15/`): BSD-2-Clause, RWTH
  Aachen University.

See [THIRD-PARTY.md](../THIRD-PARTY.md) for the complete source and licence table, the restated
program in `SvComp/Tests/Termination/LexLoop.lean`, the two modules of
`SvComp/Tests/InitGlobals.lean`, and the provenance and SHA-256 hashes of the
byte-for-byte texts in [LICENSES/](../LICENSES/).
