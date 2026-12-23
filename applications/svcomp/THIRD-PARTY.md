# Third-party material

The ten files under `validation/ll/` are LLVM IR generated from C programs in
[sv-benchmarks](https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks), pinned at commit
`386399a15f904ff08c4a2d61abb06f8440838dfa`, and two test modules and one test program come from
programs of the same collection. The first ten item names below are relative to `validation/ll/`;
licence-file names are relative to `LICENSES/`.

| item | source path at the pinned commit | licence | licence file | changes |
|---|---|---|---|---|
| `linear-inequality-inv-d.ll` | `c/loop-invariants64/linear-inequality-inv-d.c` | Apache-2.0, 2022 Dirk Beyer, Matthias Dangl, Daniel Dietsch, Matthias Heizmann, Thomas Lemberger, and Michael Tautschnig | `Apache-2.0.txt` | Compiled to LLVM IR with clang. |
| `nondet_enum.ll` | `c/nondet-memory-examples/nondet_enum.c` | Apache-2.0, 2025 The SV-Benchmarks Community | `Apache-2.0.txt` | Compiled to LLVM IR with clang. |
| `nondet_struct.ll` | `c/nondet-memory-examples/nondet_struct.c` | Apache-2.0, 2025 The SV-Benchmarks Community | `Apache-2.0.txt` | Compiled to LLVM IR with clang. |
| `NonTermination1.ll` | `c/termination-crafted/NonTermination1.c` | BSD-2-Clause, Copyright (c) 2013 University of Freiburg | `termination-crafted-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `NonTermination3-1.ll` | `c/termination-crafted/NonTermination3-1.c` | BSD-2-Clause, Copyright (c) 2013 University of Freiburg | `termination-crafted-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `NonTermination3-2.ll` | `c/termination-crafted/NonTermination3-2.c` | BSD-2-Clause, Copyright (c) 2013 University of Freiburg | `termination-crafted-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `Madrid.ll` | `c/termination-crafted/Madrid.c` | BSD-2-Clause, Copyright (c) 2013 University of Freiburg | `termination-crafted-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `WhileDecr.ll` | `c/termination-restricted-15/WhileDecr.c` | BSD-2-Clause, Copyright (c) 2015 RWTH Aachen University | `termination-restricted-15-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `java_Break.ll` | `c/termination-restricted-15/java_Break.c` | BSD-2-Clause, Copyright (c) 2015 RWTH Aachen University | `termination-restricted-15-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `NO_00.ll` | `c/termination-restricted-15/NO_00.c` | BSD-2-Clause, Copyright (c) 2015 RWTH Aachen University | `termination-restricted-15-BSD-2-Clause.txt` | Compiled to LLVM IR with clang. |
| `SvComp/Tests/InitGlobals.lean` (`strGlobalsMod`) | `c/firmware-common-simple/enum_int_cast.c` | Apache-2.0, 2026 The SV-Benchmarks Community | `Apache-2.0.txt` | Compiled to LLVM IR with clang and reduced; the file-name string is replaced by an 84-byte path of the test's own. |
| `SvComp/Tests/InitGlobals.lean` (`memcpyGlobalMod`) | `c/firmware-common-simple/union_array.c` | Apache-2.0, 2026 The SV-Benchmarks Community | `Apache-2.0.txt` | Compiled to LLVM IR with clang and reduced. |
| `SvComp/Tests/Termination/LexLoop.lean` (`lexMod`) | `c/termination-crafted/Nyala-2lex-2.c` | BSD-2-Clause, Copyright (c) 2013 University of Freiburg | `termination-crafted-BSD-2-Clause.txt` | Restated in SSA form as `lexMod`. |

The clang command, its flags and the compiler's version are recorded in `validation/README.md`.
The copyright notices in the table are the upstream ones, which this package does not hold: for the
Apache-2.0 rows, each source file's `SPDX-FileCopyrightText` line; for the BSD-2-Clause rows, whose
source files carry no copyright notice, the first line of the folder's `LICENSE.txt`. The two
BSD-2-Clause licence files are distinct upstream texts and retain their own notices.

## Where the licence texts come from

Every file under `LICENSES/` is a byte-for-byte copy of the upstream file at the pinned commit.
The URLs below use the full commit hash. Fetching the same paths with the short hash
`386399a15f9` produced identical bytes. The upstream root `LICENSE.Apache-2.0.txt` is a symlink
to `LICENSES/Apache-2.0.txt`; the target is copied here.

| file | copied from | sha256 |
|---|---|---|
| `LICENSES/Apache-2.0.txt` | [`LICENSES/Apache-2.0.txt`][apache-source] | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `LICENSES/termination-crafted-BSD-2-Clause.txt` | [`c/termination-crafted/LICENSE.txt`][crafted-source] | `5868ead182bb7e65f05e73002272f60bd7f2c00a7e9bb6b81ba8910f9af7fd96` |
| `LICENSES/termination-restricted-15-BSD-2-Clause.txt` | [`c/termination-restricted-15/LICENSE.txt`][restricted-source] | `d0d22559395ea8c09501d7c28b57e88f940166f436a379fbd19a7128e1c3a378` |

[apache-source]: https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks/-/raw/386399a15f904ff08c4a2d61abb06f8440838dfa/LICENSES/Apache-2.0.txt
[crafted-source]: https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks/-/raw/386399a15f904ff08c4a2d61abb06f8440838dfa/c/termination-crafted/LICENSE.txt
[restricted-source]: https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks/-/raw/386399a15f904ff08c4a2d61abb06f8440838dfa/c/termination-restricted-15/LICENSE.txt
