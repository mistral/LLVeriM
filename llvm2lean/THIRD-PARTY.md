# Third-party material

LLVM2Lean's code and text are this repository's own, under its licence (`../LICENSE`, Apache-2.0),
but for the material below, which comes from other projects and keeps its licence. Each file that
holds such material credits its source where the material is used. Paths are relative to this
folder; licence-file names, to `LICENSES/`.

## LLVM Project

Licence: Apache License v2.0 with LLVM Exceptions; text in `corpus/stage1/LICENSE.TXT` (the same
file is in `corpus/neg/llvm/` and `corpus/llvm-readings/`).

- `corpus/stage1/`: LLVM's tests of llubi (`llvm/test/tools/llubi`, `llvmorg-23.1.3`) and files
  derived from them (`corpus/stage1/README.md`).
- `corpus/stage0/provenance/llubi_*.ll`: modified copies of 15 of those tests: the data layout and
  target triple are x86-64 Linux's, the tests' `RUN:` and `CHECK:` lines are dropped, and
  `llubi_ptrtoaddr.ll` drops the address-space part. Each file's first lines name the test and what
  changed.
- `corpus/neg/llvm/`: LLVM's Verifier tests (`llvm/test/Verifier`, `llvmorg-23.1.6`) and inputs
  derived from them (`corpus/neg/llvm/README.md`).
- `corpus/neg/cases/`: negative cases written here; three are reduced from Verifier tests, which
  each names (`define-intrinsic.ll`, `gep-vector-i1.ll`, `phi-same-pred-different-values.ll`), and
  every case's `CHECK:` line quotes LLVM's message, as does the `error` column of
  `corpus/neg/manifest.tsv`.
- `corpus/llvm-readings/`: inputs written here, with the outputs of LLVM's `opt`, Clang's code
  generator and llubi (`corpus/llvm-readings/README.md`).
- `LLVM2Lean/Tests/IR/Sem/Pairs/licm_write_unread.ok.ll`, `LLVM2Lean/Tests/IR/Sem/Pairs/licm_write_unread_src.ok.ll`
  and `licmPromote` in `LLVM2Lean/Tests/IR/Sem/BasedOn.lean`: adapted from
  `llvm/test/Transforms/LICM/scalar-promote.ll`; `corpus/stage0/fidelity/memwrite_unread.ll` is
  written in the shape LICM gives that file's test
  `test_hoistable_existing_load_sinkable_store_writeonly`.
- `scripts/libc-names/tli.tsv` and the generated `LLVM2Lean/IR/Syntax/StdLib/Tli.lean`: the function
  names and prototypes of `llvm/include/llvm/Analysis/TargetLibraryInfo.td` at llvm-project
  `c46feed91da4`.
- LLVM's verifier and parser messages, quoted with the rules that LLVM2Lean checks (`(LLVM: …)`), in
  `LLVM2Lean/Frontend/Elab/` (`Verify.lean`, `Func.lean`, `Attrs.lean`, `Consts.lean`,
  `Intrinsics.lean`, `Module.lean`), `LLVM2Lean/IR/Syntax/Wf.lean` and
  `LLVM2Lean/Frontend/Parser/Basic.lean`: `llvm/lib/IR/Verifier.cpp` and
  `llvm/lib/AsmParser/LLParser.cpp` at `llvmorg-23.1.3` and `llvmorg-23.1.6`; llubi's messages in
  `scripts/difftest/testdata/oracle-*.jsonl`; and short comments of LLVM's sources
  (`DataLayout.cpp`, `Value.cpp`) quoted in `LLVM2Lean/IR/Memory/DataLayout.lean`,
  `LLVM2Lean/IR/Sem/Run.lean` and `LLVM2Lean/Tests/IR/Sem/Pairs/global_align.ub.ll`.
- Short quotations from the LLVM Language Reference Manual (llvm-project `c46feed91da4`) in code
  comments, test and corpus files and the manual (`docs/`), and its section titles in
  `scripts/coverage/headings.tsv`.

## Code from other projects

| what | source | licence | licence text | changes |
|---|---|---|---|---|
| TinyGo's x86-64 templates: the `setjmp` rows and TinyGo's spellings of the system-call row in `LLVM2Lean/Frontend/Elab/Asm.lean`; `corpus/tinygo/` (`tinygo_longjmp.s`, `tinygo_longjmp_rbp.s` and the four `.ll` twins); `corpus/syscall/sys_write.ll`, `sys_write_mem.ll`, `sys_getpid.ll`, `sys_exit_group.ll`; the templates in `LLVM2Lean/Tests/Frontend/Asm.lean`, `LLVM2Lean/Tests/CaseStudies/OwnTests/RawHello.lean` and `LLVM2Lean/Tests/IR/Own/SysRaw.lean` | [TinyGo](https://github.com/tinygo-org/tinygo) v0.45.0 (commit `7674ae7`) and the release before it (not pinned): `compiler/defer.go` (the `setjmp` template and its constraints), `compiler/syscall.go` (the system-call templates), `src/runtime/asm_amd64.S` (`tinygo_longjmp`); Copyright (c) 2018-2026 The TinyGo Authors; Copyright 2009 The Go Authors | BSD-3-Clause | `TinyGo-BSD-3-Clause.txt` | The templates and constraint strings as TinyGo emits them; the IR around them written here in the shapes TinyGo's back end gives; `tinygo_longjmp` written from TinyGo's; `sys_write_mem.ll` and `RawHello.lean` add a `~{memory}` clobber TinyGo's template lacks. |
| musl's system-call constraints: `corpus/syscall/sys_musl.ll`, musl's spellings in `LLVM2Lean/Frontend/Elab/Asm.lean`'s system-call row and in `LLVM2Lean/Tests/Frontend/Asm.lean` | [musl](https://musl.libc.org) 1.2.5 (commit `0784374`), `arch/x86_64/syscall_arch.h`, `__syscall0`–`__syscall6`; Copyright © 2005-2020 Rich Felker, et al. | MIT | `musl-MIT.txt` | The constraints as Clang writes musl's; the IR around them written here. |
| Two test modules of `LLVM2Lean/Tests/IR/Own/InitGlobals.lean`: `strGlobalsMod` and `memcpyGlobalMod` | Clang's `-O0` IR of `c/firmware-common-simple/enum_int_cast.c` and `union_array.c` of [sv-benchmarks](https://gitlab.com/sosy-lab/benchmarking/sv-benchmarks), at commit `386399a15f904ff08c4a2d61abb06f8440838dfa`; "SPDX-FileCopyrightText: 2026 The SV-Benchmarks Community" | Apache-2.0 | the repository's `LICENSE` | compiled to IR and cut down to the globals and functions the tests need; the assertion's file name in `strGlobalsMod` replaced by a placeholder of the same length |
| The messages of `strerror` for the error numbers that glibc names on x86-64 Linux (`errMsgs` in `LLVM2Lean/IR/Sem/Libc/LibState.lean`, the tests in `LLVM2Lean/Tests/IR/Sem/LibState.lean`, and the recorded output `corpus/llvm-readings/p01-libc.glibc.out`) | [GNU C Library](https://www.gnu.org/software/libc/) 2.39 (tag `glibc-2.39`, commit `ef321e23c20e`), `sysdeps/gnu/errlist.h`, included by `stdio-common/errlist.c`; Copyright (C) 1991-2024 Free Software Foundation, Inc. | LGPL-2.1-or-later | `glibc-LGPL-2.1.txt` | The message strings only, as a run of glibc 2.39's `strerror` gives them; the code around them written here. |

## Facts, data and quotations

These hold no one's code; each is credited where it is used.

- **Library names** (`scripts/libc-names/glibc-2.39.tsv`, `musl-1.2.5.tsv`, `runtimes.tsv`, and the
  generated `LLVM2Lean/IR/Syntax/StdLib/Names.lean`): the global symbols that Ubuntu's glibc
  2.39-0ubuntu8.9, musl 1.2.5 and the compiler runtimes `libatomic`, `libgcc_s`, `libmvec` and
  `libstdc++` define, as `nm` lists them (`scripts/gen-libc-names.py`; the runtimes' versions are
  not recorded). `scripts/corpus/build.py` lists the C functions and intrinsics llubi implements
  (`llvm/tools/llubi/lib/Library.cpp` and `lib/Interpreter.cpp`, `llvmorg-23.1.3`).
- **Binary interfaces**: x86-64 Linux's system-call convention; the areas that glibc's, musl's and
  TinyGo's `setjmp` write (`LLVM2Lean/IR/Sjlj/`); the sizes and layouts of glibc x86-64's thread
  objects (`LLVM2Lean/IR/Concurrency/ThreadLib.lean` and the `threads.h` headers of the tests); the
  bits of glibc's character classes (`LLVM2Lean/IR/Sem/Libc/Ctype.lean`), and the values of glibc's
  C-locale class and case tables against which `LLVM2Lean/Tests/IR/Sem/Ctype.lean` checks this
  package's own (`locale/C-ctype.c`, glibc 2.35; values only); the Itanium C++ ABI's names and
  exception header (`LLVM2Lean/IR/Sem/Eh.lean`).
- **Quotations**: short phrases of the C standard, POSIX (IEEE Std 1003.1), the Linux manual pages
  and the GNU C Library manual in documentation comments and the manual, each with its source.

## Models of other software's behaviour

These parts follow what other software does. They hold none of its code: they are written in
LLVM2Lean's own terms and cite the lines of the source that each rule follows (docs: credits).

- **LLVM's implementation**, under `LLVM2Lean/`: the grammar of `LLLexer.cpp` and `LLParser.cpp`
  (`Frontend/Lexer.lean`, `Parser.lean`), the quoting of `AsmWriter.cpp`
  (`Frontend/Printer.lean`), the attribute table of `Attributes.td`
  (`Frontend/Parser/Attributes.lean`), the layout rules of `DataLayout.cpp`
  (`IR/Memory/DataLayout.lean`), the intrinsic names of `Intrinsic::getName` and `lookupIntrinsicID`
  (`Frontend/Elab/Intrinsics.lean`), the floating-point literals and NaNs of `APFloat`
  (`Frontend/Elab/Float.lean`, `IR/Value/Float/Basic.lean`) and the allocator families of
  `MemoryBuiltins.cpp` (`IR/Memory/Mem.lean`), at `llvmorg-23.1.3` or `llvmorg-23.1.6`. Their
  licence is LLVM's, whose text is above.
- **C libraries**: what glibc's and musl's functions do (`LLVM2Lean/IR/Sem/Libc/`,
  `LLVM2Lean/IR/Sem/Sys/Posix.lean`, `LLVM2Lean/IR/Own/BuiltinCtype.lean`), with the lines of glibc
  and musl that each rule follows. The messages of `strerror` are the exception: see the GNU C
  Library row above.
- **The C++ runtime**: the Itanium C++ ABI's exception handling and exit handlers, as libc++abi and
  libsupc++ run them (`LLVM2Lean/IR/Sem/Eh.lean`).

## The repository's own material

- `LLVM2Lean/Tests/ProofKit/Eval/Toy.lean` holds FVM's toy language, copied from FVM's tests in this
  repository.
- `scripts/litmus/litmus_c.py` and the files in `scripts/litmus/results/` are copies of FVM's
  (`../fvm/FVM/Validations/Memory/WeakModels/scripts/litmus/`). `litmus_c.py` gives each access
  the events that Dat3M's front end gives it; `../fvm/THIRD-PARTY.md` lists that material, under
  the MIT licence (`../fvm/LICENSES/Dat3M-MIT.txt`).
- The C programs of `bench/cases/f8/` are this package's, of the classic litmus shapes; five cards
  name the tests whose shape they take: FVM's `eg` suite, Dat3M's `litmus/C11/` and CppMem's
  IRIW example.
- `corpus/libc/` is a small C library written here, with the standard prototypes.
- The recorded results (`corpus/expectations/`, the manifests of `corpus/`, the tables of
  `LLVM2Lean/Validations/` and the results under `LLVM2Lean/Tests/IR/Concurrency/litmus/`) record
  runs of llubi, LLVM, native programs and LLVM2Lean made here.

## Where the licence texts come from

The files in `LICENSES/` are byte-for-byte copies of the upstream file at the pinned commit. The
benchmark projects' texts are below, with their rows.

| file | copied from | sha256 |
|---|---|---|
| `LICENSES/TinyGo-BSD-3-Clause.txt` | `LICENSE` of TinyGo at tag `v0.45.0`, commit `7674ae7b1550bb85c377c5d2981847c495c431e8` | `4cb7d99a97ebd57584ea8398898c4b0bbbcb39662330712b43153efdad308766` |
| `LICENSES/musl-MIT.txt` | `COPYRIGHT` of musl at tag `v1.2.5`, commit `0784374d561435f7c787a555aeab8ede699ed298` | `f9bc4423732350eb0b3f7ed7e91d530298476f8fec0c6c427a1c04ade22655af` |
| `LICENSES/glibc-LGPL-2.1.txt` | `COPYING.LIB` of the GNU C Library at tag `glibc-2.39`, commit `ef321e23c20eebc6d6fb4044425c00e6df27b05f` | `dc626520dcd53a22f727af3ee42c770e56c97a64fe3adb063799d8ab032fe551` |

## Benchmark B1: functions from open-source projects

`bench/b1/ll/<case>__buggy.ll` and `<case>__fixed.ll` are the LLVM IR that Clang 14 produced
for one function of a project, before and after a bug fix. The `ll_def` strings of
`LLVM2Lean/Tests/Bench/B1/<Case>.lean` embed the same IR (`Sgdk295.lean` adds an x86-64 target). The
fixed Snappy IR is Clang 14's output with the instantiation of
`std::numeric_limits<unsigned long>::max()` renamed to `size_t_max`, a function returning the
largest `size_t`; the comment at the top of that file notes the call-site attribute group it
omits. The drivers, `run.sh`, the recorded results (`out/results.jsonl`), the proofs and the
README are this package's own.

| Case | Project, change, function | Lean module | Licence |
|---|---|---|---|
| `aait-se-demo-pr-13` | aait_se_demo, pull request 13 (commits `d5543ea4`, `d527ceb0`), `modulo_multiply` in `modulo_lib.cc` | `Aait13.lean` | MIT |
| `libass-pr-261` | libass, pull request 261 (`7347bb0e`, `3250a3b7`), `mult_alpha` in `libass/ass_parse.c` | `Libass261.lean` | ISC |
| `libfixmath-pr-20` | libfixmath, pull request 20 (`66365d58`, `54c1f927`), `fix16_lerp32` in `libfixmath/fix16.c` | `Libfixmath20.lean` | MIT |
| `libfixmath-pr-26` | libfixmath, pull request 26 (`b20bdb01`, `951f522b`), `fix16_abs` in `libfixmath/fix16.h` | `Libfixmath26.lean` | MIT |
| `sgdk-pr-295` | SGDK, pull request 295 (`d84d4566`, `4ce51e96`), `fix16Round` in `src/maths.c` | `Sgdk295.lean` | MIT |
| `sgdk-pr-295-rounded-int` | SGDK, pull request 295, `fix16ToRoundedInt` in `src/maths.c` | `Sgdk295RoundedInt.lean` | MIT |
| `snappy-pr-242` | Snappy, pull request 242 (`27ab5f7f`, `3ac3722e`), `snappy::MaxCompressedLength` in `snappy.cc` | `Snappy242.lean` | BSD-3-Clause |
| `zstd-pr-2779` | Zstandard, pull request 2779 (`8385355f`, `044c8b47`), `FSE_NCountWriteBound` in `lib/compress/fse_compress.c` | `Zstd2779.lean` | BSD-3-Clause (Zstandard is dual-licensed BSD-3-Clause or GPL-2.0; used under BSD-3-Clause) |
| `zstd-pr-3362` | Zstandard, pull request 3362 (`58508398`, `51355e1f`), `ZSTD_compressBound` in `lib/compress/zstd_compress.c` | `Zstd3362.lean` | as above |

The source files carry these copyright lines as well: `snappy.cc`, "Copyright 2005 Google Inc. All
rights reserved."; `lib/compress/fse_compress.c` and `lib/compress/zstd_compress.c`, "Copyright (c)
Yann Collet, Facebook, Inc."; `libass/ass_parse.c`, "Copyright (C) 2009 Grigori Goronzy
<greg@geekmind.org>".

### MIT License (aait_se_demo, libfixmath, SGDK)

```text
aait_se_demo: Copyright (c) 2018 birukw

libfixmath: libfixmath is Copyright (c) 2011-2021 Flatmush <Flatmush@gmail.com>,
Petteri Aimonen <Petteri.Aimonen@gmail.com>, & libfixmath AUTHORS

SGDK: MIT License - Copyright (c) 2019 Stephane Dallongeville

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

libfixmath's copyright line is from its LICENSE file, at `951f522b`; at `54c1f927` its README states
the MIT licence.

### ISC License (libass)

```text
ISC License

Copyright (C) 2006-2016 libass contributors

Permission to use, copy, modify, and/or distribute this software for any
purpose with or without fee is hereby granted, provided that the above
copyright notice and this permission notice appear in all copies.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
```

### BSD 3-Clause License (Snappy)

```text
Copyright 2011, Google Inc.
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

    * Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
    * Redistributions in binary form must reproduce the above
copyright notice, this list of conditions and the following disclaimer
in the documentation and/or other materials provided with the
distribution.
    * Neither the name of Google Inc. nor the names of its
contributors may be used to endorse or promote products derived from
this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

### BSD License (Zstandard)

```text
BSD License

For Zstandard software

Copyright (c) 2016-present, Facebook, Inc. All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

 * Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

 * Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

 * Neither the name Facebook nor the names of its contributors may be used to
   endorse or promote products derived from this software without specific
   prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
