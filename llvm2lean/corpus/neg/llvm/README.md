# LLVM's Verifier tests, vendored for the negative corpus

The negative corpus (`../manifest.tsv`, `scripts/neg/neg.py`) holds invalid IR that LLVM rejects
and that `llvm2lean-run` must reject too. Most of its inputs come from LLVM's own tests of its
verifier. They are copied here so that the gate's `neg` stage (`neg.py run`) reads only the
package and needs no LLVM tool and no download.

| path | is |
|---|---|
| `Verifier/<test>.ll` | 280 of LLVM's `llvm/test/Verifier/*.ll` at the tag `llvmorg-23.1.6` (tree `994f123e5ed5c2937b41fbf7408f01102592c8c6`), unchanged: those that give the corpus an input (one of them, `non-integer-gep-index.ll`, is listed but not run: its negative command reads a `.bc` file) |
| `Verifier-neg/<test>/<part>` | 33 inputs derived from a test: a part of it that its `split-file` command cuts out |
| `Verifier-neg/<test>.r<N>.ll` | 31 inputs derived from a test: the variant its `RUN:` line `N` makes (`sed` substitutions, `echo ... >>` appends) |
| `LICENSE.TXT` | LLVM's licence, `llvm/LICENSE.TXT` at the tag |

`../manifest.tsv` names each input with its git blob SHA (12 hex digits) and records LLVM 23.1.6's
verdict on it: the command of its `RUN:` line and plain `llvm-as`, where LLVM rejected it and its
first error line.

## Licence

These files are part of the LLVM Project, which is under the Apache License v2.0 with LLVM
Exceptions; `LICENSE.TXT` is its text. The files under `Verifier-neg/` are modified: each is a part
or a variant of the test it is named after, made by `scripts/neg/neg.py build` as described above.

## How they were made, and how to remake them

`python3 -I scripts/neg/neg.py fetch` downloads `llvm/test/Verifier/*.ll` and `llvm/LICENSE.TXT` at
the tag into the tools cache (each file checked against the blob SHA of GitHub's tree), and
`python3 -I scripts/neg/neg.py build --llvm-bin DIR`, with the tools of LLVM's release, interprets
each test's `RUN:` lines, writes the inputs here, confirms each one with LLVM's tools and writes
the manifest. `sh scripts/llvm/neg-inputs.sh` runs both with the pinned release; at an LLVM bump
it remakes this directory and the manifest, and `sh scripts/llvm/neg-inputs.sh --check` checks that remaking them changes
nothing.
