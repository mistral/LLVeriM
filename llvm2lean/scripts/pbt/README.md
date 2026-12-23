# `llvm2lean_pbt`: property-based tests of `LLVM2Lean`

A separate Lake package (docs: fidelity, "The property tests") that depends on `llvm2lean` (path
`../..`) and on [Plausible](https://github.com/leanprover-community/plausible) at tag `v4.35.0`, so
that the library stays `core` + `Std` and its axiom gate never sees a test. The properties run as a
compiled executable, `pbt`, which is the package's `testDriver`.

## Running

```sh
cd scripts/pbt
lake test                       # build, then run every property at its default count
lake exe pbt --list             # the properties and their default counts
lake exe pbt --only model,caps --n 5000 --seed 7
lake exe pbt --canary           # deliberately wrong laws: each must be caught
```

Options: `--n N` (cases per property), `--size S` (sizes `0 … S`, default 10), `--seed K`,
`--from I` (start at case `I`), `--only a,b`, `--canary`, `--dump DIR K` (write `K` generated
programs as `.ll`), `--dump-printf DIR K` (a C program printing `K` `printf` cases, and what the
semantics prints for them). Exit code 1 if a property fails (or, with `--canary`, if a canary
passes).

Case `i` has its own seed (SplitMix64 of `seed * 1000003 + i`) and size (`i mod (S + 1)`), so a
failure reported as "case `i` (seed `K`)" is replayed alone by
`pbt --only NAME --seed K --from i --n 1`. A failure is shrunk greedily
with the input type's `Shrinkable` instance, keeping only candidates that fail in the same
category (a rejection by the front end never replaces a wrong result).

Lake reuses the parent package's build of `llvm2lean` (its modules under `../../.lake`). Its
dependency `fvm`, FVM's package, is cloned again into this package's `.lake/packages/fvm`, at
the commit its manifest records (`../../CONTRIBUTING.md`, "The `fvm` dependency"), and the FVM
modules `llvm2lean` imports are built there once. The first build also
compiles Plausible's six modules this package uses and the nine `Pbt` modules. The full default run
(`lake test`, 40,000 cases) takes about 5 s. The gate runs it (`scripts/check.sh --build`, stage
`pbt`).

## Properties

| name | cases | law |
|---|---|---|
| `flags` | 5000 | Adding a poison-generating flag only adds poison: `eval (fl ∪ extra) a b ⊑ eval fl a b` for every binary operation (flags legal or not), `icmp samesign ⊑ icmp`, and the flags of `trunc`/`zext`, at widths 1–128. |
| `ops` | 5000 | `IBinOp.run`, `ICmpPred.eval`, `CastOp.eval` against an integer model written from LangRef (`Pbt/Model.lean`): UB exactly when the divisor is zero or poison, or `sdiv`/`srem` meets `INT_MIN / -1` (a poison dividend counts); poison exactly on the flags' conditions; equal values. Half the cases are divisions, with divisors biased to `0` and `-1`. |
| `freeze-value` | 3000 | `Val.freeze` on random values (integer and pointer leaves, vectors, nested aggregates, 40% poison leaves): no poison leaf, defined leaves kept, poison leaf `k` takes choice `k` (a poison pointer becomes a provenance-free address). |
| `flag-bits` | 5000 | The "i.e." in the docstrings of `IBinOp.poisonCond` and `CastOp.poisonCond`, which no theorem states: the shift-back tests equal LangRef's bit-level wording ("shifts out any bits that disagree with the resultant sign bit", "any of the truncated bits are non-zero", …). |
| `intrinsics` | 3000 | Docstring claims of `IR/Value/Intrinsic.lean`: `bswap` moves byte `i` to `w/8 - 1 - i` and is an involution; `fshl`/`fshr` concatenate and shift by `z mod w`; saturating operations are the exact result clamped. |
| `printf` | 5000 | `Libc.format` on integer conversions, `%c` and `%%` (flags in any order and repeated, widths, precisions, length modifiers, UB-making combinations, the bulk cap) against a model of C17 7.21.6.1, judged as the built-in's step judges a call: the UB of the whole format first (an integer for a pointer or floating-point conversion is UB), then `unsupported` for a conversion it does not run (`%lc`). The model was itself checked against the host C library (below). |
| `roundtrip` | 2000 | (a) `parse (print m) = m` and `print (parse (print m)) = print m` on generated raw modules. |
| `implicit-names` | 2000 | The same modules printed with some numbered values, parameters and block labels left out parse back to the same AST (the parser numbers them as `LLParser` does). |
| `elab` | 2000 | (b) Generated well-formed modules elaborate and the result passes `Module.wf`. |
| `model` | 5000 | The interpreter (`elaborate`, `Module.wf`, `Exec.run` at the zero oracle) against the integer model of the generated function: same returned value, same poison, UB exactly where the model has it (division, branch or switch on poison). Covers the elaborator's intrinsic table and the call path for `umin umax smin smax`, saturating arithmetic, `abs ctlz cttz` with their immediates, `ctpop bswap fshl fshr expect` and `*.with.overflow` through `extractvalue`. |
| `freeze` | 1000 | A returned `freeze` result is never poison, at the zero oracle and at a random internal oracle; no run at a random oracle is `illFormed`, stuck or out of fuel. |
| `caps` | 2000 | (d) A run under small `SemCfg.heapLimit`/`bulkLimit` is `unsupported` because of the bulk cap, or equals (result and standard output) the uncapped reference run at an oracle that fails some allocations. |

`--canary` runs five wrong laws that must fail: the model with the constant fold `x*0 → 0`
that loses poison (a planted bug), the model computing `llvm.smin` as
`llvm.umin` (an elaborator mapping slip), `ops` without the poison-dividend rule of
`sdiv`/`srem`, the flag law reversed, and `caps` without failure oracles. At seed 0 all five are
caught (`canary-mul0` at case 6, `canary-smin` at 152); on seeds 1–6 at 5000 cases,
`canary-smin` is caught on all six (after 31–899 cases) and `canary-mul0` on five (after
226–3509 cases): the default 5000 `model` cases are what makes that likely.

## Generators

All hand-written (`Pbt/Util.lean`, `Pbt/ValueLaws.lean`, `Pbt/Prog.lean`, `Pbt/Caps.lean`,
`Pbt/Printf.lean`) and well-formed by construction: no property has a guard and no case is
discarded.

* **Constants** of width `w` (`bitsNat`): `0` (19%), `1` and `-1` (12% each), the other edge
  values `INT_MIN`, `INT_MAX`, `w - 1`, `w`, `2`, `-2`, `INT_MIN + 1` (25%), uniform (19%), small
  (12%). Literals are spelled signed or unsigned, and sometimes out of range (`i8 300`), which LLVM
  truncates. Shift amounts are mostly in range; divisors of generated programs are half the time
  non-zero literals.
* **Programs** (`Prog.genFunc`): one function with 0–3 parameters over `i1 i8 i32 i64`, a DAG of
  up to 6 reachable blocks (each block `j ≥ 1` gets a parent `< j`, plus random forward edges),
  terminated by `ret`, `br`, `br i1` (sometimes to the same block twice) or `switch` (distinct case
  values, sometimes two cases to one block), plus up to 2 unreachable blocks (which may branch to
  themselves and use any value, since LLVM checks no dominance there). Each block has phis with one
  entry per incoming edge (repeated for repeated edges, also from unreachable predecessors) and up
  to 8 instructions: binary operations with the flags LLVM accepts, `icmp [samesign]`, `select`,
  `freeze` (often of `poison`), `trunc nuw/nsw`, `zext nneg`, `sext`, integer intrinsic calls
  (with their `declare`s) and `*.with.overflow` + `extractvalue`. Operands are values that
  dominate the use, biased to the most recent one, or literals including `poison` and `undef`.
  Half the returning blocks return a checksum, the `xor` of the 12 most recent values converted
  to the return width, so that a wrong value or a lost poison anywhere changes the result; a
  quarter return a `freeze`. Values and blocks are named or numbered (increasing in
  text order, with gaps, which LLVM 23 accepts), some with names that need quoting (`"a b"`, `"1"`,
  `"é"`, `"a\"b"`); non-entry blocks are printed in random order. Every one of 1,500 dumped
  files (`--dump 500`: programs, the same programs with unnamed entities, allocating programs)
  is accepted by `llvm-as` 23.1.3, which runs LLVM's verifier.
* **Allocating programs** (`Caps`): `main` performs `malloc`, `calloc`, `realloc`, `free`,
  `llvm.memset`, `llvm.memcpy`/`memmove` and `printf("%<w>d")` on heap slots, checks every result
  for null and continues, and returns the failure bits and the sum of the slots' first bytes.
* **Values** (`ValueLaws`): `PVal w` at widths 1–128, 10–40% poison; dynamic `Val` trees of depth
  2.

Shrinkers: programs replace an operand by `0`, remove an unused value, drop globals, header,
odd names, arguments and oracle answers (the control-flow skeleton is kept); allocating programs
drop actions and the bulk cap; values go to `0`.

## Out-of-band checks of the generators and models

```sh
lake exe pbt --dump /tmp/d 400 && for f in /tmp/d/*.ll; do llvm-as -o /dev/null $f || echo $f; done
lake exe pbt --dump-printf /tmp/p 5000 && cd /tmp/p && clang -w -S -emit-llvm -o fmt.ll printf.c \
  && lli fmt.ll > native.txt && cmp native.txt expected.txt
```

The second compares the semantics' `printf` output with the host C library's, byte for byte
(about 4,450 printing cases per seed; seeds 0–3 identical). `lli` avoids building a native
executable: on a machine with host security tooling, freshly built binaries running many `printf`
calls were killed (exit 137) and removed by it.

## Layout

| file | content |
|---|---|
| `Pbt/Util.lean` | generator combinators, biased constants |
| `Pbt/Model.lean` | the integer model of LangRef's integer operations |
| `Pbt/ValueLaws.lean` | value-layer cases and laws |
| `Pbt/Prog.lean` | abstract programs, their generator, naming, raw AST, shrinker |
| `Pbt/Exec.lean` | running modules, the model of a generated function (with intrinsics) |
| `Pbt/Caps.lean` | allocating programs and the `caps` law |
| `Pbt/Printf.lean` | `printf` cases, the C17 model, the C dump |
| `Pbt/Props.lean` | program laws, the driver, the property and canary lists |
| `Main.lean` | the command line |
