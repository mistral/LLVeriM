# Differences between LLVM2Lean and Vellvm in Lean

This file lists the places where the two semantics that this package relates disagree, found by
running both on the same programs. An entry is a program, or a single operation, on which the two
semantics' observations differ, or on which one side makes no claim (`scope`) or the front ends
differ (`front-end`). Each entry gives a minimal program under `differences/`, what each side does
and why, what LLVM says, whether the program is in one of the fragments of the theorems, and the
theorems that prove each side's behaviour.

The versions are LLVM2Lean 0.4.1 (`../../llvm2lean/`), Vellvm in Lean as in this folder (Vellvm
commit `7f0610c`), and LLVM's Language Reference at llvm-project commit `c46feed`, the version
LLVM2Lean pins. Citations `Vellvm/...lean:N` are to this folder's libraries, `src/rocq/...v:N` to
Vellvm's Rocq sources at `7f0610c`, and `LangRef c46feed:N` to lines of `LangRef.rst`.

**Proved** means: Vellvm's side by a theorem about `TopLevel.interpreter` on the entry's program, by
symbolic execution (`obs_D…`); LLVM2Lean's side by an evaluation, in the kernel, of the run at the
entry point at `Orc.zero` (`D…_llvm2lean`), or by a theorem over its oracles. The program reaches
each side through that side's front end, and both front ends are trusted: LLVM2Lean's reads it when
the module elaborates (`ll_file%` from the file, `ll_def` from its text in the module), and
Vellvm's side uses the syntax tree that Vellvm's OCaml parser printed for it, recorded beside it
(`.v.ast`) or copied into the module as a Lean term. A difference is a fact about the two
semantics, not an error in either, and the list is not complete: it holds the differences that the
programs tried so far have shown.

The classes:

- **V-deviation**: Vellvm departs from LLVM's Language Reference, and LLVM2Lean follows it.
- **L-deviation**: LLVM2Lean departs from the Language Reference.
- **both-allowed**: the Language Reference leaves the choice open, and the two sides choose
  differently.
- **scope**: one side makes no claim on the program (for LLVM2Lean, `unsupported`).
- **front-end**: the two front ends read the program differently.

## Counts

| class | entries |
|---|---:|
| V-deviation | 33 |
| L-deviation | 3 |
| both-allowed | 12 |
| scope | 9 |
| front-end | 1 |
| total | 58 |

## Index

The numbers have one gap. D-0043 has no entry: the two sides now agree on its program, as a
`free` of a pointer at address 0 does nothing in both (`FreeSiteF6.FreeZeroProvArg`), and its
number is not reused. Its program `differences/D-0043.ll` and Vellvm's side,
`Equiv/Differences/Vellvm/D0043.lean`, stay.

| id | difference | class | Vellvm's side | LLVM2Lean's side |
|---|---|---|---|---|
| D-0001 | a load from a returned callee's `alloca` is UB in Vellvm, poison in LLVM2Lean | V-deviation | `obs_D0001` | `D0001_llvm2lean`, `D0001_llvm2lean_store` |
| D-0002 | a global's explicit `align` is dropped by Vellvm; an `align 16` load of it is UB in Vellvm, defined in LLVM2Lean | V-deviation | `obs_D0002` | `D0002_llvm2lean` |
| D-0003 | an access without `align` is not checked by Vellvm; LLVM2Lean checks the ABI alignment | V-deviation | `obs_D0003` | `D0003_llvm2lean` |
| D-0004 | `free(malloc(0))` is UB in Vellvm, defined in LLVM2Lean | V-deviation | `obs_D0004` | `D0004_llvm2lean` |
| D-0005 | two `malloc(0)` return the same pointer in Vellvm, distinct ones in LLVM2Lean | V-deviation | `obs_D0005` | `D0005_llvm2lean` |
| D-0006 | `{i8, i128}` layout ignores the module's `target datalayout` in Vellvm (field offset 8 vs 16) | V-deviation | `obs_D0006` | `D0006_llvm2lean` |
| D-0007 | `getelementptr inbounds` out of its object is not poison in Vellvm | V-deviation | `obs_D0007` | `D0007_llvm2lean` |
| D-0008 | a store to a `constant` global is defined in Vellvm, UB in LLVM2Lean | V-deviation | `obs_D0008`, `obs_D0008_align` | `D0008_llvm2lean` |
| D-0009 | alignment is checked on Vellvm's one address, over every layout by LLVM2Lean | both-allowed | `obs_D0009` | `D0009_llvm2lean`, `D0009_llvm2lean_at_vellvm_address` |
| D-0010 | a constant expression with `nsw` that overflows: UB in Vellvm, folded in LLVM2Lean | front-end | `obs_D0010` | `D0010_llvm2lean` |
| D-0011 | the NaN result of an operation on a NaN (`fadd` on an sNaN; payload through `fpext`/`fptrunc`/`maxnum`): Vellvm keeps the input's payload, LLVM2Lean det gives the preferred NaN | both-allowed | `obs_D0011`, `obs_D0011_b` | `D0011_llvm2lean` |
| D-0012 | a non-byte-sized load of bytes whose excess bits are not zero: Vellvm truncates, LLVM2Lean gives poison | V-deviation | `obs_D0012` | `D0012_llvm2lean`, `D0012b_llvm2lean`, `D0012c_llvm2lean` |
| D-0013 | a read before the write of an `initializes` argument: the caller's value in Vellvm, poison in LLVM2Lean | V-deviation | `obs_D0013` | `D0013_llvm2lean` |
| D-0014 | `byval`: Vellvm passes the pointer itself and makes no copy; LLVM2Lean copies the pointee at the call | V-deviation | `obs_D0014` | `D0014_llvm2lean` |
| D-0015 | `range` on a vector parameter: Vellvm ignores it, LLVM2Lean applies it element-wise | V-deviation | `obs_D0015` | `D0015_llvm2lean` |
| D-0016 | a non-byte-sized load whose padding bits are poison, under `!noundef`: Vellvm drops the padding, LLVM2Lean reads poison (UB) | V-deviation | `obs_D0016` | `D0016_llvm2lean` |
| D-0017 | `noalias` arguments: Vellvm ignores them, LLVM2Lean makes an access not based on the argument UB | V-deviation | `obs_D0017` | `D0017_llvm2lean` |
| D-0018 | `!tbaa`: Vellvm ignores it, LLVM2Lean makes accesses that alias against their tags UB | V-deviation | `obs_D0018` | `D0018_llvm2lean_run`, `D0018_llvm2lean_aa` |
| D-0019 | the result of `puts`: Vellvm returns an `i8` 0 for `i32 @puts`, LLVM2Lean an `i32` the environment chooses (1 at the default oracle) | V-deviation | `obs_D0019` | `D0019_llvm2lean_det`, `D0019_llvm2lean_zero` |
| D-0020 | values computed from addresses differ (Vellvm's one allocator vs LLVM2Lean's oracle layouts) | both-allowed | `obs_D0020` | `D0020_llvm2lean`, `D0020_pco_llvm2lean` |
| D-0021 | a `tail`/`musttail` callee that reads its caller's `alloca`: defined in Vellvm, UB in LLVM2Lean (named reading) | L-deviation | `obs_D0021` | `D0021_llvm2lean` |
| D-0022 | a defined function's `noalias` result into storage the caller knows | scope | `obs_D0022` | `D0022_llvm2lean` |
| D-0023 | `memory(none)`, `nofree`, `norecurse`, `returned` broken: Vellvm ignores them, LLVM2Lean gives UB (allowlist rule 9) | L-deviation | `obs_D0023`, `obs_D0023_b` | `D0023_llvm2lean` |
| D-0024 | a poison pointer passed as `dereferenceable_or_null`: no effect in Vellvm, UB in LLVM2Lean | V-deviation | `obs_D0024` | `D0024_llvm2lean` |
| D-0025 | attribute breaches the pin makes UB (a write under `memory(...)` right `read`, a free through a `nofree` parameter): Vellvm ignores them, LLVM2Lean gives UB | V-deviation | `obs_D0025` | `D0025_llvm2lean` |
| D-0026 | `alloca` or global of a type whose store size is below its alloc size allocates the store size in Vellvm, so an access past the store size leaves the block | V-deviation | `obs_D0026`, `obs_D0026_b` | `D0026_llvm2lean`, `D0026_b_llvm2lean` |
| D-0027 | the padding of a global's initialiser is poison in Vellvm, zero in LLVM2Lean | both-allowed | `obs_D0027` | `D0027_llvm2lean` |
| D-0028 | `llvm.lifetime.start`/`end` are not interpreted by Vellvm; LLVM2Lean ends the object's lifetime | scope | `obs_D0028`, `obs_D0028_sae` | `D0028_llvm2lean` |
| D-0029 | an access through a `readonly`/`readnone` pointer argument: Vellvm ignores the attribute, LLVM2Lean gives UB | V-deviation | `obs_D0029` | `D0029_llvm2lean` |
| D-0030 | an access after the call through a copy of an argument whose provenance `captures(...)` does not capture: Vellvm ignores it, LLVM2Lean gives UB | V-deviation | `obs_D0030` | `D0030_llvm2lean` |
| D-0031 | a volatile or atomic first write to a byte of an `initializes` range: Vellvm ignores the attribute, LLVM2Lean gives UB | V-deviation | `obs_D0031` | `D0031_llvm2lean` |
| D-0032 | a free, during the call, of a `nofreeobj` argument's object: Vellvm ignores the attribute, LLVM2Lean gives UB | V-deviation | `obs_D0032` | `D0032_llvm2lean` |
| D-0033 | `uitofp`/`sitofp` from an integer wider than 32 bits (to `float`) or 64 bits (to `double`): Vellvm wraps the integer before rounding, LLVM2Lean rounds it correctly | V-deviation | `obs_D0033` | `D0033_llvm2lean` |
| D-0034 | fast-math `nnan`/`ninf` with a NaN or infinite operand or result: Vellvm ignores the flags, LLVM2Lean gives poison | V-deviation | `obs_D0034` | `D0034_llvm2lean` |
| D-0035 | a silent cycle in a `mustprogress` function or loop: Vellvm diverges, LLVM2Lean gives UB | V-deviation | `obs_D0035` | `D0035_llvm2lean`, `D0035_llvm2lean_hasUB` |
| D-0036 | an `alloca` of `2^63` bytes or more: Vellvm allocates it, LLVM2Lean gives UB | V-deviation | `obs_D0036` | `D0036_llvm2lean` |
| D-0037 | the value of `freeze` on poison: Vellvm returns 0, LLVM2Lean returns an oracle choice (0 at `Orc.zero`) | both-allowed | `obs_D0037`, `obs_D0037Ptr`, `obs_D0037_b` | `D0037_llvm2lean`, `D0037_llvm2lean_orc3`, `D0037b_llvm2lean`, `D0037b_llvm2lean_orc100`, `D0037Ptr_llvm2lean`, `D0037Ptr_llvm2lean_orc5` |
| D-0038 | an access through an `inttoptr` result beyond the one object it is based on: Vellvm reads the next global (wildcard provenance), LLVM2Lean gives UB | V-deviation | `obs_D0038` | `D0038_llvm2lean` |
| D-0039 | `malloc`'s alignment: Vellvm returns 8-aligned blocks, LLVM2Lean 16-aligned ones; an `align 16` access to the second block is UB in Vellvm, defined in LLVM2Lean | both-allowed | `obs_D0039` | `D0039_llvm2lean`, `D0039_llvm2lean_gap`, `D0039_llvm2lean_low4` |
| D-0040 | `contract` on an `fmul`→`fadd`/`fsub` chain: Vellvm never fuses, LLVM2Lean returns either the fused `fma` (rounded once) or the unfused result | both-allowed | `obs_D0040` | `D0040_llvm2lean_fused`, `D0040_llvm2lean_own` |
| D-0041 | a load or store through a function's address: Vellvm gives each function an 8-byte slot, so the access is defined; LLVM2Lean gives UB | V-deviation | `obs_D0041`, `obs_D0041_b` | `D0041_llvm2lean`, `D0041_llvm2lean_b` |
| D-0042 | `free` of a pointer that is not the start of a live `malloc` block: Vellvm frees by address (whatever block is there), LLVM2Lean gives UB | V-deviation | `obs_D0042`, `obs_D0042_free_oob16`, `obs_D0042_dfree`, `obs_D0042_dfree_direct` | `D0042_llvm2lean`, `D0042_llvm2lean_dfree`, `D0042_llvm2lean_start` |
| D-0044 | a zero-byte `load`/`store` through a freed, dead, out-of-bounds or null pointer: Vellvm accesses no byte, LLVM2Lean gives UB | V-deviation | `obs_D0044`, `obs_D0044_b`, `obs_D0044_c`, `obs_D0044_d` | `D0044_llvm2lean_a`, `D0044_llvm2lean_b`, `D0044_llvm2lean_c`, `D0044_llvm2lean_d` |
| D-0045 | an access through a `getelementptr` (no flags) whose address arithmetic wraps past 2^64 back into its object: Vellvm computes addresses in unbounded integers and gives UB, LLVM2Lean wraps modulo 2^64 and reads the object | V-deviation | `obs_D0045`, `obs_D0045_b` | `not_E1` |
| D-0046 | a module that defines a function named `malloc` or `free`: Vellvm fails (no address for the name), LLVM2Lean runs the definition | scope | `obs_D0046` | `not_E1` |
| D-0047 | a library call that may fail (`malloc` null, an output write error, an output call that traps or never returns): Vellvm's library calls always succeed, LLVM2Lean's oracle may choose the failure | both-allowed | `obs_D0047`, `obs_runV_D0047` | `not_E1_D0047` |
| D-0048 | an allocation beyond LLVM2Lean's address range (`alloca [2^47 x i8]`, `malloc(2^47)`, a 2^47-byte global): Vellvm allocates it (and in practice does not finish), LLVM2Lean ends in `oom` | both-allowed | `obs_d48f`, `obs_d48` | `not_E1_frag`, `not_E1` |
| D-0049 | `puts` of a string with a poison or uninitialised byte: Vellvm fails (Failure), LLVM2Lean gives UB | scope | `obs_D0049` | `D0049_llvm2lean`, `not_E1` |
| D-0050 | an `alloca` of a struct type without `align`: Vellvm aligns it to the fields' largest preferred alignment, LLVM2Lean (as LLVM) to at least 8, so a load with `align 8` is UB in Vellvm only | both-allowed | `obs_D0050` | `D0050_llvm2lean`, `not_E1` |
| D-0051 | a `getelementptr` with no index: Vellvm fails ("gep_steps: no indices"), LLVM2Lean returns the base pointer | scope | `obs_D0051` | `D0051_llvm2lean`, `not_E1` |
| D-0052 | a definition of a C library function at its C prototype, called directly: Vellvm runs the module's body, LLVM2Lean refuses the module (`unsupported` at elab) | scope | `obs_D0052` | refused (`unsupported`): `d52_refused` |
| D-0053 | a global without `align`: Vellvm places it at its type's alignment, packed after the previous global; LLVM2Lean at `Ty.globalAlign` (a struct at least 8, a type over 128 bits 16), so an over-aligned load from it is UB in Vellvm only | both-allowed | `obs_D0053` | `D0053_llvm2lean`, `not_E1` |
| D-0054 | a zero-byte `load`/`store` in a function whose `memory(...)` forbids it: Vellvm ignores `memory(...)`, LLVM2Lean judges the access as a sized one and gives UB (its own known gap) | L-deviation | `obs_D0054` | `D0054_llvm2lean` |
| D-0055 | an access through an `inttoptr` pointer whose address no exposed block holds (`ptrtoaddr`, a pointer's bytes read as an integer, a freed block): Vellvm accesses whatever is there (wildcard provenance), LLVM2Lean gives UB, nullary provenance | V-deviation | `obs_D0055` | `D0055_llvm2lean` |
| D-0056 | a load from a global declaration: Vellvm reads poison, LLVM2Lean environment bytes | both-allowed | `obs_D0056` | `D0056_llvm2lean` |
| D-0057 | a module that defines `@__llvm2lean.errno`, a name of LLVM2Lean's start link | scope | `obs_D0057` | `D0057_llvm2lean` |
| D-0058 | a module that defines a non-internal global `@__libc_single_threaded`: LLVM2Lean's linked entry refuses it as glibc's single-thread flag, Vellvm and the unlinked entry (`runL`) read an ordinary global | scope | `obs_D0058` | `D0058_llvm2lean` |
| D-0059 | a load of an aggregate with a `ptr` field over bytes that are not one pointer's eight in order: Vellvm gives a pointer without provenance at the address the bytes give, LLVM2Lean refuses the load (`unsupported`) | scope | `obs_agg_fragbits` | `lErrAll` (`Equiv/Whole/GlueF6FullAggFragL.lean`; refused at every oracle) |

## Entries

### D-0001: a load from a returned callee's `alloca` is UB in Vellvm, poison in LLVM2Lean

- **Class:** V-deviation: Vellvm raises UB where LangRef defines the load as returning poison.
- **Programs:** `differences/D-0001.ll`, `differences/D-0001-b.ll`
- **Vellvm:** Both programs end in UB, exit 2. For `D-0001.ll`, the `load` reports
  "Reading from unallocated memory". On return, `pop_call_frame` pops the frame and
  `Mempop` deletes its bytes (`Vellvm/Semantics/Denotation.lean:933-935`,
  `src/rocq/Semantics/Denotation.v:959-961`;
  `Vellvm/Semantics/Implementations/Memory.lean:648-656`,
  `src/rocq/Semantics/Implementations/Memory.v:630-637`). `Read_byte` then finds no byte
  and raises UB (`Vellvm/Semantics/Implementations/Memory.lean:555-559`, `:596-602`;
  `src/rocq/Semantics/Implementations/Memory.v:543`, `:585-591`).
  For `D-0001-b.ll`, `assert_dereferenceable`'s `load` checks the deleted bytes and raises
  the same UB (`Vellvm/Semantics/Attributes.lean:325-334`). The store mutation also
  reports UB, "Writing to unallocated memory".
- **LLVM2Lean:** `D-0001.ll` returns normally from `void @main`, and `D-0001-b.ll`
  returns `i32 0`; neither raises UB. `popFrame` ends the frame's blocks as dead, not freed,
  and a load from a dead block reads poison bytes (`LLVM2Lean/IR/Memory/Mem.lean`
  (`popFrame`, `endAll`, `bytesOf`); proved in `LLVM2Lean/IR/Memory/Laws.lean`
  (`load_dead`, `popFrame_bytesOf`)). The loaded `i32` is poison and unused.
  For the attribute variant, `checkDerefBytes` uses `Mem.check` at `.read`, which accepts
  a dead block but rejects a freed one (`LLVM2Lean/IR/Sem/Frame.lean`
  (`checkDerefBytes`); `LLVM2Lean/IR/Memory/Mem.lean` (`Mem.check`)); the freed control
  reports UB. The store mutation reports "store to a stack object outside its lifetime".
- **LLVM:** `alloca` memory is released on return (`LangRef c46feed:12286-12292`,
  `LangRef c46feed:12323-12324`), but loading from a stack object outside its lifetime is
  explicitly not UB and returns poison; storing remains UB (`LangRef c46feed:3818-3832`).
  Thus `D-0001.ll` is defined. The same exception makes the `dereferenceable(4)` read in
  `D-0001-b.ll` defined; the attribute permits speculative loads without trapping
  (`LangRef c46feed:1651-1654`, `LangRef c46feed:3830-3832`).
- **Fragments:** Both reproducers are outside every fragment: `instrOk`/`protoRet` exclude
  them in F0/F1 and their `fr` variants, F2 has no memory, F3–F5 fail `protoX`, and
  F6/F6fr fail `accessAnnOk` and `mainProtoOk`. A D-0001-like escape inside F6 is barred
  by `NoDanglingObs`.
- **Proved:** `Equiv/Differences/D0001.lean`: `D0001_llvm2lean`,
  `D0001_llvm2lean_store`; `Equiv/Sim/Examples/D0001.lean`:
  `Equiv.Sim.Examples.D0001.obs_D0001`. `Equiv/Differences/D0001b.lean`:
  `D0001b_llvm2lean`, `D0001b_llvm2lean_free`; `Equiv/Sim/Examples/D0001b.lean`:
  `Equiv.Sim.Examples.D0001b.obs_D0001b`, `obs_D0001bNoAttr`.

### D-0002: a global's explicit `align` is dropped by Vellvm; an `align 16` load of it is UB in Vellvm, defined in LLVM2Lean

- **Class:** V-deviation: Vellvm rejects a program that LLVM2Lean and LLVM define.
- **Programs:** `differences/D-0002.ll`
- **Vellvm:** Observes UB, “Load with overestimated alignment”.
  `Vellvm/Semantics/TopLevel.lean:173-179` and
  `src/rocq/Semantics/TopLevel.v:129-135` allocate a global with
  `alloca (g_typ g) 1 none`, dropping `g_align`. The block gets the type's
  alignment 4 (`Vellvm/Semantics/Implementations/Memory.lean:209-222`;
  `src/rocq/Semantics/Implementations/Memory.v:183-194`), lands after `@a`
  at an address not 16-aligned, and the load's `align 16` is checked
  (`Vellvm/Semantics/Attributes.lean:128-136`,
  `Vellvm/Semantics/Denotation.lean:603-606`;
  `src/rocq/Semantics/Attributes.v:109-115`,
  `src/rocq/Semantics/Denotation.v:603`).
- **LLVM2Lean:** Observes `ret 7`. `Global.blockAlign` in
  `LLVM2Lean/IR/Sem/Run.lean` is the maximum of the explicit `align` and the
  ABI alignment.
- **LLVM:** LangRef c46feed:887-890 says, “If an explicit alignment is
  specified, the global is forced to have exactly that alignment”; a load
  whose `align` exceeds the actual alignment is UB (c46feed:12402-12405).
  The same rules appear at LangRef20:776-781 and 11112.
- **Fragments:** Outside every headline fragment: `tleOk` admits no global
  and `atom` no `@g`; F2/F3 exclude globals and declarations via `tleX`,
  while F4–F6(fr) use `globalAnnOk` (in `globalOk`) to forbid `align` on
  globals. Full F6's `equiv_F6F_stmt` (`equiv_F6F`) also keeps the program
  out through its `InF6` premise.
- **Proved:** `D0002_llvm2lean` (`ret 7`) in `Equiv/Differences/D0002.lean`,
  at the entry point `IR.runAt … Orc.zero` with the fuelled driver
  (`decide +kernel`, `Exec.runAt_of_done`). `obs_D0002` (UB) in
  `Equiv/Differences/Vellvm/D0002.lean`, by symbolic execution using
  `vstep` and `ObsV` of `TopLevel.interpreter` with argv `["todo"]`.

### D-0003: an access without `align` is not checked by Vellvm; LLVM2Lean checks the ABI alignment

- **Class:** V-deviation: Vellvm returns a value where LLVM2Lean reports undefined behaviour.
- **Programs:** `differences/D-0003.ll`
- **Vellvm:** Vellvm in Lean observes `i32 264`: `assert_aligned_to` checks nothing when the
  instruction has no `align` (`Vellvm/Semantics/Attributes.lean:128-136`; Rocq
  `src/rocq/Semantics/Attributes.v:109-115`, `| _, _ => ret tt`).
- **LLVM2Lean:** It observes UB "misaligned access": `alignOr` uses the ABI alignment when
  `align` is omitted (`LLVM2Lean/IR/Sem/Inst.lean`), and `noprovAccess` checks the address
  without provenance (`LLVM2Lean/IR/Memory/Mem.lean`); blocks use `Mem.check`'s alignment
  clause.
- **LLVM:** `LangRef c46feed:12412-12414` says: "An omitted `align` argument means that the
  operation has the ABI alignment for the target". `i32`'s ABI alignment is 4, but the address
  is +3 (likewise `LangRef20:11121-11123`).
- **Fragments:** No fragment contains the program: `instrOk` admits no `alloca`, `load`, or
  `store` in F0/F1/F0fr/F1fr, and F2 has no memory (`instrF3` only at `3 ≤ k`). F3–F6(fr),
  including full F6's `equiv_F6F_stmt`, are excluded by `accessAnnOk`, which requires an
  explicit `align` (`Fragment.lean`, `FragmentX.lean`).
- **Proved:** `D0003_llvm2lean` (`Equiv/Differences/D0003.lean`) proves LLVM2Lean's UB
  "misaligned access" at `IR.runAt … Orc.zero` using `Exec.runAt_of_done`; `obs_D0003`
  (`Equiv/Differences/Vellvm/D0003.lean`) proves Vellvm's `ret 264` by symbolic execution with
  `vstep` and `ObsV` of `TopLevel.interpreter`, with argv `["todo"]`.

### D-0004: `free(malloc(0))` is UB in Vellvm, defined in LLVM2Lean

- **Class:** V-deviation: Vellvm departs from the C library rule for zero-size allocation.
- **Programs:** `differences/D-0004.ll`
- **Vellvm:** Vellvm in Lean reports UB “Attempt to free non-heap allocated address”.
  A zero-size block has no bytes, so nothing is added to the heap
  (`Vellvm/Semantics/Implementations/Memory.lean:480-484`,
  `add_ptrs_to_heap` at `:576-577`; Rocq
  `src/rocq/Semantics/Implementations/Memory.v:462`, `:569`), and `free`
  finds no heap entry (`Vellvm/Semantics/Implementations/Memory.lean:660-670`;
  Rocq `src/rocq/Semantics/Implementations/Memory.v:642-651`).
- **LLVM2Lean:** It returns `0` (`ret 0`): `heapAlloc` in
  `LLVM2Lean/IR/Sem/Libc/Stdlib.lean` makes a fresh size-0 block, which `free`
  accepts.
- **LLVM:** LangRef names `"alloc-family"="malloc"` but does not define `malloc`;
  its `noalias` contract requires storage disjoint from any other object
  (`LangRef c46feed:2121-2127`, `:1535-1538`; `LangRef20:1395`), and
  `allockind("alloc")` says it “returns a new block of memory or null”
  (`LangRef c46feed:2134`; `LangRef20:1939`). C17 7.22.3p1 makes a zero-size
  request implementation-defined—null, or as if nonzero with the returned pointer
  unusable for object access—and C17 7.22.3.3p2 makes `free` of that pointer
  defined.
- **Fragments:** None of F0–F6fr contains it: `callOk` excludes F0, F1, F0fr and
  F1fr, while `tleX` excludes F2 and F3 for lack of globals or declarations.
  `libArgsOk` excludes F4–F6 and F4fr–F6fr by requiring `malloc` of a literal
  `> 0` mod 2^64 (the F4–F6 fragment clause is `malloc_lit` alone); full F6’s
  `equiv_F6F_stmt` applies through its `InF6` premise.
- **Proved:** `D0004_llvm2lean` (`ret 0`) in `Equiv/Differences/D0004.lean`,
  proved at `IR.runAt … Orc.zero` using `Exec.runAt_of_done`; `obs_D0004` (UB)
  in `Equiv/Differences/Vellvm/D0004.lean`, proved by symbolic execution with
  `vstep` and `ObsV` of `TopLevel.interpreter`.

### D-0005: two `malloc(0)` return the same pointer in Vellvm, distinct ones in LLVM2Lean

- **Class:** V-deviation: Vellvm deviates from the C library rule.
- **Programs:** `differences/D-0005.ll`
- **Vellvm:** Returns `i32 1`: both pointers are equal and non-null. The next address is the
  greatest key + 1 (`Vellvm/Semantics/Handlers/Memory.lean:75-80`;
  `src/rocq/Semantics/Handlers/Memory.v:54`), and a zero-size block adds no key
  (`Vellvm/Semantics/Implementations/Memory.lean:480-484`;
  `src/rocq/Semantics/Implementations/Memory.v:462`).
- **LLVM2Lean:** Returns `ret 0`: the pointers are distinct and non-null, because each call
  allocates a fresh size-0 block (`LLVM2Lean/IR/Sem/Libc/Stdlib.lean`).
- **LLVM:** `LangRef c46feed:1535-1538` requires `noalias` returns to be disjoint from any other
  object, and `LangRef c46feed:2134` says `allockind("alloc")` returns a new block or null.
  C17 7.22.3p1 permits size 0 to return null or behave as a nonzero size, hence a new object.
- **Fragments:** Outside every headline: `callOk` requires a defined callee in F0/F1/F0fr/F1fr,
  and `tleX` excludes F2/F3, which have no globals or declarations. `libArgsOk` excludes
  F4–F6(fr) because it requires a literal `malloc` size `> 0` (`malloc_lit` alone at F6).
- **Proved:** `D0005_llvm2lean` (`ret 0`) in `Equiv/Differences/D0005.lean`, and `obs_D0005`
  (`ret 1`) in `Equiv/Differences/Vellvm/D0005.lean`.

### D-0006: `{i8, i128}` layout ignores the module's `target datalayout` in Vellvm (field offset 8 vs 16)

- **Class:** V-deviation: with the module's datalayout, Vellvm deviates from LLVM.
- **Programs:** `differences/D-0006.ll`.
- **Vellvm:** Returns `i32 8`. Every integer wider than 32 bits gets ABI alignment 4 and
  preferred alignment 8 (`Vellvm/Semantics/Implementations/Sizeof.lean:65-75`;
  `src/rocq/Semantics/Implementations/Sizeof.v:41-50`), and layout uses the preferred alignment
  (`Vellvm/Semantics/Interfaces/Sizeof.lean:46-54`;
  `src/rocq/Semantics/Interfaces/Sizeof.v:22-23`). The datalayout is parsed
  (`Vellvm/Syntax/CFG.lean:81`, `Vellvm/Syntax/CFG.lean:118`) but read by no semantic file.
- **LLVM2Lean:** At the default oracle, returns 16: `intAlign` maps `i128` to 16 and the
  field-offset computation uses it (`LLVM2Lean/IR/Memory/DataLayout.lean`).
- **LLVM:** A module may specify a data layout (`LangRef c46feed:3533-3540`); an exact `iN` match
  is used, else the next larger, else the largest (`LangRef c46feed:3734-3742`). This module
  specifies `i128:128`. Without one, LLVM2Lean reports `unsupported`; LangRef's default would give
  `i128` ABI alignment 4, not Vellvm's 8 (`LangRef c46feed:3708-3729`).
- **Fragments:** Outside every headline fragment. F0/F1/F0fr/F1fr use `intTy` and `instrOk`,
  which admits no `alloca`/`load`/`store`; F2 has no memory, while F3–F6(fr) exclude `i128` via
  `memTyOk`/`byteWidth` (F6 uses `byte_width` alone).
- **Proved:** `D0006_llvm2lean` (`ret 16`) in `Equiv/Differences/D0006.lean`; `obs_D0006`
  (`ret 8`) in `Equiv/Differences/Vellvm/D0006.lean`.

### D-0007: `getelementptr inbounds` out of its object is not poison in Vellvm
- **Class:** V-deviation: Vellvm omits the required `inbounds` object-bounds check.
- **Programs:** `differences/D-0007.ll`, `differences/D-0007-wild.ll`,
  `differences/D-0007-wild-ctl.ll`, `differences/D-0007-wild-live.ll`,
  `differences/D-0007-wild-live-ctl.ll`, `differences/D-0007-wild-live-inb.ll`.
- **Vellvm:** Returns `i32 3` for the main program, `i32 2` for the null-derived-base
  program, and `i32 2` for all wild-base programs and controls. It checks `inbounds`
  only for a null base, not against a real allocated object
  (`Vellvm/Semantics/Operations/Gep.lean:179-188`, `:207-212`; Rocq:
  `src/rocq/Semantics/Operations/Gep.v:176-186`, `:208-213`). Thus the null-derived
  `%b` is address 6 with empty provenance; a wild `inttoptr` has wildcard provenance
  (`Vellvm/Semantics/Implementations/Memory.lean:165-169`), so `%q` is `x+104` and non-null.
- **LLVM2Lean:** Reports UB “memory access through a poison pointer” for the main
  program: a partial offset outside `[0, size]` gives poison
  (`LLVM2Lean/IR/Sem/Gep.lean`). The null-derived case returns `ret poison`: `%a`
  belongs to the zero-size null block, so the `inbounds` GEP and then the `icmp` are
  poison; the plain control returns 2. For a wild base, LLVM2Lean resolves the
  integer's sole contributing block for the `.noprov` pointer and applies
  `inboundsNoprov` to that block (`LLVM2Lean/IR/Sem/Gep.lean`). The freed- and
  live-block cases return `ret poison`; the controls without `inbounds`, or with the
  result inside the block, return `ret 2`.
- **LLVM:** `LangRef c46feed:12997-13009` requires the base and every partial offset
  to stay in bounds of the allocated object, or the result is poison
  (`LangRef c46feed:12965-12967`); access through poison is UB. A pointer from an
  integer is based on the pointers the integer came from
  (`LangRef c46feed:3869-3871`).
- **Fragments:** The main GEP programs are outside every headline: F0/F1(fr) by
  `opOk`, and F2–F6(fr) by `accessAnnOk`. The null-derived and wild-base programs
  are in F6/F6fr only; their differing `inbounds` cases are kept out of
  `equiv_F6_stmt` and `equiv_F6F_stmt` by `RunHypF3.BadInboundsNull` and
  `BadInboundsWild` (`NoInboundsWild`), respectively; wild bases are also outside
  F6a by `noIntToPtr`.
- **Proved:** `Equiv/Differences/D0007.lean`: `D0007_llvm2lean`;
  `Equiv/Differences/Vellvm/D0007.lean`: `obs_D0007`.
  `Equiv/Differences/D0007Wild.lean`: `wild_llvm2lean`, `wildLive_llvm2lean`,
  `wildCtl_llvm2lean`, `wildLiveInb_llvm2lean`;
  `Equiv/Differences/Vellvm/D0007Wild.lean`: `obs_w`, `obs_wl`, `obs_wc`, `obs_wli`,
  `obs_wlc`.

### D-0008: a store to a `constant` global is defined in Vellvm, UB in LLVM2Lean

- **Class:** V-deviation: Vellvm defines a store that LLVM's `constant` rule treats as UB.
- **Programs:** `differences/D-0008.ll`, `differences/D-0008-align.ll`
- **Vellvm:** Returns `i32 0` on both programs: `g_constant` is read by no semantic file
  (only `Vellvm/Syntax`), so the global is an ordinary writable block
  (`Vellvm/Semantics/TopLevel.lean:173-179`; `src/rocq/Semantics/TopLevel.v:129-135`).
- **LLVM2Lean:** Reports UB "store to read-only memory" on both, using `BlockMeta.readOnly`
  and the read-only store check in `LLVM2Lean/IR/Memory/Mem.lean`.
- **LLVM:** `LangRef c46feed:813-818` says a `constant` global's contents "will **never** be
  modified". Vellvm's own tests quote this and assert UB
  (Vellvm's `tests/ub/store.ll:12-13`, `:142-148`).
- **Fragments:** D-0008.ll is outside every headline: `tleOk` excludes F0/F1(fr), `tleX`
  F2/F3, and `accessAnnOk` (no `align`) F4–F6(fr). D-0008-align.ll is in F4/F5/F6 and
  their `fr` variants, but `GlueF4.NoConstWrite`, `GlueF4fr.NoConstWriteFr`, and
  `FnF4.RunHypF4At` exclude it through the run hypotheses.
- **Proved:** `D0008_llvm2lean` (`Equiv/Differences/D0008.lean`) proves LLVM2Lean's UB;
  `obs_D0008` (`Equiv/Differences/Vellvm/D0008.lean`) and `obs_D0008_align`
  (`Equiv/Differences/Vellvm/Variants.lean`) prove Vellvm returns 0.

### D-0009: alignment is checked on Vellvm's one address, over every layout by LLVM2Lean

- **Class:** both-allowed: LLVM leaves the address choice open, so either observed behaviour is
  allowed.
- **Programs:** `differences/D-0009.ll`
- **Vellvm:** Returns `i32 5`: its first stack address happens to be 8-aligned, and the check uses
  the run's one address (`Vellvm/Semantics/Attributes.lean:128-136`;
  `src/rocq/Semantics/Attributes.v:109-115`). Addresses come from
  `Vellvm/Semantics/Handlers/Memory.lean:75-80`
  (`src/rocq/Semantics/Handlers/Memory.v:54`).
- **LLVM2Lean:** UB "misaligned access" (9/9 outcomes), including at the default oracle. `Mem.check`
  and `checkLive` use `Fixed.alignsFor` in `LLVM2Lean/IR/Memory/Mem.lean`: block alignment and
  offset must be multiples of the access alignment, or a `llvm.ptrmask` anchor must apply; D-0009.ll
  has none. This is "Alignment checked over every layout"
  (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`). No oracle reaches Vellvm's `ret
  5` (`D0009AllOracle.D0009_llvm2lean_all`).
- **LLVM:** `LangRef c46feed:12402-12405` makes a load whose `align` exceeds the actual
  alignment UB; `LangRef c46feed:12304-12309` says an `alloca` without a larger `align`
  may be placed at any convenient boundary. The address is an internal nondeterministic
  choice: LLVM2Lean takes it demonically (UB if some layout misaligns; any behaviour
  refines UB), while Vellvm decides on its one address.
- **Fragments:** D-0009.ll is in F3..F6 and F3fr..F6fr, but excluded internally by
  `RunHypF3.AlignedRun` / `RunHypF3fr.AlignedRun` and their glue hypotheses, not a decider.
  `instrOk` keeps it out of F0/F1/F0fr/F1fr (no `alloca`/`load`), and `instrF3` keeps it
  out of F2/F2fr.
- **Proved:** `Equiv/Differences/D0009.lean`: `D0009_llvm2lean` (UB at `Orc.zero`),
  `D0009_addr` (the `alloca` is at address 32 for `Orc.ofList [0,0,32] []`), and
  `D0009_llvm2lean_at_vellvm_address` (still UB). `Equiv/Differences/D0009AllOracle.lean`:
  `D0009_llvm2lean_all` (UB for every oracle) and `D0009_mutant_align4` (`align 4` returns 5).
  `Equiv/Differences/Vellvm/D0009.lean`: `obs_D0009` (`ret 5`).

### D-0010: a constant expression with `nsw` that overflows: UB in Vellvm, folded in LLVM2Lean

- **Class:** front-end: the same source text is read as two different programs.
- **Programs:** `differences/D-0010.ll`
- **Vellvm:** Reports undefined behavior (exit 2): `add nsw (i32 2147483647, i32 1)` is poison,
  and `icmp` followed by `br` on it branches on poison. This follows from
  `Vellvm/Semantics/Denotation.lean:301-304` (`OP_IBinop` → `eval_iop` with flags),
  `Vellvm/Semantics/DynamicValues.lean:605-609` (`Add nuw nsw` overflow gives poison),
  and `Vellvm/Semantics/Denotation.lean:733` (`br` on poison); likewise
  `src/rocq/Semantics/Denotation.v:291-294`,
  `src/rocq/Semantics/DynamicValues.v:620-626`, and
  `src/rocq/Semantics/Denotation.v:746`.
- **LLVM2Lean:** Returns `ret` with value 1. `foldBin` folds two literals to the wrapped literal and
  drops the flags, as LLVM's `ConstantFold.cpp` does; see
  `LLVM2Lean/Frontend/Elab/Consts.lean` (`foldBin` and its constant-elaboration use), documented in
  `../../llvm2lean/docs/LLVM2LeanManual/Semantics/FrontEnd.lean`.
- **LLVM:** `LangRef c46feed:5771-5772` (under constant expressions at `LangRef c46feed:5720`)
  describes `add (LHS, RHS)` as “Perform an addition on constants”.
  `LangRef c46feed:11198-11201` makes signed overflow with `nsw` poison, and
  `LangRef c46feed:10593-10594` makes `br` on poison UB. Read literally, the program is UB
  (Vellvm); LLVM's parser folds the constant expression and builds a different, defined program
  (LLVM2Lean).
- **Fragments:** Outside every headline fragment. `atom` admits no constant expression for F0, F1,
  F0fr and F1fr (`Fragment.lean`); `atomX` likewise excludes it for F2–F6, F2fr–F6fr and full F6's
  `equiv_F6F_stmt` (`FragmentX.lean`).
- **Proved:** `D0010_llvm2lean` in `Equiv/Differences/D0010.lean` proves `i32 1` at `IR.runAt`,
  using `decide +kernel` on `Exec.run` and `Exec.runAt_of_done`.
  `Equiv.Sim.Examples.D0010.obs_D0010` in `Equiv/Sim/Examples/D0010.lean` proves
  `ObsV (interpreter [] D0010) (.fin {} .ub)` by symbolic execution with `vstep`.
  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

### D-0011: the NaN result of an operation on a NaN (`fadd` on an sNaN; payload through `fpext`/`fptrunc`/`maxnum`): Vellvm keeps the input's payload, LLVM2Lean det gives the preferred NaN

- **Class:** both-allowed: LangRef permits both an input NaN's payload and the preferred NaN.
- **Programs:** `differences/D-0011.ll`, `differences/D-0011-b.ll`.
- **Vellvm:** `D-0011.ll` returns `i32 1`: `binop_nan_pl64` returns the first NaN operand
  unchanged (`Flocq/IEEE754/Bits.lean:253-259`; `choose_nan_64`,
  `Vellvm/Numeric/Archi.lean:42-51`; `binop_nan`, `Vellvm/Numeric/Floats.lean:255-257`;
  Rocq `src/rocq/Numeric/Archi.v:45-50`).
  `fpext`/`fptrunc` likewise preserve the payload, shifted by 29 bits (`of_single_nan`/
  `to_single_nan`, `Vellvm/Numeric/Floats.lean:209-226`), as does `llvm.maxnum` on two qNaNs
  (`binop_nan_pl64`, `Vellvm/Semantics/IntrinsicsDefinitions.lean:432-434`).
  On `D-0011-b.ll`, the positive NaN `0x7FC00000` violates `samesign`, making the `icmp`
  poison and the branch UB (“Branching on poison”).
- **LLVM2Lean:** At the default oracle, `D-0011.ll` returns 0 because the result is the positive
  preferred NaN `0x7FF8000000000000`; `D-0011-b.ll` has UB (`br` on poison).
  Other oracles can return 1 from a negative NaN in `D-0011-b.ll`, and some oracle reaches
  Vellvm's result for `D-0011.ll`. The default candidate is the preferred NaN in
  `LLVM2Lean/IR/Value/Float/Basic.lean` (`nanCands`/`nanRes`), selected by `pick` and
  `fbinCands` in `LLVM2Lean/IR/Sem/Float.lean`; the same default gives the preferred NaN for
  `fpext`, `fptrunc`, and `llvm.maxnum`.
- **LLVM:** `LangRef c46feed:4373-4393` makes a NaN result's sign non-deterministic and allows
  the preferred NaN, an input's payload quieted, or an input unchanged. Thus both payload
  results and both sign-dependent control-flow outcomes are allowed.
  `LangRef c46feed:13260-13266` (`fptrunc`) and `LangRef c46feed:13306-13309` (`fpext`)
  allow the propagated payload; `LangRef c46feed:18059-18061` (`llvm.maxnum`, two qNaNs)
  returns “a NaN” under `LangRef c46feed:4373-4393`.
- **Fragments:** `D-0011.ll` and `D-0011-b.ll` are in F5, F6, F5fr, and F6fr; `snan.ll` is in
  none. F0–F4(fr) exclude them for lack of FP types (`intTy`, `tyOk`); `equiv_F5_stmt` and
  `equiv_F6_stmt` are E3, using `pickAns` with `oracleF5`/`oracleOf6`, while F5fr/F6fr have
  no statement.
- **Proved:** `Equiv/Differences/D0011.lean` characterises `eval_fop` against `fbinVal {}`
  at `.double` (preferred NaN) for `fadd`/`fsub`/`fmul`/`fdiv` on `double`, all operands.
  `fop_agree_iff` and `fop_agree_iff_val` give E2 at `Orc.zero` (agreement iff
  `cond x y = false`, with poison included in the value form); `vellvm_mem_cands` and
  `e3_reach` give E3, and `nan_oracle_agree_iff` characterises each oracle on a NaN operand.
  The non-NaN case uses `bits64` and `nan64` in `Equiv/Ops/FloatRound.lean`.
  `Equiv/Differences/D0011Conv.lean` proves `ext_e3`/`trunc_e3`,
  `ext_oracle_iff`/`trunc_oracle_iff`, and `ext_det_iff`/`trunc_det_iff` for `fpext`
  `float`→`double` and `fptrunc` `double`→`float` on every NaN operand against `fcastVal`.
  Whole-program proofs are `Equiv.Sim.Examples.D0011.obs_D0011`
  (`Equiv/Sim/Examples/D0011.lean`, `ret i32 1`),
  `Equiv.Differences.D0011Prog.D0011_llvm2lean`
  (`Equiv/Differences/D0011Prog.lean`, `ret i32 0` at `Orc.zero`), and `obs_D0011_b`
  (`Equiv/Differences/Vellvm/Variants.lean`, UB). `llvm.maxnum`/`minnum`/`minimum` have no
  formal proof because `Equiv/Ops/MG.lean` has no intrinsic hook for them.

### D-0012: a non-byte-sized load of bytes whose excess bits are not zero: Vellvm truncates, LLVM2Lean gives poison

- **Class:** V-deviation: Vellvm truncates instead of producing poison; it also does not
  follow the older rule requiring a same-type store.
- **Programs:** `differences/D-0012.ll`, `differences/D-0012-b.ll`,
  `differences/D-0012-c.ll`, `differences/D-0012-d.ll`,
  `differences/D-0012-d-ctl.ll`.
- **Vellvm:** D-0012 returns `i64 5`, D-0012-b `i32 4084` (`0xff4`), and D-0012-c
  `i32 0` (low bit 1, branch taken); D-0012-d returns `i32 31` because its truncated
  load is defined. `concat_bytes_Z_mixed` keeps the last byte's low bits, "whatever
  wrote it" (`Vellvm/Semantics/MemoryBytes.lean:414-425`;
  `src/rocq/Semantics/MemoryBytes.v:549-564`). Vellvm would also raise UB on poison
  in the division (`Vellvm/Semantics/DynamicValues.lean:783-794`). The `0xfe` control
  raises "Signed division overflow" (exit 2). Its test cites the matching store rule
  (`LangRef c46feed:12573-12577`; Vellvm's `tests/ll/store-zext.ll:3-7`;
  `src/rocq/Semantics/MemoryBytes.v:162-165`), but asserts values where the pin's load
  rule gives poison (Vellvm's `tests/ll/store-zext.ll:71-87,141-142`).
- **LLVM2Lean:** D-0012 returns i64 poison and D-0012-b i32 poison; D-0012-c is UB
  from `br` on poison. `PVal.decode` gives poison when excess bits are non-zero
  (`LLVM2Lean/IR/Memory/Encode.lean`, `PVal.decode`); `br` is in
  `LLVM2Lean/IR/Sem/Step.lean`. D-0012-d's poison `load i65` reaches an `icmp` and
  then the operand of `sdiv i1 %c, true`, giving `ub`: "sdiv: divisor may be zero,
  or INT_MIN / -1", since a poison dividend with divisor -1 may be `INT_MIN`
  (`LLVM2Lean/IR/Value/Int.lean`, `UB_poison_dividend_neg_one`). The `0xfe` control
  (excess bits zero) is UB on both sides, so the cause is the load, not an `i1`
  division rule.
- **LLVM:** `LangRef c46feed:12474-12479` says a non-byte-sized load reads the next
  whole number of bytes and truncates; non-zero truncated bits make the result poison,
  like a byte-sized load followed by `trunc nuw`. Thus the loads in D-0012, D-0012-b,
  D-0012-c, and D-0012-d are poison, and D-0012-c's `br` is UB
  (`LangRef c46feed:10593-10594`). Poison may trigger UB
  (`LangRef c46feed:5550-5552`); the `sdiv`/`srem` rules are at
  `LangRef c46feed:11480-11481` and `LangRef c46feed:11606-11607`.
  On defined `i1` operands both sides agree: `sdiv`/`srem i1 true, true` is UB and
  `false, true` returns 0 (`Vellvm/Semantics/DynamicValues.lean:690-702,724-736`).
  Through the 22.x releases, LangRef instead said the result "is undefined if the
  value was not originally written using a store of the same type" (LangRef.rst at
  19.1.0, 20.1.0, 21.1.0, 22.1.0, and 22.1.8:11686-11688).
- **Fragments:** Outside every headline fragment. `instrOk` in `equiv_F0`/`F1`/`F0fr`/
  `F1fr` admits no `alloca`, `load`, or `store`; F2 has no memory because `instrF3`
  applies only at `3 ≤ k`. F3--F6(fr), including full F6's `equiv_F6F_stmt`, exclude
  these widths through `memTyOk`'s `byteWidth`, which allows only `i8`, `i16`, `i32`,
  and `i64`; the programs instead use `i1`, `i4`, `i12`, `i65`, or `i128`.
- **Proved:** For the first three programs, Vellvm proves `obs_D0012` (`.ret i64 5`),
  `obs_D0012b` (`.ret i32 4084`), and `obs_D0012c` (`.ret i32 0`), by `vstep` in
  `Equiv/Sim/Examples/D0012.lean`, `Equiv/Sim/Examples/D0012b.lean`, and
  `Equiv/Sim/Examples/D0012c.lean`. LLVM2Lean at `runAt … Orc.zero` proves
  `D0012_llvm2lean` (i64 poison), `D0012b_llvm2lean` (i32 poison), and
  `D0012c_llvm2lean` (UB, `br` on poison), by `decide +kernel` in
  `Equiv/Differences/D0012Prog.lean`. Axioms: `propext`, `Classical.choice`, and
  `Quot.sound`.

### D-0013: a read before the write of an `initializes` argument: the caller's value in Vellvm, poison in LLVM2Lean

- **Class:** V-deviation: Vellvm ignores `initializes`, despite the rule its own tests expect.
- **Programs:** `differences/D-0013.ll`
- **Vellvm:** Vellvm in Lean terminates with `i32 9`, the caller's stored value. `initializes` is
  parsed (`Vellvm/Syntax/LLVMAst.lean:246`, `PARAMATTR_Initializes`; Rocq:
  `src/rocq/Syntax/LLVMAst.v:226`) but has no semantics: nothing in `Vellvm/Semantics` reads it.
  Vellvm's tests list it as not enforced and this control as failing (`tests/ub/README.md:82`,
  `tests/ub/README.md:142`); the test quotes the rule and asserts `i32 poison`
  (Vellvm's `tests/ub/call-ptr-attrs.ll:23-26`, Vellvm's `tests/ub/call-ptr-attrs.ll:391`).
- **LLVM2Lean:** Returns `ret poison` (one outcome): bytes in an `initializes` range start
  unmarked, and a read of an unmarked byte gives poison (`LLVM2Lean/IR/Sem/Access.lean`).
- **LLVM:** `LangRef c46feed:1867-1884` says each byte of the range starts “not initialized”;
  loading such a byte returns poison. The callee loads before it stores, so it returns poison.
- **Fragments:** Outside every fragment: `defOk` and `callOk` in `equiv_F0`, `equiv_F1`,
  `equiv_F0fr`, and `equiv_F1fr` admit no parameter or return attributes (`Fragment.lean`).
  `defX` and `callX` in F2 to F6 and F2fr to F6fr, the fragments of `equiv_F2` to `equiv_F5`,
  `equiv_F2fr` to `equiv_F4fr` and `equiv_F6a`, and full `equiv_F6F` through `equiv_F6F_stmt`
  (`FragmentX.lean`, `GlueF6FullParts.lean`), also admit none; `declOk` admits only `immarg`.
- **Proved:** LLVM2Lean (`Equiv/Differences/D0013.lean`): `D0013_llvm2lean` (`i32 poison`)
  and `D0013_llvm2lean_control` (without `initializes`, `i32 9`) at `IR.runAt`, by
  `decide +kernel` on `Exec.run` and `Exec.runAt_of_done`. Vellvm
  (`Equiv/Sim/Examples/D0013.lean`): `Equiv.Sim.Examples.D0013.obs_D0013`, with
  `ObsV (interpreter [] D0013) (.fin {} (.ret (DVALUE_I 32 (repr 32 9))))`, by `vstep`.

### D-0014: `byval`: Vellvm passes the pointer itself and makes no copy; LLVM2Lean copies the pointee at the call

- **Class:** V-deviation: Vellvm ignores `byval`'s hidden-copy semantics.
- **Programs:** `differences/D-0014.ll`
- **Vellvm:** It reports `Program terminated with: none` on all eight corpus files. The write
  probe returns `i32 1`, because the callee's store reaches the caller. `PARAMATTR_Byval`
  occurs only in the syntax (`Vellvm/Syntax/LLVMAst.lean:214`;
  `src/rocq/Syntax/LLVMAst.v:194`), and no semantic file names it, so the call passes the
  caller's pointer and nothing reads the pointee.
- **LLVM2Lean:** It reports UB on all eight corpus files: null dereference, out-of-bounds
  access, poison pointer, or misaligned access, depending on the program. The write probe
  returns `ret 0`. `abiCheck` checks the read of the pointee
  (`LLVM2Lean/IR/Sem/Frame.lean`) and `makeCopies` makes the hidden copy
  (`LLVM2Lean/IR/Sem/Step.lean`).
- **LLVM:** `LangRef c46feed:1361-1378` says `byval` makes a hidden copy between caller and
  callee, interpreted as `memcpy` with the pointee type's allocation size. The callee thus
  cannot modify the caller's value; copying from null, out of bounds, or poison is UB like
  the corresponding `memcpy`.
- **Fragments:** Outside every headline fragment: `defOk`/`callOk` and `defX`/`callX` admit
  no parameter or return attributes, while `declOk` admits only `immarg`. `param_attrs`
  alone excludes the write probe at F3–F6.
- **Proved:** `Equiv/Differences/D0014.lean` proves `D0014_llvm2lean` (UB) and
  `D0014_llvm2lean_control` (a valid `byval align 4` from an `alloca` returns), by
  `decide +kernel` via `Exec.run` and `Exec.runAt_of_done`. `Equiv/Sim/Examples/D0014.lean`
  proves `obs_D0014` by symbolic execution of `TopLevel.interpreter`, observing `ret void`
  (`DVALUE_None`).

### D-0015: `range` on a vector parameter: Vellvm ignores it, LLVM2Lean applies it element-wise

- **Class:** V-deviation: Vellvm deviates from LLVM's element-wise `range` semantics.
- **Programs:** `differences/D-0015.ll`
- **Vellvm:** Terminates with `i32 0`: `value_attr_range` matches only scalar `DVALUE_I`, so a
  vector passes unchanged (`Vellvm/Semantics/Attributes.lean:161-166`, applied at
  `Vellvm/Semantics/Attributes.lean:211`; vectors are not covered at
  `Vellvm/Semantics/Attributes.lean:140-144`; `src/rocq/Semantics/Attributes.v:152`,
  `src/rocq/Semantics/Attributes.v:213`).
- **LLVM2Lean:** At the default oracle, UB “argument 0 violates noundef”: `checkAttrs` uses
  `rangeEmpty` and `Val.poisonInts` to poison every integer leaf of the empty range, so `noundef`
  on the poison value is UB (`LLVM2Lean/IR/Sem/Frame.lean`).
- **LLVM:** `LangRef c46feed:1945-1960` converts values outside the range to poison, defines the
  empty range as `0,0`, and applies `range` element-wise to vector parameters. With `noundef`, any
  undefined or poison bits make the call UB (`LangRef c46feed:1727-1731`).
- **Fragments:** Outside every headline: `defOk` and `callOk` admit no parameter or return
  attributes, and `intTy` excludes vectors; `defX` and `callX` likewise admit none, with `declOk`
  allowing only `immarg` (`param_attrs` alone at F2..F6).
- **Proved:** `Equiv/Differences/D0015.lean`: `D0015_llvm2lean` proves UB at `IR.runAt` by
  `decide +kernel` using `Exec.run` and `Exec.runAt_of_done`. `Equiv/Sim/Examples/D0015.lean`:
  `obs_D0015` proves `i32 0` by symbolic execution of `TopLevel.interpreter` (`vstep` through
  loads, `VLoad.lean`).

### D-0016: a non-byte-sized load whose padding bits are poison, under `!noundef`: Vellvm drops the padding, LLVM2Lean reads poison (UB)
- **Class:** V-deviation: Vellvm follows the pinned store rule but departs from its load rule.
- **Programs:** `differences/D-0016.ll`
- **Vellvm:** Termination is `none`: `concat_bytes_Z_mixed` keeps only the low `extra`
  bits of the last byte, so the poison high bits never reach the value
  (`Vellvm/Semantics/MemoryBytes.lean:416-431`;
  `src/rocq/Semantics/MemoryBytes.v:548-565`).
- **LLVM2Lean:** Reports UB (`!noundef: the loaded value is poison`): the load is a
  byte-sized load followed by `trunc nuw`, poison if a truncated bit is nonzero;
  `!noundef` on poison is UB (`LLVM2Lean/IR/Spec/Inst.lean`,
  `LLVM2Lean/IR/Sound/Value.lean`).
- **LLVM:** `LangRef c46feed:12472-12479` defines the load as the next larger byte-sized
  load followed by `trunc nuw`, with poison if any truncated bit is nonzero;
  `LangRef c46feed:12461-12465` makes `!noundef` on an ill-defined value UB.
- **Fragments:** Outside every headline fragment: `mdOk` rejects `!noundef`
  (`Fragment.lean`), and `instrOk` admits no `alloca`, `load`, or `store`. The wider
  fragments apply `mdOk` to every instruction and restrict `memTyOk` via `byteWidth`
  (`FragmentX.lean`).
- **Proved:** `Equiv/Differences/D0016.lean` proves `D0016_llvm2lean` (UB) at
  `IR.runAt` by `decide +kernel`, using `Exec.run` and `Exec.runAt_of_done`.
  `Equiv/Sim/Examples/D0016.lean` proves `obs_D0016`, `ret void` (`DVALUE_None`),
  by symbolic execution of `TopLevel.interpreter` through `vload`/`vstep`
  (`VLoad.lean`), with argv `[]`.

### D-0017: `noalias` arguments: Vellvm ignores them, LLVM2Lean makes an access not based on the argument UB

- **Class:** V-deviation: Vellvm omits a constraint that LLVM2Lean enforces.
- **Programs:** `differences/D-0017.ll`
- **Vellvm:** terminates with `i32 12`; `PARAMATTR_Noalias` exists only in the syntax
  (`Vellvm/Syntax/LLVMAst.lean:221`; `src/rocq/Syntax/LLVMAst.v:201`), and no semantic
  file names it.
- **LLVM2Lean:** reports UB (`9/9`): “noalias: a byte modified and accessed both through
  the parameter and not”, because of the `noalias` parameter shadow in
  `LLVM2Lean/IR/Sem/State.lean` (`ParamShadow.access`, `naAccess`).
- **LLVM:** `LangRef c46feed:1508-1520` says that locations accessed through pointers based
  on a `noalias` argument and modified during the call must not also be accessed through
  pointers not based on the argument; other such accesses make the behavior undefined.
- **Fragments:** Outside every fragment: `defOk` and `callOk` (`Fragment.lean`), and `defX`
  and `callX` (`FragmentX.lean`), admit no parameter or return attributes; `declOk` admits
  only `immarg`.
- **Proved:** `Equiv/Differences/D0017.lean`: `D0017_llvm2lean` (UB) and
  `D0017_llvm2lean_control` (two distinct objects, `i32 9`) at `IR.runAt`;
  `Equiv/Sim/Examples/D0017.lean`: `obs_D0017` (`i32 12`) by symbolic execution of
  `TopLevel.interpreter`.

### D-0018: `!tbaa`: Vellvm ignores it, LLVM2Lean makes accesses that alias against their tags UB

- **Class:** V-deviation: Vellvm returns normally where LLVM specifies undefined behavior.
- **Programs:** `differences/D-0018.ll`
- **Vellvm:** Terminates with `i32 9`. Metadata is kept only as syntax; no semantic file under
  `Vellvm` or `src/rocq` mentions `tbaa`.
- **LLVM2Lean:** Reports UB when the `i32` load with tag `!5` reads byte 0 of block 5, whose last
  write is a store with noalias tag `!8` (`LangRef c46feed:7594-7600`). The check is in
  `LLVM2Lean/IR/AliasMd/Judge.lean` (`touchByte`); the UB tier is in
  `LLVM2Lean/IR/AliasMd/Tiers.lean`.
- **LLVM:** “If memory accesses alias even though they are noalias according to `!tbaa` metadata,
  the behavior is undefined.” (`LangRef c46feed:7595-7600`)
- **Fragments:** Outside every headline fragment. F0/F1 and F0fr/F1fr exclude `alloca`, `load`, and
  `store` via `instrOk`, and their `mdOk` admits no `!tbaa`; F2–F6, their `fr` variants, and full
  F6 require `mdOk` on every instruction (`Fragment.lean`, `FragmentX.lean`).
- **Proved:** `Equiv/Differences/D0018.lean`: `D0018_llvm2lean_run`,
  `D0018_llvm2lean_control`, and `walkC_viol` cover the run and two-`alloca` control;
  `D0018_llvm2lean_aa` and `not_aaOk_of_reach` prove `AAOkAt` at `@main` fails, with every
  violation a `noalias` pair. The UB tier is executable evidence only, by `decide +kernel` on
  `Exec.run` and `Exec.runAt_of_done`. `Equiv/Sim/Examples/D0018.lean`: `obs_D0018` proves
  Vellvm’s result `i32 9` by symbolic execution of `TopLevel.interpreter`.

### D-0019: the result of `puts`: Vellvm returns an `i8` 0 for `i32 @puts`, LLVM2Lean an `i32` the environment chooses (1 at the default oracle)

- **Class:** V-deviation: Vellvm's result has width `i8` rather than the declared `i32`.
- **Programs:** `differences/D-0019.ll`
- **Vellvm:** stdout is `Hello world!\n` and termination is `i8 0`: `puts` returns
  `DVALUE_I 8 0`, an `i8` for a function declared `i32`
  (`Vellvm/Semantics/Libraries.lean:127`; `src/rocq/Semantics/Libraries.v:100`).
- **LLVM2Lean:** at the default oracle, stdout is `Hello world!\n` and the result is `i32 1`.
  `execStdio` returns `(j + 1) mod 2^31`, with `j` the environment's answer
  (`LLVM2Lean/IR/Sem/Libc/Stdio.lean` (`execStdio`)). Environment answers
  `0, 4294967294` instead give `i32 0`, so the value itself is both-allowed.
- **LLVM:** `LangRef c46feed:14319-14320` says nothing specific about `puts`, but the call's
  value must have the declared result type `i32`. C17 7.21.7.9p3 says `puts` "returns EOF if
  a write error occurs; otherwise it returns a nonnegative value". Any nonnegative `i32`,
  including 0, is allowed, but an `i8` value is not an `i32`: Vellvm's result is ill-typed.
- **Fragments:** Outside every headline fragment: `callOk` needs a defined callee and `tleOk`
  rejects declarations; F2/F3's `tleX` allows no globals or declarations. F4–F6(fr), including
  full F6's `equiv_F6F_stmt`, exclude the program through `outputUnused` in `defX`, because the
  `puts` result is used.
- **Proved:** `Equiv/Differences/D0019.lean`: `D0019_llvm2lean_det` proves `i32 1` at
  `Orc.zero`; `D0019_llvm2lean_zero` proves `i32 0` at
  `Orc.ofList [] [0, 4294967294]`, by `decide +kernel` on `Exec.run` and
  `Exec.runAt_of_done`. `Equiv/Sim/Examples/D0019.lean`: `obs_D0019` symbolically executes
  `TopLevel.interpreter` using `vstepG` and `VRetype.lean`, proving stdout `Hello world!\n`
  and `puts`'s `i8 0`. It uses argv `[]`; `main` uses neither `argc` nor `argv`.

### D-0020: values computed from addresses differ (Vellvm's one allocator vs LLVM2Lean's oracle layouts)

- **Class:** both-allowed: LLVM does not fix object placement, so each side's observation is
  permitted.
- **Programs:** `differences/D-0020.ll`
- **Vellvm:** The `alloca` address truncated to `i32` yields `i32 44`; `ptr_cmp_objects`'s pointer
  comparisons yield `i32 3`. One deterministic allocator chooses the next free address above the
  greatest key, rounded to the alignment (`Vellvm/Semantics/Handlers/Memory.lean:75-80`
  (`next_key_with_alignment`); `src/rocq/Semantics/Handlers/Memory.v:54`).
- **LLVM2Lean:** `IR.runAt … Orc.zero` yields `ret 48`; the start-linked CLI's default yields
  `ret 80`, and `ptr_cmp_objects` yields `ret 1`. Block addresses are oracle choices
  (`LLVM2Lean/IR/Memory/Mem.lean`), with layout decoding in
  `LLVM2Lean/IR/Memory/Layout.lean`. The CLI runs `runProgram`
  (`LLVM2Lean/IR/Sem/Run.lean`) and `Start.link`
  (`LLVM2Lean/IR/Sem/Libc/Start.lean`); the start code uses `startVec` for `argv`/`envp` and places
  C-library data before `main`'s `alloca`, while `IR.runAt` runs the unlinked module. Oracle lists
  `0,0,44` and `0,0,0,0,0,0,4096,4100` reach Vellvm's `ret 44` and `ret 3`, respectively.
- **LLVM:** `LangRef c46feed:12304-12309` requires at least an `alloca`'s requested alignment but
  otherwise lets the target choose any convenient boundary. Nothing fixes where an object is
  placed, so an address read by `ptrtoint` (`LangRef c46feed:4036-4037`) or `icmp` is an
  implementation choice.
- **Fragments:** `D-0020.ll`/`ptraddr.ll` are in F6 and F6fr only; `ptr_cmp_objects.O0.ll` is in
  none. Below F6, `opOk`/`opF6` exclude `ptrtoint`; from F3, `Equiv.FragX.argvUnused`,
  `Equiv.Corr.argvUnusedD`, and `Equiv.Corr.argvUnusedL` exclude argv pointer bytes;
  `equiv_F6_stmt` and `equiv_F6F_stmt` carry F6's allowance, while F6fr has no statement on `main`.
- **Proved:** `Equiv/Differences/D0020.lean` proves `D0020_llvm2lean` (`ret 48`), `D0020_e3`
  (`ret 44`), `D0020_pco_llvm2lean` (`ret 1`), and `D0020_pco_e3` (`ret 3`), using `IR.runAt`,
  explicit oracle lists, and `Exec.runAt_of_done`. `Equiv/Differences/Vellvm/D0020.lean` proves
  `obs_D0020` (`ret 44`) by symbolic execution with `vstep` and `ObsV` of `TopLevel.interpreter`.

### D-0021: a `tail`/`musttail` callee that reads its caller's `alloca`: defined in Vellvm, UB in LLVM2Lean (named reading)

- **Class:** L-deviation (named): a step-2 reading checked against LLVM's optimiser.
- **Programs:** `differences/D-0021.ll`
- **Vellvm:** Returns `i32 42` on the source programs and `poison` on optimised variants where
  LLVM deleted the store. `ANN_tail` has no semantics, so the caller's frame remains live during
  the call (`Vellvm/Syntax/LLVMAst.lean:737`; `src/rocq/Syntax/LLVMAst.v:704`).
- **LLVM2Lean:** Reports UB: “load from a caller's alloca during a tail call (LLVM reads the call
  as not accessing it)”, via `tailAllocaMsg` (`LLVM2Lean/IR/Memory/Mem.lean`). This is the named
  reading “Tail callees reading the caller's `alloca`”: BasicAA answers NoModRef and DSE deletes
  the store (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`).
- **LLVM:** Both markers imply that the callee does not access values derived from the caller's
  stack frame, covering allocas, `va_args`, and byval arguments. No UB or poison consequence for
  violating this implication is stated (`LangRef c46feed:14193-14200`).
- **Fragments:** No headline fragment contains it: `callOk`/`instrOk` bar it from F0, F1, F0fr and
  F1fr, and F2 has no memory. For F3–F6(fr), `callX` allows `tail` only without an `alloca` and
  never allows `musttail`; full F6 also requires `InF6`.
- **Proved:** Vellvm: `obs_D0021` (`ret 42`) in `Equiv/Differences/Vellvm/D0021.lean`. LLVM2Lean:
  `D0021_llvm2lean` (UB), control `D0021_llvm2lean_ctl` (`ret 42`), and mutation `prog_not_ret`
  in `Equiv/Differences/D0021.lean`.

### D-0022: a defined function's `noalias` result into storage the caller knows

- **Class:** scope: LLVM2Lean's `unsupported` makes no claim, so the sides do not disagree on a
  claimed outcome.
- **Programs:** `differences/D-0022.ll`.
- **Vellvm:** returns `i32 2`. `noalias` has no semantic effect: `PARAMATTR_Noalias` exists only in
  the syntax (`Vellvm/Syntax/LLVMAst.lean:221`; `src/rocq/Syntax/LLVMAst.v:201`).
- **LLVM2Lean:** returns `unsupported`: “noalias on a defined function's result: a non-null result
  (no consequence in LangRef)”. `CalleeLate` rejects every such result and combines the definition's
  attribute with the call site's (`LLVM2Lean/IR/Sem/Step.lean` (`CalleeLate.why?`, `callResult`,
  `CalleeLate.of`)). Earlier versions reported UB for results into storage the caller knows.
- **LLVM:** `LangRef c46feed:1528-1538` says a result `noalias` acts like a system memory
  allocation, returning storage disjoint from every other object accessible to the caller. It states
  no consequence for breaking this; the UB sentence at `LangRef c46feed:1514-1515` concerns accesses
  during the function's execution.
- **Fragments:** Outside every headline fragment. `protoRet` and `defOk` in `Fragment.lean` exclude
  return attributes in F0/F1, and `defX` in `FragmentX.lean` excludes them in F2–F6.
- **Proved:** `obs_D0022` in `Equiv/Differences/Vellvm/D0022.lean` proves Vellvm's `ret 2` by
  symbolic execution. `D0022_llvm2lean` in `Equiv/Differences/D0022.lean` proves the `unsupported`
  error; control `D0022_llvm2lean_ctl` proves `ret 2` without `noalias`, with mutation
  `prog_not_ret`. Each side uses three standard axioms.

### D-0023: `memory(none)`, `nofree`, `norecurse`, `returned` broken: Vellvm ignores them, LLVM2Lean gives UB (allowlist rule 9)

- **Class:** L-deviation: these are named step-2 readings, checked against LLVM's
  optimiser, for breaches to which LangRef assigns no consequence.
- **Programs:** differences/D-0023.ll, differences/D-0023-b.ll
- **Vellvm:** Vellvm in Lean returns `i32 2`, `i32 0`, `i32 0`, `i32 4` on the
  first program and `i32 0` on the second. It ignores the breaches because
  `FNATTR_Memory`, `FNATTR_Nofree`, `FNATTR_Norecurse`, and `PARAMATTR_Returned`
  occur only in the syntax: `Vellvm/Syntax/LLVMAst.lean:388`, `:338`, `:347`,
  `:221`; `src/rocq/Syntax/LLVMAst.v:306`, `:315`, `:362`, `:205`.
- **LLVM2Lean:** It gives UB for reads and writes under `memory(none)`, a `nofree`
  free, a `norecurse` cycle, and a `returned` mismatch. The checks are
  `noneReadWhy` and `fnNofreeWhy` in `LLVM2Lean/IR/Sem/State.lean`, `enterActive`
  in `LLVM2Lean/IR/Sem/Frame.lean`, and `returnedArgsBad` in
  `LLVM2Lean/IR/Sem/Step.lean`, with the call-site form in
  `LLVM2Lean/IR/Own/CallBody.lean`. They implement “Readings checked against
  LLVM's optimiser” in `../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`, allowlisted
  as rule 9 in `corpus/allowlist.txt`.
- **LLVM:** LangRef c46feed states `returned` at :1625-1633, `memory(none)` at
  :2309-2344, `nofree` at :2435-2445, and `norecurse` at :2520-2530, but gives no
  consequence for breaking them; `returned` is “not checked or enforced”.
- **Fragments:** Both programs lie outside every headline fragment: `equiv_F0`,
  `equiv_F1`, `equiv_F0fr`, and `equiv_F1fr` exclude them through `inertFnAttr`
  and `defOk`, while F2 to F6, F2fr to F6fr, and
  `equiv_F6F_stmt` use `fnAttrOk`, `defX`, and `callX`, with `declOk` admitting
  only `immarg`. The `nofree` declaration/free in D-0023-b.ll is also excluded by
  `declOk`/`declOkD` and, at F6, `noNofreeDef`.
- **Proved:** Vellvm: `obs_D0023` (`ret 2`) in `Equiv/Differences/Vellvm/D0023.lean`
  and `obs_D0023_b` (`ret 0`) in `Equiv/Differences/Vellvm/Variants.lean`, by
  symbolic execution with `vstep` and `ObsV` of `TopLevel.interpreter`. LLVM2Lean:
  `D0023_llvm2lean` (the `memory(none)` UB), `D0023_llvm2lean_ctl` (`ret 2`
  without `memory(none)`), and `prog_not_ret` in `Equiv/Differences/D0023.lean`,
  using the fuelled driver at `IR.runAt … Orc.zero`, `decide +kernel`, and
  `Exec.runAt_of_done`.

### D-0024: a poison pointer passed as `dereferenceable_or_null`: no effect in Vellvm, UB in LLVM2Lean
- **Class:** V-deviation: LangRef lacks an explicit poison rule, but the “exactly one”
  reading and LLVM’s code imply UB.
- **Programs:** `differences/D-0024.ll`
- **Vellvm:** observes `Program terminated with: none` on all three reproducers.
  `attr_is_noundef` omits `dereferenceable_or_null`
  (`Vellvm/Semantics/Attributes.lean:79-82`; `src/rocq/Semantics/Attributes.v:58`), and
  `assert_attrs_dereferenceable` handles only `DVALUE_Pointer`
  (`Vellvm/Semantics/Attributes.lean:339-343`; `src/rocq/Semantics/Attributes.v:351`),
  so a poison argument passes.
- **LLVM2Lean:** reports UB at the default oracle on all three: argument 0 is a poison
  pointer violating `dereferenceable_or_null(4)`. `checkAttrs` in
  `LLVM2Lean/IR/Sem/Frame.lean` performs the check; its comments cite the implied read
  of `dereferenceable` (`LangRef c46feed:1613-1616`).
- **LLVM:** `LangRef c46feed:1672-1683` says a pointer is exactly one of
  `dereferenceable(<n>)` or `null` in address space 0; poison is neither.
  `dereferenceable` explicitly implies `noundef` (`LangRef c46feed:1660-1662`), whereas
  `_or_null` implies dereferenceability only for non-null pointers
  (`LangRef c46feed:1857-1858`). LLVM’s `llvm/lib/Analysis/ValueTracking.cpp` treats
  such an argument as noundef (`:8414-8418`), and `mustTriggerUB` holds
  (`:8892-8897`, `:8938-8942`).
- **Fragments:** Outside all fragments: `defOk`/`callOk` and `defX`/`callX` admit no
  parameter or return attributes; `declOk` admits only `immarg`, and
  `equiv_F6F_stmt` requires `InF6`.
- **Proved:** `Equiv/Differences/D0024.lean`: `D0024_llvm2lean` proves UB at `IR.runAt`.
  `Equiv/Sim/Examples/D0024.lean`: `Equiv.Sim.Examples.D0024.obs_D0024` proves the
  Vellvm observation of `ret void`.

### D-0025: attribute breaches the pin makes UB (a write under `memory(...)` right `read`, a free through a `nofree` parameter): Vellvm ignores them, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm misses UB that the pinned LangRef requires.
- **Programs:** `differences/D-0025.ll`
- **Vellvm:** Terminates with `i32 1`; its own UB tests for these attribute breaches also fail.
  `FNATTR_Memory` (`Vellvm/Syntax/LLVMAst.lean:388`; `src/rocq/Syntax/LLVMAst.v:362`) and
  `PARAMATTR_Nofree` (`Vellvm/Syntax/LLVMAst.lean:223`; `src/rocq/Syntax/LLVMAst.v:203`)
  occur only in the syntax, so neither affects execution.
- **LLVM2Lean:** Reports UB: "memory(...): the function writes memory it may not access",
  through `accessCheck` and `Act.forbids` (`LLVM2Lean/IR/Sem/State.lean`). A free through
  the `nofree` parameter reports: "nofree: a free through a pointer based on a nofree parameter
  during the call", via `Act.freeRule` in the same file.
- **LLVM:** `LangRef c46feed:2334-2336` makes writing under `memory(read)` immediate UB,
  including writing back the same value; `LangRef c46feed:2363-2366` applies the default
  access kind to globals. `LangRef c46feed:1582-1586` makes freeing a `nofree` parameter's
  underlying object before return or unwind UB.
- **Fragments:** Outside every headline fragment. In F0/F1/F0fr/F1fr, `inertFnAttr`, `defOk`,
  and `callOk` admit no parameter or return attributes; in F2..F6 and their `fr` variants,
  `fnAttrOk`, `defX`, and `callX` admit none either, while `declOk` admits only `immarg`.
- **Proved:** `Equiv/Differences/D0025.lean`: `D0025_llvm2lean` (UB) and
  `D0025_llvm2lean_control` (without `memory(read)`, `i32 1`), by `decide +kernel`.
  `Equiv/Sim/Examples/D0025.lean`: `obs_D0025` (`i32 1`), by symbolic execution.

### D-0026: `alloca` or global of a type whose store size is below its alloc size allocates the store size in Vellvm, so an access past the store size leaves the block

- **Class:** V-deviation: Vellvm allocates less than the allocation size used by GEP.
- **Programs:** `differences/D-0026.ll`, `differences/D-0026-b.ll`
- **Vellvm:** Both programs have UB. `alloca` reserves `NumElements ×` the store size
  (3 bytes for `i24`), via `generate_poison_bytes` and `allocate_dtyp`
  (`Vellvm/Semantics/Implementations/Memory.lean:134-135`,
  `Vellvm/Semantics/Implementations/Memory.lean:147-153`; Rocq
  `src/rocq/Semantics/Implementations/Memory.v:99-100`,
  `src/rocq/Semantics/Implementations/Memory.v:112-117`), while GEP strides by the
  alloc size (4 bytes) (`Vellvm/Semantics/Operations/Gep.lean:67-68`,
  `sequential_stride`; Rocq `src/rocq/Semantics/Operations/Gep.v:49-50`), so element
  1 (offsets 4-6) lies past the 6-byte block. Globals take the same path:
  `allocate_global` is `alloca (g_typ g) 1 none`
  (`Vellvm/Semantics/TopLevel.lean:173-179`; Rocq
  `src/rocq/Semantics/TopLevel.v:129-135`), so `global i24` gets 3 bytes and byte 3
  is outside it.
- **LLVM2Lean:** Both programs return 7. `allocaStep` sets
  `size := n * t.allocSize` (`LLVM2Lean/IR/Sem/Step.lean`), using `Ty.allocSize`
  (`LLVM2Lean/IR/Memory/DataLayout.lean`). `initModule` allocates `g.ty.allocSize`
  through `Mem.allocGlobal` (`LLVM2Lean/IR/Sem/Run.lean`,
  `LLVM2Lean/IR/Memory/Mem.lean`), so the accesses remain in bounds.
- **LLVM:** `LangRef c46feed:12297` says `alloca` allocates
  `sizeof(<type>)*NumElements`, and `LangRef c46feed:12951` says GEP steps by the
  allocation size, rounded up to ABI alignment. An array reaches its last element
  by GEP, so `sizeof` is the alloc size; Vellvm's two rules disagree. Global variables
  define allocated regions (`LangRef c46feed:798-799`) with the allocation size and
  alignment (`LangRef c46feed:903-905`); together with GEP's stride, this implies
  byte 3 of `global i24` is inside its region. That size inference does not follow
  from `LangRef c46feed:798-799` alone.
- **Fragments:** Outside every headline fragment. `equiv_F0`, `equiv_F1`, and their
  fr variants exclude these instructions and globals through `intTy`, `instrOk`, and
  `tleOk`; `equiv_F2` has no memory, and F3 to F6 and their fr
  variants exclude `i24` through `memTyOk`'s `byteWidth`. Even inside,
  `RunHypF3.BadAllocEnd` and `F6.BadPlace` would exclude a store-size access.
- **Proved:** `D0026_llvm2lean`, `D0026_b_llvm2lean`, `D0026_b_ctl`,
  `progBOut_run`, and `D0026_b_out` are in `Equiv/Differences/D0026.lean`;
  `obs_D0026` and `obs_D0026_b` are in `Equiv/Differences/Vellvm/D0026.lean`.

### D-0027: the padding of a global's initialiser is poison in Vellvm, zero in LLVM2Lean

- **Class:** both-allowed: LangRef is silent, and LLVM2Lean's zero padding is a named reading.
- **Programs:** `differences/D-0027.ll`
- **Vellvm:** Vellvm in Lean observes UB; `vellvm -i` reports "Branching on poison" at
  `D-0027.ll:8`. A global is initialised by storing its value
  (`Vellvm/Semantics/TopLevel.lean:234-253`, store at `:253`;
  `src/rocq/Semantics/TopLevel.v:198-216`), and serialisation fills padding with poison bytes
  (`Vellvm/Semantics/MemoryBytes.lean:126-132`, `accumulate_padding`, and `:249-254`;
  `src/rocq/Semantics/MemoryBytes.v:108-114` and `:354`).
- **LLVM2Lean:** Observes `ret 0` in 9/9 runs. `encodeInit` zero-fills padding
  (`LLVM2Lean/IR/Memory/Encode.lean`, `encodeInit`), used by
  `LLVM2Lean/IR/Memory/Mem.lean`. The reading "Padding of a global's initialiser" is named in
  `../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`; the pairs test is
  `init_padding` (`LLVM2Lean/Tests/IR/Sem/Pairs.lean`).
  No LLVM2Lean oracle reaches Vellvm's behaviour: padding is deterministically zero, while
  Vellvm's UB is refined by every behaviour.
- **LLVM:** `LangRef c46feed:796ff` ("Global Variables") gives no rule for an initialiser's
  padding; only a `store` fills an aggregate's padding "with undef"
  (`LangRef c46feed:12579-12580`). `zeroinitializer` "is always exactly equivalent to using
  explicit zero initializers" (`LangRef c46feed:5325-5329`). The padding's content is therefore
  open; Vellvm reads the store rule into initialisers (poison, stronger than undef), while
  LLVM2Lean names its reading (zero). LLVM2Lean is the more defined side, so it adds no UB.
- **Fragments:** Outside every headline fragment (0 of 2 programs in F0..F6fr): `tleOk` in
  `Fragment.lean` admits no global, excluding F0/F1 and their `fr` variants; `tleX` in
  `FragmentX.lean` excludes globals and declarations from F2/F3 at `4 ≤ k`, and `padFree` in
  `globalOk` excludes F4..F6 and their `fr` variants. Full F6's `equiv_F6F_stmt` (`equiv_F6F`,
  `GlueF6FullParts.lean`) keeps it out by the premise `InF6`.
- **Proved:** `D0027_llvm2lean` (`ret 0`) in `Equiv/Differences/D0027.lean`, proved at
  `IR.runAt … Orc.zero` with the fuelled driver, `decide +kernel`, and `Exec.runAt_of_done`;
  `obs_D0027` (UB) in `Equiv/Differences/Vellvm/D0027.lean`, by symbolic execution with `vstep`
  and `ObsV` of `TopLevel.interpreter`, using `argv ["todo"]`.

### D-0028: `llvm.lifetime.start`/`end` are not interpreted by Vellvm; LLVM2Lean ends the object's lifetime

- **Class:** scope: Vellvm makes no claim on programs calling `llvm.lifetime.*`, so this is not a
  difference proper.
- **Programs:** `differences/D-0028.ll`, `differences/D-0028-b.ll`
- **Vellvm:** Both programs stop with no result: `Uninterpreted Call` (void return, one dvalue),
  exit 2. `llvm.lifetime.*` is absent from `intrinsic_table`
  (`Vellvm/Semantics/IntrinsicsDefinitions.lean:280ff`;
  `src/rocq/Semantics/IntrinsicsDefinitions.v:284ff`), leaving an external call for the driver,
  which stops (`VellvmDriver/Interpreter.lean:102-107`; `src/ml/interpreter.ml:95-101`).
- **LLVM2Lean:** D-0028.ll returns poison; D-0028-b.ll is UB with “store to a stack object outside
  its lifetime”. Calls dispatch through `LLVM2Lean/IR/Sem/Intrinsic.lean` to `Mem.lifetime` in
  `LLVM2Lean/IR/Memory/Mem.lean`; `eraseRange` erases the object's contents at `lifetime.start`.
- **LLVM:** `LangRef c46feed:24637-24705` defines `llvm.lifetime.start`/`end`; after `start`, the
  object “has an uninitialized value” (`LangRef c46feed:24660-24662`). A load from a stack object
  outside its lifetime returns poison, and a store is UB (`LangRef c46feed:3830-3832`).
- **Fragments:** None contain these programs. `callOk` requires a defined callee for F0/F1(fr);
  `tleX` excludes F2/F3(fr), and `declOk` excludes F4–F6(fr), including full F6's
  `equiv_F6F_stmt`, because `llvm.lifetime.*` is absent from `libDecls`.
- **Proved:** `D0028_llvm2lean` (`ret poison`) and `D0028_store_after_end` (lifetime UB), in
  `Equiv/Differences/D0028.lean`. Vellvm's `obs_D0028` and `obs_D0028_sae`
  (`noClaim .vExternalCall`), with mutations `not_obs_D0028_ret5`, `not_obs_D0028_ub`,
  `not_obs_D0028_sae_ub`, and `not_obs_D0028_sae_ret6`, are in
  `Equiv/Differences/Vellvm/D0028.lean`.

### D-0029: an access through a `readonly`/`readnone` pointer argument: Vellvm ignores the attribute, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm omits UB required by LLVM's pointer-argument attributes.
- **Programs:** `differences/D-0029.ll`
- **Vellvm:** Vellvm in Lean terminates with `i32 1`, as does Vellvm. The attributes
  `PARAMATTR_Readonly` and `PARAMATTR_Readnone` occur only in the syntax, not the
  semantics (`Vellvm/Syntax/LLVMAst.lean:240`, `:239`;
  `src/rocq/Syntax/LLVMAst.v:220`, `:219`), so Vellvm ignores them.
- **LLVM2Lean:** Reports UB (`readonly: a store through the parameter`) for the store and
  UB (`readnone: an access through the parameter`) for the load and store wrappers,
  because of `LLVM2Lean/IR/Sem/State.lean` (`ParamShadow.access`).
- **LLVM:** LangRef says readnone pointer arguments forbid reads and writes, and readonly
  pointer arguments forbid writes (`LangRef c46feed:1822-1823`,
  `LangRef c46feed:1830-1831`).
- **Fragments:** Outside every headline fragment (F0–F6fr): `defOk`, `callOk`, `defX`, and
  `callX` admit no parameter or return attributes; `declOk` admits only `immarg`.
- **Proved:** `Equiv/Differences/D0029.lean`: `D0029_llvm2lean` (UB) and
  `D0029_llvm2lean_control` (without `readonly`, `i32 1`);
  `Equiv/Sim/Examples/D0029.lean`: `Equiv.Sim.Examples.D0029.obs_D0029`
  (Vellvm returns `i32 1`).

### D-0030: an access after the call through a copy of an argument whose provenance `captures(...)` does not capture: Vellvm ignores it, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm omits a UB rule stated by the current LLVM LangRef.
- **Programs:** `differences/D-0030.ll`, where the callee stashes its `ptr captures(address)`
  argument in a global and `main` loads through the copy after the call.
- **Vellvm:** Terminates with `i32 5`. `PARAMATTR_Captures` occurs only in the syntax, so the
  interpreter ignores the attribute (`Vellvm/Syntax/LLVMAst.lean:247`;
  `src/rocq/Syntax/LLVMAst.v:227`).
- **LLVM2Lean:** Gives UB, “captures: an access through the argument after the call ended”,
  because `rootsForbid` forbids such accesses (`LLVM2Lean/IR/Sem/State.lean`, `rootsForbid`).
- **LLVM:** LangRef c46feed:3909-3912 says that accesses based on an argument whose provenance
  is not captured cause UB after the function returns or unwinds; if only read provenance is
  captured, only stores cause UB. The example at c46feed:3934-3940 is D-0030.ll.
- **Fragments:** Outside every headline fragment: `defOk` and `defX` admit no parameter
  attributes, while F0/F1 also exclude `alloca`, `load`, and `store` through `instrOk`
  (`Fragment.lean`, `FragmentX.lean`).
- **Proved:** `D0030_llvm2lean` (UB) and `D0030_llvm2lean_control` (`i32 5`) in
  `Equiv/Differences/D0030.lean`; Vellvm's `Equiv.Sim.Examples.D0030.obs_D0030` (`ret i32 5`)
  in `Equiv/Sim/Examples/D0030.lean`.

### D-0031: a volatile or atomic first write to a byte of an `initializes` range: Vellvm ignores the attribute, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm accepts a first write that LLVM declares undefined.
- **Programs:** `differences/D-0031.ll`
- **Vellvm:** Vellvm in Lean terminates with `i32 1`, as does `vellvm -i`.
  `PARAMATTR_Initializes` exists only in the syntax, so execution ignores it
  (`Vellvm/Syntax/LLVMAst.lean:246`, `src/rocq/Syntax/LLVMAst.v:226`).
  Vellvm's own volatile and atomic assertions expect UB but observe `i32 0`.
- **LLVM2Lean:** At the default oracle, the program and its wrappers give UB:
  “initializes: an atomic or volatile write to a byte not yet initialized”.
  The access policy's `atomicWrite` enforces this
  (`LLVM2Lean/IR/Spec/MemModel/Policy.lean`, `atomicWrite`).
- **LLVM:** `LangRef c46feed:1878-1882` says that storing a not-yet-initialized
  byte of the range with a volatile or atomic write is undefined. LLVM 20.1.0's
  `LangRef.rst:1709-1711` only requires a non-volatile, non-atomic first write,
  without stating a consequence, so this rule is newer.
- **Fragments:** `defOk` excludes the parameter attribute and `instrOk` excludes
  `store`; F2–F6 use `defX`, which also excludes it, and `store volatile` fails
  `accessAnnOk`. Thus `equiv_F6F_stmt` keeps the program out as well.
- **Proved:** `Equiv/Differences/D0031.lean` proves `D0031_llvm2lean` (UB at
  `IR.runAt`) and `D0031_llvm2lean_control` (`i32 1` without the attribute),
  using `Exec.run` and `Exec.runAt_of_done`. `Equiv/Sim/Examples/D0031.lean`
  proves `Equiv.Sim.Examples.D0031.obs_D0031`, observing `ret i32 1`.

### D-0032: a free, during the call, of a `nofreeobj` argument's object: Vellvm ignores the attribute, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm parses `nofreeobj` but does not enforce it.
- **Programs:** `differences/D-0032.ll`
- **Vellvm:** Termination is `Program terminated with: i32 7`. `PARAMATTR_Nofreeobj`
  (`Vellvm/Syntax/LLVMAst.lean:235`; `src/rocq/Syntax/LLVMAst.v:215`) occurs only in
  the syntax, so the attribute has no semantic effect.
- **LLVM2Lean:** The result is UB: "nofreeobj: a free of a nofreeobj parameter's object
  during the call". `Act.freeRule` enforces this through `Act.forbidsFree` in
  `LLVM2Lean/IR/Sem/State.lean`.
- **LLVM:** `LangRef c46feed:1595-1598` says "the underlying object of the argument cannot be
  freed during the execution of the function", and that a free must happen-before function entry
  or function exit must happen-before the free, "otherwise the behavior is undefined."
- **Fragments:** Outside every fragment: `defOk`, `defX`, and `equiv_F6F_stmt` admit no parameter
  attribute, while `tleOk` admits no declaration, keeping the program out of F0–F6fr.
- **Proved:** `Equiv/Differences/D0032.lean`: `D0032_llvm2lean` (UB) and
  `D0032_llvm2lean_control` (without `nofreeobj`, `i32 7`), by `decide +kernel`.
  `Equiv/Sim/Examples/D0032.lean`: `Equiv.Sim.Examples.D0032.obs_D0032`, proved by
  `vstepx`, observing `ret i32 7`.

### D-0033: `uitofp`/`sitofp` from an integer wider than 32 bits (to `float`) or 64 bits (to `double`): Vellvm wraps the integer before rounding, LLVM2Lean rounds it correctly

- **Class:** V-deviation: Vellvm wraps the integer before rounding instead of rounding it directly.
- **Programs:** `differences/D-0033.ll` (four checks; correct rounding returns 15).
- **Vellvm:** It returns `i32 0`: none of the four checks gives the correctly rounded value.
  For example, `uitofp i33 4294967297 to float` gives 1.0, and
  `sitofp i33 2147483648 to float` gives -2^31. `Uitofp`/`Sitofp` apply
  `Floats.Float32.of_intu/of_int` or `Floats.Float.of_longu/of_long` to
  `Integers.repr 32|64 (unsigned|signed x)`, reducing the integer modulo 2^32 or 2^64
  before rounding (`Vellvm/Semantics/Operations/Conversion.lean:117-155`, especially
  lines 123, 131, 142, 147; `src/rocq/Semantics/Operations/Conversion.v:183-224`,
  especially lines 192, 200, 213, 218; `Vellvm/Numeric/Floats.lean:340-351`, `:497-508`;
  `src/rocq/Numeric/Floats.v:380-388`, `:1162-1170`). Correct rounding differs exactly
  when `uitofp` has `x ≥ 2^k`, or `sitofp` has `x ∉ [-2^(k-1), 2^(k-1))`, where
  `k = 32` for `float` and `k = 64` for `double`.
- **LLVM2Lean:** It returns `i32 15`. `FP.itofp` rounds the whole integer, using
  `x.toInt` or `x.toNat`, to nearest with ties to even, through `itofpVal`
  (`LLVM2Lean/IR/Value/Float/Basic.lean` (`FP.itofp`);
  `LLVM2Lean/IR/Sem/Float.lean` (`itofpVal`)).
- **LLVM:** LangRef says that `uitofp` interprets its operand as an unsigned integer and
  converts it to the corresponding floating-point value, rounding if it cannot be
  represented exactly; `sitofp` says the same for a signed quantity
  (`LangRef c46feed:13424-13427`, `:13471-13474`). The default rounding mode is
  round-to-nearest (`LangRef c46feed:4338-4343`).
- **Fragments:** No headline fragment contains it: F0/F1 have no FP type, F2–F4(fr)
  allow `float`/`double` only at `5 ≤ k`, and `FragX.opF5` admits these conversions
  only from at most 32 bits to `float` and 64 bits to `double`. Accordingly,
  `Whole.GlueF5.itofpFits_of_width` derives `Sim.InstrFloat.ItofpFits` only for those widths,
  `Whole.F5Mutations.not_inF5_D0033` checks exclusion from F5, and `equiv_F5_stmt` has
  no premise for this program.
- **Proved:** `Equiv/Differences/D0033.lean` contains `vellvm_uitofp_float`,
  `vellvm_uitofp_double`, `vellvm_sitofp_float`, `vellvm_sitofp_double`,
  `characterisation_sample`, `sample_counts`, `D0033_llvm2lean`, and
  `D0033_llvm2lean_control`; the sample characterises agreement on 340 inputs, with
  `sample_counts` recording 169 disagreements, and both program theorems return `i32 15`.
  `Equiv/Differences/D0033All.lean` proves `itofp_agree_iff : ItofpAgreeIff` for every
  width `w ≥ 1`, every in-range operand, both signednesses, and both formats, superseding
  the sample characterisation. `Equiv/Sim/Examples/D0033.lean` proves `obs_D0033`,
  giving Vellvm's whole-program result `i32 0`.

### D-0034: fast-math `nnan`/`ninf` with a NaN or infinite operand or result: Vellvm ignores the flags, LLVM2Lean gives poison

- **Class:** V-deviation: Vellvm ignores fast-math flags that LLVM2Lean enforces.
- **Programs:** `differences/D-0034.ll`
- **Vellvm:** Vellvm in Lean terminates with `i32 0`; the `fcmp` is false, as without the flag.
  `OP_FBinop`, `OP_Fneg` and `OP_FCmp` drop their fast-math lists
  (`Vellvm/Semantics/Denotation.lean:311-325`, `src/rocq/Semantics/Denotation.v:301-315`), while
  `Fpext` and `Fptrunc` drop theirs (`Vellvm/Semantics/Operations/Conversion.lean:191`,
  `Vellvm/Semantics/Operations/Conversion.lean:200`; `src/rocq/Semantics/Conversion.v:273`,
  `src/rocq/Semantics/Conversion.v:285`). The flags occur only in the syntax
  (`Vellvm/Syntax/LLVMAst.lean:458-470`, `Vellvm/Syntax/LLVMAst.lean:550-552`).
- **LLVM2Lean:** LLVM2Lean reports UB, `br on poison`. `fcmpVal` yields poison under `ninf`
  for an infinite operand; arithmetic and conversions use `flagCands`, `fnegCands`,
  `fpcastCands` and `itofpVal` (`LLVM2Lean/IR/Sem/Float.lean`), and `asCond` makes a
  poison `br` condition UB (`LLVM2Lean/IR/Sem/Step.lean`). `fast`, `reassoc`, `arcp` and
  `afn` on arithmetic, and value flags on `phi`/`select`/`call`, are `unsupported`
  (`LLVM2Lean/Frontend/Elab/Func.lean`); no difference is shown there.
- **LLVM:** `LangRef c46feed:4469-4477` says `nnan` produces poison if an argument or the
  result would be NaN, and `ninf` does likewise for +/-Inf. `LangRef c46feed:5550-5559`
  makes a poison `br` condition immediate undefined behavior. LLVM 20.1.0 has the same
  flag text (`LangRef.rst:3886-3894`), so this is not a version difference.
- **Fragments:** Only the unflagged, agreeing `ctl_noflag.ll` control is in F5, F6, F5fr and
  F6fr; `D-0034.ll` is outside every headline fragment. `intTy` excludes F0/F1(fr), `tyOk`
  excludes F2–F4(fr), and `opF5`'s `fm.isEmpty` excludes the F5/F6 statement and full-F6
  fragments (`OP_Select`'s `fm.isEmpty` excludes `select_nnan.ll`).
- **Proved:** `Equiv/Differences/D0034.lean`: `D0034_llvm2lean` (UB) and
  `D0034_llvm2lean_control` (`i32 0` without `ninf`), by `decide +kernel` at `IR.runAt`;
  `Equiv/Sim/Examples/D0034.lean`: `obs_D0034` (`i32 0`, `ninf` ignored), by symbolic
  execution.

### D-0035: a silent cycle in a `mustprogress` function or loop: Vellvm diverges, LLVM2Lean gives UB

- **Class:** V-deviation: LangRef makes the silent cycle UB, while Vellvm only diverges.
- **Programs:** differences/D-0035.ll
- **Vellvm:** It produces no observation: D-0035.ll and the six corpus variants run forever,
  the two spin programs after printing `1`; loop metadata is not read by the semantics.
  `FNATTR_Mustprogress` occurs only in syntax (`Vellvm/Syntax/LLVMAst.lean:380`,
  `Vellvm/Syntax/ShowAST.lean:506`, `Vellvm/Syntax/ReprAST.lean:821`;
  `src/rocq/Syntax/LLVMAst.v:354`), so the interpreter's infinite `iter` yields no result.
  Vellvm also lists `willreturn`/`mustprogress` non-termination as untested
  (Vellvm's `tests/ub/README.md:162-166`).
- **LLVM2Lean:** It reports UB, “mustprogress: a silent cycle in a mustprogress activation”, on all
  seven programs, with stdout `1` on the two spin programs. After fuel exhaustion, `Exec.mpAfter`
  searches for a silent cycle and reports a hit as UB; `Exec.mpAfter_sound` proves this sound for
  `MPViol`/`LoopMPViol`, which `HasUB` treats as UB (`LLVM2Lean/IR/Progress/Detect.lean`,
  `../../llvm2lean/Interp.lean` (`Prepared.run`), `LLVM2Lean/IR/Progress/Violation.lean`). The
  loop-metadata reading is in `../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`: it
  only settles which loop owes progress when latches disagree, answering `unsupported` there. The
  corpus loops instead have one latch and one self-referential `distinct` metadata node containing
  `llvm.loop.mustprogress`.
- **LLVM:** `LangRef c46feed:2960-2973` requires a `mustprogress` function to return, unwind,
  or interact observably with the environment; otherwise “the behavior is undefined”
  (`LangRef c46feed:2968-2969`). The carve-out for a callee not marked `mustprogress`
  that never returns (`LangRef c46feed:2970-2972`) does not apply: the cycle contains no call.
  Loop metadata likewise requires termination, unwinding, or observable interaction and
  “corresponds to the `mustprogress` function attribute” (`LangRef c46feed:8785-8789`).
  That text has no consequence sentence of its own, so LLVM2Lean reads the attribute's
  contract and UB sentence into it. “The loop may be removed” is sound for a loop that
  does not terminate only if the violation is UB.
- **Fragments:** No program belongs to F0–F6fr or full F6. `mustprogress` is not inert:
  `fnAttrOk` excludes it from `equiv_F0`, `equiv_F1`, `equiv_F0fr`, and `equiv_F1fr`
  (`Fragment.lean`); `defX`'s `fnAttrOk` does so for F2 to F6, F2fr to F6fr, and full F6's
  `equiv_F6F_stmt` (`FragmentX.lean`, `GlueF6FullParts.lean`).
- **Proved:** `Equiv/Differences/D0035.lean` proves `D0035_llvm2lean`,
  `D0035_llvm2lean_hasUB`, and `D0035_llvm2lean_control` using `Exec.mpAfter_sound`;
  `Equiv/Differences/Vellvm/D0035.lean` proves silent divergence in `obs_D0035` and
  excludes every finite observation in `D0035_not_fin`. `Equiv/Differences/D0035Corpus.lean`
  proves `spinCppNt_llvm2lean`, `spinCCond_llvm2lean`, the O0/O1/O2/O2nv
  `isqrt_llvm2lean` results, `spinCppNt_stdout`, `spinCCond_stdout`, the empty isqrt
  stdout results, and the `*_control` results.
  `Equiv/Differences/Vellvm/D0035SpinCRun.lean` proves `obs_spinc`, `bs49_bytes`, and
  `obs_spinc_not_fin`; `Equiv/Differences/Vellvm/D0035SpinCppRun.lean` proves
  `obs_spincpp`, `bs49_bytes`, and `obs_spincpp_not_fin`.
  `Equiv/Differences/Vellvm/D0035Isqrt{O0,O1,O2,O2nv}Run.lean` proves `obs_isqrtO0`,
  `obs_isqrtO1`, `obs_isqrtO2`, `obs_isqrtO2nv`, and `not_fin_isqrt*`.
  Loop and mutation lemmas are in `Equiv/Differences/Vellvm/D0035SpinC.lean`
  (`spin_loopSpins`, `spin_n1_stays`, `spin_n0_exits`, `entry_add`),
  `Equiv/Differences/Vellvm/D0035SpinCpp.lean` (`spin_loopSpins`, `spin_k1_stays`,
  `cmp_k3`, `spin_k0_exits`, `spin_k2_exits`, `entry_add`), and
  `Equiv/Differences/Vellvm/D0035Isqrt{O0,O1,O2,O2nv}.lean` (`isqrt_bodySpins`,
  `isqrt_callSpins`, `y_osc`/`xy_osc`, `mutation_n4_exits`, `eval_add_argc2`).
  The end-to-end proofs use `Equiv/Sim/VOutDiv.lean` (`ObsV_out_div`) and
  `Equiv/Sim/VCallDiv.lean` (`obs_main_spins`, `callSpins_of_body`,
  `bodySpins_of_blocks`/`_of_call`).

### D-0036: an `alloca` of `2^63` bytes or more: Vellvm allocates it, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm's defined semantics returns 0 for a program LangRef makes UB.
- **Programs:** `differences/D-0036.ll`
- **Vellvm:** The tree allocates the block and returns `i32 0`, but execution tries to materialise
  all `2^66 - 4` bytes and does not finish. The count is taken unsigned, `allocate_dtyp` creates
  `count × store size` poison bytes without a size check, and infinite pointers never run out
  (`Vellvm/Semantics/Denotation.lean:597-599`, `src/rocq/Semantics/Denotation.v:595`,
  `Vellvm/Semantics/Implementations/Memory.lean:147-153`,
  `src/rocq/Semantics/Implementations/Memory.v:112-117`,
  `Vellvm/Semantics/Implementations/IPtrInfinite.lean:38`). No `OOME` is raised.
- **LLVM2Lean:** UB `"alloca of 2^63 bytes or more"`: `allocaStep` checks `count × allocSize`
  against `Mem.maxAlloc = 2^63` before choosing an address, and `Mem.alloca` repeats the check
  (`LLVM2Lean/IR/Sem/Step.lean` (`allocaStep`), `LLVM2Lean/IR/Memory/Mem.lean`
  (`Mem.maxAlloc`, `Mem.alloca`)).
- **LLVM:** `LangRef c46feed:3794-3800` makes an allocated object larger than the largest signed
  index-type integer (`2^63 - 1` here) UB; `LangRef c46feed:12321-12323` also makes `alloca`
  undefined when stack space is insufficient.
- **Fragments:** No fragment F0..F6fr contains it: `instrOk` admits no `alloca`, F2/F2fr have no
  memory, and the `instrF3` path through `allocaAlignOk` rejects the count. Full F6's
  `equiv_F6F_stmt` retains the same `InF6` premise.
- **Proved:** `D0036_llvm2lean` and `prog_why` (`Equiv/Differences/D0036.lean`, via
  `Exec.runAt_of_done`); `obs_D0036` (`Equiv/Differences/Vellvm/D0036.lean`, via
  `Equiv.Sim.VAlloc.allocate_dtyp_run`).

### D-0037: the value of `freeze` on poison: Vellvm returns 0, LLVM2Lean returns an oracle choice (0 at `Orc.zero`)

- **Class:** both-allowed: any fixed value is permitted, and some LLVM2Lean oracle reaches
  Vellvm's behaviour.
- **Programs:** `differences/D-0037.ll`, `differences/D-0037-b.ll`,
  `differences/D-0037-ptr.ll`
- **Vellvm:** It returns `i32 0` for `D-0037.ll` and `D-0037-ptr.ll` (the frozen pointer is
  null); for `D-0037-b.ll` it prints `AAAAAAAA`, `AAAA`, `AAAAAAAA` and returns `i32 13242`.
  `freeze_base` draws a value for a poison operand, and the executable `DrawE` handler answers
  `default_dvalue_of_dtyp`, which is 0 (`Vellvm/Semantics/Operations/Freeze.lean:67-69`,
  `Vellvm/Semantics/Handlers/Draw.lean:42-44`,
  `Vellvm/Semantics/DynamicValues.lean:1390-1391`; Rocq:
  `src/rocq/Semantics/Operations/Freeze.v:52-54`,
  `src/rocq/Semantics/Handlers/Draw.v:27`). The draw is uninterpreted in Vellvm's denotation:
  the choice is the handler's.
- **LLVM2Lean:** At `Orc.zero`, the three programs return `i32 0`, `i32 13242`, and `i32 0`,
  respectively. `D-0037.ll` returns `i32 3` at `orc3`, and `D-0037-ptr.ll` returns `i32 5` at
  `orc5`. At `orc100`, `D-0037-b.ll` ends in UB, “poison argument to a library function”, so the
  choice changes how the run ends. `freezeVal` takes one internal choice per scalar leaf
  (`chooseInts`) and replaces each poison leaf by its choice
  (`LLVM2Lean/IR/Sem/Inst.lean` (`freezeVal`, `chooseInts`), `LLVM2Lean/IR/Value/Int.lean`
  (`Val.freezeWith`)).
- **LLVM:** `LangRef c46feed:14110-14112` says: “If the argument is `undef` or `poison`,
  `freeze` returns an arbitrary, but fixed, value of type `ty`. Otherwise, this instruction is a
  no-op”. Any value is allowed, 0 included.
- **Fragments:** `D-0037.ll` and the related `freeze.ll`, `flags_poison.ll`, and
  `freezepoison.ll` are in `F0fr`–`F6fr`, and `D-0037-b.ll` is in `F4fr`–`F6fr`; scalar `freeze`
  requires `fr` (`OP_Freeze x => fr && …`, `Fragment.lean`, `FragmentX.lean`). `D-0037-ptr.ll`
  is in none because `frzNoPtr` (`FragmentX.lean`) keeps `freeze ptr` out for R_F3's `NoNoprov`
  invariant; the `equiv_F0fr`–`equiv_F4fr` statements claim only E2 at `Orc.zero` (E-0006), and
  `F5fr` and `F6fr` have no statement.
- **Proved:** `Equiv/Ops/Freeze.lean`: `freeze_agree_zero`, `freeze_poison_int_reach`, and
  `freeze_poison_int_gap`. `Equiv/Differences/D0037.lean`: `D0037_llvm2lean`,
  `D0037_llvm2lean_orc3`, `D0037b_llvm2lean`, and `D0037b_llvm2lean_orc100`, at `IR.runAt`.
  Vellvm's whole-program sides are `obs_D0037` in `Equiv/Differences/Vellvm/D0037.lean` and
  `obs_D0037_b` in `Equiv/Differences/Vellvm/D0037B.lean`, by symbolic execution with `vstep`.
  Pointer results are `vrun_freeze_ptr_good`, `freeze_ptr_step`, and `freeze_ptr_poison_gap` in
  `Equiv/Sim/FreezePtrFr.lean`; `D0037Ptr_llvm2lean` and `D0037Ptr_llvm2lean_orc5` in
  `Equiv/Differences/D0037Ptr.lean`; and `obs_D0037Ptr` in
  `Equiv/Differences/Vellvm/D0037Ptr.lean`. The whole-program LLVM2Lean theorems pin only the
  run's end (return value or UB); earlier output events remain existential.

### D-0038: an access through an `inttoptr` result beyond the one object it is based on: Vellvm reads the next global (wildcard provenance), LLVM2Lean gives UB

- **Class:** V-deviation: LangRef makes the access UB; LLVM2Lean follows it, and Vellvm
  defines it.
- **Programs:** `differences/D-0038.ll`
- **Vellvm:** returns `i32 7`, the low half of `@g5`, which the infinite-memory layout
  places right after `@g4`. `inttoptr` gives wildcard provenance via
  `int_to_ptr … wildcard_prov` (`Vellvm/Semantics/Implementations/Memory.lean:169`;
  `src/rocq/Semantics/Implementations/Memory.v:133`). Wildcard provenance “can access anything”
  (`access_allowed`, `Vellvm/Semantics/Implementations/Provenance.lean:60-62`;
  `src/rocq/Semantics/Implementations/Provenance.v:37-42`), and `Read_byte` checks only that
  (`Vellvm/Semantics/Implementations/Memory.lean:596-603`), so every byte is read from
  whatever object holds it.
- **LLVM2Lean:** gives UB “out-of-bounds access” on every run. The static slice has only
  `ptrtoint @g4` as contributor, so the result resolves to `@g4`’s block
  (`LLVM2Lean/IR/Sem/Operand.lean` (`provRes`)). `Mem.check` then rejects offset 4 plus 8
  bytes against size 8 (`LLVM2Lean/IR/Memory/Mem.lean` (`Mem.check`)).
- **LLVM:** `LangRef c46feed:3838-3840` requires every access’s pointer to be associated
  with its address range. A pointer is associated with values it is based on
  (`LangRef c46feed:3842-3843`), including all contributors to an `inttoptr` result
  (`LangRef c46feed:3869-3871`); a global’s address covers its storage
  (`LangRef c46feed:3845-3846`). Only `@g4` contributes here, so bytes 8–11 lie outside
  the associated range. `LangRef c46feed:3788-3792` likewise makes reading `@g5` through
  a pointer not based on `@g5` undefined.
- **Fragments:** `D-0038.ll` and its `inttoptr` variants are in F6 and F6fr only
  (`inttoptr`, `opF6`); the `gep_span.ll` control is in F4–F6 (+fr). `opOk` excludes
  `inttoptr` from F0–F5, while `NoWildAccess` (`BadWild`), a conjunct of `RunHypF6`,
  keeps these programs out of `equiv_F6_stmt` and `equiv_F6F_stmt`; F6fr has no statement.
- **Proved:** `D0038_llvm2lean` (UB) and `prog_why` (“out-of-bounds access”) in
  `Equiv/Differences/D0038.lean`; `obs_D0038` (`ret 7`) in
  `Equiv/Differences/Vellvm/D0038.lean`.

### D-0039: `malloc`'s alignment: Vellvm returns 8-aligned blocks, LLVM2Lean 16-aligned ones; an `align 16` access to the second block is UB in Vellvm, defined in LLVM2Lean

- **Class:** both-allowed: each side chooses an alignment LangRef leaves open and applies the
  `align` rule to the address it chose.
- **Programs:** differences/D-0039.ll
- **Vellvm:** UB, “Store with overestimated alignment”, at the `align 16` store. `malloc` uses
  alignment 8 for every size, and allocation rounds the next free address to that alignment, so
  the second block is 8 mod 16 and fails the check
  (`Vellvm/Semantics/Implementations/Memory.lean:362-365`,
  `Vellvm/Semantics/Handlers/Memory.lean:75-80`; Rocq:
  `src/rocq/Semantics/Implementations/Memory.v:352-355`). The gap and low-bits variants both
  return `i32 8`.
- **LLVM2Lean:** `ret 7`; the gap and low-bits variants return 16 and 0. `malloc`, `calloc` and
  `realloc` request alignment 16 (`LLVM2Lean/IR/Sem/Libc/Stdlib.lean`), while `place` rounds
  addresses using `maxAlign := 16` for x86-64 (`LLVM2Lean/IR/Memory/Mem.lean` (`place`,
  `Target.layout`)). The documented reason is `alignof(max_align_t)` on x86-64 Linux.
- **LLVM:** LangRef fixes no alignment for `malloc`'s result; it names `malloc` only as a C
  allocator-family function (LangRef c46feed:2124-2127). The declarations lack `allocalign`,
  whose result must have the specified alignment or be null (LangRef c46feed:1802-1808).
  Overestimating an access's alignment is UB (LangRef c46feed:12545); each side applies that
  rule to its own address.
- **Fragments:** D-0039.ll is outside every headline fragment: `i128` fails `memTyOk`'s
  `byteWidth`, and `align 16` fails `alignOk` in `accessAnnOk`. The `ptrtoint` variants are in
  F6/F6fr only but are excluded by `AddrAdmissible`'s `BadPlace` malloc arm;
  `F6FullAA.equiv_F6F_aa_stmt` replaces that arm with `NoRelocObs`.
- **Proved:** `Equiv/Differences/D0039.lean`: `D0039_llvm2lean`,
  `D0039_llvm2lean_gap`, `D0039_llvm2lean_low4`; `Equiv/Differences/Vellvm/D0039.lean`:
  `obs_D0039`; `Equiv/Differences/D0039E3.lean`: `E3_D0039`,
  `D0039_llvm2lean_mallocfail`, `not_agree_zero`, `not_libOk_orcFail`. E3 is reached only
  through a failing `malloc`, giving null-pointer UB in LLVM2Lean, not when both allocations
  succeed.

### D-0040: `contract` on an `fmul`→`fadd`/`fsub` chain: Vellvm never fuses, LLVM2Lean returns either the fused `fma` (rounded once) or the unfused result

- **Class:** both-allowed (LLVM2Lean allows more): LLVM permits both the fused and
  separately rounded results, while Vellvm observes only the latter.
- **Programs:** `differences/D-0040.ll`
- **Vellvm:** It returns `i32 1`, the unfused result: `OP_FBinop fop _` drops the
  fast-math list (`Vellvm/Semantics/Denotation.lean:311-325`;
  `src/rocq/Semantics/Denotation.v:301-315`), and `eval_fop` rounds each operation.
- **LLVM2Lean:** At the default oracle it returns `i32 1`; other contraction choices
  return either that unfused value or fused `i32 0`. `elabFmf` records `contract`
  (`LLVM2Lean/Frontend/Elab/Func.lean`), and `fbinCVal` chooses with `FVM.either`
  between `contrCands` (one-rounding `FP.fma`) and the instruction's own candidates
  (`LLVM2Lean/IR/Sem/Float.lean`).
- **LLVM:** `LangRef c46feed:4539-4543` says `contract` allows floating-point
  contraction, such as fusing a multiply followed by an addition into an FMA. This is
  a permission, so both the fused result and the separately rounded result remain
  allowed.
- **Fragments:** Both programs lie outside every headline fragment. `equiv_F0`,
  `equiv_F1`, and their `fr` variants have no FP type; `equiv_F2`–`equiv_F4(fr)`
  admit `double` only at `5 ≤ k`; and the F5/F6 fragments reject `contract` through
  `opF5`'s `fm.isEmpty`.
- **Proved:** `fbinC_reach64` and `fbinC_reach32` (`Equiv/Ops/Float.lean`) show that
  Vellvm's unfused result is reachable at some oracle, excluding `nnan`/`ninf` and
  assuming oracle-free contraction candidates. `D0040_llvm2lean_own` and
  `D0040_llvm2lean_fused` (`Equiv/Differences/D0040.lean`) prove `i32 1` at
  `Orc.zero` and `i32 0` at `[0, 0, 1]`; `obs_D0040`
  (`Equiv/Differences/Vellvm/D0040.lean`) proves Vellvm returns `i32 1`.

### D-0041: a load or store through a function's address: Vellvm gives each function an 8-byte slot, so the access is defined; LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm adds storage that LangRef does not, while LLVM2Lean follows
  LangRef.
- **Programs:** `differences/D-0041.ll`, `differences/D-0041-b.ll`
- **Vellvm:** The load returns `i32 0`; the store program returns `i32 7` because the call still
  runs `@f`. Every declared or defined non-intrinsic function receives `alloca (DTYPE_Base
  DTYPE_Pointer) 1`, an ordinary writable 8-byte block whose address is the function's, for
  declarations and definition prototypes alike (`Vellvm/Semantics/TopLevel.lean:218-226`,
  `Vellvm/Semantics/TopLevel.lean:281`; `src/rocq/Semantics/TopLevel.v:184-189`,
  `src/rocq/Semantics/TopLevel.v:235`). Loads and stores through `@f` access that block like a
  global's.
- **LLVM2Lean:** The load is UB with “out-of-bounds access”; the store is UB with “store to
  read-only memory”. A function's address is a zero-byte `.func` code block (`allocFunc`), which is
  read-only (`BlockMeta.readOnly`), and `Mem.check` rejects these accesses
  (`LLVM2Lean/IR/Memory/Mem.lean`). The manual states that an access through a function pointer is
  out of bounds (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Instructions/Calls.lean`).
- **LLVM:** LangRef requires every memory access to use a pointer associated with the access's
  address range, on pain of UB (`LangRef c46feed:3838-3857`). A function's address is not among the
  associated ranges, and a function is not an allocated object (`LangRef c46feed:3784-3788`). The
  prefix-data exception (`LangRef c46feed:1980-2018`) does not apply: these functions have no
  `prefix`, and the accesses are at offset 0.
- **Fragments:** Both reproducers are outside every headline fragment: `instrOk` excludes their
  `load`/`store` from F0/F1 and F0fr/F1fr. In F2–F6, F2fr–F6fr, and full F6 (`equiv_F6F_stmt`),
  `atomX` requires global identifiers to occur in `gl`, which holds only global variables, so
  `instrF3` rejects accesses through `@f`.
- **Proved:** `obs_D0041` and `obs_D0041_b` in `Equiv/Differences/Vellvm/D0041.lean`;
  `D0041_llvm2lean`, `D0041_llvm2lean_b`, `prog_not_ro`, and `progB_not_oob` in
  `Equiv/Differences/D0041.lean`; `D0041_llvm2lean_all` and `D0041_llvm2lean_b_all` in
  `Equiv/Differences/D0041AllOracle.lean`. `not_E3` and `not_E3_b` in
  `Equiv/Differences/D0041E3.lean` show that no LLVM2Lean oracle reaches Vellvm's behaviour;
  `E3_ctl` proves the agreeing call control.

### D-0042: `free` of a pointer that is not the start of a live `malloc` block: Vellvm frees by address (whatever block is there), LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm deviates from the C library rule for `free`, as in D-0004.
- **Programs:** `differences/D-0042.ll`
- **Vellvm:** `D-0042.ll`, `free_oob16.ll`, `dfree.ll`, and `dfree_direct.ll` return `i32 1`;
  the control returns `i32 0`, with no UB. After the null test (`handle_free`,
  `Vellvm/Semantics/Implementations/Memory.lean:338-349`), `Free` looks up `ptr_to_int p`
  and frees the root at that address (`Vellvm/Semantics/Implementations/Memory.lean:660-670`;
  `src/rocq/Memory.v:642-651`). Thus `p + 16` frees the block starting there, and a stale `p`
  frees a block reusing its address; it is UB only when no root is at that address.
- **LLVM2Lean:** `D-0042.ll` and `free_oob16.ll` are UB because the pointer is not the start of
  its block; `dfree_direct.ll` is UB for double free. `dfree.ll` returns 2 because the second
  block is placed elsewhere, and the control returns 0. `Mem.free` looks up the pointer's block
  and rejects a nonzero offset (`LLVM2Lean/IR/Memory/Mem.lean` (`Mem.free`), called by
  `LLVM2Lean/IR/Sem/Libc/Base.lean` (`freeChecked`)).
- **LLVM:** `LangRef c46feed:2121-2141` says `free` “frees the block of memory specified by
  `allocptr`” but does not define its precondition. C17 7.22.3.3p2 gives no action for null;
  otherwise, behavior is undefined if the argument matches no pointer earlier returned by a
  memory management function or the space has been deallocated. Thus `p + 16` and stale `p`
  are invalid.
- **Fragments:** `D-0042.ll`, `dfree.ll`, and `free_oob16.ll` are in F6 and F6fr only; below F6,
  `freeOk` requires each freed pointer to be a `malloc` result, while F6 drops it under
  `noNofreeDef`. `dfree_direct.ll` and `free_start.ll` are in F4..F6 (+fr); outside
  `equiv_F0..F3(fr)` there is no declaration (`tleOk`, `tleX`), and inside the run hypothesis
  `FreeOk` excludes bad frees (no `GlueF4.BadFree` on Vellvm's run).
- **Proved:** `Equiv/Differences/D0042.lean` proves `D0042_llvm2lean`,
  `D0042_llvm2lean_dfree`, and `D0042_llvm2lean_start` at `IR.runAt … Orc.zero` using
  `decide +kernel` and `Exec.runAt_of_done`. `Equiv/Differences/Vellvm/D0042.lean` proves
  `obs_D0042`, `obs_D0042_free_oob16`, `obs_D0042_dfree`, and `obs_D0042_dfree_direct` by
  symbolic execution. The heap-level statement for both sides is in `Equiv/Ops/MemDiff.lean`.
  At D-0047's failing-`malloc` oracle, LLVM2Lean reaches Vellvm's behaviour for `dfree` and
  `dfree_direct` (`E3_dfree`, `E3_dfreeDirect`, `Equiv/Differences/D0042E3.lean`).

### D-0044: a zero-byte `load`/`store` through a freed, dead, out-of-bounds or null pointer: Vellvm accesses no byte, LLVM2Lean gives UB

- **Class:** V-deviation: Vellvm defines the access while LLVM2Lean gives UB.
- **Programs:** `differences/D-0044.ll`, `differences/D-0044-b.ll`,
  `differences/D-0044-c.ll`, `differences/D-0044-d.ll`, `differences/D-0044-ctl.ll`.
- **Vellvm:** `i32 0` on (a)-(d) and the control. A `load`/`store` accesses bytes one by
  one over `get_consecutive_ptrs p (store_size_dtyp t)`; that list is empty for a zero-size
  type, so no byte or block is checked (`read_bytes`, `write_bytes`;
  `Vellvm/Semantics/Implementations/Memory.lean:90-115`;
  `src/rocq/Semantics/Implementations/Memory.v:57-81`). With one byte, (a)-(d) are UB
  ("Reading from unallocated memory.", "Writing to unallocated memory").
- **LLVM2Lean:** At the default oracle, (a) is UB "use after free", (b) "out-of-bounds access",
  (c) "store to a stack object outside its lifetime", and (d) "null pointer dereference";
  the control returns 0. `Mem.check` tests null first, then sends `n = 0` to `checkZero`;
  `zeroRefused`/`zeroRefusal` give UB for freed blocks, out-of-bounds offsets, and stores to
  dead blocks, while exactly one past the end remains in bounds
  (`LLVM2Lean/IR/Memory/Mem.lean`: `Mem.check`, `Mem.checkZero`, `Mem.zeroRefused`,
  `Mem.zeroRefusal`, `Mem.zeroUB`).
- **LLVM:** For (b) and (d), no text gives UB: an access needs a pointer associated with its
  address range (`LangRef c46feed:3838-3840`), and a zero-byte access has an empty range,
  which even null, "associated with no address", satisfies (`LangRef c46feed:3849`). LangRef
  says nothing about zero-size `load`/`store` (`LangRef c46feed:12358-12560`). Zero-length
  `llvm.memcpy`/`memmove`/`memset` are no-ops modulo argument attributes
  (`LangRef c46feed:16706`, `:16814`, `:16867`, `:16920`) and require well-defined pointers
  only when `<len>` is nonzero (`LangRef c46feed:16709-16710`). For (a) and (c), the result
  turns on whether this is an access: accessing an allocated object that is not alive is UB
  (`LangRef c46feed:3820-3822`), and storing to it remains UB
  (`LangRef c46feed:3830-3832`).
- **Fragments:** Outside every headline fragment: `instrOk` admits no `load`/`store` in
  F0/F1/F0fr/F1fr, and F2/F2fr have no memory. In F3..F6 and F3fr..F6fr, `memTyOk`,
  `memTyD`, and `memTyL` exclude zero-size parts, so `memTyL_storeSize_pos` makes every
  access at least one byte; this also excludes zero-size `alloca`, `getelementptr`, and
  global types.
- **Proved:** `Equiv/Differences/Vellvm/D0044.lean` proves `obs_D0044`, `obs_D0044_b`,
  `obs_D0044_c`, `obs_D0044_d`, and `obs_D0044_ctl`, each `ret 0`, by symbolic execution
  (`vstep`, `ObsV` of `TopLevel.interpreter`). `Equiv/Differences/D0044.lean` proves
  `D0044_llvm2lean_a`, `D0044_llvm2lean_b`, `D0044_llvm2lean_c`, `D0044_llvm2lean_d`, and
  `D0044_llvm2lean_ctl` with the outcomes above, using `runAt … Orc.zero`, `decide +kernel`,
  and `Exec.runAt_of_done`; mutations are `progA_not_ret` through `progD_not_ret` and
  `ctl_not_ub`. The `hpos : 0 < t.storeSize` premise excludes this case from
  `load_agree_scalar`, `load_agree_leaves`, and `store_agree`.

### D-0045: an access through a `getelementptr` (no flags) whose address arithmetic wraps past 2^64 back into its object: Vellvm computes addresses in unbounded integers and gives UB, LLVM2Lean wraps modulo 2^64 and reads the object

- **Class:** V-deviation: Vellvm deviates from the Language Reference pin that LLVM2Lean follows.
- **Programs:** `differences/D-0045.ll`, `differences/D-0045-b.ll`
- **Vellvm:** D-0045.ll is UB, “Reading from unallocated memory,” at the load.
  `handle_gep_ptr` adds offsets in `Z` (`Vellvm/Semantics/Operations/Gep.lean:218-223`;
  `src/rocq/Semantics/Operations/Gep.v:219`), and addresses have no modulus
  (`Vellvm/Semantics/Implementations/IPtrInfinite.lean:38`;
  `src/rocq/Semantics/Implementations/IPtrInfinite.v:23`). The load finds no byte at
  `&x - 2^64` (`Vellvm/Semantics/Implementations/Memory.lean:90-103`, `:555-559`,
  `:592-596`). D-0045-b.ll is UB, “Read from memory with invalid provenance”: its mixed
  fragments decode with `nil_prov` (`Vellvm/Semantics/MemoryBytes.lean:393-403`;
  `src/rocq/Semantics/MemoryBytes.v:528-540`), which does not allow `%x`'s allocation
  (`Vellvm/Semantics/Implementations/Memory.lean:596-603`;
  `src/rocq/Semantics/Implementations/Memory.v:585-591`).
- **LLVM2Lean:** Both programs return `i32 42`. A pointer is a block plus a 64-bit offset,
  and flagless `gep` wraps that offset with `BitVec.ofInt 64`
  (`LLVM2Lean/IR/Sem/Gep.lean` (`gep`)); the offset is zero again and `Mem.check` passes
  (`LLVM2Lean/IR/Memory/Mem.lean` (`Mem.check`)). In D-0045-b.ll, `%w` is again
  `<blk x, 0>`, so the copied bytes are one pointer's fragments in order and the load
  yields `%x`.
- **LLVM:** Flagless `getelementptr` uses “silently-wrapping two's complement arithmetic”
  and may produce an address outside the object (`LangRef c46feed:12954-12961`), while the
  result remains based on `%x` (`LangRef c46feed:3862-3863`). No text makes the wrapped
  pointer or this access UB without `inbounds`, `nusw`, or `nuw`.
- **Fragments:** D-0045.ll is in F3–F6 and F3fr–F6fr, but `AccessInRange` excludes it;
  D-0045-b.ll is in F6/F6fr only, and `StoreInRange` (`BadStoreRange`) excludes it.
- **Proved:** `Equiv/Differences/Vellvm/D0045.lean`: `obs_D0045`, `obs_D0045_b`, and
  `obs_D0045_back`. `Equiv/Differences/D0045.lean`: `obs_d45`, `runL_d45`, `inF3_d45`,
  `Equiv.Differences.D0045.not_E1`, `obs_d45b`, `runL_d45b`, and `d45b_run0_ne`.
  `Equiv/Differences/E3AllOracleRest.lean`: `D0045.not_E3` (using
  `D0045_llvm2lean_noUB` and `not_E3_of_noUB`) and control `D0045.E3_ctl` (using
  `obs_back` and `back_run0`). No oracle makes LLVM2Lean's D-0045.ll run UB.

### D-0046: a module that defines a function named `malloc` or `free`: Vellvm fails (no address for the name), LLVM2Lean runs the definition

- **Class:** scope: Vellvm's `Failure` makes no claim; the IR is valid and LLVM2Lean's
  results follow LangRef, so this is not a difference proper.
- **Programs:** `differences/D-0046.ll`
- **Vellvm:** Vellvm in Lean returns no result (`Failure`, exit 2), reporting “Could not look
  up global id `malloc`” (or `free`), on the reproducer and the three defining variants.
  `build_global_environment` uses `allocate_declaration`, which skips names accepted by
  `is_intrinsic`, including `malloc` and `free`; `address_one_function` then fails its `gread`
  (`Vellvm/Semantics/TopLevel.lean:221-226`, `:280-281`, `:288-294`;
  `src/rocq/Semantics/TopLevel.v:184-189`, `:234-235`, `:245-252`), and the global handler
  fails on the missing name (`Vellvm/Semantics/Handlers/Global.lean:65`;
  `src/rocq/Semantics/Handlers/Global.v:43`). `is_intrinsic` covers the names mapped by
  `lookup_intrinsic`; `malloc` and `free` are its only accepted names without the `llvm.`
  prefix (`Vellvm/Semantics/IntrinsicsDefinitions.lean:361-375`;
  `src/rocq/Semantics/IntrinsicsDefinitions.v:368-377`, `:379`). The `@mymalloc` and unknown
  `llvm.foo` controls return `i32 0`.
- **LLVM2Lean:** It returns `ret 0` on the reproducer and the `free` variant, and `ret 7`
  when `main` calls the `malloc` definitions, including the C-prototype and `nobuiltin`
  cases. The front end refuses definitions whose names start `llvm.`, while
  `checkLibcDefinitions` permits `malloc`, `calloc`, `strdup`, and `strndup`
  (`LLVM2Lean/Frontend/Elab/Module.lean`). A call LLVM recognizes as `malloc` runs the
  module's body; `checkEmittedCalls` refuses the routes by which LLVM writes such a call,
  or `mallocSwapLive` runs the `malloc`+`memset`-to-`calloc` swap under the named assumption
  `libc-replacement` (same file).
- **LLVM:** LangRef reserves only names beginning `llvm.` for intrinsics
  (`LangRef c46feed:14656-14659`), so the reproducer and three variants are valid IR and may
  define `malloc` or `free`. A call to a definition at C's prototype may be treated as the
  library function (`LangRef c46feed:14373-14377`); `nobuiltin` is described at
  `LangRef c46feed:2401-2406`. Treating `malloc`/`free` as intrinsics is a Vellvm modelling
  choice, and failing on their definition is a Vellvm limitation.
- **Fragments:** Outside every headline fragment. `f0fr?` and `f1fr?` end with
  `(defNames p).all (!is_intrinsic ·)` (`Fragment.lean`), and `fxfr?` carries the corresponding
  clause for F2–F6 and their `fr` variants (`FragmentX.lean`, `Equiv/Whole/HniFX.lean`);
  full F6 uses the same exclusion through `equiv_F6F_stmt`.
- **Proved:** `obs_D0046` (Vellvm `noClaim .vFailure`) and control `obs_D0046_ctl` (`i32 0`)
  are in `Equiv/Differences/Vellvm/D0046.lean`; front-end acceptance (`ll_file%`), `d46_run0`
  and `runL_d46` (`ret 0` at `Orc.zero`), `Equiv.Differences.D0046.not_E2`, and
  `Equiv.Differences.D0046.not_E1` are in `Equiv/Differences/D0046.lean`.

### D-0047: a library call that may fail (`malloc` null, an output write error, an output call that traps or never returns): Vellvm's library calls always succeed, LLVM2Lean's oracle may choose the failure

- **Class:** both-allowed: both always-successful library calls and oracle-chosen failure are
  permitted.
- **Programs:** `differences/D-0047.ll`
- **Vellvm:** The reproducer returns `i32 0`; the store/load variant returns `i32 7`, and
  `putchar(65)` prints `A` and returns `i32 0`. There is no failing alternative:
  `handle_malloc` always calls `malloc_bytes` and returns a fresh pointer, never null
  (`Vellvm/Semantics/Implementations/Memory.lean:362-366`,
  `Vellvm/Semantics/Implementations/Memory.lean:239-242`); `putchar` always emits
  `io_stdout` and returns the character, and `puts` likewise, with no write-error or EOF
  result (`Vellvm/Semantics/Libraries.lean:90-108`,
  `Vellvm/Semantics/Libraries.lean:111-`).
- **LLVM2Lean:** At the default oracle, every program agrees with Vellvm. For `malloc`,
  `heapAlloc` asks `allocOk`/`allocSucceeds`; internal answer `1` fails, returns null, and
  sets `errno` (`LLVM2Lean/IR/Sem/Libc/Stdlib.lean` (`heapAlloc`),
  `LLVM2Lean/IR/Sem/Libc/Base.lean` (`allocOk`, `allocSucceeds`)). This gives `ret 1` on
  the reproducer and null-dereference UB on the store/load variant. For output, `puts` and
  `putchar` consult `outEnd?`/`outAct`—abort traps and spin never returns—then
  `writeOrFail`; an odd answer is a write error that writes a prefix and returns EOF
  (`LLVM2Lean/IR/Sem/Libc/Stdio.lean` (`puts`, `putchar`),
  `LLVM2Lean/IR/Sem/Libc/Base.lean` (`outEnd?`, `outAct`, `writeOrFail`)). On the output
  program, one choice gives empty stdout and `ret 0`, another traps, and another never
  ends through fuel exhaustion. The zero oracle `Orc.zero` succeeds in every case.
- **LLVM:** C17 7.22.3p1 allows every allocation function to return null when space cannot
  be allocated; 7.21.7.8p3 and 7.21.7.9p3 allow `putchar`/`puts` to return EOF on a write
  error, and 7.21.3 leaves stream behaviour such as abnormal or non-completing writes to
  the environment. LangRef says nothing more: a call to a declared library function is the
  C library's. Thus both Vellvm's always-success environment and LLVM2Lean's failures are
  allowed.
- **Fragments:** The store/load and output programs are in F4..F6 (+fr); the reproducer's
  pointer `icmp` is in F6/F6fr only. Outside `equiv_F0`..`equiv_F3(fr)` no declaration
  applies (`tleOk`, `tleX`); inside, `equiv_F4`/`equiv_F4fr`, `equiv_F5`, and
  `equiv_F6a`/`equiv_F6F` use only LibOk or success/zero oracles (`E1ok`, `libOk_zero`,
  `oracleF5`, `oracleOf6`), F5fr/F6fr have no whole-program theorem, and every failure here
  is outside those claims.
- **Proved:** `Equiv.Differences.D0047.not_E1_D0047 : ¬ E1 ι D0047.prog "D-0047.ll"`
  (`orcFail`: LLVM2Lean `ret 1`, Vellvm `ret 0`), `E2_D0047` (both `ret 0` at `Orc.zero`),
  and `not_libOk_fail`; proofs use `obsL_fail`, `obs_D0047`, `obs_runV_D0047`
  (`Equiv/Differences/Vellvm/D0047.lean`) and `obsL_zero`, in
  `Equiv/Differences/D0047.lean`; standard axioms only.

### D-0048: an allocation beyond LLVM2Lean's address range (`alloca [2^47 x i8]`, `malloc(2^47)`, a 2^47-byte global): Vellvm allocates it (and in practice does not finish), LLVM2Lean ends in `oom`

- **Class:** both-allowed: both resource ends are permitted; Vellvm's tree is defined, so
  this is neither a LangRef violation nor a scope exclusion.
- **Programs:** `differences/D-0048.ll`, `differences/D-0048-global.ll`
- **Vellvm:** The 2^47-byte runs do not finish in practice. For the `alloca`, the tree is
  defined and symbolically returns `i32 0`; no `OOME` is raised. `allocate_dtyp`
  materialises poison bytes without a size check
  (`Vellvm/Semantics/Implementations/Memory.lean:147-153`;
  `Vellvm/Semantics/Denotation.lean:597-599`), and `get_free_block` builds one pointer
  per byte (`Vellvm/Semantics/Implementations/Memory.lean:615-621`, `:90-94`), so the
  work is linear in the allocation size. `malloc` uses the same construction
  (`Vellvm/Semantics/Implementations/Memory.lean:329-335`, `:239`), and addresses never
  run out (`Vellvm/Semantics/Implementations/IPtrInfinite.lean:38`). Globals use
  `alloca (g_typ g) 1 none`, also without a size limit
  (`Vellvm/Semantics/TopLevel.lean:173-182`); a 2^23-byte global returns `i32 0`, while
  the 2^47-byte interpreter run can exhaust host memory.
- **LLVM2Lean:** Both available programs end in `oom` at the default oracle.
  `Target.layout` sets `top = 2^47`, and `Mem.alloc`/`place` raises `oom` when no
  address is admissible; `Mem.alloca` reaches this below `maxAlloc = 2^63`
  (`LLVM2Lean/IR/Memory/Mem.lean`). `Mem.malloc` does likewise under its internal
  `succeed` choice (`LLVM2Lean/IR/Memory/Mem.lean`;
  `LLVM2Lean/IR/Sem/Libc.lean`). For a global, `initModule` performs `allocGlobal`
  before `allocCode` and `@main` (`LLVM2Lean/IR/Sem/Run.lean`). The 2^23-byte global is
  already `oom`, whereas the 2^12-byte control returns `i32 0`. This is an allowed
  resource end (`LLVM2Lean/IR/Progress/Budget.lean`).
  `Equiv.Ops.PlaceOk.big_oom` proves that empty-memory `alloca (2^47) 1` is
  `.error .oom` at every oracle (`Equiv/Ops/PlaceOk.lean`).
- **LLVM:** `LangRef c46feed:12321-12323` (`alloca`) states: "The operation itself is
  undefined if there is insufficient stack space for the allocation." No text makes heap
  exhaustion UB, and an allocation function may fail. Under the `alloca` sentence the
  program can even be UB when stack space is insufficient, which both ends refine.
- **Fragments:** The `alloca` programs pass the F3–F6/F3fr–F6fr instruction checks, but
  the headline equivalences exclude them through `RunHypF3.MemBound`,
  `RunHypF3fr.MemBound`, and the F4–F6 wrappers; `malloc` is excluded by
  `GlueF4.MallocBound`, `GlueF4fr.MallocBoundFr`, or `FnF4.RunHypF4At`.
  `D-0048-global.ll` is kept out below F4 by `tleX` and out of
  F4–F6/F4fr–F6fr by `FragX.globalsSmallX`; its small control stays in F4, and
  the count-form `alloca` is excluded by `allocaAlignOk`.
- **Proved:** `Equiv.Differences.D0048.not_E1_frag` and
  `Equiv.Differences.D0048.not_E1` are in `Equiv/Differences/D0048.lean`, with
  `inF3_d48f`, `obs_d48f`, `runL_d48f`, and `obs_d48`. The first shows that E1 fails
  on `D-0048.ll` in F3, so `MemBound` is necessary; the second covers the count form.
  Vellvm's symbolic step uses `Equiv.Sim.VAlloc.allocate_dtyp_array_run`, and
  LLVM2Lean's result uses `Equiv.Ops.PlaceOk.big_oom` (`Equiv/Ops/PlaceOk.lean`).
  `Equiv.Differences.D0048Global.big_run0`, `not_inF4_big`, and `inF4_global_array`
  are in `Equiv/Differences/D0048Global.lean`: respectively `quietOom` during
  initialisation, exclusion of the large global, and retention of a global instance in F4.

### D-0049: `puts` of a string with a poison or uninitialised byte: Vellvm fails (Failure), LLVM2Lean gives UB

- **Class:** scope: Vellvm's `Failure` makes no claim (§2.1), so no claimed run disagrees.
- **Programs:** `differences/D-0049.ll`
- **Vellvm:** No result (`Failure`, exit 2), with
  "i8_str_index failed with non-DVALUE_I8 poison" on all three programs. `puts_denotation`
  uses `i8_str_index` (`Vellvm/Semantics/Libraries.lean:79-85`), which raises `FailureE`,
  not UB, when a byte is not a defined `i8`.
- **LLVM2Lean:** At the default oracle, UB "C string: a byte is poison" for the global and
  alloca cases, and UB "C string: a byte is uninitialised (uninit)" for the unwritten
  `alloca`. `puts` uses `cStr`/`readCStr` (`LLVM2Lean/IR/Sem/Libc/Stdio.lean`); `readCStr`
  makes a byte that is not a defined integer UB (`LLVM2Lean/IR/Memory/CStr.lean`).
  Defined-byte controls print the string and return 0 on both sides.
- **LLVM:** No LangRef or LLVM-code claim is made. The entry cites C17 7.21.7.9p2 for
  `puts` writing the pointed-to string, and 6.2.6.1p5 with 7.1.4p1 for undefined behaviour
  when an indeterminate byte is read or a library argument is invalid.
- **Fragments:** D-0049.ll and its global control are in F4–F6 (+fr); the alloca programs
  and controls are outside every headline because `libArgsOk` requires a global `puts`
  argument, and outside F0–F3(fr) by `tleOk`/`tleX`. Inside, Vellvm ends in `Failure`
  (`noClaim`, related to nothing by `Agree`), and `PutsDefined`/`PutsDefinedFr`, plus
  `BadPutsByte` for F6/F6fr, exclude the run from the stated hypotheses.
- **Proved:** `Equiv/Differences/Vellvm/D0049.lean`: `obs_D0049`, `obs_D0049_ctl`;
  `Equiv/Differences/D0049.lean`: `D0049_llvm2lean`, `runL_d49`, `not_E2`, `not_E1`,
  `inF4_d49`.

### D-0050: an `alloca` of a struct type without `align`: Vellvm aligns it to the fields' largest preferred alignment, LLVM2Lean (as LLVM) to at least 8, so a load with `align 8` is UB in Vellvm only

- **Class:** both-allowed: LangRef lets the target choose a compatible allocation boundary.
- **Programs:** `differences/D-0050.ll`
- **Vellvm:** UB, “Load with overestimated alignment.” An `alloca` without `align` uses
  `preferred_alignment (dtyp_alignment t)` (`Vellvm/Semantics/Implementations/Memory.lean:209-222`);
  a non-packed struct takes its fields’ maximum alignment, so `{i8}` has alignment 1
  (`Vellvm/Semantics/Implementations/Sizeof.lean:65-74`,
  `Vellvm/Semantics/Implementations/Sizeof.lean:120-122`). The load checks `align 8` against
  that address (`Vellvm/Semantics/Attributes.lean:128-136`,
  `Vellvm/Semantics/Denotation.lean:603-606`).
- **LLVM2Lean:** Returns `5`. The front end gives the `alloca` `align.getD t.prefAlign`
  (`LLVM2Lean/Frontend/Elab/Func.lean`), while `Ty.prefAlign` makes every struct at least
  8-aligned through the default aggregate spec `a:0:64` and `StructPrefAlignment = 8`
  (`LLVM2Lean/IR/Memory/DataLayout.lean`). Thus `alignsAt`, read through `Fixed.alignsFor`,
  accepts the load (`LLVM2Lean/IR/Memory/Mem.lean`).
- **LLVM:** `LangRef c46feed:12304-12309` lets the target choose any convenient boundary
  compatible with the type; `LangRef c46feed:12402-12405` makes an overestimated load alignment
  UB. Both choices are therefore allowed. LLVM’s LLParser, using the module layout, chooses 8,
  as LLVM2Lean does; Vellvm’s intended preferred-alignment rule lacks the aggregate minimum.
- **Fragments:** The program is in F3–F6 and F3fr–F6fr; `instrOk` keeps it out of F0/F1 and
  `instrF3` out of F2. `AlignedRun` and its glue exclude it in F3–F5 and their framed variants;
  F6/F6fr use `RunHypF3.Bad`, F6 also uses `F6.BadPlace` (in `AddrAdmissible`) via
  `allocaAlignL`, and F5fr/F6fr have no statement on `main`.
- **Proved:** `obs_D0050` and `obs_D0050_ctl`
  (`Equiv/Differences/Vellvm/D0050.lean`); `Equiv.Differences.D0050.not_E1`, with
  `D0050_llvm2lean`, `runL_d50`, and `inF3_d50` (`Equiv/Differences/D0050.lean`); and
  `Equiv.Differences.D0050AllOracle.not_E3`, `D0050_llvm2lean_noUB`, and `E3_ctl`
  (`Equiv/Differences/D0050D0053E3.lean`), proving ¬E3 at every oracle. The excused cases are
  `load_align8_excused` and `load_align1_not_excused`
  (`Equiv/Sim/InstrF3ExcusedExamples.lean`), discharged by
  `Equiv.Whole.GlueF3.valignFails_not_reach` using `RunHypF3.reach_logAligned`
  (`Equiv/Whole/RunHypF3Align.lean`).

### D-0051: a `getelementptr` with no index: Vellvm fails ("gep_steps: no indices"), LLVM2Lean returns the base pointer

- **Class:** scope: Vellvm's failure makes no claim about valid IR, so this is not a
  difference proper; `gep_steps` is partial on a valid instruction.
- **Programs:** `differences/D-0051.ll`
- **Vellvm:** observes no result (`Failure`, "gep_steps: no indices", exit 2): `gep_steps`
  raises on `[]` (`Vellvm/Semantics/Operations/Gep.lean:133`;
  `src/rocq/Semantics/Operations/Gep.v:124`). The lemma `handle_gep_ptr_nil`
  (`src/rocq/Semantics/Operations/Gep.v:235-237`) states this for `handle_gep_ptr`.
  The one-index control returns `i32 7`.
- **LLVM2Lean:** returns `ret i32 7` on the reproducer and control. With no index, `IR.gep`
  adds no term and returns the base pointer (`LLVM2Lean/IR/Sem/Gep.lean`,
  `[] => pure []`).
- **LLVM:** `LangRef c46feed:12848` gives the `getelementptr` syntax, so the index list may
  be empty; "the remaining arguments are indices" (`LangRef c46feed:12867`). The verifier
  does not reject it: the reproducer is valid IR, and the base pointer adds no offset.
- **Fragments:** The reproducer is outside F0–F6fr: `opOk` excludes `getelementptr` in the
  lower fragments, and `opF3`'s `!idxs.isEmpty` (with `opOkD3`) excludes it in F3–F6 and
  their `fr` variants, including `equiv_F6F_stmt`. The one-index control is inside F3–F6
  and F3fr–F6fr and agrees.
- **Proved:** `obs_D0051` and `obs_D0051_ctl` in
  `Equiv/Differences/Vellvm/D0051.lean`; `D0051_llvm2lean` and `runL_d51` in
  `Equiv/Differences/D0051.lean`; whole-program `Equiv.Differences.D0051.not_E2` and
  `Equiv.Differences.D0051.not_E1`. Vellvm's observations use symbolic execution;
  LLVM2Lean's use `decide` + `kernel`; three standard axioms.

### D-0052: a definition of a C library function at its C prototype, called directly: Vellvm runs the module's body, LLVM2Lean refuses the module (`unsupported` at elab)

- **Class:** scope: LLVM2Lean's `unsupported` is a declared non-claim, not a difference proper.
- **Programs:** `differences/D-0052.ll`
- **Vellvm:** `i32 7` on the reproducer and `nobuiltin` program, and `i32 1` on the control:
  a definition is an ordinary function, and library denotations (`puts`, `putchar`) bind only to
  declarations: `library_functions` filters `_LIBRARIES` by `m_declarations`
  (`Vellvm/Semantics/Libraries.lean:138-159`, used at `Vellvm/Semantics/TopLevel.lean:316`; Rocq
  `src/rocq/Semantics/Libraries.v:139`, `src/rocq/Semantics/TopLevel.v:299`). It does not
  recognise a call to a defined function as the library function's.
- **LLVM2Lean:** refuses the reproducer at elab as `unsupported`; the `nobuiltin` program and
  control run their bodies, returning `i32 7` and `i32 1`. `checkLibcDefinitions`
  (`LLVM2Lean/Frontend/Elab/Module.lean`) refuses a definition at a `libraryProto` prototype
  recognised by `TargetLibraryInfo` when a direct call is recognised, or its address is taken and
  it is not `nobuiltin`; a `nobuiltin` call site is not recognised.
- **LLVM:** calls with names and arguments matching standard C99 library functions are treated as
  those functions, and their UB is IR-level UB (`LangRef c46feed:14373-14377`); the rule excepts
  no function the module defines, so recognition may give the library semantics rather than the
  body's. The reproducer is valid IR, and `nobuiltin` call sites are not recognised
  (`LangRef c46feed:2401-2406`).
- **Fragments:** The reproducer is in F3..F6 and F3fr..F6fr, but not F0..F2(fr) (`instrOk`,
  `tyOk`) or `CorrP`, so the F3..F6(fr) equivalences make no claim; the control is in F1..F6 and
  F1fr..F6fr and agrees. The `nobuiltin` program is outside every headline because `callOk` and
  `callX` reject its attribute; on F4, `GlueF4.libIO?` is relative to `m_declarations`, so a
  defined `@puts` is an ordinary callee.
- **Proved:** `obs_D0052`, `obs_D0052_ctl`, and `obs_D0052_nobuiltin`
  (`Equiv/Differences/Vellvm/D0052.lean`); `#ll_refused`, `d52_refused`, `runL_d52n`, and
  `E2_d52n` (`Equiv/Differences/D0052.lean`). The full elaborator's refusal is checked at build
  time, while `d52_refused` proves the check in the kernel.

### D-0053: a global without `align`: Vellvm places it at its type's alignment, packed after the previous global; LLVM2Lean at `Ty.globalAlign` (a struct at least 8, a type over 128 bits 16), so an over-aligned load from it is UB in Vellvm only

- **Class:** both-allowed: LangRef leaves an unannotated global's placement to the target.
- **Programs:** `differences/D-0053.ll`
- **Vellvm:** UB, "Load with overestimated alignment.": `@g` is at address 33, one byte
  after `@a`. `allocate_global` allocates with `alloca (g_typ g) 1 none`
  (`Vellvm/Semantics/TopLevel.lean:173-179`; `src/rocq/Semantics/TopLevel.v:129-135`),
  giving `preferred_alignment (dtyp_alignment t)`
  (`Vellvm/Semantics/Implementations/Memory.lean:209-222`). Struct and array alignment is
  the maximum field or element alignment
  (`Vellvm/Semantics/Implementations/Sizeof.lean:114-124`), hence 1 for `{i8}`. The load
  checks `align` against that address (`Vellvm/Semantics/Attributes.lean:128-136`;
  `Vellvm/Semantics/Denotation.lean:603-606`).
- **LLVM2Lean:** `ret 5`. A definition without `align` gets
  `Global.blockAlign = g.ty.globalAlign` (`LLVM2Lean/IR/Sem/Run.lean`
  (`Global.blockAlign`)); `DataLayout::getPreferredAlign` uses `Ty.prefAlign`, at least 8
  for a struct and raised to 16 above 128 bits
  (`LLVM2Lean/IR/Memory/DataLayout.lean` (`Ty.prefAlign`, `StructPrefAlignment`)).
  Thus `{i8}` is 8-aligned and `alignsAt` holds (`LLVM2Lean/IR/Memory/Mem.lean`
  (`alignsAt`, `Fixed.alignsFor`)).
- **LLVM:** `LangRef c46feed:887-890` says an explicit alignment is forced exactly, while
  otherwise the target chooses whatever alignment it finds convenient;
  `LangRef c46feed:12402-12405` makes an over-aligned load UB. Both placements are allowed;
  LLVM's `DataLayout::getPreferredAlign` gives LLVM2Lean's.
- **Fragments:** The program is in F4–F6 and F4fr–F6fr, but `AlignedRun` on the log with
  globals overlaid (`GlueF4.logG`) excludes it: `@g` has `declAlign {i8} [] = 1`, while
  `headAccess` gives `k = accAlign = 8`, and `8 ∤ 1`. This conservative hypothesis also
  excludes agreeing runs; it narrows coverage rather than opening a hole.
- **Proved:** `Equiv/Whole/GlobalAlignF4.lean`: `not_alignedOn4_d53`,
  `not_runF3On4_d53`, `inF4_d53`, from generic `badAlign_logG_global`, and control
  `d53_align1_not_badAlign`. `Equiv/Whole/GlobalAlignF4Arr.lean`: `arr_pos`,
  `not_alignedOn4_arr`, `not_runF3On4_arr`, `inF4_arr`.
  `Equiv/Differences/Vellvm/D0053.lean`: `obs_D0053` (UB) and `obs_D0053_ctl` (`i32 5`).
  `Equiv/Differences/D0053.lean`: `Equiv.Differences.D0053.not_E1`, using
  `D0053_llvm2lean` / `runL_d53`. `Equiv/Differences/D0050D0053E3.lean`:
  `Equiv.Differences.D0053AllOracle.not_E3` (every oracle), using
  `D0053_llvm2lean_noUB` via `UBFreeF4AlignLUBFree.d53_call`, and rule 6 `E3_ctl`;
  all use three standard axioms.

### D-0054: a zero-byte `load`/`store` in a function whose `memory(...)` forbids it: Vellvm ignores `memory(...)`, LLVM2Lean judges the access as a sized one and gives UB (its own known gap)

- **Class:** L-deviation: LLVM2Lean's named known gap adds UB that LangRef does not give.
- **Programs:** differences/D-0054.ll, differences/D-0054-ctl.ll
- **Vellvm:** Vellvm in Lean observes `i32 3` on both programs. `FNATTR_Memory` exists only in
  the syntax (as at D-0023), and a zero-size type has no byte to read or write.
- **LLVM2Lean:** The reproducer gives UB with `noneReadWhy`'s message; the control returns 3.
  The access is judged as sized, so `none` forbids it (`LLVM2Lean/IR/Sem/State.lean`
  (`noneReadWhy`)). The manual names this a known gap that adds UB
  (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`), pinned by `zeroMemNone`
  (`LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean`).
- **LLVM:** `LangRef c46feed:2309-2344` has no rule for an access of no byte. LLVM2Lean's manual
  says LLVM's code reads it as defined (`c70`).
- **Fragments:** No fragment F0..F6fr contains either program: `memTyOk`'s no-zero-size-part
  clause excludes `{}`, and `fnAttrOk` does not treat the reproducer's `memory(none)` as inert.
- **Proved:** `Equiv/Differences/D0054.lean`: `D0054_llvm2lean` (UB with `noneReadWhy`'s
  message), mutation `prog_not_ret`, and `D0054_llvm2lean_ctl` (`ret 3`).
  `Equiv/Differences/Vellvm/D0054.lean`: `obs_D0054` and `obs_D0054_ctl` (both `i32 3`).

### D-0055: an access through an `inttoptr` pointer whose address no exposed block holds (`ptrtoaddr`, a pointer's bytes read as an integer, a freed block): Vellvm accesses whatever is there (wildcard provenance), LLVM2Lean gives UB, nullary provenance

- **Class:** V-deviation: Vellvm defines accesses that LLVM and LLVM2Lean make UB.
- **Programs:** differences/D-0055.ll, differences/D-0055-ctl.ll
- **Vellvm:** Vellvm in Lean returns `i32 2` on both listed programs, `i32 1` on c91's pass
  outputs, `i32 3` for the pointer-bytes variant, and `i32 5` for the freed-block variant.
  `inttoptr` always yields wildcard provenance (`None`), which can access anything
  (`Vellvm/Semantics/Implementations/Memory.lean:165-169`,
  `Vellvm/Semantics/Implementations/Provenance.lean:56,56-63`; Rocq
  `src/rocq/Semantics/Implementations/Memory.v:129-134`,
  `src/rocq/Semantics/Implementations/Provenance.v:37,41-50`).
  `ptrtoint` and `ptrtoaddr` share a branch that returns the address and exposes nothing
  (`Vellvm/Semantics/Implementations/Memory.lean:170-177`;
  `src/rocq/Semantics/Implementations/Memory.v:136-143`). Pointer bytes loaded as an integer
  become its address (`Vellvm/Semantics/MemoryBytes.lean:349-354,423-430`;
  `src/rocq/Semantics/MemoryBytes.v:469-474,566-573`). The allocator places the next block
  after the greatest key, so the freed-block variant reuses the old address
  (`Vellvm/Semantics/Handlers/Memory.lean:75-80`;
  `src/rocq/Semantics/Handlers/Memory.v:54-61`). Exposure is only an unused hook
  (`Vellvm/Semantics/Handlers/Memory.lean:99`;
  `src/rocq/Semantics/Handlers/Memory.v:77`). Vellvm's memory-model paper calls wildcard
  provenance safe but optimization-limiting (arXiv 2404.16143, §4.2, footnote 13).
- **LLVM2Lean:** The reproducer is UB with the nullary-provenance message; the `ptrtoint` control
  returns `2` because `optnone` lets its exposure stand. R36 gives an `inttoptr` result an address
  but no provenance: a use reaches the block holding that address only if the cast's exposure stamp
  recorded it (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`,
  `LLVM2Lean/IR/Sem/Resolve.lean` (`StG.exposedRes`, `StG.unexposedAt`, `nullaryMsg`,
  `PPtr.resolveR`)). `ptrtoaddr` and pointer bytes read as integers record no exposure; in the
  freed-block variant, the only exposed block that held the address was freed. The control's
  exposure stands under `Module.allOptnone` (`LLVM2Lean/IR/Syntax/Ast.lean`,
  `LLVM2Lean/IR/Sem/Resolve.lean` (`StG.exposureStands`)). The exposed pointer-byte control is
  `unsupported` under R36.
- **LLVM:** LangRef says an `inttoptr` pointer is based on all pointer values contributing to its
  computation (`LangRef c46feed:3869-3871`); `ptrtoaddr` does not capture provenance (`LangRef
  c46feed:13563`), whereas `ptrtoint` captures address and provenance (`LangRef c46feed:13518`).
  Access through a pointer not associated with the accessed address range is UB (`LangRef
  c46feed:3838-3840`). Pointer bytes read as an integer lose provenance
  (`../../llvm2lean/docs/LLVM2LeanManual/Semantics/Readings.lean`). Thus the reproducer and
  pointer-byte variants are UB under either data flow or exposure. LangRef does not use “exposure”;
  that is LLVM's code reading of the text. GVN and InstCombine fold c91's final load to `ret i32 1`;
  BasicAA treats `inttoptr` as an escape source reaching no block not captured before it, and
  `ptrtoaddr` captures only the address (`Analysis/BasicAliasAnalysis.cpp:1691-1698`,
  `Analysis/CaptureTracking.cpp:371-375`). For the freed-block variant, definedness under exposure
  can depend on address reuse; the reproducer's UB rests on the text alone.
- **Fragments:** F6 and F6fr contain the control and the `inttoptr`/`ptrtoint` variants, not
  F6a; `RunHypF6`'s `NoWildAccess` clause (`BadWild`) excludes wild accesses from
  `equiv_F6_stmt` and `equiv_F6F_stmt`. The `ptrtoaddr` reproducer and c91 variants lie
  outside every headline fragment because `ptrtoaddr` belongs to none.
- **Proved:** `Equiv/Differences/D0055.lean` proves `D0055_llvm2lean` (UB with `nullaryMsg`),
  `prog_not_ret`, and `D0055_llvm2lean_ctl` (`ret 2`);
  `Equiv/Differences/Vellvm/D0055.lean` proves `obs_D0055` and `obs_D0055_ctl` (both
  `i32 2`).

### D-0056: a load from a global declaration: Vellvm reads poison, LLVM2Lean environment bytes

- **Class:** both-allowed: LangRef permits either content for the linked definition.
- **Programs:** `differences/D-0056.ll`, `differences/D-0056-ctl.ll`.
- **Vellvm:** The declaration's `load i32` ends in `poison`; the control returns `i32 0`.
  Symbolic execution uses `initialize_global` and `poison_of_dtyp` when `g_exp = none`
  (`Vellvm/Semantics/TopLevel.lean:234-253`). The pointer variant also reads `poison`;
  dereferencing it is UB, "Loading from something that isn't an address."
- **LLVM2Lean:** A global without an initialiser holds environment bytes, one answer per byte
  (`LLVM2Lean/IR/Sem/Run.lean`: `Val.ofEnv`, `envBytes`, `initModule`), and a pointer loaded
  from them has no provenance. At the default oracle, the reproducer returns `0`, the pointer
  variant returns `1`, and the control returns `0`; dereferencing gives UB "null pointer
  dereference" (`LLVM2Lean/IR/Memory/Mem.lean`: `noprovAccess`). `Val.ofEnv` creates only
  defined bytes, so no oracle reaches Vellvm's poison.
- **LLVM:** LangRef leaves the definition linked into the module open: it may define `@g` as
  `poison` (or `undef`), or `0`. Both observed contents are therefore allowed.
- **Fragments:** `tleOk` admits no global (`Fragment.lean`); later fragments use `tleX`, which
  admits one only at `4 ≤ k`, where `globalOk` requires an initialiser (`FragmentX.lean`), so
  an `external global` is excluded. The control is excluded because `globalAnnOk` refuses its
  `align 4`.
- **Proved:** `Equiv/Differences/D0056.lean` proves `D0056_llvm2lean` (`ret 0` at `Orc.zero`),
  `prog_not_poison`, and `D0056_llvm2lean_ctl`; `Equiv/Differences/Vellvm/D0056.lean` proves
  `obs_D0056` (poison) and `obs_D0056_ctl` (`i32 0`). Only `Orc.zero` is proved on LLVM2Lean's
  side; the other environment answers are tested runs. Three standard axioms are used.

### D-0057: a module that defines `@__llvm2lean.errno`, a name of LLVM2Lean's start link

- **Class:** scope: LLVM2Lean's public linked entry reports the reproducer `unsupported`.
- **Programs:** `differences/D-0057.ll`, `differences/D-0057-ctl.ll`
- **Vellvm:** returns `i32 7` on the reproducer and on its control, which names the global `@g`.
  Vellvm ignores `memory(...)` (D-0023), and its libc has no `errno` object, so the name denotes
  an ordinary global.
- **LLVM2Lean:** the linked entry (`runProgram`, through `Start.link`) refuses the reproducer at
  either extent of `ctype-signed-char`, with "the start link: the module names a symbol of the
  start link (__llvm2lean.)", and links the control, which `llvm2lean-run` runs to `ret 7`. The start link's own
  symbols carry the prefix `__llvm2lean.`: `@__llvm2lean.errno` is its `errno` object
  (`Start.errnoName`), and `Start.refusal?` refuses a module that names one
  (`LLVM2Lean/IR/Sem/Libc/Start.lean:202-205`). The unlinked entry (`runL`, `IR.runAt`) does not
  refuse: `initModule` takes the module's global as the `errno` object (`Start.errnoAddr`), so the
  load under `errnomem: none` is UB at `Orc.zero` (`noneReadWhy`, `LLVM2Lean/IR/Sem/State.lean`);
  the control returns `i32 7` there.
- **LLVM:** no LangRef c46feed text is quoted: a global's name is not an IR semantic property, and
  Vellvm's result is the value of the module's own instructions. Only LLVM2Lean's start link
  reserves the prefix.
- **Fragments:** in none: `@main`'s `memory(...)` is not among the function attributes the
  fragments allow (`inertFnAttr`, in `Fragment.lean`), and from F4 on the reserved-prefix clause
  (`reservedFree`, in `FragmentX.lean`) also excludes the reproducer.
- **Proved:** `obs_D0057` and `obs_D0057_ctl` in `Equiv/Differences/Vellvm/D0057.lean`. In
  `Equiv/Differences/D0057.lean`: `D0057_llvm2lean` (from `prog_refusal`), `link_refused`,
  `progCtl_refusal`, `progCtl_linked`, `D0057_runAt_unlinked`, and `D0057_runAt_unlinked_ctl`.

### D-0058: a module that defines a non-internal global `@__libc_single_threaded`: LLVM2Lean's linked entry refuses it as glibc's single-thread flag, Vellvm and the unlinked entry (`runL`) read an ordinary global

- **Class:** scope: LLVM2Lean's public linked entry reports both reproducers `unsupported`.
- **Programs:** `differences/D-0058.ll`, `differences/D-0058-ctl.ll`
- **Vellvm:** returns `i32 15` on the reproducer and its `internal` control, and `i32 0`
  on the glibc-type `i8` variant and its control. Its libc has no single-thread flag, so
  the name denotes an ordinary global.
- **LLVM2Lean:** the linked entry (`runProgram`, through `Start.link`) refuses both
  non-`internal` definitions at every configuration, heap, and oracle, with "the start link:
  a definition of __libc_single_threaded, the C library's object"; the controls return
  `ret 15` and `ret 0`. See `LLVM2Lean/IR/Sem/Run.lean` (`runProgram`) and
  `LLVM2Lean/IR/Sem/Libc/Start.lean` (`Start.refusal?`, `singleThreadedName`, `dataSyms`).
  The link models the name as a C-library data symbol; `Start.refusal?` exempts globals in
  `m.localGlobals` (`LLVM2Lean/IR/Syntax/Ast.lean`), which includes `internal` globals.
  Without the link, `runL` returns `i32 15` and `i32 0` at all four tested oracles. Its only
  reader is `singleThreadedAt?` for `pthread_create` (`singleFirst?`) in
  `LLVM2Lean/IR/Concurrency/ThreadLib.lean`, which these fragments exclude, so the global is
  ordinary.
- **LLVM:** no LangRef c46feed text is quoted: a global's name is not an IR semantic
  property, and Vellvm's result is the value of the module's own instructions. glibc's
  "Single-Threaded" manual declares "Variable: char __libc_single_threaded" and says
  "Applications must never write to this variable." That C-library rule is modelled only by
  the linked entry.
- **Fragments:** all four programs are in F4–F6 and F4fr–F6fr; a global (`tleOk`, in
  `Fragment.lean`) keeps them out of F0–F3(fr). No decider clause excludes them; the named
  premise `noLibcSingleDef` excludes the reproducers only from the start-link statements.
- **Proved:** `obs_D0058` and `obs_D0058_ctl` in
  `Equiv/Differences/Vellvm/D0058.lean`. In `Equiv/Differences/D0058.lean`: `D0058_llvm2lean`
  (from `prog_refusal`), `link_refused`, `progCtl_refusal`, `progCtl_linked`,
  `D0058_runAt_unlinked`, and `D0058_runAt_unlinked_ctl`. Only `Orc.zero` is proved for the
  unlinked runs; the other oracles are tested.

### D-0059: a load of an aggregate with a `ptr` field over bytes that are not one pointer's eight in order: Vellvm gives a pointer without provenance at the address the bytes give, LLVM2Lean refuses the load (`unsupported`)

- **Class:** scope: LLVM2Lean's `unsupported` makes no claim; Vellvm gives LangRef's value.
- **Programs:** differences/D-0059.ll, differences/D-0059-ctl.ll
- **Vellvm:** Returns `i32 0` on D-0059, its control, `agg_mix` and `arr_mix`, and
  `i32 1` on `agg_nullmix`, `arr_nullpun` and `agg_nullpun_hi`. An aggregate `ptr` leaf
  is decoded by `memory_bytes_to_pointer`
  (`Vellvm/Semantics/MemoryBytes.lean:397-403`), through `memory_bytes_to_dvalue`
  (`Vellvm/Semantics/MemoryBytes.lean:539-541`,
  `Vellvm/Semantics/MemoryBytes.lean:619-644`;
  `src/rocq/Semantics/MemoryBytes.v:532-539`). Bytes failing `valid_pointer_bytes` fall
  back to `memory_bytes_to_address_ptr`, giving a `nil_prov` pointer at their address
  (`Vellvm/Semantics/MemoryBytes.lean:393-395`;
  `src/rocq/Semantics/MemoryBytes.v:528-530`). D-0059's address is non-null, so `icmp eq`
  returns 0. On arm 2 the pun gives `(0, nil_prov)`, hence null
  (`Vellvm/Semantics/Implementations/Pointer.lean:44`); the final leaf has null's bytes in order and
  `icmp eq` returns 1.
- **LLVM2Lean:** Refuses all six non-control programs as `unsupported` at every oracle;
  the control returns `ret 0`. For a non-`ptr` load, `Fixed.loadRefusal` yields `addrRead`
  when `Fixed.loadHidesAddr` holds; `Fixed.leafHidesAddr`'s `.ptr` arm detects leaf bytes
  holding a fragment but not one pointer's eight fragments in order
  (`LLVM2Lean/IR/Memory/Mem.lean`, `Fixed.loadRefusal`, `Fixed.loadHidesAddr`,
  `Fixed.leafHidesAddr`). A scalar `ptr` load is instead decoded by `loadBytesBy` and
  `Fixed.ptrHidesAddr` (`LLVM2Lean/IR/Memory/Mem.lean`).
- **LLVM:** `LangRef c46feed:13681-13690` gives bytes not in one pointer's order a pointer
  without provenance at the address they encode (stated for `bitcast` from a byte type);
  a poison bit makes it poison (`LangRef c46feed:13694-13695`). D-0059 has no poison bit,
  so LangRef gives Vellvm's value; the docstring in `LLVM2Lean/IR/Memory/Mem.lean` reads
  this for loads by analogy.
- **Fragments:** All seven programs are in F6 and F6fr only: a `ptr` memory type requires
  `6 ≤ k` in `memTyOk`'s `TYPE_Pointer` case (`FragmentX.lean`); `ptr` vector probes are
  outside F6. `RunHypF6` clause 6, `NoPtrMix` (`Equiv/Whole/F6.lean`), excludes them from
  `equiv_F6_stmt`/`equiv_F6F_stmt`: arm 1 `BadFragPtrLoad` covers D-0059, `agg_mix` and
  `arr_mix`; arm 2 `BadIntPtrLoad` covers `agg_nullmix`, `arr_nullpun` and
  `agg_nullpun_hi`.
- **Proved:** `GlueF6FullAggFrag.noPtrMix_witness (ι)`
  (`Equiv/Whole/GlueF6FullAggFrag.lean`) is unconditional: for every `ι`, it combines
  InF6, CorrP, FileOk, ArgcFileOk, ¬NoPtrMix, ¬RunHypF6 and ¬ConclF6F ι on
  `agg_fragbits.ll`, whose body is D-0059.ll's. Vellvm's
  `GlueF6FullAggFrag.obs_agg_fragbits`
  (`Equiv/Whole/GlueF6FullAggFragCorpus.lean`) proves `ret i32 0`; LLVM2Lean's
  `GlueF6FullAggFrag.lErrAll` (`Equiv/Whole/GlueF6FullAggFragL.lean`) proves an error.
  `GlueF6FullAggFragReach.not_noPtrMix_agg_fragbits`
  (`Equiv/Whole/GlueF6FullAggFragReach.lean`), via `aggFrag_reach_bad`, proves arm 1
  `BadFragPtrLoad`. The other programs have executable evidence only.
