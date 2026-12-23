# Benchmark B1: nine bug-fix cases, run on `llvm2lean-run` and proved

The benchmark is nine functions from eight upstream bug fixes in open-source projects, each
function changed by its fix: SGDK (pull request 295, two functions), libass (261), libfixmath (20
and 26), Snappy (242), zstd (2779 and 3362) and aait_se_demo (13); `THIRD-PARTY.md` gives each
project, change and licence. Each case has the function's LLVM IR before and after the fix, in
`ll/`, and a property that states what the fix establishes. The first part of the benchmark runs
both versions under a concrete driver. The question for each case is whether our semantics exposes
the bug in the buggy version, as UB or as a wrong result, and runs the fixed version on the same
input without one. The runs prove nothing; the second part proves the cases (below).

The IR in `ll/` is third-party; see `THIRD-PARTY.md`.

**Result (recorded in `out/results.jsonl` by 0.4.1's `llvm2lean-run`): caught 9/9.** Seven cases
are caught by a wrong result, `libfixmath-pr-26` by UB, and `aait-se-demo-pr-13` both ways. On
every input, each fixed version returns the specified value. None of the 18 fixtures gives
`unsupported`, `timeout` or `crash`. This says little about the semantics' coverage. All 18
fixtures are integer-only functions of 26 to 59 lines of IR, each a single function except
Snappy's fixed version, which calls a one-line helper, with no memory access, loops or floating
point. sgdk-pr-295's IR keeps SGDK's m68k target directives as comments, sgdk-pr-295-rounded-int's
was compiled for x86-64, and the fixed Snappy IR omits a call-site `nounwind` group; the probes
below run the m68k directives, and the group on the driver's call. See "Gaps" below.

## Layout and rerunning

```
ll/<case>__{buggy,fixed}.ll    the IR before and after the fix; snappy's fixed one renames a helper
drivers/_common.ll             @chk / @chk64: print "#i: got G, want W", return 1 on a mismatch
drivers/<case>.ll              main for the case: bug inputs plus inputs where both versions agree
drivers/<case>.<probe>.ll      an extra run on the same target (a UB or coverage probe)
run/<name>__{buggy,fixed}.ll   generated: ll + _common + driver, the file llvm2lean-run executes
out/results.jsonl              one JSON record per run (verdicts as in scripts/difftest/run_ours.sh)
run.sh                         sh run.sh [NAME...]   (default: every driver; ~1 s in total)
```

`run.sh` runs the built `.lake/build/bin/llvm2lean-run` (it does not rebuild it). It runs one
process at a time, each under a 60 s alarm (`SECS=` overrides this), and prints one summary line
per run. A case's `main` returns the number of inputs whose result differs from the specified
value, so `ret 0` means every input was correct. The `want` values come from the fixed source and
the case's property, computed by hand. Every fixed version reproduces all of them, which
cross-checks the arithmetic. The target files keep their own data layout and triple. The driver is
appended as plain IR.
`@chk` takes `noundef` parameters, as Clang emits for a C `int` parameter, so passing it a poison
result is UB.

## Results

| Case | Bug (one line) | Bug input | Buggy | Fixed | Caught | Blocker |
|---|---|---|---|---|---|---|
| sgdk-pr-295 | `fix16Round` tests `FIX16(v) > FIX16(0.5)`, i.e. `(s16)(v<<6) > 32`, instead of the fraction `v & 63`, so it rounds up values with fraction ≤ ½ | `v = 1` (1/64) | `ret`: 64, want 0 (3 of 8 inputs wrong) | `ret`: 0 (8/8 right) | yes, wrong result | — |
| sgdk-pr-295-rounded-int | same wrong test in `fix16ToRoundedInt` | `v = 1` | `ret`: 1, want 0 (3/8 wrong) | `ret`: 0 (8/8) | yes, wrong result | — |
| libass-pr-261 | `mult_alpha` computes `0xFF - (0xFF-a)(0xFF-b)/0xFF` in u32, which wraps once an operand exceeds 0xFF | `(a, b) = (0, 256)` | `ret`: 4278124543 (printed as −16842753), want 256 (2/7 wrong) | 256 (7/7) | yes, wrong result | — |
| libfixmath-pr-20 | `fix16_lerp32` weights `a` by `(u32)(0 - f)`, which is 0 rather than 2³² when `f = 0` | `lerp(1.0, 2.0, 0)` | `ret`: 0, want 65536 (2/5 wrong) | 65536 (5/5) | yes, wrong result | — |
| libfixmath-pr-26 | `fix16_abs` negates with `sub nsw`, so `INT32_MIN` gives poison | `x = INT32_MIN` | `ub`: `argument 1 violates noundef` (the poison reaches a `noundef` argument); the 5 other inputs print first, all right | `ret`: −2147483648 (6/6) | yes, UB | — |
| snappy-pr-242 | `MaxCompressedLength` = `32 + n + n/6` wraps for large `n`, giving an undersized bound | `n = SIZE_MAX` | `ret`: 3074457345618258633, want SIZE_MAX (2/6 wrong) | SIZE_MAX (6/6) | yes, wrong result | — |
| zstd-pr-2779 | `FSE_NCountWriteBound` = `((v+1)·t >> 3) + 3` omits the 4 + 2 extra header bits | `(v, t) = (1, 1)` | `ret`: 3, want 4 (3/7 wrong) | 4 (7/7) | yes, wrong result | — |
| zstd-pr-3362 | `ZSTD_compressBound` wraps above `0xFF00FF00FF00FF00` instead of returning an error | `n = SIZE_MAX`; `n = 0xFF00FF00FF00FF01` | `ret`: 2⁵⁶−2 and 0, want −72 = `ERROR(srcSize_wrong)` (2/6 wrong) | −72 (6/6) | yes, wrong result | — |
| aait-se-demo-pr-13 | `modulo_multiply` divides by `mod + 1` instead of `mod` | `(3, 5, 7)`; `(3, 5, −1)`; `(3, 5, INT32_MAX)` | `ret`: 7, want 1; `ub`: `srem: divisor may be zero, or INT_MIN % -1` for `m = −1` (divides by 0) and for `m = INT32_MAX` (the `add nsw` overflows, so the divisor is poison) | 1; 0; 15 | yes, wrong result and UB | — |

**Caught 9/9** (7 by wrong result, 1 by UB, 1 by both). No case is blocked.

The probes on the same targets, all in `out/results.jsonl`:

| Probe | Buggy | Fixed | What it shows |
|---|---|---|---|
| `libass-pr-261.rounding` (`mult_alpha(100, 50)`) | `ret`: 131 | 130 | The fix also changes rounding for in-range alphas, from truncation to round-to-nearest (the exact value is 130.4). |
| `libfixmath-pr-26.printf-poison` | `ub`: `poison argument to a library function` | −2147483648 | Without a `noundef` parameter, the poison is still caught when it reaches `printf`. |
| `snappy-pr-242.callsite-nounwind` | `ret` (bug shown) | `ret` | A call-site `nounwind` group, on the driver's call: the semantics accepts it. |
| `sgdk-pr-295.m68k` (original m68k triple and layout) | `unsupported` | `unsupported` | `unsupported target triple m68k-unknown-unknown-elf: the semantics fixes x86-64 Linux` (docs: modules and global values, "The two targets") |
| `sgdk-pr-295.bigendian` (layout only, no triple) | `unsupported` | `unsupported` | `unsupported data layout "E-m:e-p:32:16:32-…": the semantics fixes x86-64 Linux` (docs: modules and global values, "The data layout") |

## Gaps, ranked by cases blocked

No gap blocks any of the nine functions as extracted. Below are the gaps that would block a case
if it were run in its original form, or extended to the rest of its fix.

1. **Target fixed to x86-64 Linux (docs: modules and global values, "The two targets"): 2 cases**
   (`sgdk-pr-295`, `sgdk-pr-295-rounded-int`). The original SGDK IR targets
   `m68k-unknown-unknown-elf`, which is big-endian, with 32-bit pointers and 16-bit-aligned `i32`.
   Both the triple and the layout are rejected at elaboration. sgdk-pr-295's IR in `ll/` keeps
   the directives as comments. Both functions use only integer arithmetic, so they behave the same
   on any target. A memory-touching m68k function would need a second layout, and big-endian byte
   order, in the memory model.
2. **Floating point: 1 case, the rest of `libass-pr-261`.** The case covers only
   `mult_alpha`. The other parts of that upstream fix are `dtoi32` (`isnan`, a `double` →
   `int32_t` conversion with range checks), `calc_anim_int32`, `interpolate_alpha` and the
   `\move`/`\t` timing code (`double` division, `pow`). All of them need FP arithmetic and
   `fptosi`, plus the libm calls.
3. **Inline asm: 0 cases.** SGDK's `maths.c` defines `divu`/`divs`/`modu` with m68k inline asm,
   but neither extracted function calls them.

**Diagnostics.** `checkAttrs` (`LLVM2Lean/IR/Sem/Frame.lean`) names the boundary of a `noundef`
violation on a parameter or a return value (`argument 1 violates noundef`, `return value of @f
violates noundef`); `out/results.jsonl` records the first. Open: `srem` by a poison divisor (aait,
`m = INT32_MAX`) reports "divisor may be zero, or INT_MIN % -1" without saying that the divisor is
poison.

## The cases: bug, property, and what the proofs must show

For each case, the proof of the fixed version states UB-freedom (no `ub` outcome) and the
functional property under the case's preconditions, and the proof about the buggy version exhibits
the concrete counterexample above.

**sgdk-pr-295.** SGDK's `fix16` is a 10.6 fixed-point `s16`. `fix16Round` should round up exactly
when the six fraction bits exceed ½ (32/64). The buggy test `FIX16(value) > FIX16(0.5)` shifts the
whole value left by 6 and compares that, so 1/64 rounds up to 1.0. The property: for every `v` with
`frac(v) ≤ 32`, the result is `v & 0xFFC0` (the integer part). *To prove:* the function is UB-free
on every `i16` (`mul nsw i32 (sext v), 64` cannot overflow, and the rest is `and`/`trunc`), in both
versions. The proof obligation is the functional property only: masking under `frac ≤ 32`.

**sgdk-pr-295-rounded-int.** The same wrong test in `fix16ToRoundedInt`, which returns `v >> 6`,
plus 1 when rounding up. The property: `frac(v) ≤ 32` implies the result is `v >>ₛ 6`. *To prove:*
UB-free on every `i16` (`add nsw (v >>ₛ 6), 1` is at most 2⁹ + 1), and the functional property `v
>>ₛ 6`.

**libass-pr-261.** `mult_alpha` multiplies two alpha values (0xFF = transparent). The buggy formula
assumes both operands are ≤ 0xFF. With `b > 0xFF`, `0xFF - b` wraps in `u32` and the result is
garbage. The fix computes `a - (a·b + 0x7F)/0xFF + b` in 64 bits. The property: `mult_alpha(0, b) =
b` for every `u32 b`. *To prove:* UB-free on all inputs (no flags, and `udiv` by the constant 255).
Functional property: `a = 0` implies the result is `b`. As the rounding probe shows, the fix also
changes in-range results from truncation to round-to-nearest.

**libfixmath-pr-20.** `fix16_lerp32(a, b, f)` interpolates 16.16 values as `(a·(2³² − f) + b·f) >>
32`. The buggy code computes the weight `2³² − f` as `(u32)(0 − f)`, which is 0 instead of 2³² when
`f = 0`, so `lerp(a, b, 0)` returns 0. The property: for `f = 0` and non-negative `a, b < 2³¹`, the
result is `a`. *To prove:* UB-freedom over all inputs needs the bounds behind its four `nsw`
flags: two products of inputs, and the `add nsw` of those products, whose bound is non-linear too.
`|a·(2³² − f)| ≤ 2⁶³` holds, with equality at
`a = −2³¹, f = 0`, and the `add nsw` is bounded because the two weights sum to 2³². The functional
property is `f = 0` implies `a`; the run shows it also holds for negative `a`.

**libfixmath-pr-26.** `fix16_abs(x)` is `x < 0 ? -x : x`, and `-INT32_MIN` overflows (UB in C, `sub
nsw` poison in IR). The fix negates as `uint32_t`, which wraps to `INT32_MIN`. The property: on
every defined input, the result is a defined 32-bit value and execution does not fail. *To prove:*
this property is the poison-freedom of the result itself. The fixed version has no flags, so it
holds on all inputs. For the buggy version, the proof exhibits `INT32_MIN` with a poison result.
`fix16_abs` has no `noundef` on its return, so the UB happens only at the caller's use.

**snappy-pr-242.** `MaxCompressedLength(n) = 32 + n + n/6` is the worst-case output size used to
size buffers. Near `SIZE_MAX` it wraps to a small number, which leads to an undersized allocation.
The fix returns `SIZE_MAX` when `n > (SIZE_MAX − 32)/7·6`. The property: above that cutoff, the
result is `SIZE_MAX`. *To prove:* UB-free on all inputs (no flags). The fixed version calls
`std::numeric_limits<size_t>::max()` (`@size_t_max` in `ll/`), so the proof needs the call rule or
an inlined callee summary. Functional property: `n > 15811494920322472782` implies `SIZE_MAX`.

**zstd-pr-2779.** `FSE_NCountWriteBound(v, t)` bounds the size of an FSE normalized-count header.
The buggy `((v+1)·t >> 3) + 3` ignores that the bit counter starts at 4 and that the first two
symbols may take one extra bit each. The fix uses `((v+1)·t + 6)/8 + 3`. The property: for `t = 1`
and `0 < v < 100000`, the result is `(v + 7)/8 + 3`. *To prove:* UB-free on all inputs (no flags;
the `u32` product can wrap for large `v·t`, which the precondition keeps out). Functional property
under `t = 1`.

**zstd-pr-3362.** `ZSTD_compressBound(n) = n + n/256 + small margin` wraps above
`ZSTD_MAX_INPUT_SIZE = 0xFF00FF00FF00FF00`. At `threshold + 1` it returns exactly 0, a "bound" that
callers accept. The fix returns `ERROR(srcSize_wrong)` (`(size_t)−72`) when the bound would be 0.
The property: `n > 0xFF00FF00FF00FF00` implies −72. *To prove:* UB-free on all inputs (no flags).
Functional property: the saturated branch returns −72.

**aait-se-demo-pr-13.** `modulo_multiply(a, b, m)` should return `(a·b) % m`, but the buggy version
divides by `m + 1`. This gives wrong results everywhere, division by zero at `m = −1`, and signed
overflow at `m = INT32_MAX`. The property: whenever `a·b` does not overflow, `m ≠ 0` and `(a·b, m) ≠
(INT32_MIN, −1)`, the result is `(a·b) srem m`. *To prove:* UB-freedom of the fixed version holds
exactly under those three preconditions: `mul nsw` poison would make the `noundef` return UB, and
`srem` by 0 or `INT32_MIN % −1` is immediate UB. The functional property is the `srem` equation. The
buggy version additionally has UB at `m = −1` and `m = INT32_MAX`, both shown in the runs above.

# Proving the cases with the program logic

The proofs show, for each case, what the runs only ran: the fixed version meets the case's
property under total correctness, and the buggy version violates it. The proofs are written as a
user of the framework would write them (`ll_def`, `llvm_lvcgen`, `vcs_eq`, `llvm_simp`, the Core's
cut rules, the native entry rules; below).
The nine cases are in `LLVM2Lean/Tests/Bench/B1/<Case>.lean`, one module per case (the template case,
`sgdk-pr-295`, is `Sgdk295.lean`), with shared lemmas in
`LLVM2Lean/Tests/Bench/B1/Common.lean`; `LLVM2Lean/Tests/Bench.lean` imports them all. They are outside the
`LLVM2Lean` namespace and may use `bv_decide`. Build one module at a time:
`lake build LLVM2Lean.Tests.Bench.B1.Zstd2779`.

**All nine cases are proved over owned memory**, with the ownership logic of `LLVM2Lean/IR/Own/`,
at the call level: each body is walked by `llvm_lvcgen`, owning nothing, from the state
inside the call; each fixed body, the helpers' included, gives the caller its state back at the
`ret` (`St.Kept`); a buggy body's postcondition is its result only; each call contract follows by
the native entry rules (`IR/Own/CallOfBody.lean`, `IR/Own/CallUnrooted.lean`). Each theorem of the
table keeps its name and its statement, with `s.mem.Wf` added to the start state's precondition
(`llvm_from_native`, `IR/Own/Bridge.lean`); `buggy_violates_property` keeps its exact statement. In
every case but aait-se-demo-pr-13, the precondition of each body and each call contract is shown to
hold at a concrete state (`Applies`). The call-site rules built from a tested contract (`max_keep`,
`fixed_property_keep`, by `ltripleL_call_keep`) and libass's `fixed_property_local`
(`fixed_spec_local` at `a = 0`) have no test of their own: they are used inside the tested bodies.
aait-se-demo-pr-13 has no `Applies` test: its contracts are instantiated at the empty state only, by
the `stEmpty` examples of `fixed_property` and `buggy_spec` and by the two `buggy_violates_property`
proofs, and its `fixed_property_local` and `fixed_property_heap` are not instantiated at all.

**Result: fixed 9/9, buggy 9/9.** All nine fixed versions are proved at the call level (a contract
on `Module.call`).

**What is proved.** For the fixed version, each `fixed_property` is a total-correctness triple
(`ET`: no outcome, so no UB, `unsupported` or ill-formed run, and no divergence). It covers a call
in any containing module, from any caller state where the callee is not active, for every input that
satisfies the case's precondition. The call returns the specified value and preserves the
caller's blocks, contents, frames, activations and root flag (`St.Kept`). No module-wide `norecurse`
ban or `activeOK` assumption remains. In every case the caller state's memory is also well-formed
(`Mem.Wf`, the invariant every memory operation keeps, `IR/Memory/Wf.lean`). Snappy also requires
the containing module to hold its helper at slot 1 (`hmax`), and that slot not to be active; the
slot is embedded in its internal calls.
Relocated-callee examples include `norecurse` callers, and Libass's `identity_twice` demonstrates
composition through the call-site contract.
For the buggy version, each `buggy_violates_property` is `¬ ∀ inputs, pre → ⦃…⦄ call ⦃r = the
specified value; EF⦄`. The proof combines a total-correctness spec of the buggy function at a
counterexample input with the property, which uses only partial correctness, and runs both from the
empty state (`ltripleL_forces` from the native contract, or `ltripleL_refutes` when the run ends in
UB). Most cases also prove a general spec of each version on every input (`fixed_spec`,
`buggy_spec`), and derive the property from it.

**How the properties are stated.** Inputs are `BitVec`s, so a bound `x < 2³¹` is
`x.toNat < 2³¹`. "The run does not fail and the result is a defined value" is "no outcome" and
`r = .ret (.int w (.val v))`: a `.val` is never poison, and the `noundef` returns are checked by
the `ret`. The theorems are total correctness, with UB-freedom stated explicitly, and the fixed
call-level contracts quantify over containing modules and caller contexts and prove state
preservation.

| Case | Fixed: property proved (`fixed_property`) | Buggy: violation proved | Lines fixed / buggy (VCs) | Axioms | Blockers |
|---|---|---|---|---|---|
| aait-se-demo-pr-13 | `¬smulOverflow a b`, `m ≠ 0`, `¬sdivOverflow (a·b) m` ⟹ result `(a·b).srem m` | wrong result: `(3,5,7)` gives `7`, want `1` (`buggy_violates_property`); UB: `(3,5,−1)` meets the precondition and every run ends in `srem`-by-0 UB (`buggy_violates_property_ub`) | 97 (2) / 85 (2) | std | — |
| libass-pr-261 | `mult_alpha(0, b) = b` for every `b` (`fixed_spec`: UB-free on every input) | `(0, 256)` gives `4278124543` | 119 (0) / 38 (0) | std | — |
| libfixmath-pr-20 | `f = 0`, `a, b < 2³¹` ⟹ result `a` (the bounds are not needed); also `fixed_total`: UB-free with value `fixedResult a b f` on *every* input | `lerp(1.0, 2.0, 0)` gives `0`; `buggy_f0`: `0` for every `a, b` at `f = 0` | 139 (1) / 58 (1) | fixed: std + `bv_decide`; buggy: std | — |
| libfixmath-pr-26 | every input returns a defined (`.val`) `i32` | `INT32_MIN` returns poison (`buggy_spec`: the result is `poisonIf (ssubOverflow 0 x) (−x)`) | 101 (6) / 53 (6) | std | — |
| sgdk-pr-295 | `(sext v & 63) ≤ 32` ⟹ `trunc₁₆ (sext v & ~63)`; also the template's partial `fix16Round_spec` and `fix16Round_property` | `80` (1.25) gives `128` (2.0), want `64` (1.0) | 120 (7) / 66 (7) | std | — |
| sgdk-pr-295-rounded-int | `(sext v & 63) ≤ 32` ⟹ `trunc₁₆ (sext v >>ₛ 6)` | `v = 1` (1/64) gives `1`, want `0` | 115 (7) / 57 (7) | std + `bv_decide` | — |
| snappy-pr-242 | `n > 15811494920322472782` ⟹ `SIZE_MAX`. The callee `numeric_limits::max()` gets its own state-preserving total contract (`max_spec_local`), used at each call site by `max_keep` | `SIZE_MAX` gives `3074457345618258633` | 161 (8) / 49 (0) | std | `ltripleL_call_keep` (library rule) |
| zstd-pr-2779 | `t = 1`, `0 < v < 100000` ⟹ `(v + 7)/8 + 3` | `(1, 1)` gives `3`, want `4` | 112 (1) / 76 (1) | std | — |
| zstd-pr-3362 | `n > 0xFF00FF00FF00FF00` ⟹ `2⁶⁴ − 72` (10 blocks) | `SIZE_MAX` gives `2⁵⁶ − 2` | 147 (6) / 76 (2) | std | — |
| **Total (9 cases)** | | | **1111 (38) / 558 (26)**, + 26 shared (`Common.lean`) | | |

*Lines* are non-blank, non-comment lines, excluding the `ll_def` text and the `import`/`open`/
`namespace`/`section`/`variable`/`end`/`set_option` lines. All declarations and composition
examples before the buggy `ll_def` count as fixed-side work; those after it count as buggy-side
work. `Common.lean` is counted separately.
*VCs* is the sum of the `vcs_eq n` checks across every block proof, composition examples included;
it does not count the separate entry-side conditions. It counts the goals `llvm_lvcgen` leaves,
pinned by those checks. The `Applies` tests and concrete examples count with the side whose `ll_def`
they follow: in aait-se-demo-pr-13, libass-pr-261, libfixmath-pr-20, libfixmath-pr-26,
sgdk-pr-295 and sgdk-pr-295-rounded-int the fixed side's tests come before the buggy `ll_def` and
count as fixed-side lines; in the other three cases every test sits at the module's end and counts
as buggy-side lines.
*Axioms* (`#print axioms` of `fixed_property` and every `buggy_violates_property*`): "std" is
`propext`, `Classical.choice`, `Quot.sound`. "+ `bv_decide`" adds the native-evaluation axioms
that `bv_decide` introduces (`<lemma>._native.bv_decide.ax_*`), from `noOv_f0`/`fixed_property`
(libfixmath-pr-20; `fixed_total` has those of `ov_mul_a`, `ov_mul_b`) and from `no_overflow`, `no_overflow_mul` and `cond_false`
(sgdk-pr-295-rounded-int), the certificates of the reviewed list (`layers.toml`). libass-pr-261's
`fixedResult_zero` calls `bv_decide`, which closes it without a certificate. No `sorry`.

**Where the effort goes.** The nine case modules contain 1,669 counted lines plus 26 shared. The
block proofs let the walk (`llvm_lvcgen`) discharge instruction bookkeeping, leaving arithmetic and
control flow. The cost grows with the number of blocks: each
spells out its environment shape and has a case in the cut-map match. Zstd3362 has ten blocks and
147 fixed-side lines with 6 VCs, including its call contract and relocated-caller example. The shared unrooted entry lemma removes repeated
module-wide checks without changing the instruction proofs. Remaining per-block boilerplate
could be generated from the CFG (`Block.idom`, `inherit`, `params`).

**Blockers and gaps in the program logic** (none stops a case):

1. **Total-correctness call-site rules are available.** Snappy's helper calls go through
   `max_keep`, the library's `ltripleL_call_keep` over the helper's native contract
   `max_spec_local`. It keeps the caller's facts and requires only that the helper is not active.
   The whole-state rule `max_call`, derived from `max_spec` by the library's
   `spec_of_contract_rel_total`, serves a whole-state caller; it preserves caller state and
   requires the helper not active and a well-formed memory (`s.mem.Wf`). The fixed main contract
   tracks the helper's inactivity across both branches and helper calls; no module-wide
   `norecurse` ban remains.
2. **`llvm_simp` leaves `IBinOp.shiftOOR <literal>` unreduced.** Every `lshr`/`ashr` needs
   `llvm_simp [IBinOp.shiftOOR]`. `Sgdk295.lean` has no shift, so the template does not show it.
3. **Block labels are in reverse postorder, not source order.** For a diamond, the label after
   the entry is the false successor. A user must inspect `f.blocks`
   (`idom`/`inherit`/`params`) to write the cut map, and nothing in the template says so.
4. **`ll_def` declares `name.f<i>` and `name.get_f<i>` in the current namespace**, like `name`
   (`FVM.FrontendKit.defProgram`), so two modules that both use `ll_def fixed` inside their own
   namespaces can be imported together. The case modules call it outside their namespace with the
   fully qualified name, which declares the same names.
5. The library supplies consequence and total-correctness rules (`total_mono`,
   `spec_of_contract_rel_total`). The `directOK` VC of a direct call is left to the user and closed by `rfl`.

**UB-freedom on every input, libfixmath-pr-20.** The fixed version is UB-free on *every* input
only if its four `nsw` flags never fire (`NoOv`). `bv_decide` discharges three of them in
seconds. The fourth is the `add nsw` of `a·(2³² − f) + b·f`, a convex combination of two 64-bit
products. It timed out in the SAT solver, at the 10 s default and again after more than 6 minutes
with a 600 s timeout. So `ov_add` proves it on `toInt` instead: `toInt_mul_of_not_smulOverflow`,
then `Int.mul_le_mul_of_nonneg_right` for each weight, then `omega`, in 30 lines. `fixed_total`
is then total correctness on all inputs.

**Not proved.** The UB probe run at `m = INT32_MAX` for aait's buggy version, where `add nsw`
overflows, is not re-proved. Only the `m = −1` UB is.
