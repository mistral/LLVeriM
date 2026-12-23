import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Attrs
import LLVM2Lean.Tests.IR.Sem.Pairs.Checked
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory
import LLVM2Lean.Tests.IR.Sem.Pairs.OverApprox
import LLVM2Lean.Tests.IR.Sem.Pairs.Calls
import LLVM2Lean.Tests.IR.Sem.Pairs.Coverage
import LLVM2Lean.Tests.IR.Sem.Pairs.CoverageLibc
import LLVM2Lean.Tests.IR.Sem.Pairs.CoverageRuntime
import LLVM2Lean.Tests.IR.Sem.Pairs.Label
import LLVM2Lean.Tests.IR.Sem.Pairs.KnownGaps
import LLVM2Lean.Tests.IR.Sem.Pairs.Capture
import LLVM2Lean.Tests.IR.Sem.Pairs.Env
import LLVM2Lean.Tests.IR.Sem.Pairs.Abi
import LLVM2Lean.Tests.IR.Sem.Pairs.CallExact
import LLVM2Lean.Tests.IR.Sem.Pairs.CallOrder
import LLVM2Lean.Tests.IR.Sem.Pairs.NullAddr
import LLVM2Lean.Tests.IR.Sem.Pairs.ZeroSize

/-!
# UB/control pairs

Every check that llubi cannot see, and every deliberate over-approximation, pinned by a pair of
`.ll` programs in `LLVM2Lean/Tests/IR/Sem/Pairs/`: `X.ub.ll` must be UB, with a message naming the check
(`Pairs.ubWith`), or, for an `unsupported` boundary of the semantics (a text LangRef
gives no consequence, a memory access it cannot be exact on; docs: coverage, "Where the semantics
answers unsupported"), `unsupported` with a message naming the check or the refusal
(`Memory.unsuppWith`); and `X.ok.ll`, a minimal variant, must return a known value
(`Pairs.verdict`). One exception keeps its name: `abi_byval_named.ub.ll` is defined since `byval`
types are compared by allocation size (docs: attributes and operand bundles, "byval copies"), and
its guard says so. A mutant that makes the semantics more defined inside llubi's sight is killed by
the differential corpus; one in llubi's blind spot, or one that removes an over-approximation,
agrees with llubi at least as well as the semantics does and is killed only by the UB side of a
pair. The control kills the opposite mutant, one that makes the check fire where it must not.

Modules: `Run` (running a pair), `Attrs` (attributes llubi does not check), `Checked` (checks
llubi makes too), `Memory` (the alignment and initial contents of globals, and the access rules
where the semantics answers `unsupported` or reads what LangRef gives), `OverApprox`
(deliberate over-approximations), `Calls` (controls for the programs of `LLVM2Lean/Tests/IR/Sem/calls/`, which
are the UB sides), and the rules a coverage measurement of the semantics found unreached:
`Coverage` (memory model), `CoverageLibc` (C library), `CoverageRuntime` (C++ runtime, exit
processing, environment frames), `Label` (label addresses, which llubi compares and converts as
pointers), `Capture` (what a comparison or a pointer's bits read of an address `captures` keeps
private), `KnownGaps` (known gaps
that remove UB and stay open: each UB side is pinned to its current, defined verdict, so a fix
flips it; the table is in `KnownGaps.lean`; docs: limits, "Known gaps pinned by tests"), `Env` (what
an unknown external function does, judged against the live activations), `Abi` (ABI attributes on
one side of a call only, `unsupported`; `llvm.memcpy.inline` with overlapping ranges, UB, and with
equal ones, defined), `CallExact` (a call's boundary checks: UB where LangRef decides, by one text or
by composing several, `unsupported` where it gives no consequence), `CallOrder` (a call's refusals
come after the UB decided on the same step, docs: semantics, "Refusals come after decided UB"),
`NullAddr` (a deallocation of a pointer equal to null) and `ZeroSize` (accesses of no byte).

**llubi** is llubi 23.1.3 (Homebrew LLVM 23.1.3; llubi 23.1.5 for the access-rule rows of
`Memory.lean` and the rows of `env_heldfrag`, `env_escfrag` and `resume_nounwind`) through
`scripts/difftest/oracle.py` (`--deterministic`, `--max-mem=268435456 --max-steps=10000000`, 20 s
timeout, one run at a time): its verdict on the
UB side, then on the control. "UB" means llubi checks it;
`ret n` on the UB side means llubi does not (or, for an over-approximation, that LLVM is
defined); "status 7" is `exit(7)`; "unsupp." means llubi rejects the program (C++ exceptions,
`strlen`, unknown externals). Every control that llubi runs returns the same value (and output) as
ours. **Ours** is the substring of our UB message each test pins; for a check that makes a value
poison, the UB is the use that consumes it, and the same file without the attribute is defined
(`Pairs.without`).

## Attributes llubi does not check (`Attrs.lean`)

| check | pair | llubi | ours | manual |
|---|---|---|---|---|
| `returned` (definition; LLVM's reading) | `returned` | ret 5 / ret 3 | `returned: the result is not the argument` | (docs: readings of LangRef, "A result other than the returned argument") |
| `returned` (call site; LLVM's reading) | `returned_site` | ret 5 / ret 3 | `returned: the call's result is not its argument` | (docs: readings of LangRef, "A result other than the returned argument") |
| `noreturn` (definition) | `noreturn` | ret 3 / status 7 | `return from a noreturn function` | (docs: attributes and operand bundles, "noreturn, nounwind and norecurse") |
| `noreturn` (call site) | `noreturn_site` | ret 3 / status 7 | `a noreturn call returned` | (docs: attributes and operand bundles, "noreturn, nounwind and norecurse") |
| `nounwind` (definition) | `nounwind` | unsupp. / unsupp. | `unwinding out of a nounwind function` | (docs: calls, "How a frame ends: return or unwind"; attributes and operand bundles, "noreturn, nounwind and norecurse") |
| `nounwind` (call site) | `nounwind_site` | unsupp. / unsupp. | `a nounwind call unwound` | (docs: calls, "How a frame ends: return or unwind"; attributes and operand bundles, "noreturn, nounwind and norecurse") |
| `norecurse` (LLVM's reading) | `norecurse` | ret 1 / ret 0 | `norecurse: f is on a cycle` | (docs: attributes and operand bundles, "noreturn, nounwind and norecurse"; readings of LangRef, "norecurse cycles on the call stack") |
| `memory(none)` (LLVM's reading) | `memory_none` | ret 7 / ret 7 | `memory(...): … gives the right none` | (docs: attributes and operand bundles, "The effect check"; readings of LangRef, "Reads under a memory(...) right none") |
| `memory(read)` | `memory_read` | ret 1 / ret 7 | `memory(...): … writes` | (docs: attributes and operand bundles, "The effect check") |
| `memory(write)` (a read before the write is poison) | `memory_write` | ret 1 / ret 9 | `br on poison` | (docs: attributes and operand bundles, "Reads before the write are poison") |
| `memory(write)` (that poison is the read's only; memory keeps the byte) | `memory_write_unread` | ret 1 / ret 1 | `br on poison` | (docs: attributes and operand bundles, "Reads before the write are poison") |
| `memory(...)` on a call site (LLVM's reading) | `memory_site` | ret 7 / ret 7 | `memory(...): … gives the right none` | (docs: attributes and operand bundles, "The effect check"; readings of LangRef, "Reads under a memory(...) right none") |
| `memory(argmem: read)` | `memory_argmem` | ret 1 / ret 6 | `memory(...): … writes` | (docs: attributes and operand bundles, "The effect check") |
| `captures(none)` | `captures` | ret 5 / ret 5 | `captures: an access … after the call ended` | (docs: pointers, "Capture") |
| `captures(read_provenance)` | `captures_readprov` | ret 6 / ret 5 | `captures(read_provenance): a store …` | (docs: pointers, "Capture") |
| `readonly` (parameter) | `readonly` | ret 1 / ret 5 | `readonly: a store through the parameter` | (docs: attributes and operand bundles, "The effect check") |
| `writeonly` (parameter; a read before the write is poison) | `writeonly` | ret 1 / ret 3 | `br on poison` | (docs: attributes and operand bundles, "Reads before the write are poison") |
| `readnone` (parameter) | `readnone` | ret 4 / ret 4 | `readnone: an access through the parameter` | (docs: attributes and operand bundles, "The effect check") |
| `nofree` (function) | `nofree` | ret 0 / ret 0 | `nofree: a function frees memory … (LLVM reads such memory as never freed)` | (docs: attributes and operand bundles, "nofree and nofreeobj"; readings of LangRef, "Frees only a function's nofree forbids") |
| `nofree` (parameter) | `nofree_param` | ret 0 / ret 0 | `nofree: a free through a pointer based on a nofree parameter …` | (docs: attributes and operand bundles, "nofree and nofreeobj") |
| `noalias` (`noaliasExact` on; off: the UB side returns 1) | `noalias` | ret 1 / ret 7 | `noalias: a byte modified and accessed …` | (docs: attributes and operand bundles, "noalias"; attributes and operand bundles, "noalias as a caller assumption") |
| `initializes` (definition) | `initializes` | ret 5 / ret 3 | `argument 0 violates noundef` | (docs: attributes and operand bundles, "The initializes attribute") |
| `initializes` (declaration) | `initializes_decl` | unsupp. / unsupp. | `br on poison` | (docs: attributes and operand bundles, "The initializes attribute") |
| `inrange` | `inrange` | ret 40 / ret 20 | `inrange: an access outside …` | (docs: pointers, "Roots: what a pointer is based on") |
| `writable` | `writable` | ret 1 / ret 1 | `store to read-only memory` | (docs: attributes and operand bundles, "sret and writable arguments") |
| `dead_on_unwind` | `dead_on_unwind` | unsupp. / ret 5 | `br on poison` | (docs: attributes and operand bundles, "dead_on_unwind and dead_on_return") |
| `dead_on_return` | `dead_on_return` | ret 1 / ret 9 | `br on poison` | (docs: attributes and operand bundles, "dead_on_unwind and dead_on_return") |
| the entry function's own return attributes (rule 5) | `ret_main` | ret 7 / ret 3 | `return value of @main violates noundef` | (docs: attributes and operand bundles, "A call's result: one combined check") |
| a declaration's `noundef` with a call-site `range`, environment frame | `ret_env_site_range` | unsupp. / unsupp. | `call result violates noundef` | (docs: attributes and operand bundles, "A call's result: one combined check") |

## ABI attributes on one side of a call, `llvm.memcpy.inline` (`Abi.lean`)

llubi with the same flags.

| check | pair | llubi | ours | manual |
|---|---|---|---|---|
| `zeroext` on the callee's parameter only | `abi_zeroext` | ret 7 / ret 7 | `argument 0: zeroext on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `sret` on the callee's parameter only | `abi_sret` | ret 5 / ret 5 | `argument 0: sret on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `inreg` on an indirect call site only | `abi_inreg_indirect` | ret 7 / ret 7 | `argument 0: inreg on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `byval` at different `align`s | `abi_byval_align` | UB (poison pointer) / ret 7 | `argument 0: byval with different alignments` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `zeroext` on a declaration's call site only | `abi_decl` | unsupp. / unsupp. | `argument 0: zeroext on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `signext` on an intrinsic's argument | `abi_intrinsic` | ret 7 / ret 7 | `argument 0: signext on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `inreg` on a variadic callee's declared parameter (extra argument not compared) | `abi_vararg` | ret 1 / ret 1 | `argument 0: inreg on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `signext` on the callee's result only, refused before the callee runs | `abi_signext_ret` | status 3 / status 3 | `call result: signext on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `byval` at two named structures with one body: one allocation size, one copy | `abi_byval_named` | ret 7 / ret 7 | (defined) | (docs: attributes and operand bundles, "ABI attributes agree at a call"; attributes and operand bundles, "byval copies") |
| `llvm.memcpy.inline` with ranges overlapping from different addresses; the control's are equal (defined, as LLVM 23.1.6 reads them) | `abi_memcpy_inline` | UB / ret 7 | `llvm.memcpy.inline with overlapping ranges` | (docs: readings of LangRef, "llvm.memcpy.inline and overlapping ranges") |
| `llvm.memcpy.inline` from a dead block at the destination's address (oracle `reuse4096`; ours: `unsupported`) | `abi_memcpy_inline_dead` | ret 0 / ret 0 | `load from a dead stack object whose addresses an alive block has taken` | (docs: pointers, "Dead blocks whose addresses were reused"; readings of LangRef, "llvm.memcpy.inline and overlapping ranges") |

## Checks llubi makes too (`Checked.lean`)

| check | pair | llubi | ours | manual |
|---|---|---|---|---|
| `noundef` (argument) | `noundef` | UB / ret 4 | `argument 0 violates noundef` | (docs: attributes and operand bundles, "Value checks") |
| `noundef` (return value) | `noundef_ret` | UB / ret 0 | `return value of @f violates noundef` | (docs: attributes and operand bundles, "Value checks") |
| `nonnull` | `nonnull` | UB / ret 1 | `argument 0 violates noundef` | (docs: attributes and operand bundles, "Value checks") |
| `align` (argument) | `align` | UB / ret 1 | `argument 0 violates noundef` | (docs: memory access and addressing operations, "One alignment rule over every layout"; attributes and operand bundles, "Value checks") |
| `dereferenceable` | `dereferenceable` | UB / ret 1 | `argument 0 violates dereferenceable(8): out-of-bounds access` | (docs: attributes and operand bundles, "Value checks") |
| `range` (argument) | `range` | UB / ret 9 | `argument 0 violates noundef` | (docs: attributes and operand bundles, "Value checks") |
| `byval` on one side only | `byval` | UB / ret 7 | (unsupported) `byval on one side of the call only` | (docs: attributes and operand bundles, "ABI attributes agree at a call") |
| `sret` | `sret` | UB (callee's store) / ret 2 | `argument 0 violates sret: out-of-bounds access` (at the call) | (docs: attributes and operand bundles, "sret and writable arguments") |
| a declaration's `noundef` with a call-site `range` | `ret_decl_site_range` | UB / ret 5 | `call result violates noundef` | (docs: attributes and operand bundles, "A call's result: one combined check") |
| `!range` (call) | `range_md_call` | UB / ret 1 | `br on poison` | (docs: attributes and operand bundles, "A call's result: one combined check") |
| `!range` (load) | `range_md_load` | UB / ret 1 | `br on poison` | (docs: memory access and addressing operations, "Metadata on a load") |
| `!noundef` (load) | `noundef_md` | UB / ret 3 | `!noundef: the loaded value is poison` | (docs: memory access and addressing operations, "Metadata on a load") |
| `!nonnull` (load) | `nonnull_md` | UB / ret 2 | `br on poison` | (docs: memory access and addressing operations, "Metadata on a load") |
| `!align` (load) | `align_md` | UB / ret 2 | `br on poison` | (docs: memory access and addressing operations, "Metadata on a load") |

## The memory: globals' layout and contents, and the access rules (`Memory.lean`)

| rule | pair | llubi | ours | manual |
|---|---|---|---|---|
| a global without `align`: preferred alignment, ABI alignment if `linkonce_odr`/`weak_odr` | `global_align` | UB / ret 0 | `misaligned access` | (docs: modules and global values, "Alignment of a global without align") |
| a global initialiser's padding is zero, a `store`'s is undef | `init_padding` | ret 0 / ret 0 | `br on poison` | (docs: readings of LangRef, "Padding of a global's initialiser") |
| a global initialised with `undef` is poison in every byte, padding included | `init_padding_undef` | ret 0 / ret 0 | `br on poison` | (docs: readings of LangRef, "Padding of a global's initialiser") |
| an access through `inttoptr (ptrtoint %a)`, based on `%a`: it reads `%a` | `inttoptr` | ret 7 / ret 7 | (both ret 7) | (docs: readings of LangRef, "No provenance from integers"; pointers, "Accesses through an address without provenance") |
| an access through the address 0 without provenance: UB | `noprov_null` | UB / ret 7 | `null pointer dereference` | (docs: pointers, "Accesses through an address without provenance") |
| `gep inbounds` off a pointer without provenance: the `inbounds` rule relative to its one contributing block | `gep_noprov` | ret 4 / ret 4 | (both ret 4) | (docs: readings of LangRef, "No provenance from integers"; pointers, "Accesses through an address without provenance") |
| `gep nusw`/`nuw` past the object: defined unless the address wraps; `inbounds`: poison | `gep_nusw_oob` | UB / ret 1 | `br on poison` | (docs: readings of LangRef, "getelementptr nusw and nuw past the object") |
| a `tail` callee's store into its caller's frame: UB; its load of the caller's `alloca`: UB too (`main2`, LLVM's reading) | `tail_hidden` | ret 0 / ret 1 | `store to a caller's stack during a tail call` | (docs: calls, "Tail calls"; readings of LangRef, "Tail callees reading the caller's alloca") |
| a `tail`/`musttail` callee's read of its caller's `alloca`, the call without `byval`: UB; the controls (no `tail`, the `alloca` passed `byval`, after the reveal) defined; `byval` calls, `va_start` areas, `byval` parameters `unsupported` (`tail_alloca_kept`) | `tail_alloca` | — | `load from a caller's alloca during a tail call` | (docs: calls, "Tail calls"; readings of LangRef, "Tail callees reading the caller's alloca") |
| a failed `cmpxchg` is a load; a successful one on a constant is UB | `cmpxchg_ro_fail` | unsupp. / unsupp. | `store to read-only memory` | (docs: readings of LangRef, "Failed cmpxchg and cmpxchg on poison") |
| a `cmpxchg` on a dead stack object compares poison: `unsupported` | `cmpxchg_dead` | unsupp. / unsupp. | (unsupported) `cmpxchg: a comparison with a poison value` | (docs: memory model and atomic orderings, "Which atomic accesses are modelled"; readings of LangRef, "Failed cmpxchg and cmpxchg on poison") |
| a C library read of a block a `tail` call hides: UB, as a dead object (`main2`: a `memcpy` source) | `libc_tail_hidden` | unsupp. / unsupp. | `C string: the object's lifetime has ended`; `library call: …` | (docs: calls, "Tail calls"; readings of LangRef, "Tail callees reading the caller's alloca") |
| pointer bytes read through an aggregate's integer leaf give the address | `ptr_agg_int` | ret 1 / ret 1 | (both ret 1) | (docs: readings of LangRef, "Pointer bytes read through an integer leaf") |
| `free`, `delete` or `realloc` of a pointer equal to null (address 0, its block's provenance kept): nothing freed, `realloc` is `malloc`; one byte into the block: UB (`NullAddr.lean`) | `null_addr` | UB / ret 0 | `free of a pointer that is not the start of its block` | (docs: library functions, "Heap blocks and allocator families") |
| an access of no byte (`{}`, `[0 x i32]`): UB through null, misaligned, freed, out of bounds, a store to a dead (a returned frame's too) or read-only object (llubi's reading); a `tail`-hidden frame and any volatile one `unsupported`; a dead load, one past the end and `llvm.memcpy`/`llvm.memset` of length 0 defined (`ZeroSize.lean`) | `zero_size` | UB / ret 0 | `null pointer dereference`; (unsupported) `zero-size access to a block a tail call hides` | (docs: readings of LangRef, "How a reading is chosen") |

llubi reads the `store`'s undef padding as 0 (`--deterministic`); LangRef makes the branch on it UB.

## Deliberate over-approximations (`OverApprox.lean`)

A rule in the last column is the rule of `corpus/allowlist.txt` that covers the difference in the
difftest corpus. A row without one matches no recorded difference of that corpus, so no rule
covers it (the alignment rows and the call-metadata rows lost theirs when the allowlist dropped
them).

| over-approximation | pair | llubi | ours | manual, allowlist |
|---|---|---|---|---|
| uninitialised `alloca` is poison | `uninit` | ret 1 / ret 1 | `br on poison` | (docs: readings of LangRef, "Uninitialised memory reads as poison"), rule 1 |
| uninitialised `malloc` memory is poison | `uninit_heap` | ret 1 / ret 1 | `br on poison` | (docs: readings of LangRef, "Uninitialised memory reads as poison"), rule 1 |
| `undef` is poison | `undef` | ret 1 / ret 1 | `br on poison` | (docs: readings of LangRef, "undef read as poison"), rule 1 |
| alignment over every layout (`alloca`) | `align_layout` | ret 7 / ret 7 | `misaligned access` | (docs: readings of LangRef, "Alignment checked over every layout") |
| alignment over every layout (global) | `align_global` | ret 7 / ret 7 | `misaligned access` | (docs: readings of LangRef, "Alignment checked over every layout") |
| a load through an `align` argument, over every layout | `align_attr_layout` | ret 6 / ret 6 | `misaligned access` | (docs: readings of LangRef, "Alignment checked over every layout") |
| `byval` source alignment over every layout | `align_byval` | ret 7 / ret 7 | `misaligned access` | (docs: attributes and operand bundles, "byval copies") |
| call `!range` with a definition's `noundef`: UB by composition, llubi differs | `ret_def_md_range` | ret 5 / ret 5 | `call result violates noundef (poison from the call's metadata)` | (docs: attributes and operand bundles, "A call's result: one combined check") |
| call `!range` with a declaration's `noundef`: UB by composition, llubi differs | `ret_decl_md_range` | ret 5 / ret 5 | `call result violates noundef (poison from the call's metadata)` | (docs: attributes and operand bundles, "A call's result: one combined check") |
| `free` of `operator new` memory | `free_new` | ret 3 / ret 3 | `unsupported`: `… another allocation family` (C++ leaves whether `operator new` uses `malloc` open) | (docs: library functions, "Allocator family mismatches") |
| `operator delete` of `new[]` memory | `delete_array` | ret 3 / ret 3 | `unsupported`: `… another allocation family` (the default `new[]` calls `new`: two readings) | (docs: library functions, "Allocator family mismatches") |

## Controls for the programs of `calls/` (`Calls.lean`; UB side `calls/X.ll`, control `calls_X.ok.ll`)

| program | check | llubi | ours |
|---|---|---|---|
| `t1` | `strlen` through `writeonly` (poison bytes) | unsupp. / unsupp. | `C string: a byte is poison` |
| `t2` | `strlen` after a `captures(none)` call | unsupp. / unsupp. | `captures: an access …` |
| `t3c` | `strlen` under `memory(none)` | unsupp. / unsupp. | `memory(...): … reads` |
| `t11` | `strlen` of unmarked `initializes` bytes | unsupp. / unsupp. | `C string: a byte is poison` |
| `p1_puts` | `puts` through `writeonly` (poison bytes) | ret 0 / ret 0 | `C string: a byte is poison` |
| `p1_ps` | `printf("%s")` under `memory(none)` | ret 3 / ret 3 | `memory(...): @printf accesses inaccessible memory`; with it allowed, `memory(...): … reads` |
| `p1_pn` | `printf("%n")` through `readonly` | ret 0 / ret 0 | `readonly: a store …` |
| `t8` | `memmove` of unmarked `initializes` bytes | unsupp. / unsupp. | `argument 0 violates noundef` |
| `t9` | `byval` copy under `memory(none)` | ret 7 / ret 7 | (unsupported) `a byval copy of memory …` |
| `t9b` | `byval` copy through `readnone` | ret 7 / ret 7 | (unsupported) `a byval copy of memory …` |
| `t9c` | `byval` copy after a `captures(none)` call | ret 7 / ret 7 | `captures: an access …` |
| `byval_mem` | `byval` copy of a global under `memory(none)` | ret 3 / ret 3 | (unsupported) `a byval copy of memory …` |
| `byval_init` | `byval` copy of unmarked `initializes` bytes | ret 1 / ret 1 | `br on poison` |
| `byval_capt` | `byval` copy after a `captures(none)` call | ret 5 / ret 5 | `captures: an access …` |
| `writable_ro` | `writable` store-back through `readonly` | ret 7 / ret 7 | `readonly: a store …` |
| `byval_readnone` | `byval` copy through `readnone` | ret 7 / ret 7 | (unsupported) `a byval copy of memory …` |
| `byval_memnone` | `byval` copy of `@G` under `memory(none)` | ret 7 / ret 7 | (unsupported) `a byval copy of memory …` |
| `fa_main` | callee `memory(none)`: LLVM infers the caller's | ret 3 / ret 3 | (unsupported) `a byval copy of memory …` |
| `tail_intr` | `tail` memcpy from a `byval` copy | ret 4 / ret 4 | (unsupported) `load from a caller's stack during a tail call` |
| `tail_memcpy_byval` | the same, copy as source (`main2`: an `alloca`, UB) | ret 7 / ret 7 | (unsupported) `load from a caller's stack during a tail call`; `main2`: `load from a caller's alloca during a tail call` |
| `atexit_byval` | exit handler taking `byval` | unsupp. / unsupp. | (unsupported) `exit handler: ABI attributes …` |
| `decl_dor` | `dead_on_return` on a declaration | unsupp. / unsupp. | `br on poison` |
| `byval_noalign` | `byval` without `align` (`unsupported`, not UB) | UB / ret 4 | (unsupported) |

The reads after the function's own write (`memory_write_reread.ok.ll`, `writeonly_reread.ok.ll`), the caller's read after a callee's read before its write
(`writeonly_unread.ok.ll`), the LICM regression (`licm_write_unread_src.ok.ll` and
`licm_write_unread.ok.ll`, the source and target of a hoisted read before the write, both 5;
adapted from LLVM's `LICM/scalar-promote.ll`, under LLVM's licence,
`corpus/llvm-readings/LICENSE.TXT`) and
`calls/fa3_main.ll` (defined: the caller's copy is a read before its write) are single defined
programs, checked in `Attrs.lean` and `Calls.lean`.

## Label addresses (`Label.lean`)

LangRef `blockaddress` (`LangRef c46feed:5620-5627`): defined only as an `indirectbr` operand
or compared with null; its bits may not be inspected. llubi run directly (`llubi --deterministic`).

| rule | pair | llubi | ours | manual |
|---|---|---|---|---|
| two unreachable label addresses compared | `label_dead_eq` | ret 2 / ret 2 | `icmp of a label address …` | (docs: terminators and value operations, "Label addresses and indirectbr"; pointers, "Addresses a program cannot observe") |
| two reachable label addresses compared | `label_live_eq` | ret 4 / ret 3 | `icmp of a label address …` | (docs: terminators and value operations, "Label addresses and indirectbr"; pointers, "Addresses a program cannot observe") |
| a label address compared with a data pointer | `label_global_eq` | ret 2 / ret 2 | `icmp of a label address …` | (docs: terminators and value operations, "Label addresses and indirectbr"; pointers, "Addresses a program cannot observe") |
| a label's bytes loaded as an integer (the load is `unsupported`, no longer poison) | `label_load_int` | ret 1 / ret 2 | (unsupported, at the load) | (docs: pointers, "Addresses a program cannot observe") |
| `ptrtoint` of a label (no control) | `label_ptrtoint.ll` | ret 1 | (unsupported) | (docs: readings of LangRef, "Inspecting a label address") |
| pointers computed from labels compared (no control) | `label_gep_eq.ll` | ret 2 | (unsupported) | (docs: readings of LangRef, "Inspecting a label address") |
| the round trip to `indirectbr` (no control) | `label_roundtrip.ll` | ret 7 | (unsupported, at the `ptrtoint`) | (docs: readings of LangRef, "Inspecting a label address") |

## The environment, judged against the live activations (`Env.lean`)

`checkEnvStep` (docs: attributes and operand bundles, "Environment steps judged by live
activations"): writes through every pointer the environment may hold (`St.envHeld`), reads judged
demonically (a read only a right `none` forbids is UB, LLVM's reading, after every other UB the step
decides), the location kinds no block holds, `nosync`. In this table and
the libc table, the "ours" column of a UB side may be an `unsupported` boundary. llubi
rejects every unknown external function ("Unrecognized instruction", exit 1), so all sides are
"unsupp.". "scripted" marks a pair run with an environment that writes
(`Env.envOrc`).

| rule | pair | llubi | ours | manual |
|---|---|---|---|---|
| `readonly`: a write through a pointer stored earlier (scripted) | `env_readonly_leak` | unsupp. / unsupp. | `readonly: a store through the parameter` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `argmem`: a write through a pointer an earlier call kept (scripted) | `env_argmem_leak` | unsupp. / unsupp. | `memory(...): … writes` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `captures(none)`: a revoked copy the environment holds | `env_captures_leak` | unsupp. / unsupp. | `captures: an access … after the call ended` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `readnone`: an argument the environment may read through | `env_readnone_arg` | unsupp. / unsupp. | `readnone: an access through the parameter` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `memory(...)`: memory the environment may read under a right `none` (LLVM's reading) | `env_memory_read` | unsupp. / unsupp. | `memory(...): an external call may read block …`; declared to write (scripted): `memory(...): … writes` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `noalias` (`noaliasExact` on; off: the UB side returns 2) | `env_noalias_read` | unsupp. / unsupp. | `noalias: a byte modified and accessed …` | (docs: attributes and operand bundles, "Environment steps judged by live activations"; attributes and operand bundles, "noalias as a caller assumption") |
| `memory(...)`: inaccessible memory | `env_inaccessible` | unsupp. / unsupp. | `memory(...): an external call may access inaccessible memory` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `nosync` | `env_nosync` | unsupp. / unsupp. | `nosync: an external call that may synchronize` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| the C++ by-value return stays defined (scripted; no UB side) | `env_nrvo.ll` | unsupp. | ret 7 | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| a built-in's inaccessible memory under the caller's `memory(...)` | `env_builtin_inaccessible` | ret 0 / ret 0 | `memory(...): @malloc accesses inaccessible memory` | (docs: library functions, "Attributes on built-in library functions") |
| a `nosync` function calling built-ins stays defined (no UB side) | `env_builtin_nosync.ll` | ret 0 (prints `hi`) | ret 0 | (docs: library functions, "Attributes on built-in library functions") |
| a pointer the environment wrote (`Root.env`) under `readonly` (scripted) | `env_frag_root` | unsupp. / unsupp. | `readonly: a store through the parameter` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| an environment free through the pointers it holds (`nofree`; scripted) | `env_free_nofree` | unsupp. / unsupp. | `nofree: a function frees memory …` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `readonly`: an external that may write keeps the argument, a later write through it; the control's is `memory(read)` (scripted) | `env_pure_arg` | unsupp. / unsupp. | `readonly: a store through the parameter` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| a `captures(address)` parameter passed to a `memory(read)` external stays defined (no UB side) | `env_pure_captures.ll` | unsupp. | ret 1 | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `nofree`: a free through a held pointer (scripted) | `env_free_held` | unsupp. / unsupp. | `nofree: a function frees memory …` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `readonly`: a pointer the environment produced (`Root.env`), handed back as an argument (scripted) | `env_put_arg` | unsupp. / unsupp. | `readonly: a store through the parameter` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `captures(none)`: a revoked copy the environment produced, read by a later external (scripted) | `env_captures_arg` | unsupp. / unsupp. | `captures: an access … after the call ended` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `captures(none)`: a revoked copy as the current argument of a `captures(none)` external | `env_revoked_arg` | unsupp. / unsupp. | `captures: an access … after the call ended` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `captures(none)`: a fragment of a block a live frame holds, written by the environment, used after the call (scripted) | `env_heldfrag` | unsupp. / unsupp. | `captures: an access through the argument after the call ended` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| `captures(none)`: the escape closure stops at an ended call's copy; an access through the pointer stays `unsupported` (scripted) | `env_escfrag` | unsupp. / unsupp. | (unsupported) `only through a pointer the environment may or may not hold` | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| a `memory(none)` external under a `nosync` caller stays defined (no UB side) | `env_memnone_nosync.ll` | unsupp. | ret 0 | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| an `errnomem: write` external under `other: none` stays defined (no UB side) | `env_errno_write.ll` | unsupp. | ret 0 | (docs: attributes and operand bundles, "Environment steps judged by live activations") |
| a `memory(none)` external's callback into a function that may write is `unsupported` (`callbackFits`; without the `memory(none)`, UB) (scripted; no UB file) | `env_callback_memnone.ll` | unsupp. | `unsupported`: `callback into @cb, whose declared attributes may exceed those of @g`; returning: ret 0; without `memory(none)`: `memory(...): an external call may access inaccessible memory` | (docs: calls, "Environment actions and callbacks") |

## Rules a coverage measurement found unreached (`Coverage.lean`, `CoverageLibc.lean`, `CoverageRuntime.lean`)

| rule | pair | llubi | ours | module |
|---|---|---|---|---|
| unwinding out of a `nounwind` function (a cleanup pad that resumes) | `resume_nounwind` | unsupp. / unsupp. | `unwinding out of a nounwind function` | `Coverage.lean` |
| `stackrestore` of a poison token | `stackrestore_poison` | unsupp. / unsupp. | (unsupported) `stackrestore of a poison or provenance-less token` | `Coverage.lean` |
| `lifetime.start` of an `alloca` a `stackrestore` popped | `lifetime_restored` | unsupp. / unsupp. | (unsupported) `lifetime.start of an alloca that an llvm.stackrestore popped` | `Coverage.lean` |
| `lifetime.end` of an `alloca` a `stackrestore` popped stays defined (no UB side) | `lifetime_end_restored.ll` | unsupp. | ret 7 | `Coverage.lean` |
| a store to an `alloca` a `stackrestore` popped | `store_restored` | unsupp. / unsupp. | `store to a stack object outside its lifetime` | `Coverage.lean` |
| `realloc` of an `inttoptr` pointer | `realloc_noprov` | unsupp. / unsupp. | (unsupported) `free of a pointer without provenance (inttoptr)` | `Coverage.lean` |
| `realloc` to size 0 | `realloc_zero` | unsupp. / unsupp. | (unsupported) `realloc to size 0` | `Coverage.lean` |
| `realloc` of an `alloca` | `realloc_alloca` | unsupp. / unsupp. | `realloc of a pointer not returned by malloc` | `Coverage.lean` |
| `memcpy` ranges overlapping by address (oracle `reuse4096`) | `memcpy_addr_overlap` | ret 0 / ret 0 | `memcpy with ranges overlapping in the address space` | `Coverage.lean` |
| `printf`: `#` with `%d` | `printf_alt_d` | ret 0 / ret 0 | ``printf: `#` flag with %d`` | `CoverageLibc.lean` |
| `printf`: `0` with `%s` | `printf_zero_s` | ret 0 / ret 0 | ``printf: `0` flag with %s`` | `CoverageLibc.lean` |
| `printf`: a precision with `%c` | `printf_prec_c` | unsupp. / ret 0 | `printf: a precision with %c` | `CoverageLibc.lean` |
| `printf`: `L` with `%d` | `printf_L_d` | unsupp. / ret 0 | ``printf: `L` with an integer conversion`` | `CoverageLibc.lean` |
| `printf`: `h` with `%c` | `printf_h_c` | ret 0 / ret 0 | `printf: a length modifier with %c` | `CoverageLibc.lean` |
| `printf`: `h` with `%s` | `printf_h_s` | ret 0 / ret 0 | `printf: a length modifier with %s` | `CoverageLibc.lean` |
| `printf`: `l` with `%p` | `printf_l_p` | ret 0 / ret 0 | `printf: a length modifier with %p` | `CoverageLibc.lean` |
| `printf`: `h` with `%f` | `printf_h_f` | ret 0 / ret 0 | `printf: a length modifier with a float conversion` | `CoverageLibc.lean` |
| `printf`: a width with `%n` | `printf_width_n` | ret 2 / ret 2 | `printf: flags, width or precision with %n` | `CoverageLibc.lean` |
| `printf`: `L` with `%n` | `printf_L_n` | unsupp. / ret 2 | ``printf: `L` with %n`` | `CoverageLibc.lean` |
| `printf`: an `i64` for `%d` | `printf_wrong_ty` | ret 0 / ret 0 | `printf: an argument does not have the type …` | `CoverageLibc.lean` |
| `malloc` declared `memory(none)` | `libc_memory` | ret 0 / ret 0 | `@malloc: its memory(...) excludes …` | `CoverageLibc.lean` |
| `exit` declared `willreturn` | `libc_willreturn` | status 3 / status 3 | `@exit: willreturn, but it ends the program` | `CoverageLibc.lean` |
| `puts` with a `readnone` parameter | `libc_readnone_arg` | ret 0 / ret 0 | `@puts: argument 0 is writeonly or readnone, …` | `CoverageLibc.lean` |
| `free` with a `nofree` parameter | `libc_nofree_arg` | ret 0 / ret 0 | `@free: frees its argument, but it is nofree` | `CoverageLibc.lean` |
| `puts` declared `noreturn` | `builtin_noreturn` | ret 0 / ret 0 | `@puts returned, but is noreturn` | `CoverageLibc.lean` |
| `putchar` with a `returned` parameter (LLVM's reading, docs: readings of LangRef, "A result other than the returned argument") | `builtin_returned` | unsupp. / unsupp. | `returned: the result is not the argument` | `CoverageLibc.lean` |
| C `memcpy` from a dead `alloca` | `libc_dead` | unsupp. / unsupp. | `library call: the object's lifetime has ended …` | `CoverageLibc.lean` |
| C `memcpy` of overlapping ranges | `libc_memcpy_overlap` | unsupp. / unsupp. | `memcpy: the source and destination overlap …` | `CoverageLibc.lean` |
| `__cxa_free_exception` of a `malloc` block | `eh_not_exc` | unsupp. / unsupp. | `__cxa_free_exception: not an exception object` | `CoverageRuntime.lean` |
| an integer over the type-info field | `eh_corrupt_hdr` | unsupp. / unsupp. | `__cxa_free_exception: corrupted exception header` | `CoverageRuntime.lean` |
| a stack address over a caught exception's type-info field | `eh_corrupt_type` | unsupp. / unsupp. | `__cxa_begin_catch: corrupted exception header` | `CoverageRuntime.lean` |
| `__cxa_begin_catch` of an exception never thrown | `eh_never_thrown` | unsupp. / unsupp. | `… the exception was never thrown` | `CoverageRuntime.lean` |
| `__cxa_free_exception` of a thrown exception | `eh_free_thrown` | unsupp. / unsupp. | `__cxa_free_exception: the exception was thrown` | `CoverageRuntime.lean` |
| `__cxa_throw` of a thrown exception | `eh_throw_twice` | unsupp. / unsupp. | `__cxa_throw: the exception was already thrown` | `CoverageRuntime.lean` |
| `__cxa_throw` with a stack type-info | `eh_tinfo_local` | unsupp. / unsupp. | `__cxa_throw: not a type-info object` | `CoverageRuntime.lean` |
| `__cxa_throw` with an `inttoptr` type-info | `eh_tinfo_noprov` | unsupp. / unsupp. | `__cxa_throw: not a type-info object` | `CoverageRuntime.lean` |
| `__cxa_throw` with an `inttoptr` destructor | `eh_dtor_noprov` | unsupp. / unsupp. | `__cxa_throw: invalid destructor pointer` | `CoverageRuntime.lean` |
| a second `__cxa_end_catch` | `eh_end_catch_none` | unsupp. / unsupp. | `__cxa_end_catch: no caught exception` | `CoverageRuntime.lean` |
| `llvm.eh.typeid.for` of a stack address | `eh_typeid_local` | unsupp. / unsupp. | `llvm.eh.typeid.for: not a type-info global` | `CoverageRuntime.lean` |
| `llvm.eh.typeid.for` of an `inttoptr` pointer | `eh_typeid_noprov` | unsupp. / unsupp. | `llvm.eh.typeid.for: not a type-info global` | `CoverageRuntime.lean` |
| `__cxa_free_exception(ptr poison)` | `eh_poison_arg` | unsupp. / unsupp. | `poison argument to a C++ runtime function` | `CoverageRuntime.lean` |
| `__cxa_throw` declared `nounwind` | `eh_nounwind` | unsupp. / unsupp. | `@__cxa_throw unwound, but is nounwind` | `CoverageRuntime.lean` |
| an exit handler that calls `exit` | `exit_twice` | unsupp. / unsupp. | `exit: exit processing has already begun …` | `CoverageRuntime.lean` |
| `exit` declared `nocallback`, a handler registered | `exit_nocallback` | unsupp. / unsupp. | `exit: the exit handlers call back into the module, …` | `CoverageRuntime.lean` |
| a global variable as exit handler | `atexit_global` | unsupp. / unsupp. | `exit handler: not a function` | `CoverageRuntime.lean` |
| an `inttoptr` exit handler (`unsupported`: it may be based on a function) | `atexit_noprov` | unsupp. / unsupp. | (unsupported) `exit handler: a pointer without provenance (inttoptr)` | `CoverageRuntime.lean` |
| an `i32 (i32)` exit handler (`unsupported`: target-specific) | `atexit_ty` | unsupp. / unsupp. | (unsupported) `exit handler: a function whose type is not void (ptr)` | `CoverageRuntime.lean` |
| an external `noreturn willreturn nounwind` | `env_noreturn_willreturn` | unsupp. / unsupp. | `call to external @g: noreturn, willreturn and nounwind` | `CoverageRuntime.lean` |

`havoc_exc_cap.ll` is one program, not a pair: the interpreter-only cap on the environment's
writes to a caught exception (`unsupported` in `llvm2lean-run`), checked in `CoverageRuntime.lean`
at a smaller size; `trap.ll`, in `Coverage.lean`, ends in `Outcome.trap`.

**Not paired here.** `willreturn` and `mustprogress` are trace properties (`IR/Progress`; docs:
termination and progress, "Violations of mustprogress and willreturn"), not run outcomes;
`speculatable`, call-site `readonly`/`writeonly`/`readnone`/ `nofree`/`captures`/`initializes` and
`byval` without `align` are `unsupported`, not UB; `dereferenceable_or_null`, `nofreeobj`,
`range(iN 0, 0)` and the `align` bundle of `llvm.assume` have defined and UB programs in
`BasedOn.lean`, `Pending.lean` and `Abi.lean`.
-/
