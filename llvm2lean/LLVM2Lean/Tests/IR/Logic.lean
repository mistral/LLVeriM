import LLVM2Lean.Tests.IR.Logic.Usability
import LLVM2Lean.Tests.IR.Logic.Pointers
import LLVM2Lean.Tests.IR.Logic.Specs2
import LLVM2Lean.Tests.IR.Logic.Modifies
import LLVM2Lean.Tests.IR.Logic.Entry
import LLVM2Lean.Tests.IR.Logic.Effect
import LLVM2Lean.Tests.IR.Logic.Nested
import LLVM2Lean.Tests.IR.Logic.CallSite
import LLVM2Lean.Tests.IR.Logic.O1Effects
import LLVM2Lean.Tests.IR.Logic.Run
import LLVM2Lean.Tests.IR.Logic.Capture
import LLVM2Lean.Tests.IR.Logic.Float
import LLVM2Lean.Tests.IR.Logic.Tactic

/-!
# Tests for the LLVM program logic

Each test is a real `.ll` (parsed and elaborated at elaboration time by `ll_def`), its blocks walked
over owned memory with `llvm_lvcgen` where the entry says so, or facts of the semantics checked on
literal modules and states.

* `Usability`: `llvm_simp` decides shifts by literals, `ll_def` records block labels (reverse
  post-order) and declares in the namespace;
* `Pointers` (h): a `byval` pointer argument through the pointer entry rule (`entryOKp`,
  `Spec.enterFn_args`), the copy charged by the call;
* `Specs2` (i): specs added for benchmark B2: a call to `llvm.smax`, an `undef` `phi` input, a
  pointer load and `icmp eq ptr …, null`, a `range` return attribute, `ptrtoint` with provenance
  (`ltripleL_ptrtoint`, the exposure kept by `InCallWR f []`); all but the pointer load over owned
  memory, the `ret` from a frame that may own blocks by `ltripleL_popFrame_top`;
* `Modifies` (k): write sets and `St.WritesOnly` on literal memories (an executable bounded form,
  proved to imply the relation, checked on an `alloca`, stores, `memset`, `memcpy`, an escape and a
  free), the laws, the frames, a linked list (`PtrChain`), `InCallW`, `InCallWR`, the global
  part (`St.GlobKept`, `St.GlobAbove`) and the call-site rules;
* `Entry` (l): entering functions with Clang's default `-O1` attributes (rooted pointer parameters,
  `memory(argmem: …)`, `norecurse`): the roots and the top activation by `root_simp`, `ArgPass`/
  `ArgNote` from the entry, fresh activation ids, and the entry conditions;
* `Effect` (m): the effect checks of accesses through rooted pointers and under a restricting
  `memory(...)` (`St.TopJudges` and the verdict specs, `ArgPass`, `ArgNote`) on states built by
  entering, and `initializes` at the return (`finalizeInit`);
* `Nested` (n): Clang `-O1` output where a caller whose own activation restricts memory
  (`memory(argmem: read)`, a rooted pointer) calls a rooted callee at a `tail call`: every live
  activation judges the access (`St.Judges`, `EffectOK.nested`, `StG.CallerPasses`), and the
  callee's contract is used without unfolding it;
* `CallSite` (o): Clang `-O1` call sites, each block walked over owned memory (`llvm_lvcgen`):
  `nonnull`/`align`/`dereferenceable` pointer arguments from the site or the callee, and call
  results (`Spec.checkArg_ptrArgs`, `Spec.checkAttrsAll_ptrArgs`, `PtrArgsOK`), a global operand
  (`ltripleL_const_global`), a constant `getelementptr` (`Spec.const_gep`), a `tail` call's hide
  and reveal (`triple_hideFrame_empty`), the arguments after the call
  (`triple_checkReturnedArgs_quiet`), a call result under a `range`
  (`ltripleL_checkAttrsAll_int_val`), the callee's specification read as a local triple
  (`ltripleL_call_of_spec`): `main` calling `sum`, a C++ reference call, and `tail_sum` with its
  callee proved (`tailSumBlk_sum`);
* `O1Effects` (p): own `alloca`s and constants under `memory(none)` (the exemption), a `writeonly`
  callee under an `-O1` caller, an `initializes` out-parameter (Clang `-O1` `setpt`), and executable
  checks of every verdict against the semantics;
* `Run` (q): whole-program runs: exit handlers at the start frame (`#guard`s), `sum` as a whole
  program (`sum_run`, `run_of_call`);
* `Capture` (r): total contracts of an address leak and a constant-return function, proved over
  owned memory (`llvm_lvcgen`, `Spec.castVal_ptrtoint_noprov`, a call contract `address_local`)
  with the state and history named exactly, then used to prove/refute relational address-capture
  conditions;
* `Float`: floating-point instructions over owned memory (`llvm_lvcgen`, every candidate kept):
  exact bits, NaN cases, flags, `fma`/`fmuladd`, conversions;
* `Tactic`: the LLVM simplification set on negative literals (`add_m1_*`), and the walk over owned
  memory on the literal attribute conditions of a function's exit.
-/
