import LLVM2Lean.IR.Spec.Inst
import LLVM2Lean.IR.Spec.Norm
import LLVM2Lean.IR.Spec.Block
import LLVM2Lean.IR.Spec.Tactic
import LLVM2Lean.IR.Spec.Call
import LLVM2Lean.IR.Spec.Mem
import LLVM2Lean.IR.Spec.MemIntrinsic
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Spec.KeepsOs
import LLVM2Lean.IR.Spec.KeepsSig
import LLVM2Lean.IR.Spec.Float

/-!
# Program logic for LLVM: the specifications and their library

(docs: program logic, "Specifications and vcgen")

* `Spec/Inst.lean`: per-instruction `@[spec]`s for `vcgen`, global operands (`Spec.const_global`),
  constant `getelementptr`s (`Spec.const_gep`), `ptrtoint` (`Spec.castVal_ptrtoint`), the unary
  integer intrinsics (`Spec.exec_abs`, …) and results under a `range` (`Spec.checkAttrsFull_range`);
* `Spec/Norm.lean`: normal forms of the value layer on defined operands, literal sizes and shifts;
* `Spec/Block.lean`: a function's big-step call as a jumps-as-exceptions loop over its blocks
  (`Module.call_fn`). **Block labels are the front end's reverse post-order numbering** (label 0
  is the entry, every block after its immediate dominator), not source order: a cut map is keyed on
  them (`ll_def` records each label's source name as `name.labels_f<i>`); Clang `-O1` call sites:
  pointer arguments and results under `nonnull`/`align`/`dereferenceable`, from the call site or
  the callee (`PtrArgsOK`, `Spec.checkAttrsAll_ptrArgs`), `tail` calls (`Spec.stepI_call_tail`), results under a
  `range` (`Spec.checkAttrsAll_int_val`), `void` results (`Spec.checkAttrsAll_unit`);
* `Spec/Call.lean`: function contracts on the big-step call: the entry (`Spec.enterFn`, its side
  conditions decided on the literal module, `entryOK`), what a call keeps of the caller's state
  (`St.Kept`, `InCall`), contracts as call-site specs relative to the caller's state
  (`spec_of_contract_rel_total`), `EF`/`ET`; the entry and exit with "based on" roots (Clang's
  default `-O1`: `EnteredR`, `root_simp`), what a caller lets a callee do (`StG.CallerPasses`,
  with `.of_untaggedFree`, `.top`, `.stack`, `.const`, `.untagged`, and `.ofEntered` for a pointer
  passed down from a rooted caller), the top activation's shadow of an out-parameter
  (`StG.shadow?`), and the global part a call keeps (`St.GlobKept`, `St.GlobAbove`, `St.StackKept`,
  `St.KeptR`; a reader that marks a block escaped states `St.WritesOnlyR []` instead);
* `Spec/Mem.lean`: memory: `alloca` corollaries, `Spec.gep_val64`, integer arrays (`IntArr`,
  `IntArrW`, `IntArrOrNull`) and the frame of a function without `alloca`; the effect checks of
  accesses through pointers with roots, under every live activation and its exemptions (own
  `alloca`s, constant reads): `EffectOK`, `EffectNoted`, `EffectMarked`/`EffectRead`
  (`initializes`), `St.Judges`, and the cut-map facts `ArgPass`/`ArgNote` (unrestricted callers),
  `ArgPassR`/`ArgNoteR`/`ArgMark` (any caller), `ArgMarked` (an out-parameter's marked bytes, read
  back through the any-mask loads `Spec.exec_load_int_ur`/`_ptr_ur`), and `EffectConst` (an access
  through a constant pointer operand);
* `Spec/Modifies.lean`: modifies clauses: write sets of byte ranges
  (`WSet`), the relation `St.WritesOnly` of a callee that writes only inside one (`St.Kept` is its
  case for every write set; a callee may mark a caller block escaped), frame lemmas for `IntArr`,
  pointer loads and linked structures (`PtrChain`), write sets of `memcpy`/`memmove`/`memset` and
  `ptrtoint`, `InCallW` and the call-site rule
  `spec_of_contract_writes_total`; for callees entered with roots `St.WritesOnlyR`, `InCallWR` (with
  noted and marked writes under any caller); a writable array that may hold poison (`IntArrU`);
* `Spec/Run.lean`: whole-program runs: a call in a module without declarations registers no
  exit handler (`Module.call_noHandlers`, from `Fixes StG.atexit` for every primitive of a
  defined function), the run from an initialisation triple and a call contract
  (`run_of_call`), total state triples for `initModule` (`TST`, `Mem.allocFunc_ok`,
  `TST.initModule_of_globals`);
* `Spec/KeepsOs.lean` (with `Spec/KeepsOs/Fn.lean`, `Spec/KeepsOs/Env.lean`): every call of a
  module without system calls keeps the OS state (`Module.call_keepsOs`, `Module.noOsCalls`), from
  `Fixes StG.os` for every primitive of the frame semantics, the environment's included;
* `Spec/KeepsSig.lean` (with `Spec/KeepsSig/Base.lean`, `Spec/KeepsSig/Sys.lean`,
  `Spec/KeepsSig/Fn.lean`, `Spec/KeepsSig/Env.lean`): every call of every module keeps the thread's
  signal state (`Module.call_keepsSig`), from `Fixes StG.sig` for every primitive of the frame
  semantics, the OS entries included, with no hypothesis on the module;
* `Spec/Float.lean` (with `Spec/Float/Pick.lean`, `Spec/Float/Basic.lean`): the
  floating-point steps, per format: the ∀-spec of the NaN choice (`Spec.pickM`), the exact result
  on defined operands without flags (`Spec.fbinVal_double_val`, …), `llvm.fma`/`llvm.fmuladd`,
  loads of a format (`Spec.exec_load_double`, …), `select` on a defined condition
  (`Spec.select_i1_val`);
* `Spec/Tactic.lean`: the LLVM simplification set, `llvm_simp`, and `vcs_eq n`, which checks how
  many VCs a walk left.

The ownership logic (`IR/Own`) stands on this library: its walks (`llvm_lvcgen`, `llvm_bwalk`)
take the memory-free steps through these per-instruction specifications and normalise with the
simplification set (`llvmNames`, `IR/Own/VCGen.lean`).

A program's `.ll` text enters a proof as a module literal through `ll_def`/`ll_module%`
(`Frontend/LLDef.lean`, imported on its own).
-/
