import LLVM2Lean.ProofKit.Arrays.Index
import LLVM2Lean.ProofKit.Calls.WF
import LLVM2Lean.ProofKit.Calls.Rel
import LLVM2Lean.ProofKit.Eval.Diag
import LLVM2Lean.ProofKit.Eval.Run
import LLVM2Lean.ProofKit.Perf.NegLit
import LLVM2Lean.ProofKit.Perf.Profile
import LLVM2Lean.ProofKit.VC.Tags
import LLVM2Lean.ProofKit.Values.IntCast
import LLVM2Lean.ProofKit.Values.Overflow
import LLVM2Lean.ProofKit.Values.Trunc

/-!
# ProofKit

The generic half of the proof kit: tactics, commands and lemmas for sequential verification over
FVM's core, free of any LLVM notion. It imports only `Init`, `Std` and `FVM.Core`, and its
meta modules (`LLVM2Lean.ProofKit.Eval.Diag`, `LLVM2Lean.ProofKit.Perf.Profile`, `LLVM2Lean.ProofKit.VC.Tags`) also `Lean`;
besides its own tests, only the top imports it (`LLVMKit`, its tests and the user proofs), never the
semantics nor its tests and validations (`scripts/layers.py`). It is meant to move to FVM as a
library. One folder per area.

The proof kit has two homes: this library, and `LLVMKit`, LLVM2Lean's proof library. A piece that
needs no LLVM notion belongs here; a piece about LLVM2Lean's own functions (its memory, values, calls
and VC generator) belongs in `LLVMKit`. Neither restates a lemma of Lean core or of LLVM2Lean: a
proof uses the original. LLVM2Lean itself changes only to close a gap the kit works around, and the
workaround then goes.
-/
