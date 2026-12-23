import LLVM2Lean.Kit.Arrays.Frame
import LLVM2Lean.Kit.Calls.Budget
import LLVM2Lean.Kit.Calls.Rec
import LLVM2Lean.Kit.Eval.Run
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Kit.MemOps.Alloca
import LLVM2Lean.Kit.MemOps.AllocaArr
import LLVM2Lean.Kit.MemOps.Basic
import LLVM2Lean.Kit.MemOps.Copy
import LLVM2Lean.Kit.MemOps.Memset
import LLVM2Lean.Kit.VC.Labels
import LLVM2Lean.Kit.VC.Named
import LLVM2Lean.Kit.VC.OwnNamed
import LLVM2Lean.Kit.Values.Float
import LLVM2Lean.Kit.Values.FloatLit
import LLVM2Lean.Kit.Values.Overflow

/-!
# LLVMKit

LLVM2Lean's proof library, a top-layer library: LLVM-specific tactics and lemmas for user proofs over
LLVM2Lean (named verification conditions over `llvm_lvcgen`, evaluation of modules, lemmas on the
memory intrinsics, values and arrays, call rules). `CaseStudies` and the kit's own tests import it;
the semantics and its own tests and validations never do. One folder per area.

The proof kit has two homes: this library, and `ProofKit`, its generic half over the Core, meant
to move to FVM. A piece that needs no LLVM notion belongs in `ProofKit`. Neither restates a lemma
of Lean core or of LLVM2Lean: a proof uses the original. LLVM2Lean itself changes only to close a gap
the kit works around, and the workaround then goes.
-/
