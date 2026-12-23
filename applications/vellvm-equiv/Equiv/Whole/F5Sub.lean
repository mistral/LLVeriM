import Equiv.Whole.Defs
import Equiv.FragmentF5Sub

/-!
# E1 on F5's sub-fragment without NaN bits as integers: the statement

**Status: statement only.** Nothing here is proved.
F5's theorem is E3 (D-0011, F5d-1049). This file
records the optional strengthening: **E1** on the
sub-fragment `InF5noNaNBitcast` (`Equiv/FragmentF5Sub.lean`), where no scalar `bitcast` float→int
and no integer load of floating-point bytes can see a NaN.

`E1F5Sub Hyp` is the proposition to prove; `E2F5frSub Hyp` is its `freeze` variant. `Hyp p m`
stands for the premises the F5 theorem will need besides the fragment: parameter types (as
F2's `intParamsD`, and the run hypotheses of F3 and above
that F5 inherits through F4 (FreeOk,
AccessInRange, StoreInRange, the D-0008 one on `constant` globals).
These are not fixed yet, so they are a parameter. A proof must use the same `Hyp` as `equiv_F5`.
`Hyp := fun _ _ => False` makes the statement trivial and is not a proof of it.

Why E1 is expected to hold there (to be made precise by the proof): D-0011 is the only F5
difference in a run's observation (`DIFFERENCES.md`), and its NaN bits are LLVM2Lean's
choice. Outside `bitcast` f2i and memory, a NaN reaches an integer only through `fcmp`, which reads
neither sign nor payload, or `fptosi`/`fptoui`, which give `poison` on both sides. `@main` returns
`i32`. The excluded witness is F5d-1049 (`not_inF5noNaNBitcast_F5d1049`, in
`Equiv/FragmentF5SubExamples.lean`).
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (Prog InF5noNaNBitcast InF5frNoNaNBitcast)
open Equiv.Corr (CorrP)

/-- **The statement of E1**: for every program of `InF5noNaNBitcast` related to its
LLVM2Lean module by `CorrP`, under the F5 theorem's other premises `Hyp`, the two runs agree
exactly, at every oracle. Not proved. -/
def E1F5Sub (Hyp : Prog → LLVM2Lean.IR.Module → Prop) : Prop :=
  ∀ (ι : PtrMap) (p : Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF5noNaNBitcast p → Hyp p m → CorrP p m → FileOk file → E1 ι p m file

/-- **The `freeze` variant (E2 at `Orc.zero`, D-0037)**: the same on `InF5frNoNaNBitcast`. Not
proved. -/
def E2F5frSub (Hyp : Prog → LLVM2Lean.IR.Module → Prop) : Prop :=
  ∀ (ι : PtrMap) (p : Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF5frNoNaNBitcast p → Hyp p m → CorrP p m → FileOk file → E2 ι p m file

/-- The E1 statement gives the E2 one on the programs without `freeze` (`E1.E2`). A sanity check
on the two definitions. -/
theorem E1F5Sub.e2 {Hyp} (h : E1F5Sub Hyp) {ι p m file} (hp : InF5noNaNBitcast p) (hh : Hyp p m)
    (hc : CorrP p m) (hf : FileOk file) : E2 ι p m file :=
  (h ι p m file hp hh hc hf).E2

end Equiv.Whole
