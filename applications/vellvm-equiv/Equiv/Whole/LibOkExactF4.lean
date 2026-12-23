import Equiv.Whole.F4
import Equiv.Whole.LibOkExact

/-!
# `equiv_F4` at the position-exact oracles

`equiv_F4'_stmt` is `equiv_F4`'s statement (`Whole/F4.lean`) with `E1ok` replaced by `E1ok'`:
agreement at every `LibOk'` oracle (`Whole/LibOkExact.lean`), the oracles that avoid only the
D-0047 failing answers at the positions the run reads them. It implies `equiv_F4`'s conclusion
(`E1ok'.E1ok`). It is a statement only; its proof replaces the pointwise hypothesis `o.int n ≠ 1`,
read where `malloc` asks `allocSucceeds` and nowhere else that the walk relies on, by `LibOk'` at
the reached configuration.
-/

namespace Equiv.Whole.LibOkExactF4

open Equiv.Whole
open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP)
open LLVM2Lean.IR FVM Equiv.Whole.Glue

/-- **`equiv_F4` at `LibOk'`**: the hypotheses of `equiv_F4`, concluding `E1ok'`. -/
def equiv_F4'_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → GlueF4.RunHypF4 p → E1ok' ι p m file

/-- `equiv_F4'_stmt` gives `equiv_F4`'s conclusion. -/
theorem equiv_F4_of_stmt (h : equiv_F4'_stmt) (ι : PtrMap) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p) :
    E1ok ι p m file :=
  (h ι p m file hp hi hc hf hav hrun).E1ok

end Equiv.Whole.LibOkExactF4
