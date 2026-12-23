import Equiv.Whole.F3
import Equiv.Whole.RelF3fr
import Equiv.Whole.F4
import Equiv.Whole.RelF4fr
import Equiv.Corr.AggParams

/-!
# Whole-program statements with aggregate and vector parameters (statements)

`equiv_F3`, `equiv_F3fr`, `equiv_F4` and `equiv_F4fr` take `hs : Corr.scalarParamsD p = true`:
every parameter of a definition other than `@main` is an integer or a pointer. The F3 fragments
also admit aggregate and vector parameters (`InF3` checks `FragX.protoX`), which LLVM2Lean's
`entryOKr` does not pass, so the premise limits only the proof (an invariant gap, not a semantic
disagreement). It excludes most of the generated programs with aggregate parameters; the corpus loses
none.

This file states the four theorems with the premise weakened to `Corr.aggParamsD p = true`
(`Equiv/Corr/AggParams.lean`): every non-main parameter is a
pointer or has **no pointer leaf**. Under `InF4` the parameters it admits are `ptr` and F2's register
types (integers, integer vectors, arrays and non-packed structs of those). It excludes only
aggregates with a pointer leaf (no aggregate or vector parameter of the generated programs
has one). Each statement is a `Prop` definition (no `sorry`); the
theorems `equiv_F3_aggp`, … come with the proof.

Each `_stmt` is word for word the corresponding theorem's type with that one premise changed (same
binders, same order, same conclusion):

| statement | from | conclusion |
|---|---|---|
| `equiv_F3_aggp_stmt` | `F3.equiv_F3` (`Whole/F3.lean`) | `E1` under `GlueF3.RunHypF3` |
| `equiv_F3fr_aggp_stmt` | `RelF3fr.equiv_F3fr` | `E2` under `RunHypF3fr.RunHypF3fr` |
| `equiv_F4_aggp_stmt` | `equiv_F4` (`Whole/F4.lean`) | `E1ok` under `GlueF4.RunHypF4` |
| `equiv_F4fr_aggp_stmt` | `RelF4fr.equiv_F4fr` | `E2` under `GlueF4fr.RunHypF4fr` |

`aggParamsD_of_scalarParamsD` makes each existing theorem a special case (`equiv_F3_of_aggp`, …,
proved here from the statement). Rule 6 (instance on `call_agg.ll`, whose `@swap` takes and returns a
`{i32, i32}` by value, both sides kernel-evaluated, a premise-keeping mutation and a pointer-leaf
control) is in `F3AggParamsExamples.lean`.
-/

namespace Equiv.Whole.F3AggParams

open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)

set_option autoImplicit false

/-- **F3 with aggregate and vector parameters** (statement). `equiv_F3` with
`hs : Corr.aggParamsD p = true` in place of `hs : Corr.scalarParamsD p = true`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F3_aggp_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF3 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file →
    Equiv.Corr.aggParamsD p = true → GlueF3.RunHypF3 p →
    E1 ι p m file

/-- **F3fr with aggregate and vector parameters** (statement). `equiv_F3fr` with
`hi : Corr.aggParamsD p = true` in place of `hi : scalarParamsD p = true`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F3fr_aggp_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF3fr p → Equiv.Corr.aggParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → RunHypF3fr.RunHypF3fr p →
    E2 ι p m file

/-- **F4 with aggregate and vector parameters** (statement). `equiv_F4` with
`hi : Corr.aggParamsD p = true` in place of `hi : Corr.scalarParamsD p = true`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4_aggp_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF4 p → Equiv.Corr.aggParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → GlueF4.RunHypF4 p →
    E1ok ι p m file

/-- **F4fr with aggregate and vector parameters** (statement).
`equiv_F4fr` with `hi : Corr.aggParamsD p = true` in place of `hi : Corr.scalarParamsD p = true`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4fr_aggp_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF4fr p → Equiv.Corr.aggParamsD p = true → CorrP p m → FileOk file →
    GlueF3.ArgcFileOk m file → GlueF4fr.RunHypF4fr p →
    E2 ι p m file

/-! ## The existing theorems are special cases

Each new statement gives the existing theorem's type, through `aggParamsD_of_scalarParamsD`. -/

/-- `equiv_F3_aggp_stmt` gives `equiv_F3`'s type. -/
theorem equiv_F3_of_aggp (h : equiv_F3_aggp_stmt) (ι : PtrMap) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF3 p) (hc : CorrP p m) (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file)
    (hs : Equiv.Corr.scalarParamsD p = true) (hrun : GlueF3.RunHypF3 p) :
    E1 ι p m file :=
  h ι p m file hp hc hf hav (Equiv.Corr.aggParamsD_of_scalarParamsD hs) hrun

/-- `equiv_F3fr_aggp_stmt` gives `equiv_F3fr`'s type. -/
theorem equiv_F3fr_of_aggp (h : equiv_F3fr_aggp_stmt) (ι : PtrMap) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF3fr p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : RunHypF3fr.RunHypF3fr p) :
    E2 ι p m file :=
  h ι p m file hp (Equiv.Corr.aggParamsD_of_scalarParamsD hi) hc hf hav hrun

/-- `equiv_F4_aggp_stmt` gives `equiv_F4`'s type. -/
theorem equiv_F4_of_aggp (h : equiv_F4_aggp_stmt) (ι : PtrMap) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p) :
    E1ok ι p m file :=
  h ι p m file hp (Equiv.Corr.aggParamsD_of_scalarParamsD hi) hc hf hav hrun

/-- `equiv_F4fr_aggp_stmt` gives `equiv_F4fr`'s type. -/
theorem equiv_F4fr_of_aggp (h : equiv_F4fr_aggp_stmt) (ι : PtrMap) (p : Equiv.Fragment.Prog)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF4fr p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4fr.RunHypF4fr p) :
    E2 ι p m file :=
  h ι p m file hp (Equiv.Corr.aggParamsD_of_scalarParamsD hi) hc hf hav hrun

section
-- The binder names below are `equiv_F3`'s own; they are unused in a type check.
set_option linter.unusedVariables false

/-- The existing theorems against the new statements: `equiv_F3` is `equiv_F3_of_aggp`'s type
(a check that the binders above are word for word `equiv_F3`'s). -/
example : ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF3 p) (hc : CorrP p m) (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file)
    (hs : Equiv.Corr.scalarParamsD p = true) (hrun : GlueF3.RunHypF3 p), E1 ι p m file :=
  equiv_F3
example : ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF3fr p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : RunHypF3fr.RunHypF3fr p),
    E2 ι p m file :=
  RelF3fr.equiv_F3fr
example : ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p),
    E1ok ι p m file :=
  equiv_F4
example : ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF4fr p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4fr.RunHypF4fr p),
    E2 ι p m file :=
  RelF4fr.equiv_F4fr

end

end Equiv.Whole.F3AggParams
