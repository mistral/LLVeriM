import Equiv.Ops.PlainActsF4
import Equiv.Whole.ArgvStrAccessFreeOpd

/-!
# `PlainActs`: plain operands keep `PF`

The `KeepsPF` twins of `ArgvStrAccessFreeOpd`: a plain operand (`OpdPlain`) is evaluated without
touching the state (`MemFree`), so it keeps every projection (`fixes_of_memFree`), `PF` included.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops (KeepsPF PF)
open Equiv.Whole.ArgvStrEq

theorem keepsPF_of_memFree {α : Type} {x : M α} (h : MemFree x) : KeepsPF x :=
  FixesFrom.of_fixes (fixes_of_memFree h)

variable [Who]

theorem keepsPF_constEval {c : Const} (hc : ConstPlain c) : KeepsPF (c.eval : M Val) :=
  keepsPF_of_memFree (MemFree.constEval c hc)

theorem keepsPF_constEvalList {cs : List Const} (hc : ∀ c ∈ cs, ConstPlain c) :
    KeepsPF (Const.evalList cs : M (List Val)) :=
  keepsPF_of_memFree (MemFree.constEvalList cs hc)

theorem keepsPF_opdEval (ρ : Env) {a : Opd} (h : OpdPlain a) : KeepsPF (a.eval ρ : M Val) :=
  keepsPF_of_memFree (MemFree.opdEval ρ h)

theorem keepsPF_opdEvalList (ρ : Env) {os : List Opd} (h : ∀ a ∈ os, OpdPlain a) :
    KeepsPF (Opd.evalList ρ os : M (List Val)) :=
  keepsPF_of_memFree (MemFree.opdEvalList ρ h)

end Equiv.Whole.PlainActs
