import Equiv.Whole.PrefixLockCallArity
import Equiv.Whole.PrefixLockCallSide

/-!
# `ArityAt` holds

`PrefixLockCallArity.callArity_reach4` is `PrefixLockCallSide.ArityAt`'s text up to binder order,
and this instance checks that by elaboration (as `kVAt` does for `KVAt`).
-/

set_option autoImplicit false

namespace Equiv.Whole.PrefixLockCallArityAt

/-- **`ArityAt` holds** for every program: `callArity_reach4`, with `ArityAt`'s binder order. -/
theorem arityAt (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (ws : List Equiv.Corr.FnWit) : Equiv.Whole.PrefixLockCallSide.ArityAt p m file ws :=
  fun hs hC _ _ hx _ _ _ _ _ _ _ _ _ hc hi hP hfv hdm hl =>
    Equiv.Whole.PrefixLockCallArity.callArity_reach4 hs hC hx hc hi hP hfv hdm hl

end Equiv.Whole.PrefixLockCallArityAt
