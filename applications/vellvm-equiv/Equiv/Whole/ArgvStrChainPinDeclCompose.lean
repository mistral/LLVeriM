import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.ArgvStrChainPinDeclMalloc
import Equiv.Whole.ArgvStrChainPinDeclMallocRun
import Equiv.Whole.ArgvStrChainPinDeclFree
import Equiv.Whole.ArgvStrChainPinDeclPuts
import Equiv.Whole.ArgvStrChainPinDeclPutsCore

/-!
# hRD compose: `RetF6OfCallDecl` from the arms' pins

`retF6OfCallDecl_of`: case 6's named premise `ArgvStrChainEnv.RetF6OfCallDecl` from the three arms'
pins (`MallocRunPin`, `FreeRunPin`, `SiteCore6 "puts"`), through `retF6_of_callF6_decl_of_arms` and
`declResumeArm_or`. Each pin that lands removes one premise:

* `SiteCore6 "puts"`: `putsSite_core6`, giving `retF6OfCallDecl_of'`.
* `MallocRunPin`: `MallocRun.mallocRunPin`, giving
  `retF6OfCallDecl_of_free`.
* `FreeRunPin`: `freeRunPin` (`ArgvStrChainPinDeclFreePin`, which imports this
  file). There `retF6OfCallDecl := retF6OfCallDecl_of_free freeRunPin` and
  `chainStep6 := chainStep6_of_free freeRunPin` have no premise.
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **`RetF6OfCallDecl` from the three arms' pins** (hRD compose). -/
theorem retF6OfCallDecl_of (hM : MallocRunPin) (hF : FreeRunPin) (hP : SiteCore6 "puts") :
    RetF6OfCallDecl :=
  retF6_of_callF6_decl_of_arms (declResumeArm_puts_of hP)
    (declResumeArm_or (declResumeArm_malloc_of hM) (declResumeArm_free_of hF))

/-- **`RetF6OfCallDecl` from the two heap pins** (the puts pin is discharged by
`putsSite_core6`). -/
theorem retF6OfCallDecl_of' (hM : MallocRunPin) (hF : FreeRunPin) : RetF6OfCallDecl :=
  retF6OfCallDecl_of hM hF putsSite_core6

/-- **`RetF6OfCallDecl` from the free pin alone**: the malloc pin is discharged by
`MallocRun.mallocRunPin`. -/
theorem retF6OfCallDecl_of_free (hF : FreeRunPin) : RetF6OfCallDecl :=
  retF6OfCallDecl_of' MallocRun.mallocRunPin hF

/-- **Case 6 of chain invariant C from the free pin alone**: `chainStep6_of'` at
`retF6OfCallDecl_of_free`. -/
theorem chainStep6_of_free (hF : FreeRunPin) : ChainStep6 :=
  chainStep6_of' (retF6OfCallDecl_of_free hF)

end Equiv.Whole.ArgvStrEq
