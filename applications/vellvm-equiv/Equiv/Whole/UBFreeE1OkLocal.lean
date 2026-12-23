import Equiv.Whole.PrefixLockClose
import Equiv.Whole.FnF4PtrLocalProofExamples
import Equiv.Whole.FnF4PtrLocalUBFree
import Equiv.Whole.FnF4PtrLocalRule6
import Equiv.Whole.FnF4PtrLocalExamples

/-!
# A closed UB-free whole-program instance

`ubfree_e1ok_local` discharges every premise of `PrefixLockClose.equiv_F4_of_ubfree` for
`data/fn-call/fn_call_ptr_local.ll`. Its only parameter is the pointer map `ι`, and its conclusion
is `E1ok` for that program.
-/

namespace Equiv.Whole

theorem ubfree_e1ok_local (ι : Equiv.Bridge.PtrMap) :
    E1ok ι FnF4PtrLocalExamples.localP FnF4PtrLocalExamples.localM "fn_call_ptr_local.ll" :=
  let s := FnF4PtrLocalProofExamples.setting_local
  PrefixLockClose.equiv_F4_of_ubfree ι _ _ _ s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
    FnF4PtrLocalUBFree.ubfreeL_local FnF4PtrLocalRule6.kept_local'

end Equiv.Whole
