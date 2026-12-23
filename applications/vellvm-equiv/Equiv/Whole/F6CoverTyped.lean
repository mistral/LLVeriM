import Equiv.Whole.F6Typing
import Equiv.Whole.F6Cover

/-!
# `TypedRunF4` from the typing statements

`F6Cover.TypedRunF4 p` is clauses 2 (`StoreInRange`) and 4 (`NoUnnamedAddrObs`) of `RunHypF6`.
This file proves it, for every F4/F5 program in correspondence, from three statements of
`F6Typing`, and so `runHypF6_of_F4_stmt` and `runHypF6_of_F5_stmt` from them
(`F6Cover.runHypF6_of_F4_of`, `runHypF6_of_F5_of`):

* clause 2: a stored value has no pointer leaf (`store_noPtr_stmt`), so none is outside `[0, 2^64)`;
  its `ptrtoint` arm (`BadPtrIntRange`) is the code fact `F6Cover.storeInRange_of_store_F45`;
* clause 4, first arm (4a): an address-observing operand (`headAddrObs`: an `icmp` operand, F4/F5 have
  no `ptrtoint`) is not a pointer (`addrObs_noPtr_stmt`);
* clause 4, second and third arms (4b): no non-`ptr` load (`BadUnnamedLoad`) and no `puts` string
  read (`BadUnnamedPuts`) reads a byte of a pointer into an `unnamed_addr` symbol
  (`unnamedLoad_stmt`, from `PtrBytesAvoid`).
-/

namespace Equiv.Whole.F6CoverTyped

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.F6 Equiv.Whole.F6Cover Equiv.Whole.F6Typing

set_option autoImplicit false

/-- **The reduction**: the three typing statements give `TypedRunF4` on F4/F5 programs in
correspondence. -/
theorem typedRunF4_of (hs : store_noPtr_stmt) (ho : addrObs_noPtr_stmt) (hl : unnamedLoad_stmt)
    {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} (hc : Equiv.Corr.CorrP p m)
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) : TypedRunF4 p := by
  refine ⟨Equiv.Whole.F6Cover.storeInRange_of_store_F45 hp ?_, ?_⟩
  · rintro F x hx ⟨id, t, ev, pa, anns, md, c, v, a, hh, he, ha, -⟩
    rw [(hs p m F x id t ev pa anns md c v hc hp hx hh he).1] at ha
    cases ha
  · intro F x hx hbad
    rcases (badUnnamedObs_iff _ F x).1 hbad with ⟨o, v, c, aid, hoo, he, hpv, -⟩ | hb
    · rw [ho p m F x o v hc hp hx hoo he] at hpv
      cases hpv
    · exact hl p m F x hc hp hx hb

/-- **`runHypF6_of_F4_stmt` from the typing statements.** -/
theorem runHypF6_of_F4_of_typing (hs : store_noPtr_stmt) (ho : addrObs_noPtr_stmt)
    (hl : unnamedLoad_stmt) : runHypF6_of_F4_stmt :=
  runHypF6_of_F4_of fun _ _ hp hc => typedRunF4_of hs ho hl hc (.inl hp)

/-- **`runHypF6_of_F5_stmt` from the typing statements.** -/
theorem runHypF6_of_F5_of_typing (hs : store_noPtr_stmt) (ho : addrObs_noPtr_stmt)
    (hl : unnamedLoad_stmt) : runHypF6_of_F5_stmt :=
  runHypF6_of_F5_of fun _ _ hp hc => typedRunF4_of hs ho hl hc (.inr hp)

end Equiv.Whole.F6CoverTyped
