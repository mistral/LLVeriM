import Equiv.Whole.ArgvStrLock
import Equiv.Whole.F6Oracle
import Equiv.Whole.PlaceF6
import Equiv.Whole.AllocaF6Mem

/-!
# F4's tick lemmas, shared by the `alloca` and `malloc` arms

`StrPlace` (`ArgvStrLock`, F4) asks, at an `alloca` and at a `malloc`'s environment frame, that the
oracle's placement answer at the current internal tick is `PlaceAt`: admissible over LLVM2Lean's
occupied ranges and below `argvLow`. At an `R_F6` block position the oracle side is the position's
tick fact `Tr (tick s .int)`, `Tr = OracleFrom6 (VStep6 q F) Rq o x`: the oracle answers every run
of F6's machine from `x` from that counter on. This file turns that into `PlaceAt` once the arm has
found Vellvm's step from `x`, the index `j` of the placement request in `Rq x`, and `PlaceOk` for it
(from `¬ BadPlace`). The `alloca` arm uses `j = 0`; the `malloc` arm reads its placement at `j = 1`,
after the success answer.

* `int_at_tick`: the hand-off `oracleFrom6_handoff` at one index: `o.int (tick s .int + j)` is the
  answer of `Rq x`'s `j`-th request;
* `placeAt_of_placeOk`: `PlaceOk` at Vellvm's state and `MemF6` give `PlaceAt` on LLVM2Lean's memory
  (`RelF6.admissible_of_placeOk` and `PlaceOk`'s `c + size < argvLow`);
* `placeAt_tick`: the two together;
* `max_one_of_placeOk`: `AllocaF6.max_one_of_placeOk`, for `StrPlace.alloca`'s `max … 1`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (MemMap VState)
open Equiv.Whole.RelF6 (MemF6)

section
universe u
variable {α : Type u} {S : α → α → Prop} {Rq : α → List F6.Req6}

/-- **The oracle's answer at the tick, at one index**: if the oracle answers the runs of `S` from
`x` from counter `tick s .int` (`OracleFrom6`) and `x` steps, the answer at `tick s .int + j` is the
answer of `Rq x`'s `j`-th request. -/
theorem int_at_tick {H : Type} {o : FVM.Orc} {x y : α} {s : LLVM2Lean.IR.StG H}
    (hT : F6.OracleFrom6 S Rq o x (FVM.HasTicks.tick s .int)) (hs : S x y)
    {j : Nat} {r : F6.Req6} (hj : (Rq x)[j]? = some r) :
    o.int (FVM.HasTicks.tick s .int + j) = r.ans := by
  obtain ⟨hlt, hr⟩ := List.getElem?_eq_some_iff.1 hj
  have h := F6.oracleFrom6_handoff hT hs (s := s) rfl j (by simpa [F6.ansList6] using hlt)
  rw [h]
  simp [F6.ansList6, hr]

end

/-- **`PlaceOk` gives `PlaceAt`**: a Vellvm address `c` that passes `PlaceOk` at Vellvm's state `σ`
is admissible over the occupied ranges of an LLVM2Lean memory related to `σ` by `MemF6`
(`RelF6.admissible_of_placeOk`), and `c + size < argvLow` (`PlaceOk`'s fourth conjunct). -/
theorem placeAt_of_placeOk {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool}
    (hM : MemF6 μ σ mem wild) {size align : Nat} {c : Int} (hok : F6.PlaceOk σ size align c) :
    PlaceAt mem size align c.toNat :=
  ⟨Equiv.Whole.RelF6.admissible_of_placeOk hM hok, hok.2.2.2.1⟩

/-- **F4 at the tick**: at an `R_F6` position's tick fact (`OracleFrom6 (VStep6 q F) Rq o x` at
`tick s .int`), if `x` steps and `Rq x`'s `j`-th request is the placement `.place c.toNat` of a
`PlaceOk` address `c` at Vellvm's state, then the oracle's answer at `tick s .int + j` is `PlaceAt`
on any LLVM2Lean memory `MemF6`-related to that state. -/
theorem placeAt_tick {H : Type} {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp}
    {F : Equiv.Whole.RunHypF3.FTab} {Rq : Equiv.Whole.RunHypF3.VPos → List F6.Req6} {o : FVM.Orc}
    {x y : Equiv.Whole.RunHypF3.VPos} {s : LLVM2Lean.IR.StG H}
    (hT : F6.OracleFrom6 (F6.VStep6 q F) Rq o x (FVM.HasTicks.tick s .int)) (hs : F6.VStep6 q F x y)
    {j : Nat} {c : Int} (hj : (Rq x)[j]? = some (.place c.toNat))
    {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool} (hM : MemF6 μ σ mem wild)
    {size align : Nat} (hok : F6.PlaceOk σ size align c) :
    PlaceAt mem size align (o.int (FVM.HasTicks.tick s .int + j)) := by
  rw [int_at_tick hT hs hj]
  exact placeAt_of_placeOk hM hok

/-- **`PlaceOk`'s alignment is positive**, so `max align 1 = align` (`AllocaF6.max_one_of_placeOk`):
`StrPlace.alloca` passes `max (alignOr t al) 1`. -/
theorem max_one_of_placeOk {σ : VState} {size align : Nat} {c : Int}
    (hok : F6.PlaceOk σ size align c) : max align 1 = align :=
  Equiv.Whole.AllocaF6.max_one_of_placeOk hok

end Equiv.Whole.ArgvStrEq
