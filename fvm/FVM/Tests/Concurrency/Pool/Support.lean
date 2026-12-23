import FVM.Libraries.Concurrency.Pool.Basic

/-!
# Shared support for the pool tests

* `sameOrc po t` — whether two reads of `po.thr t` give the same object: the address probe that a
  pool oracle builds a thread's oracle once, in `unsafe` code that only `#eval` runs, shared by
  `FVM.Tests.Concurrency.Pool.Basic` (`POrc.ofListOnce`) and `FVM.Tests.Concurrency.Pool.Replay`
  (`POrc.replay`).
-/

namespace FVM.Tests.Concurrency.Pool

open FVM.Concurrency

/-- Whether two reads of `po.thr t` give the same object (`map` keeps both alive and makes two
calls). -/
unsafe def sameOrc (po : POrc) (t : Tid) : Bool :=
  match (List.replicate 2 t).map po.thr with
  | [a, b] => ptrAddrUnsafe a == ptrAddrUnsafe b
  | _ => false

end FVM.Tests.Concurrency.Pool
