import FVM.Tests.Memory.Binding.CohRC11.Basic
import FVM.Libraries.Memory.Binding.CohFrag

/-! Part of `FVM.Tests.Memory.Binding.CohRC11`: CE-1, CE-D1, CE-D2. -/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_cons_of_check)

namespace FVM.Tests.Memory.Binding.CohRC11

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
  FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.Extension.JointUpd FVM.Tests.Memory.WeakModels.Extension.JointUpd

/-! ## CE-1: two failing trylocks through two lock words

`main` writes the lock words `m1` (`0`) and `m2` (`1`) plainly (`I1`, `I2`, value `0`) and spawns
`T1`, `T2`. `T1`: `A`, `trylock(m1)` failing: a monotonic read of `m1`, reading
`T2`'s lock; `B`, `trylock(m2)` succeeding: an acquire update of `m2` reading `I2`. `T2`: `C`, a
monotonic read of `m2` reading `B`; `D`, an acquire update of `m1` reading `I1`.

**Claim**: the graph is race-free and `po ∪ rf`-cyclic (`A po B rf C po D rf A`);
coherence-only accepts it, RC11 rejects it, and `Graph.RelAcq` fails. One cell per lock word
here (a lock word is 4 bytes): `I1` is a plain source, read in two parts whatever its extent. -/

/-- CE-1's threads (lock values: `T1` owns with `1`, `T2` with `2`). -/
def ce1Thr : Thr :=
  [[.wr .na 0 0, .wr .na 1 0, .spawn 1, .spawn 2],
   [.rd .rlx 0 2, .upd .acq 1 0 1],
   [.rd .rlx 1 1, .upd .acq 0 0 2]]

/-- CE-1's reads-from: `A ← D`, `B ← I2`, `C ← B`, `D ← I1`. -/
def ce1Rf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]

/-- CE-1's coherence: `I1 → D`, `I2 → B`. -/
def ce1Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

abbrev GCE1 : FVM.Tests.Concurrency.Model.Gr := mkG ce1Thr ce1Rf ce1Co

/-- **Coherence-only accepts CE-1, RC11 rejects it**, per event and per access. -/
example : cohJ.cons .anyValue GCE1 := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue GCE1 :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : cohA1.cons .anyValue (mkG (liftThr 0 ce1Thr) ce1Rf ce1Co) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA1.cons .anyValue (mkG (liftThr 0 ce1Thr) ce1Rf ce1Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`Graph.RelAcq` fails**: the failing trylock's read `A` is monotonic, not acquiring. -/
example : ¬ GCE1.RelAcq := fun h => absurd ((h ⟨1, 0⟩ (.rd .rlx 0 2) rfl rfl).2 rfl) (by decide)

/-! ## CE-D1, CE-D2: load buffering through acquire-only and release-only updates

**CE-D1**: `main` writes `l1` (`0`) and `l2` (`1`) plainly; `A`: `rA` acquire load of `l2` reading
`1` from `uB`, then `uA`, an acquire exchange of `l1` reading `0` from `i1`; `B`: `rB` acquire load
of `l1` reading `1` from `uA`, then `uB`, an acquire exchange of `l2` reading `0` from `i2`.
**CE-D2**: `A`: `uA` release add at `x` reading `1` from `vB`, then `vA` release add at `y` reading
`0`; `B`: `uB` release add at `y` reading `1` from `vA`, then `vB` release add at `x` reading `0`.

**Claim**: coherence-only accepts both, RC11 rejects both (`po ∪ rf` cycle); with acq_rel
updates (`Graph.RelAcq`) coherence-only rejects both too (each `rf` synchronises: an `hb`
cycle). -/

/-- CE-D1's threads, the exchanges at mode `m`. -/
def d1Thr (m : Mo) : Thr :=
  [[.wr .na 0 0, .wr .na 1 0, .spawn 1, .spawn 2],
   [.rd .acq 1 1, .upd m 0 0 1],
   [.rd .acq 0 1, .upd m 1 0 1]]

/-- CE-D1's reads-from: `rA ← uB`, `uA ← i1`, `rB ← uA`, `uB ← i2`. -/
def d1Rf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 1⟩)]

/-- CE-D1's coherence: `i1 → uA`, `i2 → uB`. -/
def d1Co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 1⟩)]

example : cohJ.cons .anyValue (mkG (d1Thr .acq) d1Rf d1Co) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue (mkG (d1Thr .acq) d1Rf d1Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : cohA1.cons .anyValue (mkG (liftThr 0 (d1Thr .acq)) d1Rf d1Co) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA1.cons .anyValue (mkG (liftThr 0 (d1Thr .acq)) d1Rf d1Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- With acq_rel exchanges (`Graph.RelAcq`) coherence-only rejects it too. -/
example : ¬ cohJ.cons .anyValue (mkG (d1Thr .ar) d1Rf d1Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- CE-D2's threads, the adds at mode `m`. -/
def d2Thr (m : Mo) : Thr :=
  [[.wr .na 0 0, .wr .na 1 0, .spawn 1, .spawn 2],
   [.upd m 0 1 2, .upd m 1 0 1],
   [.upd m 1 1 2, .upd m 0 0 1]]

/-- CE-D2's reads-from: `uA ← vB`, `vA ← i_y`, `uB ← vA`, `vB ← i_x`. -/
def d2Rf : List (Eid × Eid) :=
  [(⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]

/-- CE-D2's coherence: `i_x → vB → uA`, `i_y → vA → uB`. -/
def d2Co : List (Eid × Eid) := chain [⟨0, 0⟩, ⟨2, 1⟩, ⟨1, 0⟩] ++ chain [⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩]

example : cohJ.cons .anyValue (mkG (d2Thr .rel) d2Rf d2Co) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcJ.cons .anyValue (mkG (d2Thr .rel) d2Rf d2Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : cohA1.cons .anyValue (mkG (liftThr 0 (d2Thr .rel)) d2Rf d2Co) :=
  cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ rcA1.cons .anyValue (mkG (liftThr 0 (d2Thr .rel)) d2Rf d2Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- With acq_rel adds (`Graph.RelAcq`) coherence-only rejects it too. -/
example : ¬ cohJ.cons .anyValue (mkG (d2Thr .ar) d2Rf d2Co) :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.CohRC11
