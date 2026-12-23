import LLVM2Lean.Tests.IR.Concurrency.Bind.ByteLab
import LLVM2Lean.IR.Concurrency.LogicRace
import FVM.Libraries.Memory.Binding.DRF.Program
import FVM.Libraries.Memory.Binding.DRF.Check

/-!
# Tests of `LLVM2Lean.IR.Concurrency.LogicRace`: races over byte labels

Graph-level tests of the race theorems over **LLVM's byte labels**. A mutex logging its accesses
as byte labels, with the guard discipline, one extent for the atomic accesses of each byte, race
freedom of its graphs and plain DRF-SC, is LLVM's own mutex: `N` threads incrementing a counter
under `pthread_mutex_lock` (`Tests/IR/Concurrency/MutexN.lean`: `guardedN`, `atomInN`,
`race_free_graph_of`, `drf_scA`, `drf_sc`).

RC11 is taken with LangRef's release sequence (`RC11.rs20`), as in every LLVM instantiation:
C++11's (`RC11.rs11`) continues through a later write of the releasing thread, which may be an
access of other bytes, and so synchronises a mixed-size pair LangRef leaves racing (`rs11Mixed`).

## Two extents at one cell, ordered

`apartHb`: thread `0` makes a `seq_cst` `i32` store, then a `seq_cst` `i8` store of a flag;
thread `1` reads the flag (`seq_cst`, the same byte), then makes a `seq_cst` `i16` load inside the
`i32`. The two accesses at the `i32`'s first bytes have different extents, so the graph is outside
the narrow fragment (`Graph.ScSync`); the flag orders them, and the graph has no race of either
kind, so graph-level DRF-SC in the general fragment makes it SC-consistent
(`sc_of_rc11_raceFreeA`).

## The lock word in two extents: the take does not synchronise with the give

`Mixed`: two threads each take a lock byte as byte `0` of an `i32` read-modify-write, write a
data byte, and give the lock as byte `0` of an `i16` one, all `seq_cst`; the second take reads the
first give. The take and the give are atomic accesses of different extents at one cell, so their
modes are apart and the take does not synchronise with the give: the two data writes race under
RC11 (`Mixed.racy`), where the same graph with the lock in one extent has no race
(`Mixed.oneExtent_free`). So a mutex's guards order its critical sections only when the atomic
accesses of its lock word have one extent, the hypothesis of `race_free_bytes` (`atomInN` for
LLVM's mutex).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.LogicRace

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
open FVM.Concurrency.Check (mkG wfB_iff cons_of_check)
open FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check raceFreeA_of_check
  scModes_of_check not_scSync_of_check)
open LLVM2Lean.Tests.IR.Concurrency.Bind.ByteLab (dLoc fLoc hLoc b0 b1)

/-! ## The release sequence: LangRef's, not C++11's -/

/-- Thread `0`: a plain data byte; an `i32` release store of the flag; an `i16` monotonic store
inside it. Thread `1`: an `i16` acquire load reading the `i16` store; a plain read of the data. -/
def thrR : List (List (BLab Empty)) :=
  [ILab.expand 0 (.wr .na dLoc [b1]) ++
      ILab.expand 1 (.wr (.atom .release .system) fLoc [b0, b0, b0, b0]) ++
      ILab.expand 2 (.wr (.atom .monotonic .system) hLoc [b1, b0]),
    ILab.expand 3 (.rd (.atom .acquire .system) hLoc [b1, b0]) ++ ILab.expand 4 (.rd .na dLoc [b1])]

/-- the `i16` load reads the `i16` store, the data read the data write; the `i16` store's bytes
come after the `i32`'s in coherence -/
abbrev rs11Mixed : Graph ByteMode ByteLoc Byte Empty :=
  mkG thrR [(⟨1, 0⟩, ⟨0, 5⟩), (⟨1, 1⟩, ⟨0, 6⟩), (⟨1, 2⟩, ⟨0, 0⟩)]
    [(⟨0, 1⟩, ⟨0, 5⟩), (⟨0, 2⟩, ⟨0, 6⟩)]

#guard thrR.map List.length == [7, 3]

theorem rs11Mixed_rc11 : (RC11.cat20 : Cat ByteMode ByteLoc Byte Empty).cons .forbidden rs11Mixed :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **C++11's release sequence synchronises the mixed-size pair**: the `i32` release store's
sequence goes on through the same thread's later `i16` store (`RC11.rs11`'s same-thread step,
which compares no extents), which the `i16` acquire load reads, so the data accesses do not race.
LangRef's reading: only the same bytes synchronise, and only read-modify-writes of the same bytes
continue a release sequence (`LangRef c46feed:4202-4206`, `:4260-4266`), so they race
(`RC11.rs20`). This is why LLVM's instantiations take `rs20`: over `rs11` RC11 reports fewer
races than LangRef. -/
theorem rs11Mixed_free11 : rs11Mixed.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

theorem rs11Mixed_racy20 : ¬ rs11Mixed.RaceFree RC11.rs20 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

/-! ## Two extents at one cell, ordered -/

/-- the flag: an `i8` at `(5, 0)` -/
def gLoc : AccLoc := { blk := 5, off := 0, size := 1 }

/-- `seq_cst` at the system scope -/
def scSys : AccMode := .atom .seqCst .system

/-- Thread `0`: an `i32` store at `fLoc`, then the flag; thread `1`: the flag, then an `i16` load
inside `fLoc`. All `seq_cst`. -/
def thrH : List (List (BLab Empty)) :=
  [ILab.expand 0 (.wr scSys fLoc [b1, b0, b0, b0]) ++ ILab.expand 1 (.wr scSys gLoc [b1]),
    ILab.expand 2 (.rd scSys gLoc [b1]) ++ ILab.expand 3 (.rd scSys hLoc [b1, b0])]

/-- the flag read reads the flag; the `i16` load's bytes read the `i32` store's -/
abbrev apartHb : Graph ByteMode ByteLoc Byte Empty :=
  mkG thrH [(⟨1, 0⟩, ⟨0, 4⟩), (⟨1, 1⟩, ⟨0, 0⟩), (⟨1, 2⟩, ⟨0, 1⟩)] []

#guard thrH.map List.length == [5, 3]

theorem apartHb_rc11 : (RC11.cat20 : Cat ByteMode ByteLoc Byte Empty).cons .forbidden apartHb :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **No race of either kind**: the flag orders the `i32` store before the `i16` load. -/
theorem apartHb_freeA : apartHb.RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- Its synchronising bytes are `seq_cst`. -/
theorem apartHb_modes : apartHb.ScModes := scModes_of_check (by decide +kernel)

/-- **Outside the narrow fragment**: two atomic bytes of different extents at one cell. -/
theorem apartHb_not_sync : ¬ apartHb.ScSync := not_scSync_of_check (by decide +kernel)

/-- **Graph-level DRF-SC in the general fragment, on byte labels with a mixed-size pair**
(`sc_of_rc11_raceFreeA`): SC-consistent. -/
theorem apartHb_sc : (SC.cat : Cat ByteMode ByteLoc Byte Empty).cons .forbidden apartHb :=
  sc_of_rc11_raceFreeA rs20_ok (wfB_iff.mp (by decide +kernel)) apartHb_rc11 apartHb_modes
    apartHb_freeA

/-! ## The lock word in two extents -/

namespace Mixed

/-- the lock byte -/
def lkB : ByteLoc := (6, 0)

/-- the data byte -/
def dcB : ByteLoc := (7, 0)

/-- `seq_cst` at the system scope, at byte `0` of an access of `n` bytes of the lock word -/
def lockMode (n : Nat) : ByteMode :=
  { md := .atom .seqCst .system, grp := 0, acc := { blk := lkB.1, off := lkB.2, size := n }, idx := 0 }

/-- a plain one-byte store of the data byte -/
def dataMode : ByteMode := { md := .na, grp := 0, acc := { blk := dcB.1, off := dcB.2, size := 1 }, idx := 0 }

/-- Each thread takes the lock (`0` to `1`) in an access of `t` bytes, writes the data byte and
gives the lock (`1` to `0`) in an access of `g` bytes. -/
def thr (t g : Nat) : List (List (BLab Empty)) :=
  [[.upd (lockMode t) lkB b0 b1, .wr dataMode dcB b1, .upd (lockMode g) lkB b1 b0],
    [.upd (lockMode t) lkB b0 b1, .wr dataMode dcB b0, .upd (lockMode g) lkB b1 b0]]

/-- **The run's graph**: thread `0` takes, writes, gives; thread `1` takes (reading `0`'s give),
writes, gives. Each update reads the last write to the lock byte before it; coherence follows
the run. -/
abbrev graph (t g : Nat) : Graph ByteMode ByteLoc Byte Empty :=
  mkG (thr t g) [(⟨0, 2⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 2⟩), (⟨1, 2⟩, ⟨1, 0⟩)]
    [(⟨0, 0⟩, ⟨0, 2⟩), (⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨1, 2⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 2⟩, ⟨1, 2⟩),
      (⟨1, 0⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **The data writes race under RC11 when the lock word has two extents**: the take, of an `i32`,
reads the give, of an `i16`, so it does not synchronise. -/
theorem racy : ¬ (graph 4 2).RaceFree RC11.rs20 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

/-- **With the lock word in one extent, the same graph has no race**: the take reading the give
synchronises, which orders the data writes. -/
theorem oneExtent_free : (graph 4 4).RaceFree RC11.rs20 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

end Mixed

#print axioms ByteMode.not_noApart
#print axioms rs11Mixed_free11
#print axioms rs11Mixed_racy20
#print axioms apartHb_sc
#print axioms Mixed.racy
#print axioms Mixed.oneExtent_free

end LLVM2Lean.Tests.IR.Concurrency.LogicRace
