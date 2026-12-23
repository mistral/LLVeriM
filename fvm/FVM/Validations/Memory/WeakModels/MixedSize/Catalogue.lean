import FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

/-!
# RVWMO over whole accesses against herd7: its catalogue, and RISC-V's mixed-size `RSW`

Four tests of herdtools7's mixed-size catalogue (`catalogue/aarch64-mixed/tests/`, copied in
`scripts/mixed/tests/`), over bytes: the outcome each test asks about, with herd7's verdict from
`scripts/mixed/herd7.txt`, under RVWMO over accesses (`acc`), with only its communication edges
lifted (`accObs`) and per location (`perCell`). Then the three mixed-size `RSW` variants of the
RISC-V specification, which its axiomatic models permit. The modes and the threads' helpers are
those of `FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize`.

The four tests are herdtools7's (revision `1ae595498c7a`), copyright 2013-present Institut National
de Recherche en Informatique et en Automatique and the authors (Jade Alglave, Luc Maranget), under
the CeCILL-B licence (`fvm/LICENSES/CeCILL-B.txt`; `scripts/mixed/tests/NOTICE.md`). The `RSW`
variants follow The RISC-V Instruction Set Manual at commit `3142f66`,
`src/unpriv/mm-explanatory.adoc`, under the CC BY 4.0 licence
(`fvm/LICENSES/riscv-isa-manual-CC-BY-4.0.txt`; `fvm/THIRD-PARTY.md`).
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (verdict)

namespace FVM.Validations.Memory.WeakModels.MixedSize

open FVM.Concurrency FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels.Rvwmo
open FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

/-! ## herdtools7's catalogue -/

/-- `2+2W+posb0b0+posb1b1`: each thread writes one byte of `x` twice, then reads the half word;
`exists (0:X3=0x0402 /\ 1:X3=0x0402 /\ x=0x0402)`. herd7: allowed (`Sometimes`). -/
def w22 : Thr := [initN 2 2, W 1 0 [1] ++ W 2 0 [2] ++ R 3 0 [2, 4],
  W 1 1 [3] ++ W 2 1 [4] ++ R 3 0 [2, 4]]
def w22co : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨2, 1⟩)]
#guard verdict w22 .forbidden acc w22co = some true
#guard verdict w22 .forbidden accObs w22co = some true

/-- `CoRW2+posb1b0+h0`: thread `1` writes the half word `0x0101`; thread `2` reads its high byte,
writes `2` to its low byte, reads the half word;
`exists (1:X0=0x0 \/ 1:X0=0x1) /\ 1:X3=0x102 /\ x=0x101`. herd7: forbidden (`Never`). -/
def corw2 (a : Nat) : Thr := [initN 2 2, W 1 0 [1, 1], R 1 1 [a] ++ W 2 0 [2] ++ R 3 0 [2, 1]]
def corw2co : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨2, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]
#guard verdict (corw2 0) .forbidden acc corw2co = some false
#guard verdict (corw2 1) .forbidden acc corw2co = some false
#guard verdict (corw2 0) .forbidden accObs corw2co = some false
#guard verdict (corw2 1) .forbidden accObs corw2co = some false

/-- `MP-Koeln`: thread `1` writes the half word `x`, then `y`'s low byte with a release, then the
half word `y` (`0x0202`); thread `2` reads `y`'s high byte with an acquire, then the half word `x`;
`exists (y=0x202 /\ 1:X0=0x2 /\ 1:X3=0x0)`. Cells: `x` `0`, `1`; `y` `2`, `3`. herd7: forbidden
(`Never`); RVWMO per location allows it. -/
def koeln : Thr := [initN 4 2,
  W 1 0 [1, 1] ++ W 2 2 [1] (k := .acc false true) ++ W 3 2 [2, 2],
  R 1 3 [2] (k := .acc true false) ++ R 2 0 [0, 0]]
def koelnco : List (Eid × Eid) := [(⟨0, 2⟩, ⟨1, 3⟩), (⟨1, 2⟩, ⟨1, 3⟩), (⟨0, 3⟩, ⟨1, 4⟩)]
#guard verdict koeln .forbidden acc koelnco = some false
#guard verdict koeln .forbidden accObs koelnco = some false
#guard verdict koeln .forbidden perCell koelnco = some true

/-- `MP+dmb.syb0b1+datab1b1-rfib1h0`: thread `1` writes `x`'s low byte, `DMB SY` (`fence rw,rw`),
`y`'s high byte; thread `2` reads `y`'s high byte, writes `x`'s high byte with a data dependency on
it, reads the half word `x`; `exists (x=0x0102 /\ 1:X5=0x0100 /\ 1:X0=0x01)`. Cells: `x` `0`, `1`;
`y`'s high byte `2`. herd7: allowed (`Sometimes`), and so is it with only the communication edges
lifted; RVWMO over accesses forbids it, by rule 12 on the half-word read as a whole. -/
def mpDataRfi : Thr := [initN 3 2,
  W 1 0 [2] ++ [F frwK] ++ W 2 2 [1],
  R 1 2 [1] ++ W 2 1 [1] (deps := [(.data, 0)]) ++ R 3 0 [0, 1]]
def mpDataRfiCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 1⟩)]
#guard verdict mpDataRfi .forbidden acc mpDataRfiCo = some false
#guard verdict mpDataRfi .forbidden accObs mpDataRfiCo = some true

/-! ## RISC-V's mixed-size `RSW` variants

Cells are 4-byte words: `x` `0`; `y` `1` (low), `2` (high); `z` `3`, `4`. Hart `0` (thread `1`)
reads `x`, `fence rw,rw`, writes `1` to `y`'s low word; hart `1` (thread `2`) ends with a write of
`1` to `x` whose address depends on its last read. The outcome has hart `0` read that write. -/

/-- the threads of every variant: hart `0`, then hart `1` -/
def rsw (h1 : List L) : Thr := [initN 5 2, R 1 0 [1] ++ [F frwK] ++ W 2 1 [1], h1]

/-- `rsw1`: `lw y` (`1`), `amoswap.w.rl z` (reads `0`, writes `1`), `ld z` (`1`, `0`),
`lw z+4` (`0`), then the write to `x`. -/
def rsw1 : Thr := rsw (R 1 1 [1] ++ [.upd (md 2 1 0 (.amo false true)) 3 0 1] ++ R 3 3 [1, 0] ++
  R 4 4 [0] ++ W 5 0 [1] (deps := [(.addr, 4)]))
/-- `rsw2`: `ld y` (`1`, `0`), `lw y+4` (`0`), then the write to `x`. -/
def rsw2 : Thr := rsw (R 1 1 [1, 0] ++ R 2 2 [0] ++ W 3 0 [1] (deps := [(.addr, 2)]))
/-- `rsw3`: `sw y+4` (`1`), `ld y` (`1`, `1`), `lw y+4` (`1`), then the write to `x`. -/
def rsw3 : Thr := rsw (W 1 2 [1] ++ R 2 1 [1, 1] ++ R 3 2 [1] ++ W 4 0 [1] (deps := [(.addr, 3)]))

#guard verdict rsw1 .forbidden acc [] = some true
#guard verdict rsw2 .forbidden acc [] = some true
#guard verdict rsw3 .forbidden acc [] = some true

end FVM.Validations.Memory.WeakModels.MixedSize
