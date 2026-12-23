import FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

/-!
# RVWMO over whole accesses against herd7: every state of seven shapes

For each shape of `FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize`, the states herd7 lists in
`scripts/mixed/herd7.txt` (the word read and the final word), and one `#guard` per model that the
states it allows are exactly these: RVWMO over accesses (`acc`) and with only its communication
edges lifted (`accObs`). RVWMO per location allows more (`perCell`).
-/

open FVM.Memory.WeakModels

namespace FVM.Validations.Memory.WeakModels.MixedSize

open FVM.Concurrency FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

/-- herd7's states of `MS1` (`MS1-lo`, `MS1-hi`) -/
def herdMs1 : List (Nat × Nat) := [(0, 0x22221111), (0x22221111, 0x22221111)]
/-- herd7's states of `MS2` -/
def herdMs2 : List (Nat × Nat) :=
  [(0, 0x22221111), (0x1111, 0x22221111), (0x22220000, 0x22221111), (0x22221111, 0x22221111)]
/-- herd7's states of `MS3` -/
def herdMs3 : List (Nat × Nat) :=
  [(0, 0x33331111), (0, 0x33333333), (0x1111, 0x33333333), (0x33331111, 0x33331111),
    (0x33333333, 0x33331111), (0x33333333, 0x33333333)]
/-- herd7's states of `MS4`, with `DMB ST` (and with `DMB SY`) -/
def herdMs4 : List (Nat × Nat) :=
  [(0, 0x22221111), (0x22220000, 0x22221111), (0x22221111, 0x22221111)]
/-- herd7's states of `MS4` without its fence (`MS4NF-mp`) -/
def herdMs4nf : List (Nat × Nat) :=
  [(0, 0x22221111), (0x1111, 0x22221111), (0x22220000, 0x22221111), (0x22221111, 0x22221111)]
/-- herd7's states of `MS5` -/
def herdMs5 : List (Nat × Nat) :=
  [(0, 0x11111111), (0, 0x22222222), (0x11111111, 0x11111111), (0x11111111, 0x22222222),
    (0x22222222, 0x11111111), (0x22222222, 0x22222222)]
/-- herd7's states of `MS7` -/
def herdMs7 : List (Nat × Nat) :=
  [(0, 0x11113333), (0, 0x33333333), (0x11110000, 0x33333333), (0x11113333, 0x11113333),
    (0x33333333, 0x11113333), (0x33333333, 0x33333333)]

#guard sameStates (states acc ms1 ms1lo ms1hi) herdMs1
#guard sameStates (states acc ms2 ms2lo ms2hi) herdMs2
#guard sameStates (states acc ms3 ms3lo ms3hi) herdMs3
#guard sameStates (states acc ms4 ms4lo ms4hi) herdMs4
#guard sameStates (states acc ms4nf ms4nflo ms4hi) herdMs4nf
#guard sameStates (states acc ms5 ms5lo ms5hi) herdMs5
#guard sameStates (states acc ms7 ms7lo ms7hi) herdMs7

#guard sameStates (states accObs ms1 ms1lo ms1hi) herdMs1
#guard sameStates (states accObs ms2 ms2lo ms2hi) herdMs2
#guard sameStates (states accObs ms3 ms3lo ms3hi) herdMs3
#guard sameStates (states accObs ms4 ms4lo ms4hi) herdMs4
#guard sameStates (states accObs ms4nf ms4nflo ms4hi) herdMs4nf
#guard sameStates (states accObs ms5 ms5lo ms5hi) herdMs5
#guard sameStates (states accObs ms7 ms7lo ms7hi) herdMs7

/-! RVWMO per location allows more: the torn reads of `MS1`, `MS4`'s message passing between the
halves, `MS5`'s read of one half from each word write. -/

#guard (states perCell ms1 ms1lo ms1hi).contains (0x1111, 0x22221111)
#guard (states perCell ms4 ms4lo ms4hi).contains (0x1111, 0x22221111)
#guard (states perCell ms5 ms5lo ms5hi).contains (0x11112222, 0x22222222)

end FVM.Validations.Memory.WeakModels.MixedSize
