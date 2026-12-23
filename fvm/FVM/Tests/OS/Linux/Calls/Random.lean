import FVM.Tests.OS.Linux.Toy
import FVM.Libraries.OS.Linux.Calls.Random

/-!
# Tests of `FVM.Libraries.OS.Linux.Calls.Random`

`getrandom` run on the toy instance: invalid flags fail with `EINVAL` before the environment is
asked (reading K10); the bytes answered are written at the buffer and counted; a length is cut to
`MAX_RW_COUNT`; a failure answered is the result; and the answers Linux gives (`Random.admits`).
-/

namespace FVM.Tests.OS.Linux

open FVM.OS FVM.OS.Linux FVM.OS.Linux.X86_64

/-- A `getrandom` of `len` bytes into address `8` under `flags`, from state `s`. -/
def randomOn (len flags : Nat) (s : State Toy) : Option (Option (Next Unit) × State Toy) :=
  runSection (Random.getrandom (C := Unit) 8 len flags) s

-- Flags outside the three, or `GRND_RANDOM` with `GRND_INSECURE`, fail with `EINVAL`.
#guard [8, 6, 7, 0x100].all fun f =>
  (randomOn 4 f (t0 [.bytes [1, 2, 3, 4]])).map (·.1) == some (some (Next.fail ErrorNumber.EINVAL))
#guard match randomOn 4 6 (t0) with
  | some (_, s) => s.extension.asked == []
  | none => false

-- Four bytes answered: written at address 8, the result four.
#guard match randomOn 4 0 (t0 [.bytes [1, 2, 3, 4]]) with
  | some (r, s) => r == some (.done (.value 4)) &&
      (s.extension.memory.drop 8).take 5 == [1, 2, 3, 4, 0] &&
      s.extension.asked == [.random 4] && s.extension.log == []
  | none => false

-- `GRND_RANDOM` alone, and `GRND_NONBLOCK` with `GRND_INSECURE`, are valid.
#guard [2, 1, 5].all fun f =>
  (randomOn 2 f (t0 [.bytes [9, 9]])).map (·.1) == some (some (.done (.value 2)))

-- A length of zero returns zero and writes nothing.
#guard match randomOn 0 0 (t0 [.bytes []]) with
  | some (r, s) => r == some (.done (.value 0)) && s.extension.memory == (t0).extension.memory
  | none => false

-- A failure answered is the result.
#guard (randomOn 4 1 (t0 [.fail ⟨ErrorNumber.EAGAIN⟩])).map (·.1) ==
  some (some (.done (.error ⟨ErrorNumber.EAGAIN⟩)))

-- A length above `MAX_RW_COUNT` asks for `MAX_RW_COUNT` bytes.
#guard match randomOn (2 ^ 40) 0 (t0 [.bytes [7]]) with
  | some (r, s) => r == some (.done (.value 1)) && s.extension.asked == [.random MAX_RW_COUNT]
  | none => false

-- The answers Linux gives: the whole length up to a page; a multiple of a page below a longer
-- length; `EAGAIN` with `GRND_NONBLOCK`, `EINTR` without, neither with `GRND_INSECURE`.
#guard Random.admits 4 0 (.bytes [1, 2, 3, 4]) && !Random.admits 4 0 (.bytes [1, 2])
#guard Random.admits 10000 0 (.bytes (List.replicate 8192 0)) &&
  !Random.admits 10000 0 (.bytes (List.replicate 100 0)) &&
  Random.admits 10000 0 (.bytes (List.replicate 10000 0))
#guard Random.admits 4 1 (.fail ⟨ErrorNumber.EAGAIN⟩) &&
  !Random.admits 4 0 (.fail ⟨ErrorNumber.EAGAIN⟩)
#guard Random.admits 4 0 (.fail ⟨ErrorNumber.EINTR⟩) &&
  !Random.admits 4 4 (.fail ⟨ErrorNumber.EINTR⟩)
#guard !Random.admits 4 5 (.fail ⟨ErrorNumber.EAGAIN⟩) && !Random.admits 4 0 (.number 4)

/-- `getrandom` touches no kernel location. -/
example (len flags : Nat) :
    (Random.getrandom (X := Toy) (C := Unit) (8 : Nat) len flags).TouchesOk :=
  Random.getrandom_touchesOk 8 len flags

end FVM.Tests.OS.Linux
