import LLVM2Lean.FrameWrap.JumpRecs
import LLVM2Lean.Tests.FrameWrap.JumpToy

/-!
# The records layer on the toy

The toy of `LLVM2Lean.Tests.FrameWrap.JumpToy`, with its hooks compiled from record hooks
(`JumpHooks.ofRecs`) instead of written by hand: one buffer, at location 0, the state's second
component; a record's bytes are a fresh token. The runs agree with the hand-written hooks': the
jump lands and `main` returns 40 (`recs_run`), and a jump whose recording activation has returned
passes every frame and leaves the call as a jump (`recs_stale`). A jump whose buffer was written
again after its record is an error (`recs_overwritten`).
-/

namespace FrameWrapTests.JumpRecs

open FVM FVM.SemM FrameWrap FrameWrapTests.JumpToy

/-- The toy's record hooks: a recording call writes a fresh token into the buffer, a landing checks
the record still valid and the jump's bytes equal to the record's, then resumes the recording
frame with the jump's value. -/
def HR : RecHooks TM TCall TFr Nat Nat Nat Nat Unit Unit where
  classify
    | .save => some (.set 0 ())
    | .jump v => some (.jump 0 v ())
    | .fn _ => none
  mark _ _ _ := do
    let (n, _) ← get
    set ((n + 1, n) : TSt)
    return n
  watch0 _ _ _ := pure ()
  watchStep _ w := pure w
  intact _ s := do return (← get).2 == s
  first _ := 0
  read _ _ _ := do return (← get).2
  land _ rc j := do
    if rc.valid && j.bytes == rc.snap then
      match ← F.resume rc.susp j.val with
      | .inl fr => pure fr
      | .inr _ => throw ()
    else throw ()
  pass _ _ := pure ()

/-- The wrapped toy, its hooks from the record hooks. -/
abbrev FR := withJump F (JumpHooks.ofRecs F HR)

/-- **The jump lands**: `main` returns 40, one token used. -/
theorem recs_run : runFuel FR o₀ 20 (.call (.fn 0) []) (0, 0) = some (.ok (.inl 40), (1, 0)) := by
  rfl

/-- **A stale jump** leaves the call as the jump in flight: buffer 0, bytes 0, value 4. -/
theorem recs_stale :
    runFuel FR o₀ 20 (.call (.fn 3) []) (0, 0) = some (.ok (.inr ⟨0, 0, 4⟩), (1, 0)) := by
  rfl

/-- **A buffer written again** after its record (token 7 in place of 0, as the state where `g`
jumps) makes the record stale: the landing is an error. -/
theorem recs_overwritten :
    runFuel FR o₀ 20
      (.exec (⟨1, 0, 0⟩, {}) [(⟨0, 0, 0⟩, { recs := [⟨0, 0, true, ⟨0, 0, 0⟩, ()⟩] })]) (1, 7) =
      some (.error (), (1, 7)) := by
  rfl

/-- With no call classified, the records layer is transparent. -/
example (c : TCall) :
    callBig (withJump F (JumpHooks.ofRecs F { HR with classify := fun _ => none })) c =
      Sum.inl <$> callBig F c :=
  callBig_withJump_ofRecs F _ (fun _ => rfl) c

end FrameWrapTests.JumpRecs
