import Equiv.Whole.StartLinkErrnoStepSlow

/-!
# `checkEffectOff_stmt`: `checkEffect` off the `errno` block, on the slow path (proof)

Proof of `StepSlow.checkEffectOff_stmt`
(StartLinkErrnoStepSlow.lean, `envStepSlow_stmt` route): through a pointer whose block
is not `q.blk`, `checkEffect` commutes with `withErrno (some q)` from `SG` (no `errno` object yet,
and `accessFree = false`).

Route, along `checkEffect` (`Sem/Effect.lean:43`):
* `get`: the continuation does not tell `withErrno (some q) s` from `s` (`CommAt.get_bind`).
  - `accessFree` is false on both sides (`accessFree_W`: `withErrno` only turns `errno.isNone`
    false, and `tagged` and `acts` are unchanged, `St.accessFree_setAddrs`).
  - `checkForeign` is `pure ()` at `Mem` (`checkForeign_mem`); `rootSets`, `acts` and `relaxNone`
    do not read `addrs` (`rfl`).
  - `accessVerdict` is `accessVerdictIn` at `Mem` (`St.accessVerdict_eq`), and `accessVerdictIn`
    reads `addrs` only through `errnoAt p.blk`, which is false on both sides (`verdict_W`:
    `StG.errnoAt_of_none` for `s`, `p.blk ≠ q.blk` for `withErrno (some q) s`); this holds for
    `s.relaxNone` too.
* The continuation from `s`: `ub`, `pure`, or `modify (setActs _)` then `pure`; `setActs`
  commutes with `setAddrs` (`setActs_W`, `rfl`).

No premise beyond `checkEffectOff_stmt`'s binders.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.CheckEffectOff
set_option autoImplicit false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves Equiv.Whole.StartLinkErrno.Step
  Equiv.Whole.StartLinkErrno.StepSlow

/-- `withErrno` keeps the activations. -/
theorem acts_W (q : Ptr) (s : St) : (withErrno (some q) s).acts = s.acts := rfl
/-- `withErrno` keeps the root sets (`rootSets` reads `envHeld` and the heap). -/
theorem rootSets_W (q p : Ptr) (s : St) : (withErrno (some q) s).rootSets p = s.rootSets p := rfl
/-- `relaxNone` (a `setActs`) commutes with `withErrno`. -/
theorem relaxNone_W (q : Ptr) (s : St) :
    (withErrno (some q) s).relaxNone = withErrno (some q) s.relaxNone := rfl
/-- `setActs` commutes with `withErrno`. -/
theorem setActs_W (q : Ptr) (s : St) (a : List Act) :
    (withErrno (some q) s).setActs a = withErrno (some q) (s.setActs a) := rfl

/-- From no `errno` object and the slow path, `withErrno (some q)` stays on the slow path. -/
theorem accessFree_W (q : Ptr) {s : St} (he : s.addrs.errno = none) (h : s.accessFree = false) :
    (withErrno (some q) s).accessFree = false := by
  have h' : s.accessFree = (!s.tagged && s.acts.all (·.mem == .readwrite) &&
      (s.addrs.errno.isNone || s.acts.all (·.errnomem == .readwrite))) := rfl
  rw [h', he, Option.isNone_none, Bool.true_or, Bool.and_true] at h
  unfold withErrno
  rw [St.accessFree_setAddrs]
  simp only [h, Bool.false_and]

/-- Off the `errno` block and with no `errno` object yet, `withErrno (some q)` keeps the verdict:
`errnoAt p.blk` is false on both sides. -/
theorem verdict_W (q : Ptr) {s : St} (he : s.addrs.errno = none) {p : Ptr} (hb : p.blk ≠ q.blk)
    (n : Nat) (w mk : Bool) :
    accessVerdictIn (withErrno (some q) s) p n w mk = accessVerdictIn s p n w mk := by
  have h1 : (withErrno (some q) s).errnoAt p.blk = false := by
    unfold StG.errnoAt withErrno
    have : (q.blk == p.blk) = false := by simpa using (Ne.symm hb)
    simp [StG.setAddrs, this]
  have h2 : s.errnoAt p.blk = false := StG.errnoAt_of_none he
  unfold accessVerdictIn accessCheck
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **(d3) `checkEffect` off the `errno` block commutes with `withErrno (some q)` from `SG`.** -/
theorem checkEffectOff : checkEffectOff_stmt := by
  intro _ q o p n w d hb
  unfold checkEffect
  refine CommAt.get_bind (fun s hs => ?_) (fun s hs => ?_)
  · simp only [accessFree_W q hs.1 hs.2, hs.2, St.accessVerdict_eq, relaxNone_W, rootSets_W, acts_W,
      verdict_W q hs.1 hb, verdict_W q (s := s.relaxNone) hs.1 hb, checkForeign_mem]
  · have hm : ∀ a : List Act, CommAt (withErrno (some q)) o (fun t => t = s)
        (modify (fun x : St => x.setActs a) : M PUnit) :=
      fun a => CommAt.modify fun _ _ => setActs_W q _ a
    simp only [hs.2, Bool.false_eq_true, ↓reduceIte, checkForeign_mem, St.accessVerdict_eq,
      pure_bind]
    rcases accessVerdictIn s p n w true with _ | _ | ⟨_, acts, pz, ur⟩
    · dsimp only
      split
      · rcases accessVerdictIn s.relaxNone p n false true with _ | _ | ⟨_, acts', pz', ur'⟩
        · exact CommAt.ub _
        · exact CommAt.pure _
        · exact CommAt.bindU (hm _) fun _ => CommAt.pure _
      · exact CommAt.ub _
    · exact CommAt.pure _
    · exact CommAt.bindU (hm _) fun _ => CommAt.pure _

end Equiv.Whole.StartLinkErrno.CheckEffectOff
