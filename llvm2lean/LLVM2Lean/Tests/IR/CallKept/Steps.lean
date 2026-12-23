import LLVM2Lean.IR.CallKept.Steps
import LLVM2Lean.Tests.IR.CallKept.Step

/-!
# Tests for `LLVM2Lean.IR.CallKept.Steps`

* **The statements without hypothesis** (`Main`'s, with `KeepSteps` discharged by `keepSteps`),
  on every call of every module from a concrete caller's memory (`callerMem`: a frame owning a
  block, whose access guard, `alloca`'s guard and `OwnedLt` are proved): `CallKept` from it
  (`Module.call_kept_run`), and the two guards after the call (`Module.call_accessOK`,
  `Module.call_frames_ne_nil`).
* **The call instruction at its caller** (`callInst_kept`) and `freeCopy` at the call's end
  (`callInst_freeCopy`), from the same memory, and from `Mem.Wf` through `ownedLt_of_wf`.
* **On runs**, with the module of `LLVM2Lean.Tests.IR.CallKept.Main` (`@f` passes an `alloca` `byval` to
  `@g`, which has an `alloca` of its own and makes a `tail` call to `@leaf`): from the caller's
  state just before the step that suspends it to its state after `fnResume`, `CallKept` holds
  (`keptB`), for `@f`'s call (nothing hidden) and for `@g`'s `tail` call (`@g`'s `alloca` and the
  copy it received are hidden during the callee, so `CallKept` fails at the suspension, and the
  reveal gives it back). At the suspension the caller's relation `CallerSusp` holds
  (`callerSuspB`), and both of its exceptions are used: without the one for the caller's own
  frame, or the one for its `byval` blocks (`tailHidden`), it fails. The layer view `fnResumeL`
  from the callee's end gives the same result and global part as `fnResume`, and frees `@f`'s
  `byval` copy.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Steps

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.CallKept (keptB keptExceptB src)
open LLVM2Lean.Tests.IR.CallKept.Step (copyBlk)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The statements without hypothesis, from a concrete caller -/

/-- An 8-byte stack block. -/
def blkA : BlockMeta := { size := 8, align := 8, addr := 8, kind := .stack, live := .alive }

/-- A caller's memory: one frame owning `blkA`, block 1. -/
def callerMem : Mem :=
  { blocks := #[BlockMeta.null, blkA], contents := ∅, frames := [{ usedAt := 0, blks := [1] }],
    used := 8, peak := 8 }

/-- The caller's pointer to its block. -/
def pA : Ptr := ⟨1, 0, []⟩

theorem blocks_callerMem :
    (globOf callerMem).blocks = #[normLive BlockMeta.null, normLive blkA] := by
  simp [globOf, callerMem]

theorem callerMem_accessOK : AccessOK (globOf callerMem) pA 4 4 .write := by
  refine ⟨by decide, normLive blkA, by rw [blocks_callerMem]; rfl, rfl, fun _ => rfl, ?_, ?_,
    ?_⟩ <;> decide

theorem callerMem_frames : callerMem.frames ≠ [] := List.cons_ne_nil _ _

theorem callerMem_ownedLt : OwnedLt (globOf callerMem) := by
  intro b hb
  rw [blocks_callerMem]
  simp [Glob.owned, globOf, callerMem] at hb
  simp [hb]

/-- Every call of every module from the caller's memory, when it returns: `CallKept` from that
memory, the access guard of the caller's block and `alloca`'s guard. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) {o : Orc} {s' : St} {l : List Event}
    {r : Ret} (h : (Module.call cfg m c).run o { mem := callerMem } = .ret l (.ok r, s')) :
    CallKept (globOf callerMem) (globOf s'.mem) ∧ AccessOK (globOf s'.mem) pA 4 4 .write ∧
      s'.mem.frames ≠ [] :=
  ⟨Module.call_kept_run c h, Module.call_accessOK c h callerMem_accessOK,
    Module.call_frames_ne_nil c h callerMem_frames⟩

/-! ## The call instruction at its caller -/

/-- From the caller's memory, a call instruction of its frame `fr` (the step that suspends it,
the callee, `fnResume` continuing it): the caller's access guard and `alloca`'s guard after it. -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) {o : Orc} {s₁ s₂ s₃ : St}
    {l₁ l₂ l₃ : List Event} {t : CallTarget} {fr' : FnFrame} {r : Ret} {cf : CallFrame}
    (h₁ : (fnStep cfg m fr).run o { mem := callerMem } =
      .ret l₁ (.ok (.inr (.inr (t, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m t).run o s₁ = .ret l₂ (.ok r, s₂))
    (h₃ : (fnResume m fr' r).run o s₂ = .ret l₃ (.ok (.inl cf), s₃)) :
    AccessOK (globOf s₃.mem) pA 4 4 .write ∧ s₃.mem.frames ≠ [] :=
  let hk := callInst_kept cfg m fr h₁ h₂ h₃
  ⟨hk.accessOK callerMem_accessOK, hk.frames_ne_nil callerMem_frames⟩

/-- From the caller's memory, `fnResume` after the callee runs as its layer view `fnResumeL`. -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) {o : Orc} {s₁ s₂ : St}
    {l₁ l₂ : List Event} {t : CallTarget} {fr' : FnFrame} {r : Ret}
    (h₁ : (fnStep cfg m fr).run o { mem := callerMem } =
      .ret l₁ (.ok (.inr (.inr (t, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m t).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ :=
  callInst_freeCopy cfg m fr callerMem_ownedLt h₁ h₂

/-- `freeCopy` at the call's end from `Mem.Wf` at the call instruction's start. -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) {o : Orc} {s₀ s₁ s₂ : St}
    {l₁ l₂ : List Event} {t : CallTarget} {fr' : FnFrame} {r : Ret} (hw : s₀.mem.Wf)
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (t, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m t).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ :=
  callInst_freeCopy cfg m fr (ownedLt_of_wf hw) h₁ h₂

/-! ## On runs -/

/-- `g` with the `byval` copies' charge of the call `fr` is suspended in (`FnFrame.copyCharge`). -/
def chargedG (fr : FnFrame) (g : Glob) : Glob := { g with used := g.used + fr.copyCharge }

/-- `CallerSusp m fr g g'` as a `Bool` on concrete global parts: `keptB` up to the copies' charge,
except that when `fr` is suspended in a `tail` call, a block of `g`'s innermost frame or of
`tailHidden m fr` may be hidden. -/
def callerSuspB (m : Module) (fr : FnFrame) (g g' : Glob) : Bool :=
  keptExceptB (if fr.tail then g.topBlks ++ tailHidden m fr else []) (chargedG fr g) g'

/-- Step the frame `fr` (at most `n` steps) until a step suspends it on a call: the state just
before that step, the call target and the suspended frame. -/
def toCall (m : Module) : Nat → FnFrame → M (Option (St × CallTarget × FnFrame))
  | 0, _ => pure none
  | n + 1, fr => do
    let s₀ ← get
    match ← fnStep {} m fr with
    | .inl (.fn fr') => toCall m n fr'
    | .inr (.inr (t, .fn fr')) => pure (some (s₀, t, fr'))
    | _ => pure none

/-- What a call instruction shows at its caller. -/
structure CallObs where
  /-- `CallKept` up to the copies' charge from just before the step to the suspension (fails when
  a `tail` call hides a visible block). -/
  atSusp : Bool
  /-- The call charged its copies (`FnFrame.copyCharge`): `CallKept` itself fails at the
  suspension. -/
  charged : Bool
  /-- `CallerSusp` from just before the step to the suspension. -/
  callerSusp : Bool
  /-- `CallerSusp` fails without its exception for the caller's own frame (`tailHidden`'s alone):
  the `tail` call hid one of the frame's blocks. -/
  hidOwn : Bool
  /-- `CallerSusp` fails without its exception for `tailHidden` (the frame's alone): the `tail`
  call hid one of the frame's `byval` blocks. -/
  hidByval : Bool
  /-- `CallKept` from just before the step to after `fnResume`. -/
  kept : Bool
  /-- `fnResumeL` from the callee's end continues the frame with the same global part. -/
  layer : Bool
  /-- The call's `byval` copy is freed by `fnResumeL` (`true` when the call has none). -/
  freedL : Bool

/-- Drive the frame `fr` to its next call, run the callee, then the layer view `fnResumeL` and,
from the same state, `fnResume`; the frame that `fnResume` continues. -/
def callInstObs (m : Module) (fr : FnFrame) : M (Option (CallObs × FnFrame)) := do
  let some (s₀, t, frS) ← toCall m 20 fr | pure none
  let g₀ := globOf s₀.mem
  let g₁ := globOf (← get).mem
  let r ← Module.call {} m t
  let s₂ ← get
  let xL ← fnResumeL m frS r
  let gL := globOf (← get).mem
  let freedL := match copyBlk t.args with
    | some b => gL.blocks[b]?.any (·.live matches .freed)
    | none => true
  set s₂
  let x ← fnResume m frS r
  let g₃ := globOf (← get).mem
  match x, xL with
  | .inl (.fn fr₃), .inl (.fn _) =>
    let o : CallObs :=
      { atSusp := keptB (chargedG frS g₀) g₁,
        charged := frS.copyCharge != 0 && !keptB g₀ g₁, callerSusp := callerSuspB m frS g₀ g₁,
        hidOwn := !keptExceptB (tailHidden m frS) (chargedG frS g₀) g₁,
        hidByval := !keptExceptB g₀.topBlks (chargedG frS g₀) g₁,
        kept := keptB g₀ g₃, layer := keptB gL g₃ && keptB g₃ gL, freedL }
    pure (some (o, fr₃))
  | _, _ => pure none

/-- `@f`'s call to `@g` (not a `tail` call), and `@g`'s `tail` call to `@leaf`, entered from
`@f`'s suspension. -/
def obsRun (src : String) : Option (CallObs × CallObs) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == "f") with
    | none => none
    | some f =>
      let x : M (Option (CallObs × CallObs)) := do
        initModule m
        memWrite fun mm => .ok mm.pushFrame
        let .fn frF ← IR.init {} m { code := .fn f, args := [] }
          | throwIllFormed "not a defined function"
        let s ← get
        -- `@g`'s `tail` call: from `@f`'s suspension, enter `@g` and drive it
        let some (_, tG, _) ← toCall m 20 frF | pure none
        let .fn frG ← IR.init {} m tG | throwIllFormed "not a defined function"
        let some (oG, _) ← callInstObs m frG | pure none
        -- `@f`'s call, from the start again
        set s
        let some (oF, _) ← callInstObs m frF | pure none
        pure (some (oF, oG))
      match (x.run Orc.zero { mem := Mem.empty } :
          T Event (Except Outcome (Option (CallObs × CallObs)) × St)) with
      | .ret _ (.ok o, _) => o
      | _ => none

-- `@f`'s call hides nothing and charges its copy: `CallKept` up to the charge at the
-- suspension, and `CallKept` after the resumption, which gives the charge back; the layer view
-- agrees and frees the copy. `@g`'s `tail` call hides its `alloca` and its `byval` copy:
-- `CallKept` fails at the suspension and `CallerSusp` holds, with both of its exceptions needed;
-- the reveal gives `CallKept` back after the resumption.
#guard match obsRun src with
  | some (oF, oG) =>
    oF.atSusp && oF.charged && oF.callerSusp && !oF.hidOwn && !oF.hidByval && oF.kept &&
      oF.layer && oF.freedL &&
    !oG.atSusp && oG.callerSusp && oG.hidOwn && oG.hidByval && oG.kept && oG.layer && oG.freedL
  | none => false

end LLVM2Lean.Tests.IR.CallKept.Steps
