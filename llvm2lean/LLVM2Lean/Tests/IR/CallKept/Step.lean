import LLVM2Lean.IR.CallKept.Step
import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Step`

* **The lemmas in use.** `fnStep_kept` is `KeepSteps`' `fnStep` field; an `alloca` keeps a running
  frame's assertion; a call's arguments, `byval` copies included, keep `CallKept`.
* **`freeCopy`'s guard**, its two halves at their sites: the copies of a suspended
  call are marked as copies (`kt_fnStep_copies`); a callee keeps them so; and where they still
  are, the free is the layer's operation (`argAtExit_freeCopy_eq`).
* **On a run.** `@f` makes an `alloca`, stores into it, and passes it `byval` to `@g`, which
  overwrites its copy. Driven one frame step at a time, `@f` keeps a running frame's assertion as
  a `Bool` (`fnKeptB`); at the suspension the copy is a fresh block, marked as a copy, that no
  frame owns (`beginCall`); the callee keeps `CallKept`; the copy is still marked (`freeCopy`'s
  guard) and unowned when the callee returns; the resumption frees it (`argAtExit`); the whole
  call keeps `CallKept`;
  and `@f` reads its own `alloca` unchanged (`7 + 7`).
-/

namespace LLVM2Lean.Tests.IR.CallKept.Step

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.CallKept (keptB fnKeptB)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The lemmas in use -/

/-- The `fnStep` field of `KeepSteps`. -/
example (cfg : SemCfg) (m : Module) :
    ∀ g fr, KT (FrameA g (.fn fr)) (fnStep cfg m fr) (StepA m g) :=
  fnStep_kept cfg m

/-- An `alloca`'s charge, then its placement, keep the running frame's assertion. -/
example {g : Glob} {mm m₁ mm' : Mem} {cfg : SemCfg} {n : Nat} {p : Ptr}
    (h : FnKept g (globOf mm)) (hc : mm.charge cfg.budget (cfg.cost.alloca true n) = .ok m₁)
    (ha : m₁.alloca n 8 false 0 = .ok (p, mm')) : FnKept g (globOf mm') :=
  fnKept_alloca (fnKept_charge h hc) ha

/-- `allocaStep` from a running frame's assertion. -/
example (g : Glob) (cfg : SemCfg) (ρ : Env) (t : Ty) (o : Opd) :
    KT (fun s => FnKept g (globOf s.mem)) (allocaStep cfg ρ true false t 32 o 8)
      (fun _ s => FnKept g (globOf s.mem)) :=
  fnKept_allocaStep g cfg ρ true false t 32 o 8

/-- A call's arguments that charge no copy keep `CallKept`. -/
example (cfg : SemCfg) (ρ : Env) (ps : List ParamAttrs) (as : List Arg) (g : Glob) :
    KT (Post g) (evalCallArgs cfg 0 ρ ps 0 as) (fun _ => Post g) :=
  (keeps_evalCallArgs 0 as).post g

/-- A call's arguments with their copies' charge: `CallKept` up to the charge. -/
example (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (as : List Arg) (g : Glob) :
    KT (fun s => CallKept g (globOf s.mem)) (evalCallArgs cfg n ρ ps 0 as)
      (fun _ s => CallKeptBy n g (globOf s.mem)) :=
  kt_evalCallArgs_by

/-! ## `freeCopy`'s guard -/

example : OwnedLt (globOf Mem.empty) := ownedLt_of_wf Mem.Wf.empty

/-- A suspended call's `byval` arguments are marked copies (stated from `OwnedLt`). -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnStep cfg m fr)
      (fun r s => SuspCopies r (globOf s.mem)) :=
  kt_fnStep_copies cfg m fr

/-- The callee keeps them so, and at the free the first one's end is the layer's operation. -/
example {args : List Arg} {xs : List Val} {g g' : Glob} (h : CopiesOK args xs g)
    (hk : CallKept g g') : CopiesOK args xs g' :=
  h.callKept hk

example {t : Ty} {o : Opd} {a : ParamAttrs} {as : List Arg} {x : Val} {xs : List Val}
    (orc : Orc) (s : St) (h : CopiesOK (⟨t, o, a⟩ :: as) (x :: xs) (globOf s.mem))
    (hb : a.byval.isSome = true) :
    (argAtExit a false x).run orc s =
      (do Memory.memOp stL id (Op.freeCopy x); stackWrite (Stack.dropCopy x) : M Unit).run orc s :=
  argAtExit_freeCopy_eq orc s h hb

/-! ## On a run -/

/-- The module: `@f` passes its `alloca` `byval` to `@g`, which reads its copy and overwrites it;
`@f` then reads its `alloca` again. -/
def src : String := "
%struct.S = type { i32, i32 }

define i32 @g(ptr byval(%struct.S) align 4 %s) {
  %x = load i32, ptr %s, align 4
  store i32 100, ptr %s, align 4
  ret i32 %x
}

define i32 @f() {
  %a = alloca %struct.S, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(%struct.S) align 4 %a)
  %w = load i32, ptr %a, align 4
  %t = add i32 %r, %w
  ret i32 %t
}
"

/-- Run the frame `fr` until it suspends or ends (at most `n` steps); the `Bool` is whether
every state after a step that continued it satisfied `fnKeptB g`. -/
def stepUntil (cfg : SemCfg) (m : Module) (g : Glob) : Nat → FnFrame → Bool → M (StepRes × Bool)
  | 0, fr, _ => pure (.inl (.fn fr), false)
  | n + 1, fr, ok => do
    match ← fnStep cfg m fr with
    | .inl (.fn fr') =>
      let s ← get
      stepUntil cfg m g n fr' (ok && fnKeptB g (globOf s.mem))
    | r => pure (r, ok)

/-- What a run of `@f` shows, driven frame step by frame step. -/
structure Obs where
  /-- `@f`'s result. -/
  result : Ret
  /-- `fnKeptB` after every step that continued `@f`, and after the resumption. -/
  running : Bool
  /-- At the suspension, the call hides nothing: `fnKeptB`, the link of a non-`tail` call. -/
  linked : Bool
  /-- The `byval` copy, `@g`'s argument, is a block created since the call started, alive, marked
  as a copy, and owned by no frame. -/
  fresh : Bool
  /-- `@g`'s run keeps `CallKept`. -/
  callee : Bool
  /-- When `@g` has returned, before the resumption frees it, the copy is still marked
  (`freeCopy`'s guard) and owned by no frame. -/
  guard : Bool
  /-- After the resumption, the copy is freed. -/
  freed : Bool
  /-- The whole call of `@f` keeps `CallKept`. -/
  post : Bool

/-- The copy a call's argument list points to. -/
def copyBlk : List Val → Option BlockId
  | [.ptr (.val p)] => some p.blk
  | _ => none

/-- Initialise the module, push a caller's frame, enter `@f` and drive it. -/
def byvalRun (src : String) : Option Obs :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == "f") with
    | none => none
    | some f =>
      let x : M Obs := do
        initModule m
        memWrite fun mm => .ok mm.pushFrame
        let g := globOf (← get).mem
        let .fn fr ← IR.init {} m { code := .fn f, args := [] }
          | throwIllFormed "not a defined function"
        let (r, ok₁) ← stepUntil {} m g 20 fr true
        let .inr (.inr (tgt, .fn frS)) := r | throwIllFormed "no suspension"
        let gS := globOf (← get).mem
        let fresh := match copyBlk tgt.args with
          | some b => decide (g.blocks.size ≤ b) && !gS.owned.contains b && gS.copyAt b &&
              (gS.blocks[b]?.any (·.live matches .alive))
          | none => false
        let ret ← Module.call {} m tgt
        let gR := globOf (← get).mem
        let guard := match copyBlk tgt.args with
          | some b => gR.copyAt b && !gR.owned.contains b
          | none => false
        let .inl (.fn fr₂) ← fnResume m frS ret | throwIllFormed "no resumption"
        let gA := globOf (← get).mem
        let freed := match copyBlk tgt.args with
          | some b => gA.blocks[b]?.any (·.live matches .freed)
          | none => false
        let (r₂, ok₂) ← stepUntil {} m g 20 fr₂ true
        let .inr (.inl res) := r₂ | throwIllFormed "no return"
        let gE := globOf (← get).mem
        return { result := res, running := ok₁ && fnKeptB g gA && ok₂, linked := fnKeptB g gS,
                 fresh, callee := keptB gS gR, guard, freed, post := keptB g gE }
      match (x.run Orc.zero { mem := Mem.empty } : T Event (Except Outcome Obs × St)) with
      | .ret _ (.ok o, _) => some o
      | _ => none

-- `@f` returns `7 + 7` (its `alloca` is unchanged by `@g`'s write to the copy), and every clause
-- holds.
#guard match byvalRun src with
  | some o =>
    (match o.result with
      | .ret (.int 32 (.val x)) => x.toNat == 14
      | _ => false) &&
    o.running && o.linked && o.fresh && o.callee && o.guard && o.freed && o.post
  | none => false

-- `fnKeptB` is not vacuous: the snapshot itself has no frame on top, a frame pushed at another
-- `used` is not the running frame's, and hiding a visible block breaks it.
#guard
  let g : Glob := globOf Mem.empty
  fnKeptB g (globOf Mem.empty.pushFrame) && !fnKeptB g g &&
    !fnKeptB g { g with frames := { usedAt := 1 } :: g.frames } &&
    !fnKeptB g (globOf (Mem.empty.pushFrame.setHidden 0 true))

end LLVM2Lean.Tests.IR.CallKept.Step
