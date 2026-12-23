import LLVM2Lean.IR.CallKept
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf

/-!
# Tests for `LLVM2Lean.IR.CallKept`

* **On runs.** `CallKept`'s clauses, spelled as a `Bool` on concrete global parts (`keptB`;
  `keptExceptB`, `oneUpB` and `fnKeptB` serve the other test modules), hold between the start
  and the end of real calls: a function with an `alloca` that passes it `byval` to a function
  that has an `alloca` of its own and makes a `tail` call (its frame's `alloca` and its `byval`
  copy are hidden during the tail callee, and it reads both after the call, so the run returns
  its value only if `fnResume` reveals both); and the `tail` callee called directly. The checker
  is not vacuous: hiding a visible block, or pushing a frame, breaks it.
* **The guards.** `AccessOK` and `frames ≠ []` carried across a `CallKept` step, and across a
  call by `Module.call_accessOK_of` given the obligations.
* **The obligations**: the five proved ones (`init_kept`, `fnStep_kept`, `envStep_kept`,
  `fnResume_kept`, `envResume_kept`) are `KeepSteps`' fields, and make the structure that
  `keepSteps` (`IR/CallKept/Steps.lean`) proves.
-/

namespace LLVM2Lean.Tests.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## `CallKept` on runs -/

/-- `CallKept g g'` as a `Bool` on concrete global parts, except that a block of `g` visible before
may be hidden in `g'` when it is in `allow` (the `unowned` clause of `GRel` follows from the frames
being equal). -/
def keptExceptB (allow : List BlockId) (g g' : Glob) : Bool :=
  decide (g.blocks.size ≤ g'.blocks.size) && g'.frames == g.frames && g'.used == g.used &&
    decide (g.peak ≤ g'.peak) &&
    (List.range g.blocks.size).all fun i =>
      match g.blocks[i]?, g'.blocks[i]? with
      | some k, some k' =>
        decide (stat k' = stat k) && (!k.escaped || k'.escaped) &&
          (k.hidden || !k'.hidden || allow.contains i)
      | _, _ => false

/-- `CallKept g g'` as a `Bool` on concrete global parts. -/
def keptB (g g' : Glob) : Bool := keptExceptB [] g g'

/-- `OneUp g g'` as a `Bool` on concrete global parts: the frames are `g`'s with one on top,
pushed when `used` was `g.used`, owning only blocks created since `g`. -/
def oneUpB (g g' : Glob) : Bool :=
  match g'.frames with
  | top :: rest => rest == g.frames && top.usedAt == g.used && top.blks.all (g.blocks.size ≤ ·)
  | [] => false

/-- `FnKept g g'` as a `Bool` on concrete global parts: `oneUpB`, and `keptB` on the blocks
(`GRel`'s `unowned` clause follows from the frames). -/
def fnKeptB (g g' : Glob) : Bool :=
  oneUpB g g' && keptB g { g' with frames := g.frames, used := g.used }

/-- The module: `@f` stores 7 in an `alloca` and passes it `byval` to `@g`. `@g` stores 1 in an
`alloca` of its own, loads its copy and makes a `tail` call to `@leaf`, which hides both blocks;
after the call it reads both again, which is UB unless `fnResume` reveals them (its frame's
`alloca`, and its `byval` copy). `@f` then reads its own `alloca` again. -/
def src : String := "
%struct.S = type { i32, i32 }

define i32 @leaf(i32 %x) {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @g(ptr byval(%struct.S) align 4 %s) {
  %l = alloca i32, align 4
  store i32 1, ptr %l, align 4
  %x = load i32, ptr %s, align 4
  %r = tail call i32 @leaf(i32 %x)
  %z = load i32, ptr %l, align 4
  %x2 = load i32, ptr %s, align 4
  %q = add i32 %r, %z
  %q2 = add i32 %q, %x2
  ret i32 %q2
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

-- `@f()` returns `(8 + 1 + 7) + 7` and keeps `CallKept`.
/-- Initialise the module, push a caller's frame, then call `fname` with `args` at oracle `o`: the
result, and whether `keptB` holds from the call's start to its end. -/
def callCheckedAt (o : Orc) (src fname : String) (args : List Val := []) :
    Option (Except Outcome Ret × Bool) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == fname) with
    | none => none
    | some f =>
      let x : M (Ret × Bool) := do
        initModule m
        memWrite fun mm => .ok mm.pushFrame
        let s₀ ← get
        let r ← Module.call {} m { code := .fn f, args }
        let s ← get
        return (r, keptB (globOf s₀.mem) (globOf s.mem))
      match (x.run o { mem := Mem.empty } : T Event (Except Outcome (Ret × Bool) × St)) with
      | .ret _ (.ok (r, b), _) => some (.ok r, b)
      | .ret _ (.error e, _) => some (.error e, false)
      | .div _ => none

/-- `callCheckedAt` with every choice `0`. -/
def callChecked (src fname : String) (args : List Val := []) : Option (Except Outcome Ret × Bool) :=
  callCheckedAt Orc.zero src fname args

#guard match callChecked src "f" with
  | some (.ok (.ret (.int 32 (.val x))), true) => x.toNat == 23
  | _ => false

-- `@leaf(1)` keeps `CallKept`.
#guard match callChecked src "leaf" [.int 32 (.val 1)] with
  | some (.ok _, true) => true
  | _ => false

-- The checker is not vacuous: hiding the visible null block breaks it, and so does pushing a
-- frame. Allowing the hidden block restores it, allowing another does not.
#guard
  let g : Glob := globOf Mem.empty
  let g' : Glob := globOf (Mem.empty.setHidden 0 true)
  !keptB g g' && !keptB g (globOf Mem.empty.pushFrame) && keptB g (globOf (Mem.empty.escape 0)) &&
    keptExceptB [0] g g' && !keptExceptB [1] g g'

/-! ## The guards across `CallKept` -/

example {g g' : Glob} (h : CallKept g g') {q : Ptr} {n a : Nat} (hA : AccessOK g q n a .write) :
    AccessOK g' q n a .write :=
  h.accessOK hA

example {g₁ g₂ g₃ : Glob} (h₁ : CallKept g₁ g₂) (h₂ : CallKept g₂ g₃) (hf : g₁.frames ≠ []) :
    g₃.frames ≠ [] :=
  (h₁.trans h₂).frames_ne_nil hf

/-- Across a call, given the obligations. -/
example {cfg : SemCfg} {m : Module} (S : KeepSteps cfg m) (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    {q : Ptr} (hA : AccessOK (globOf s.mem) q 4 4 .read) : AccessOK (globOf s'.mem) q 4 4 .read :=
  Module.call_accessOK_of S c h hA

/-! ## The obligations -/

example (cfg : SemCfg) (m : Module) : ∀ g c, KT (Pre g) (IR.init cfg m c) (FrameA g) :=
  init_kept cfg m

example (cfg : SemCfg) (m : Module) :
    ∀ g fr, KT (FrameA g (.fn fr)) (fnStep cfg m fr) (StepA m g) :=
  fnStep_kept cfg m

example (cfg : SemCfg) (m : Module) :
    ∀ g e, KT (FrameA g (.env e)) (envStep cfg m e) (StepA m g) :=
  envStep_kept cfg m

example : ∀ (g : Glob) (e : EnvFrame) (g' : Glob) (r : Ret), CallKept g g' →
    KT (Post g') (EnvFrame.resume e r) (ResumeA g) :=
  fun g e g' r h => envResume_kept g g' e r h

example (m : Module) : ∀ (g : Glob) (fr : FnFrame) (g' : Glob) (r : Ret), SuspKept m g fr g' →
    KT (Post g') (fnResume m fr r) (ResumeA g) :=
  fun g fr g' r h => fnResume_kept m g g' fr r h

/-- The five obligations make `KeepSteps`, with no hypothesis. -/
example (cfg : SemCfg) (m : Module) : KeepSteps cfg m :=
  ⟨init_kept cfg m, fnStep_kept cfg m, envStep_kept cfg m,
    fun g fr g' r h => fnResume_kept m g g' fr r h, fun g e g' r h => envResume_kept g g' e r h⟩

end LLVM2Lean.Tests.IR.CallKept
