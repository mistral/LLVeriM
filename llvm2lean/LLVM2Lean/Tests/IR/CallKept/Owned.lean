import LLVM2Lean.IR.CallKept.Owned
import LLVM2Lean.Frontend.Elab

/-!
# Tests for `LLVM2Lean.IR.CallKept.Owned`

* **The theorems, instantiated**: the frame-moving steps, the primitives, the frame invariant
  `ownedInv` through `FrameInv.callBig`, `Module.call_ownedLt`, the machine (`runM_ownedLt`,
  `mstep_ownedLt`, `machine_reach_ownedLt`), the reference run (`runAt_reach_ownedLt`) and
  `freeCopy`'s guard at every call instruction of it (`runAt_callInst_freeCopy`).
* **On a run.** `OwnedLt` as a `Bool` (`ownedLtB`), checked at every configuration of the
  executable driver's run (`Exec.run`, through its `tap`) of a module whose frames move in every
  way a step can move them: `alloca`, a `byval` copy, `stacksave`/`stackrestore`, a `tail` call's
  hide and reveal, the push and pop of frames. The checker is not vacuous: a frame owning a block
  that does not exist fails it. The module (`src`) is reused by `LLVM2Lean/Tests/IR/CallKept/Layer.lean`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.Tests.IR.CallKept.Owned

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The theorems -/

example {mm mm' : Mem} {c : Nat} {p : Ptr} (h : OwnedLt (globOf mm))
    (hs : mm.stacksave c = .ok (p, mm')) : OwnedLt (globOf mm') :=
  ownedLt_stacksave h hs

example {mm mm' : Mem} {tok : PPtr} (h : OwnedLt (globOf mm))
    (hs : mm.stackrestore tok = .ok mm') : OwnedLt (globOf mm') :=
  ownedLt_stackrestore h hs

example (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnStep cfg m fr) (fun _ s => OwnedLt (globOf s.mem)) :=
  ownedLt_fnStep cfg m fr

example (m : Module) (fr : FnFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnResume m fr r) (fun _ s => OwnedLt (globOf s.mem)) :=
  ownedLt_fnResume m fr r

/-- The frame invariant gives the big step directly. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) :
    KT (fun s => OwnedLt (globOf s.mem)) (Module.call cfg m c)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  (ownedInv cfg m).callBig () c

/-- `OwnedLt` after a call, read off a run. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) {o : Orc} {s s' : St} {l : List Event}
    {r : Ret} (hs : OwnedLt (globOf s.mem))
    (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    OwnedLt (globOf s'.mem) := by
  have := (Module.call_ownedLt (w := inferInstance) cfg m c).run (o := o) hs
  rw [h] at this
  exact this

example (cfg : SemCfg) (m : Module) (ms : MState CallTarget CallFrame Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (runM (sem cfg m) ms)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  runM_ownedLt cfg m ms

example (cfg : SemCfg) (m : Module) (ms : MState CallTarget CallFrame Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (mstep (sem cfg m) ms)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  mstep_ownedLt cfg m ms

/-- Every configuration reached from one in `OwnedLt`. -/
example (cfg : SemCfg) (m : Module) (o : Orc) {x y : MCfg} {t : List Event}
    (h : TStep.Star (toTStep (machineT cfg m o)) x t y) (hx : OwnedLt (globOf x.2.mem)) :
    OwnedLt (globOf y.2.mem) :=
  machine_reach_ownedLt cfg m o h hx

/-- **`freeCopy`'s guard at every call instruction of the reference run**, with no hypothesis on
the module. -/
example (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc) {l : List Event}
    {c : CallTarget} {s : St} (hs : (Exec.callSetup m f args).run o St.init = .ret l (.ok c, s))
    {t : List Event} {fr : FnFrame} {st : List CallFrame} {s₀ s₁ s₂ : St}
    {l₁ l₂ : List Event}
    {tgt : CallTarget} {fr' : FnFrame} {r : Ret}
    (h : TStep.Star (toTStep (machineT cfg m o)) (.call c rootStack, s) t (.exec (.fn fr) st, s₀))
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (tgt, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m tgt).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ :=
  runAt_callInst_freeCopy cfg m f args o hs h h₁ h₂

/-! ## On a run -/

/-- `OwnedLt` as a `Bool`. -/
def ownedLtB (g : Glob) : Bool := g.owned.all (· < g.blocks.size)

theorem ownedLtB_iff (g : Glob) : ownedLtB g = true ↔ OwnedLt g := by
  simp [ownedLtB, OwnedLt]

/-- The module: `@f` passes an `alloca` `byval` to `@g`, which copies it into an `alloca`,
allocates under a `stacksave` token and restores it, then makes a `tail` call to `@leaf`. -/
def src : String := "
%struct.S = type { i32, i32 }

declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)

define i32 @leaf(i32 %x) {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @g(ptr byval(%struct.S) align 4 %s) {
  %b = alloca i32, align 4
  %x = load i32, ptr %s, align 4
  store i32 %x, ptr %b, align 4
  %sp = call ptr @llvm.stacksave.p0()
  %t = alloca i32, align 4
  store i32 1, ptr %t, align 4
  call void @llvm.stackrestore.p0(ptr %sp)
  %v = load i32, ptr %b, align 4
  %r = tail call i32 @leaf(i32 %v)
  ret i32 %r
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

/-- Run `fname` on the executable driver for at most `fuel` steps, checking `ownedLtB` at every
configuration a step starts from (the driver's `tap`) and at the end: the result, the number of
configurations checked, and whether all passed. -/
def checkRun (src fname : String) (fuel : Nat := 1000) :
    Option (Except Outcome Ret × Nat × Bool) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == fname) with
    | none => none
    | some f =>
      let tap : Nat × Bool → MCfg → List Event → Nat × Bool :=
        fun (n, ok) x _ => (n + 1, ok && ownedLtB (globOf x.2.mem))
      match Exec.run {} m (Exec.callSetup m f []) Orc.zero tap fuel (0, true) with
      | (.done _ (r, s), (n, ok)) => some (r, n, ok && ownedLtB (globOf s.mem))
      | _ => none

-- `@f()` returns `8 + 7`, through a run of 26 machine steps, each from a state in `OwnedLt`,
-- and ends in one.
#guard match checkRun src "f" with
  | some (.ok (.ret (.int 32 (.val x))), n, true) => x.toNat == 15 && n == 26
  | _ => false

-- The checker is not vacuous: a frame that owns block 5 of a memory with one block fails it.
#guard
  let mm : Mem := Mem.empty.pushFrame
  let bad : Mem := { mm with frames := mm.frames.map fun fr => { fr with blks := [5] } }
  ownedLtB (globOf Mem.empty) && ownedLtB (globOf mm) && !ownedLtB (globOf bad)

end LLVM2Lean.Tests.IR.CallKept.Owned
