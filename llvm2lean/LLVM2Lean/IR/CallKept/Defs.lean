import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Sem.Env

/-!
# What a whole call keeps of the memory's global part: the definitions

The rely of the LLVM memory instance, `MemInst.GRel` (`IR/Memory/Model/Instance.lean`), lets the
frames (but an existing block no frame owns stays unowned), `used`, the `hidden` flags and the
alive set move freely: it is what one memory operation keeps. Two guards a caller needs after a
call are not `GRel`-stable: the access guard `AccessOK` (its `hidden = false`) and `alloca`'s guard
`frames ≠ []` (`IR/Memory/Model/Sep.lean`). A whole call gives them back: it pushes a frame
(`initFn`), the callee pops exactly that frame (`popFrame`, which restores `used`), and a `tail`
call's hiding of the caller's stack is undone when the callee returns or unwinds into it
(`hideFrame`, `fnResume`), a `tail` memory intrinsic's once the intrinsic has run (`beginCall`).
This module states that as a relation `CallKept g g'` between the global part at a call's start
and at its end, and the assertions of the proof that every call keeps it
(`LLVM2Lean.IR.CallKept.Main`, by `FrameInvLink`, `FVM/Core/Machine/InvariantLink.lean`).

**`CallKept g g'`**: `GRel g g'`; the frames and `used` are `g`'s; and every block of `g` that is
visible (not hidden) stays visible. Only that direction of `hidden` is kept: the reveal of a `tail`
call (`hideByval fn ρ false`) clears the flag of each `byval` parameter's block whatever it was
before the hide. `Module.call_kept` covers every call target with any arguments, and the frame
assertions do not record what a `byval` parameter slot holds (`initFn` does not check it), so a slot
may point at a block already hidden at the call's start, which a `tail` call in the callee then
hides and reveals: it comes out visible. The visible direction is the one the access guard needs
(`CallKept.accessOK`).

**The activation's frame assertions**, at the snapshot `g` taken when the call started:
* a defined function's running frame (`FnKept`): the memory's frames are `g`'s with one frame on
  top, pushed when `used` was `g.used`, owning only blocks created since `g` (`OneUp`); `GRel g`;
  `g`'s visible blocks visible;
* an environment frame (it pushes no memory frame, `init`): `CallKept g` itself;
* a defined function's frame suspended on a call (`SuspKept`, the link to the callee's snapshot
  `g'`): as `FnKept` at `g'`, except that a `tail` call has hidden the frame's `byval` parameter
  blocks (`tailHidden`; its own frame's blocks are not `g`'s);
* an environment frame suspended on a callback: `CallKept g g'`.

No `Mem.Wf` is assumed: every fact is about which `Mem` function wrote which field.
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR

/-- Block `b` exists in `g` and is not hidden by a `tail` call or around a `tail` memory
intrinsic. -/
def Glob.Visible (g : Glob) (b : BlockId) : Prop :=
  ∃ k, g.blocks[b]? = some k ∧ k.hidden = false

/-- **What a whole call keeps of the global part**, from the state `g` at its start to the state
`g'` when it returns or unwinds to its caller (module docstring). -/
structure CallKept (g g' : Glob) : Prop where
  /-- The rely of one operation: count, static fields, `escaped`, `peak`, unowned blocks. -/
  grel : MemInst.GRel g g'
  /-- The callee popped exactly the frame it pushed. -/
  frames : g'.frames = g.frames
  /-- `popFrame` restored the stack bytes charged. -/
  used : g'.used = g.used
  /-- A visible block of `g` is visible. -/
  visible : ∀ b, g.Visible b → g'.Visible b

namespace CallKept

theorem refl (g : Glob) : CallKept g g :=
  ⟨GRel.refl g, rfl, rfl, fun _ h => h⟩

theorem trans {g₁ g₂ g₃ : Glob} (h₁ : CallKept g₁ g₂) (h₂ : CallKept g₂ g₃) : CallKept g₁ g₃ :=
  ⟨h₁.grel.trans h₂.grel, h₂.frames.trans h₁.frames, h₂.used.trans h₁.used,
    fun b h => h₂.visible b (h₁.visible b h)⟩

/-- The owned blocks are the same: the frames are. -/
theorem owned_eq {g g' : Glob} (h : CallKept g g') : g'.owned = g.owned := by
  simp only [Glob.owned, h.frames]

/-- **`alloca`'s guard is `CallKept`-stable.** -/
theorem frames_ne_nil {g g' : Glob} (h : CallKept g g') (hf : g.frames ≠ []) : g'.frames ≠ [] :=
  h.frames ▸ hf

/-- **The access guard is `CallKept`-stable**: the static fields by `GRel`, `hidden = false` by
the visible clause. -/
theorem accessOK {g g' : Glob} (h : CallKept g g') {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (hA : AccessOK g q n a acc) : AccessOK g' q n a acc := by
  obtain ⟨h0, k, hk, hh, hro, hsz, hal, hoff⟩ := hA
  obtain ⟨k', hk', hs, -⟩ := h.grel.static _ k hk
  obtain ⟨k'', hk'', hh''⟩ := h.visible q.blk ⟨k, hk, hh⟩
  have hkk : k'' = k' := Option.some.inj (hk''.symm.trans hk')
  subst hkk
  have hsize : k''.size = k.size := congrArg Fixed.size hs
  have halign : k''.align = k.align := congrArg Fixed.align hs
  have hkind : k''.kind = k.kind := congrArg Fixed.kind hs
  refine ⟨h0, k'', hk', hh'', fun hw => ?_, hsize ▸ hsz, halign ▸ hal, hoff⟩
  simp only [BlockMeta.readOnly, hkind]; exact hro hw

end CallKept

/-- **`CallKept` with `n` more stack bytes in use**: from the state `g` at a call's start to the
state `g'` after its arguments, whose `byval` copies are charged `n` bytes (`chargeCopies`) until
the call ends (`releaseCopies`). -/
structure CallKeptBy (n : Nat) (g g' : Glob) : Prop where
  /-- The rely of one operation. -/
  grel : MemInst.GRel g g'
  /-- The frames are the caller's. -/
  frames : g'.frames = g.frames
  /-- The copies' charge is in use. -/
  used : g'.used = g.used + n
  /-- A visible block of `g` is visible. -/
  visible : ∀ b, g.Visible b → g'.Visible b

namespace CallKeptBy

theorem of_callKept {g g' : Glob} (h : CallKept g g') : CallKeptBy 0 g g' :=
  ⟨h.grel, h.frames, by rw [Nat.add_zero]; exact h.used, h.visible⟩

/-- `CallKept` extends it. -/
theorem callKept {n : Nat} {g g₁ g₂ : Glob} (h : CallKeptBy n g g₁) (h₂ : CallKept g₁ g₂) :
    CallKeptBy n g g₂ :=
  ⟨h.grel.trans h₂.grel, h₂.frames.trans h.frames, h₂.used.trans h.used,
    fun b hb => h₂.visible b (h.visible b hb)⟩

end CallKeptBy

end LLVM2Lean.IR.MemInst

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

/-! ## The blocks a `tail` call hides -/

/-- The blocks of the `byval` parameters of `fn` in the scope `ρ` (parameter `i` at level `i`):
what `hideByval fn ρ` hides and reveals (`IR/Sem/Step.lean`). -/
def byvalBlks (fn : Func) (ρ : Env) : List BlockId :=
  (fn.paramAttrs.zip (List.range fn.paramAttrs.length)).filterMap fun (a, i) =>
    if a.byval.isSome then
      match ρ[i]? with
      | some (.ptr (.val p)) => some p.blk
      | _ => none
    else none

/-- The blocks of `g` a frame of module `m` suspended in a `tail` call has hidden besides its own
frame's: its `byval` parameters' (`hideFrame`, `fnResume`). -/
def tailHidden (m : Module) (fr : FnFrame) : List BlockId :=
  match m.funcs[fr.fn]? with
  | some fn => byvalBlks fn fr.env
  | none => []

/-! ## The frame assertions -/

/-- `g'`'s frames are `g`'s with one frame on top: pushed when `used` was `g.used` (`popFrame`
gives it back), owning only blocks created since `g` (`alloca` and `stacksave` add the new id,
`stackrestore` drops some). -/
def OneUp (g g' : Glob) : Prop :=
  ∃ top : Frame, g'.frames = top :: g.frames ∧ top.usedAt = g.used ∧
    ∀ b ∈ top.blks, g.blocks.size ≤ b

/-- **A defined function's running frame**, of a call that started at `g`, in global part `g'`. -/
def FnKept (g g' : Glob) : Prop :=
  OneUp g g' ∧ MemInst.GRel g g' ∧ ∀ b, g.Visible b → g'.Visible b

/-- **A defined function's frame `fr` of module `m`, suspended on a call** whose callee starts
at `g'`: as `FnKept`, except that a `tail` call has hidden the frame's `byval` parameter blocks,
which `fnResume` reveals. The link of `FrameInvLink`. -/
def SuspKept (m : Module) (g : Glob) (fr : FnFrame) (g' : Glob) : Prop :=
  OneUp g g' ∧ MemInst.GRel g g' ∧
    ∀ b, g.Visible b → g'.Visible b ∨ (fr.tail = true ∧ b ∈ tailHidden m fr)

/-- The precondition of a call: the ghost is the global part at its start. -/
def Pre (g : Glob) (s : St) : Prop := globOf s.mem = g

/-- The postcondition of a call (normal return or unwinding). -/
def Post (g : Glob) (s : St) : Prop := CallKept g (globOf s.mem)

/-- The frame assertion of an activation of a call that started at `g`. -/
def FrameA (g : Glob) : CallFrame → St → Prop
  | .fn _, s => FnKept g (globOf s.mem)
  | .env _, s => CallKept g (globOf s.mem)

/-- The link between the snapshot `g` of a caller and the snapshot `g'` of its callee, which a
suspended frame keeps (pure: `g'` is a value). -/
def Link (m : Module) (g : Glob) : CallFrame → Glob → Prop
  | .fn fr, g' => SuspKept m g fr g'
  | .env _, g' => CallKept g g'

/-- The postcondition of a frame step of an activation that started at `g`: an activation's
frame, its end, or a suspension linked to the current global part (the callee's snapshot). -/
def StepA (m : Module) (g : Glob) : StepRes → St → Prop
  | .inl fr, s => FrameA g fr s
  | .inr (.inl _), s => Post g s
  | .inr (.inr (_, fr)), s => Link m g fr (globOf s.mem)

/-- The postcondition of a resumption of an activation that started at `g`. -/
def ResumeA (g : Glob) : CallFrame ⊕ Ret → St → Prop
  | .inl fr, s => FrameA g fr s
  | .inr _, s => Post g s

@[simp] theorem frameA_fn {g : Glob} {fr : FnFrame} {s : St} :
    FrameA g (.fn fr) s = FnKept g (globOf s.mem) := rfl
@[simp] theorem frameA_env {g : Glob} {e : EnvFrame} {s : St} :
    FrameA g (.env e) s = CallKept g (globOf s.mem) := rfl
@[simp] theorem link_fn {m : Module} {g g' : Glob} {fr : FnFrame} :
    Link m g (.fn fr) g' = SuspKept m g fr g' := rfl
@[simp] theorem link_env {m : Module} {g g' : Glob} {e : EnvFrame} :
    Link m g (.env e) g' = CallKept g g' := rfl
@[simp] theorem stepA_inl {m : Module} {g : Glob} {fr : CallFrame} {s : St} :
    StepA m g (.inl fr) s = FrameA g fr s := rfl
@[simp] theorem stepA_ret {m : Module} {g : Glob} {r : Ret} {s : St} :
    StepA m g (.inr (.inl r)) s = Post g s := rfl
@[simp] theorem stepA_call {m : Module} {g : Glob} {c : CallTarget} {fr : CallFrame} {s : St} :
    StepA m g (.inr (.inr (c, fr))) s = Link m g fr (globOf s.mem) := rfl
@[simp] theorem resumeA_inl {g : Glob} {fr : CallFrame} {s : St} :
    ResumeA g (.inl fr) s = FrameA g fr s := rfl
@[simp] theorem resumeA_inr {g : Glob} {r : Ret} {s : St} :
    ResumeA g (.inr r) s = Post g s := rfl

/-! ## Composition with a callee's `CallKept` -/

theorem OneUp.callKept {g g₁ g₂ : Glob} (h : OneUp g g₁) (h₂ : CallKept g₁ g₂) : OneUp g g₂ := by
  obtain ⟨top, hf, hu, hb⟩ := h
  exact ⟨top, h₂.frames.trans hf, hu, hb⟩

/-- A running frame's assertion survives anything that keeps `CallKept` (a nested call, or a step
that does not touch the frames, `used` or a visible flag). -/
theorem FnKept.callKept {g g₁ g₂ : Glob} (h : FnKept g g₁) (h₂ : CallKept g₁ g₂) : FnKept g g₂ :=
  ⟨h.1.callKept h₂, h.2.1.trans h₂.grel, fun b hb => h₂.visible b (h.2.2 b hb)⟩

theorem SuspKept.callKept {m : Module} {g g₁ g₂ : Glob} {fr : FnFrame} (h : SuspKept m g fr g₁)
    (h₂ : CallKept g₁ g₂) : SuspKept m g fr g₂ :=
  ⟨h.1.callKept h₂, h.2.1.trans h₂.grel, fun b hb => (h.2.2 b hb).imp (h₂.visible b) id⟩

/-- A frame of a call not suspended in a `tail` call: its link is its frame assertion. -/
theorem SuspKept.fnKept {m : Module} {g g' : Glob} {fr : FnFrame} (h : SuspKept m g fr g')
    (ht : fr.tail = false) : FnKept g g' :=
  ⟨h.1, h.2.1, fun b hb => (h.2.2 b hb).resolve_right fun ⟨h', _⟩ => by simp [ht] at h'⟩

/-- Suspending a running frame on a call that hides nothing of `g`: the link holds. -/
theorem FnKept.suspKept {m : Module} {g g' : Glob} (fr : FnFrame) (h : FnKept g g') :
    SuspKept m g fr g' :=
  ⟨h.1, h.2.1, fun b hb => .inl (h.2.2 b hb)⟩

/-- `SuspKept` reads of the suspended frame only its function, its scope and its `tail` flag. -/
theorem SuspKept.of_eq {m : Module} {g g' : Glob} {fr fr' : FnFrame} (h : SuspKept m g fr g')
    (hfn : fr'.fn = fr.fn) (he : fr'.env = fr.env) (ht : fr'.tail = fr.tail) :
    SuspKept m g fr' g' := by
  have hh : tailHidden m fr' = tailHidden m fr := by unfold tailHidden; rw [hfn, he]
  exact ⟨h.1, h.2.1, fun b hb => (h.2.2 b hb).imp id fun ⟨h₁, h₂⟩ => ⟨ht ▸ h₁, hh ▸ h₂⟩⟩

/-! ## `freeCopy`'s guard across a call -/

/-- **`freeCopy`'s guard across a callee's run.** `memWrite_freeCopy_of_grel`
(`IR/Spec/MemModel/Ops.lean`) needs `GRel` from the copy (made by the caller in `beginCall`) to
its free (in `fnResume`); the callee's run in between keeps `CallKept`, hence `GRel`, so the guard
reduces to the caller's own steps on either side of the call. -/
theorem grel_across_call {g₀ g₁ g₂ g₃ : Glob} (h₀ : MemInst.GRel g₀ g₁) (h : CallKept g₁ g₂)
    (h₃ : MemInst.GRel g₂ g₃) : MemInst.GRel g₀ g₃ :=
  (h₀.trans h.grel).trans h₃

end LLVM2Lean.IR.CallKept
