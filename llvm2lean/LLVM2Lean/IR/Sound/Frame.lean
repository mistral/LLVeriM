import LLVM2Lean.IR.Sound.Mem

/-!
# The frame invariant of checker soundness

(docs: reading a module, "The checker is sound"; semantics, "The machine")

The assertions of the `FrameInv` instance for `sem cfg m`, with ghost `g : Nat`, the depth of the
memory's frame stack when the call began:

* `Pre m g c`: `Inv m g` and the arguments fit the callee (`CallTarget.ArgsOk`);
* `Post m g c r`: `Inv m g` (the callee popped exactly its frame) and the result fits the call;
* `FrameOk m g c fr`: a defined function's frame is placed (`FnFrame.Placed`) at depth `g + 1`;
  an environment frame is not the start frame, its declaration exists and its arguments fit it,
  at depth `g`;
* `Susp m g c fr c'`: the pure part of a frame suspended on the call `c'`: `FnFrame.Waiting` with
  `c'`'s function type, or an environment frame as above.

`StepOk` and `ResumeOk` are the postconditions of a frame step and of a resumption.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

/-- The arguments of an environment frame fit its declaration, as `CallTarget.ArgsOk` for a
declaration (the arguments are those of the call that created it). -/
def EnvFrame.ArgsOk (m : Module) (e : EnvFrame) : Prop :=
  ∃ dc, m.decls[e.decl]? = some dc ∧
    Val.haveTys (e.args.take dc.ty.params.length) dc.ty.params = true ∧
    (dc.ty.varargs = true ∨ e.args.length = dc.ty.params.length) ∧
    Val.haveTys e.args e.argTys = true

/-- The pure part of an environment frame's invariant. -/
def EnvOk (m : Module) (c : CallTarget) (e : EnvFrame) : Prop :=
  c.code = .decl e.decl ∧ e.NotStart ∧ EnvFrame.ArgsOk m e

/-- The precondition of a call at ghost depth `g`. -/
def Pre (m : Module) (g : Nat) (c : CallTarget) (s : St) : Prop := Inv m g s ∧ c.ArgsOk m

/-- The postcondition of a call at ghost depth `g`. -/
def Post (m : Module) (g : Nat) (c : CallTarget) (r : Ret) (s : St) : Prop :=
  Inv m g s ∧ c.RetOk m r

/-- The invariant of a running frame of the call `c` at ghost depth `g`. -/
def FrameOk (m : Module) (g : Nat) (c : CallTarget) : CallFrame → St → Prop
  | .fn fr, s => c.code = .fn fr.fn ∧ (∃ fn, m.funcs[fr.fn]? = some fn ∧ fr.Placed fn) ∧
      Inv m (g + 1) s
  | .env e, s => EnvOk m c e ∧ Inv m g s

/-- The pure invariant of a frame of the call `c` suspended on the call `c'`. -/
def Susp (m : Module) (c : CallTarget) : CallFrame → CallTarget → Prop
  | .fn fr, c' => c.code = .fn fr.fn ∧ ∃ fn, m.funcs[fr.fn]? = some fn ∧
      ∃ fty, c'.code.ty? m = some fty ∧ fr.Waiting fn fty
  | .env e, _ => EnvOk m c e

/-- The ghost depth of a callee: one more than its caller's for a defined function's frame (which
pushed a memory frame), the same for an environment frame. -/
def calleeG (g : Nat) : CallFrame → Nat
  | .fn _ => g + 1
  | .env _ => g

/-- The postcondition of a frame step of the call `c` at ghost depth `g`. -/
def StepOk (m : Module) (g : Nat) (c : CallTarget) : StepRes → St → Prop
  | .inl fr, s => FrameOk m g c fr s
  | .inr (.inl r), s => Post m g c r s
  | .inr (.inr (c', fr)), s => Susp m c fr c' ∧ Pre m (calleeG g fr) c' s

/-- The postcondition of a resumption of a frame of the call `c` at ghost depth `g`. -/
def ResumeOk (m : Module) (g : Nat) (c : CallTarget) : CallFrame ⊕ Ret → St → Prop
  | .inl fr, s => FrameOk m g c fr s
  | .inr r, s => Post m g c r s

@[simp] theorem stepOk_inl {m : Module} {g : Nat} {c : CallTarget} {fr : CallFrame} {s : St} :
    StepOk m g c (.inl fr) s = FrameOk m g c fr s := rfl
@[simp] theorem stepOk_ret {m : Module} {g : Nat} {c : CallTarget} {r : Ret} {s : St} :
    StepOk m g c (.inr (.inl r)) s = Post m g c r s := rfl
@[simp] theorem stepOk_call {m : Module} {g : Nat} {c c' : CallTarget} {fr : CallFrame} {s : St} :
    StepOk m g c (.inr (.inr (c', fr))) s = (Susp m c fr c' ∧ Pre m (calleeG g fr) c' s) := rfl
@[simp] theorem resumeOk_inl {m : Module} {g : Nat} {c : CallTarget} {fr : CallFrame} {s : St} :
    ResumeOk m g c (.inl fr) s = FrameOk m g c fr s := rfl
@[simp] theorem resumeOk_inr {m : Module} {g : Nat} {c : CallTarget} {r : Ret} {s : St} :
    ResumeOk m g c (.inr r) s = Post m g c r s := rfl

end LLVM2Lean.IR.Sound
