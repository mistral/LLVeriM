import LLVM2Lean.IR.Sound.Logic
import LLVM2Lean.IR.Syntax.Sound

/-!
# The invariant of checker soundness (docs: reading a module, "The checker is sound")

What a run of a checked module keeps true, so that no dynamic check of the semantics fails with
`illFormed`:

* **the state** (`St.Ok`): the address table has one entry per global, function, declaration and
  block address of the module (constants read it); the active functions are functions of the
  module (`enterActive` looks them up); the registered exit handlers are pointers with a pointer
  argument (`exitStep` calls them as `void (ptr)`). With the depth of the memory's frame stack
  this is `Inv m n` (`alloca`, `stacksave`, `ret` need a frame);
* **calls** (`CallTarget.ArgsOk`): the callee exists and the arguments have its parameter types;
  **results** (`CallTarget.RetOk`): a returned value has the callee's return type, an unwinding
  payload is a `{ ptr, i32 }`;
* **frames** (`FnFrame.Placed`): the block exists, `pc` is in range, and the environment is typed
  by the block's context at `pc` (`Block.ctx`, `IR.Syntax.Sound`); a frame suspended in a call
  (`FnFrame.Waiting`) sits at that call, whose return type is its callee's.

The step lemmas also read three properties of the module's attributes and indices, which follow
from `Module.wf` (`Sound/Gaps.lean`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## The state -/

/-- The parts of the state the semantics' `illFormed` checks read, for module `m`. -/
structure St.Ok (m : Module) (s : St) : Prop where
  globals : s.addrs.globals.size = m.globals.size
  funcs : s.addrs.funcs.size = m.funcs.size
  decls : s.addrs.decls.size = m.decls.size
  /-- Every block that a `blockaddress` may name has an address. -/
  blocks : ∀ f fn l, m.funcs[f]? = some fn → l < fn.addrCount →
    ((s.addrs.blocks.find? (·.1 == (f, l))).map (·.2)).isSome = true
  /-- The active functions are functions of the module. -/
  active : ∀ f ∈ s.active, f < m.funcs.size
  /-- The exit handlers are a pointer and a pointer argument. -/
  handlers : ∀ h ∈ s.atexit.handlers, (∃ p, h.1 = .ptr p) ∧ h.2.hasTy .ptr = true

/-- **The state invariant at frame depth `n`**: `St.Ok`, and the memory has `n` frames. -/
def Inv (m : Module) (n : Nat) (s : St) : Prop := St.Ok m s ∧ s.mem.frames.length = n

namespace St.Ok
variable {m : Module} {s : St}

theorem setMem (h : St.Ok m s) (mm : Mem) : St.Ok m (s.setMem mm) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem setTicks (h : St.Ok m s) (t : Ticks) : St.Ok m (s.setTicks t) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem setActs (h : St.Ok m s) (a : List Act) : St.Ok m (s.setActs a) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem setEh (h : St.Ok m s) (e : List Ptr) : St.Ok m (s.setEh e) :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem bump (h : St.Ok m s) (k : ChoiceKind) : St.Ok m (HasTicks.bump s k) := h.setTicks _

end St.Ok

namespace Inv
variable {m : Module} {n : Nat} {s : St}

theorem ok (h : Inv m n s) : St.Ok m s := h.1
theorem frames (h : Inv m n s) : s.mem.frames.length = n := h.2

theorem bump (h : Inv m n s) (k : ChoiceKind) : Inv m n (HasTicks.bump s k) :=
  ⟨h.1.bump k, h.2⟩
theorem setActs (h : Inv m n s) (a : List Act) : Inv m n (s.setActs a) := ⟨h.1.setActs a, h.2⟩
theorem setEh (h : Inv m n s) (e : List Ptr) : Inv m n (s.setEh e) := ⟨h.1.setEh e, h.2⟩
theorem setMem (h : Inv m n s) {mm : Mem} (hf : mm.frames.length = n) : Inv m n (s.setMem mm) :=
  ⟨h.1.setMem mm, hf⟩
/-- Recording the pointers the environment holds (`StG.noteHeld`) keeps the invariant. -/
theorem noteHeld (h : Inv m n s) (rd : BlockId → Option BlockMeta) (qs : List Ptr) :
    Inv m n (s.noteHeld rd qs) :=
  ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2⟩
/-- `ptrtoint`'s exposure (`StG.expose`) keeps the invariant. -/
theorem expose (h : Inv m n s) (q : Ptr) : Inv m n (s.expose q) :=
  (h.noteHeld s.mem.meta? [q]).setMem (mm := s.mem.escape q.blk) h.frames

end Inv

/-! ## Calls and results -/

/-- The function type of the code a call enters, `none` if the module has no such code or it is
a block address. -/
def _root_.LLVM2Lean.IR.Code.ty? (m : Module) : Code → Option FnTy
  | .fn f => (m.funcs[f]?).map (·.ty)
  | .decl d => (m.decls[d]?).map (·.ty)
  | .block .. => none

/-- **The arguments of a call fit its callee**: a defined function's parameter
types exactly; for a declaration, its parameters then any extra arguments of a variadic one, and
the call site's argument types (`EnvFrame.argTys`) are those of the arguments. A block address is
not callable (`init` is UB), so it constrains nothing. -/
def _root_.LLVM2Lean.IR.CallTarget.ArgsOk (m : Module) (c : CallTarget) : Prop :=
  match c.code with
  | .fn f => ∃ fn, m.funcs[f]? = some fn ∧
      Val.haveTys (c.args.take fn.ty.params.length) fn.ty.params = true ∧
      (fn.ty.varargs = true ∨ c.args.length = fn.ty.params.length)
  | .decl d => ∃ dc, m.decls[d]? = some dc ∧
      Val.haveTys (c.args.take dc.ty.params.length) dc.ty.params = true ∧
      (dc.ty.varargs = true ∨ c.args.length = dc.ty.params.length) ∧
      Val.haveTys c.args c.argTys = true
  | .block .. => True

/-- **A result fits its call**: a returned value has the callee's return type (`unit` for
`void`); an unwinding payload is a landing-pad payload `{ ptr, i32 }`. -/
def _root_.LLVM2Lean.IR.CallTarget.RetOk (m : Module) (c : CallTarget) : Ret → Prop
  | .ret v => ∀ t, c.code.ty? m = some t → v.hasTy t.ret = true
  | .unwind e => e.hasTy Ty.lpad = true

/-! ## Frames -/

/-- `dereferenceable(n)`/`dereferenceable_or_null(n)` with `n ≠ 0`, and `sret(T)`/`byval(T)`
(which imply dereferenceable bytes, `ParamAttrs.derefBytes`), only on a pointer (LLVM's verifier
rejects them elsewhere; `checkDeref` is `illFormed` on a non-pointer, and copies a `byval` argument
whatever its size). -/
def _root_.LLVM2Lean.IR.ParamAttrs.derefOnPtr (a : ParamAttrs) (t : Ty) : Bool :=
  (a.derefBytes == 0 && a.derefOrNull == 0 && a.byval.isNone) || t == .ptr


/-- **A running frame is placed** in function `fn`: its block exists, `pc` is at an instruction
or at the terminator, and its environment is typed by the block's context at `pc`. -/
def _root_.LLVM2Lean.IR.FnFrame.Placed (fn : Func) (fr : FnFrame) : Prop :=
  ∃ b, fn.blocks[fr.blk]? = some b ∧ fr.pc ≤ b.insts.length ∧
    Env.Typed (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env

/-- **A frame suspended in a call** whose callee has type `fty`: at a `call` instruction, or at an
`invoke` terminator, in the right `RetK`, with the call recorded as `site`, the environment typed
at `pc`, the call's return type `fty`'s (its function type may differ from the callee's, for a K&R
call, `Call.knrOk`), and the callee's return attributes (`calleeRet`) fitting its return type. -/
def _root_.LLVM2Lean.IR.FnFrame.Waiting (fn : Func) (fr : FnFrame) (fty : FnTy) : Prop :=
  ∃ b, fn.blocks[fr.blk]? = some b ∧ fr.site.fty.ret = fty.ret ∧
    fr.calleeRet.derefOnPtr fty.ret = true ∧
    Env.Typed (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env ∧
    ((b.insts[fr.pc]? = some (.call fr.site) ∧ fr.k = .inst) ∨
     (fr.pc = b.insts.length ∧ ∃ normal unwind, b.term = .invoke fr.site normal unwind ∧
        fr.k = .invoke normal unwind))

/-- An environment frame of a call: running, or in exit processing begun by `exit` (`beginExit`).
Neither the start frame (`EnvExit.main`: stepping it is `illFormed`) nor the start frame after the
entry function returned (`EnvExit.ret`) occurs inside a call. -/
def _root_.LLVM2Lean.IR.EnvFrame.NotStart (e : EnvFrame) : Prop :=
  e.exit = none ∨ ∃ c, e.exit = some (.status c)

end LLVM2Lean.IR.Sound
