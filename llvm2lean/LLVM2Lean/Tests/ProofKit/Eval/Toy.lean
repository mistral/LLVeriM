import FVM.Core.Machine.Frame
import FVM.Core.Effects.Monad
import FVM.Core.Effects.Adequacy
import FVM.Core.Effects.Walk

/-!
# FVM's toy frame language over `SemM`, copied for the tests of `LLVM2Lean.ProofKit.Eval.Run`

A copy of the part of FVM's toy CFG language with calls that
`LLVM2Lean/Tests/ProofKit/Eval/Run.lean` uses: a language's tests import no FVM test module (FVM's
layer gate), so the toy is copied here, with the same definitions. It comes from three of FVM's
test modules:

* `fvm/FVM/Tests/Core/Machine/Toy.lean`: the effects the language needs (`ToyEff`), its syntax,
  its frames, its frame semantics (`sem`) and its program (`prog`);
* `fvm/FVM/Tests/Core/Effects/Toy.lean`: the semantic monad `TM := SemM String Unit Nat` and the
  language's effects in it;
* `fvm/FVM/Tests/Core/Effects/Adequacy.lean`: its primitives never diverge
  (`toy_primsNoDivAll`), by one walk of each primitive's body (`semwalk`).

The language: functions are lists of blocks; a block is a list of instructions (register
assignment, an observable `tick`, a call) and a terminator (jump, branch on zero, return). A frame
saves `(fn, blk, pc)`: a call suspends the frame at `pc + 1` and the callee's result is written to
the call's destination register on resume (fvm docs: machine layer, "Three rules for a frame
semantics", rule 3).
-/

namespace ProofKitTests.Eval.Toy

open FVM

/-! ## Effects -/

/-- What the toy language needs from its monad: an abort (a missing function or block), and an
observable effect. `fail` must be a left zero of `bind`. -/
class ToyEff (m : Type → Type) [Monad m] where
  /-- Abort, with a message. -/
  fail : ∀ {α : Type}, String → m α
  /-- The observable effect, with a value. -/
  tick : Nat → m Unit
  /-- `fail` is a left zero of `bind`. -/
  fail_bind : ∀ {α β : Type} (w : String) (f : α → m β), fail w >>= f = fail w

/-! ## Syntax -/

/-- Register expressions. -/
inductive Expr where
  /-- The constant `k`. -/
  | const (k : Nat)
  /-- The value of register `r`. -/
  | reg (r : Nat)
  /-- `a + b`. -/
  | add (a b : Expr)
  /-- `a - b`, truncated at `0`. -/
  | sub (a b : Expr)
  /-- `a * b`. -/
  | mul (a b : Expr)

/-- Registers. -/
abbrev Regs := Nat → Nat

/-- The value of an expression in the registers `ρ`. -/
def Expr.eval (ρ : Regs) : Expr → Nat
  | .const k => k
  | .reg r => ρ r
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Instructions. -/
inductive Instr where
  /-- `r_d := e` -/
  | op (d : Nat) (e : Expr)
  /-- An observable effect with the value of register `r`. -/
  | tick (r : Nat)
  /-- `r_d := call f(r_args)` -/
  | call (d f : Nat) (args : List Nat)

/-- Terminators. -/
inductive Term where
  /-- Jump to block `l`. -/
  | br (l : Nat)
  /-- Branch to `t` if register `r` is zero, else to `e`. -/
  | brz (r t e : Nat)
  /-- Return the value of register `r`. -/
  | ret (r : Nat)

/-- A block: its instructions, then its terminator. -/
structure Block where
  /-- The instructions, in order. -/
  insts : List Instr
  /-- The terminator. -/
  term : Term

/-- A function: its blocks; the entry is block 0. -/
structure Func where
  /-- The blocks; the entry is block 0. -/
  blocks : List Block

/-- A program: its functions, numbered from 0. -/
abbrev Prog := List Func

/-- A call: the callee's number in the program, and the argument values. -/
abbrev Call := Nat × List Nat

/-- Block `b` of function `f`, if both exist. -/
def Prog.block (p : Prog) (f b : Nat) : Option Block := p[f]? >>= fun fn => fn.blocks[b]?

/-! ## Frames -/

/-- A frame: its program point (function, block, next instruction), registers, and the destination
of the pending call. -/
structure Frame where
  /-- The function's number in the program. -/
  fn : Nat
  /-- The block's number in the function. -/
  blk : Nat
  /-- The next instruction's index in the block. -/
  pc : Nat
  /-- The registers. -/
  regs : Regs
  /-- The destination register of the pending call. -/
  dst : Nat

/-- Write `v` to register `r`. -/
def Regs.set (ρ : Regs) (r v : Nat) : Regs := fun x => if x = r then v else ρ x

/-- The registers at a function's entry: argument `i` in register `i`, the others `0`. -/
def initRegs (args : List Nat) : Regs := fun r => args.getD r 0

namespace Frame

/-- Move to the next instruction. -/
def next (fr : Frame) : Frame := { fr with pc := fr.pc + 1 }

/-- Write a register. -/
def set (fr : Frame) (r v : Nat) : Frame := { fr with regs := fr.regs.set r v }

/-- Enter block `l` at its first instruction
(fvm docs: machine layer, "Three rules for a frame semantics", rule 3). -/
def enter (fr : Frame) (l : Nat) : Frame := { fr with blk := l, pc := 0 }

/-- The callee returned `v`: write it to the pending destination. -/
def resume (fr : Frame) (v : Nat) : Frame := fr.set fr.dst v

/-- Suspend at a call to `r_d := …`: the frame resumes at the next instruction. -/
def suspend (fr : Frame) (d : Nat) : Frame := { fr.next with dst := d }

end Frame

/-- The terminator: a jump to a block entry, or a return. Pure. -/
def Term.step (fr : Frame) : Term → Frame ⊕ Nat
  | .br l => .inl (fr.enter l)
  | .brz r t e => .inl (fr.enter (if fr.regs r = 0 then t else e))
  | .ret r => .inr (fr.regs r)

/-! ## The frame semantics -/

section Sem
variable {m : Type → Type} [Monad m] [ToyEff m]

/-- One instruction: continue at `pc + 1`, or suspend at a call. -/
def Instr.step (fr : Frame) : Instr → m (Frame ⊕ (Nat ⊕ (Call × Frame)))
  | .op d e => pure (.inl (fr.set d (e.eval fr.regs)).next)
  | .tick r => do ToyEff.tick (fr.regs r); pure (.inl fr.next)
  | .call d f as => pure (.inr (.inr ((f, as.map fr.regs), fr.suspend d)))

/-- One frame step: the instruction at `pc`, or the block's terminator. Call-free, loop-free. -/
def fstep (p : Prog) (fr : Frame) : m (Frame ⊕ (Nat ⊕ (Call × Frame))) :=
  match p.block fr.fn fr.blk with
  | none => ToyEff.fail "no block"
  | some b =>
    match b.insts[fr.pc]? with
    | some i => i.step fr
    | none => pure (Sum.map id .inl (b.term.step fr))

/-- A call's first frame: the callee's block 0, with the arguments in its registers; an abort if
the callee does not exist. -/
def init (p : Prog) (c : Call) : m Frame :=
  match p[c.1]? with
  | none => ToyEff.fail "no function"
  | some _ => pure ⟨c.1, 0, 0, initRegs c.2, 0⟩

/-- The toy language as a frame semantics. -/
def sem (p : Prog) : FrameSem m Call Frame Nat where
  init := init p
  fstep := fstep p
  resume fr v := pure (.inl (fr.resume v))

end Sem

/-! ## Programs -/

/-- `fact(n) = n = 0 ? 1 : n * fact(n - 1)`, with a `tick` of the result of each recursive call. -/
def fact : Func where
  blocks := [
    ⟨[], .brz 0 1 2⟩,
    ⟨[.op 1 (.const 1)], .ret 1⟩,
    ⟨[.op 1 (.sub (.reg 0) (.const 1)), .call 2 0 [1], .tick 2, .op 3 (.mul (.reg 0) (.reg 2))],
      .ret 3⟩ ]

/-- `fib(n) = n < 2 ? n : fib(n - 1) + fib(n - 2)`: two calls in one block. -/
def fib : Func where
  blocks := [
    ⟨[.op 1 (.sub (.reg 0) (.const 1))], .brz 1 1 2⟩,
    ⟨[], .ret 0⟩,
    ⟨[.op 2 (.sub (.reg 0) (.const 2)), .call 3 1 [1], .call 4 1 [2],
      .op 5 (.add (.reg 3) (.reg 4))], .ret 5⟩ ]

/-- `sum(n) = 0 + 1 + … + n` by a loop (no call): `acc := 0; while n ≠ 0 { acc += n; n-- }`. -/
def sumLoop : Func where
  blocks := [
    ⟨[.op 1 (.const 0)], .br 1⟩,
    ⟨[], .brz 0 3 2⟩,
    ⟨[.op 1 (.add (.reg 1) (.reg 0)), .op 0 (.sub (.reg 0) (.const 1))], .br 1⟩,
    ⟨[], .ret 1⟩ ]

/-- `main(n) = fact(n) + fib(n) + sum(n)`, ticking each result. -/
def main : Func where
  blocks := [
    ⟨[.call 1 0 [0], .tick 1, .call 2 1 [0], .tick 2, .call 3 2 [0], .tick 3,
      .op 4 (.add (.reg 1) (.add (.reg 2) (.reg 3)))], .ret 4⟩ ]

/-- `spin() = spin()` through a jump: a silent infinite loop. -/
def spin : Func where
  blocks := [⟨[], .br 0⟩]

/-- `bad()` jumps to a block that does not exist. -/
def bad : Func where
  blocks := [⟨[], .br 7⟩]

/-- `twice(n) = fact(1) + fact(n)`, ticking each result: a shallow call, then a deep one. -/
def twice : Func where
  blocks := [
    ⟨[.op 1 (.const 1), .call 2 0 [1], .tick 2, .call 3 0 [0], .tick 3,
      .op 4 (.add (.reg 2) (.reg 3))], .ret 4⟩ ]

/-- Functions 0–6: `fact`, `fib`, `sumLoop`, `main`, `spin`, `bad`, `twice`. -/
def prog : Prog := [fact, fib, sumLoop, main, spin, bad, twice]

/-! ## Over the semantic monad `SemM` -/

/-- The semantic monad over the trace base: abort is an outcome, `tick v` emits `v`. -/
abbrev TM := SemM String Unit Nat

/-- The toy's effects in `TM`: abort throws the message, `tick v` emits `v`. -/
instance : ToyEff TM where
  fail w := throw w
  tick v := SemM.emit v
  fail_bind _ _ := rfl

/-! ## The toy's primitives never diverge, by the walk -/

section Adequacy

open FVM.SemM

/-- The toy's abort is an outcome: a leaf of the walk. -/
@[semwalk] theorem noDiv_fail {α : Type} (w : String) (o : Orc) : (ToyEff.fail w : TM α).NoDiv o :=
  SemM.noDiv_throw w o

/-- The toy's tick emits an event: a leaf of the walk. -/
@[semwalk] theorem noDiv_tick (v : Nat) (o : Orc) : (ToyEff.tick v : TM Unit).NoDiv o :=
  SemM.noDiv_emit v o

/-- An instruction's step, by the walk of its body; registered, it ends the walk of `fstep`. -/
@[semwalk] theorem noDiv_instrStep (fr : Frame) (i : Instr) (o : Orc) :
    (i.step fr : TM _).NoDiv o := by
  unfold Instr.step; semwalk

/-- A frame step of `prog`, by the walk of its body. -/
theorem noDiv_fstep (fr : Frame) (o : Orc) : (fstep prog fr : TM _).NoDiv o := by
  unfold fstep; semwalk

/-- A call's first frame in `prog`, by the walk of its body. -/
theorem noDiv_init (c : Call) (o : Orc) : (init prog c : TM _).NoDiv o := by
  unfold init; semwalk

/-- **The toy's primitives never diverge**, at every oracle: the part of rule 2 that adequacy
uses. -/
theorem toy_primsNoDivAll : (sem prog : FrameSem TM _ _ _).PrimsNoDivAll where
  init c o := noDiv_init c o
  fstep fr o := noDiv_fstep fr o
  resume _ _ o := SemM.noDiv_pure _ o

end Adequacy

end ProofKitTests.Eval.Toy
