import FVM.Core.Machine.Frame
import FVM.Core.Machine.View

/-!
# A toy CFG language with calls, as a frame semantics

The machine tests' language: functions are lists of blocks; a block is a list of instructions
(register assignment, an observable `tick`, a call) and a terminator (jump, branch on zero,
return). A frame saves `(fn, blk, pc)`: a call suspends the frame at `pc + 1` and the callee's
result is written to the call's destination register on resume
(docs: machine layer, "Three rules for a frame semantics", rule 3).

The language is generic in the monad through `ToyEff` (an abort and an observable `tick`), and is
instantiated at

* `Option` (abort = `none`, tick does nothing);
* `StateT Nat (ExceptT String Option)` (abort = an exception, tick adds to a counter);
* `ReaderT Nat (ExceptT String (LogBase Nat))`, a reader and an exception over the log base, with
  the event log in the state rather than in the trace base (abort = an outcome, tick appends an
  event, kept when a later step aborts).

The instance over the trace base is in `FVM.Tests.Core.Trace.Adequacy`.
-/

open Lean.Order

namespace FVM.Tests.Core.Machine.Toy

open FVM

/-! ## Effects -/

/-- What the toy language needs from its monad: an abort (a missing function or block), and an
observable effect. `fail` must be a left zero of `bind`. -/
class ToyEff (m : Type → Type) [Monad m] where
  fail : ∀ {α : Type}, String → m α
  tick : Nat → m Unit
  fail_bind : ∀ {α β : Type} (w : String) (f : α → m β), fail w >>= f = fail w

instance : ToyEff Option where
  fail _ := none
  tick _ := pure ()
  fail_bind _ _ := rfl

/-- Abort is an exception, `tick v` adds `v` to the counter. -/
abbrev SM := StateT Nat (ExceptT String Option)

instance : ToyEff SM where
  fail w := throw w
  tick v := modify (· + v)
  fail_bind _ _ := rfl

/-- A reader and an exception over the log base: `ReaderT ρ (ExceptT ε (StateT σ Option))` with
the event log as the state `σ`. Abort is an outcome, `tick v` appends `v`. The reader stands for
the oracle and is not read. -/
abbrev LM := ReaderT Nat (ExceptT String (LogBase Nat))

instance : ToyEff LM where
  fail w := throw w
  tick v := modify (· ++ [v])
  fail_bind _ _ := rfl

/-! ## Syntax -/

/-- Register expressions. -/
inductive Expr where
  | const (k : Nat)
  | reg (r : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

/-- Registers. -/
abbrev Regs := Nat → Nat

def Expr.eval (ρ : Regs) : Expr → Nat
  | .const k => k
  | .reg r => ρ r
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

inductive Instr where
  /-- `r_d := e` -/
  | op (d : Nat) (e : Expr)
  /-- An observable effect with the value of register `r`. -/
  | tick (r : Nat)
  /-- `r_d := call f(r_args)` -/
  | call (d f : Nat) (args : List Nat)

inductive Term where
  | br (l : Nat)
  /-- Branch to `t` if register `r` is zero, else to `e`. -/
  | brz (r t e : Nat)
  | ret (r : Nat)

structure Block where
  insts : List Instr
  term : Term

/-- A function: its blocks; the entry is block 0. -/
structure Func where
  blocks : List Block

abbrev Prog := List Func

/-- A call: the callee's number in the program, and the argument values. -/
abbrev Call := Nat × List Nat

def Prog.block (p : Prog) (f b : Nat) : Option Block := p[f]? >>= fun fn => fn.blocks[b]?

/-! ## Frames -/

/-- A frame: its program point (function, block, next instruction), registers, and the destination
of the pending call. -/
structure Frame where
  fn : Nat
  blk : Nat
  pc : Nat
  regs : Regs
  dst : Nat

def Regs.set (ρ : Regs) (r v : Nat) : Regs := fun x => if x = r then v else ρ x

def initRegs (args : List Nat) : Regs := fun r => args.getD r 0

namespace Frame

/-- Move to the next instruction. -/
def next (fr : Frame) : Frame := { fr with pc := fr.pc + 1 }

/-- Write a register. -/
def set (fr : Frame) (r v : Nat) : Frame := { fr with regs := fr.regs.set r v }

/-- Enter block `l` at its first instruction
(docs: machine layer, "Three rules for a frame semantics", rule 3). -/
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

def init (p : Prog) (c : Call) : m Frame :=
  match p[c.1]? with
  | none => ToyEff.fail "no function"
  | some _ => pure ⟨c.1, 0, 0, initRegs c.2, 0⟩

/-- The toy language as a frame semantics. -/
def sem (p : Prog) : FrameSem m Call Frame Nat where
  init := init p
  fstep := fstep p
  resume fr v := pure (.inl (fr.resume v))

@[simp] theorem sem_init (p : Prog) : (sem p : FrameSem m _ _ _).init = init p := rfl
@[simp] theorem sem_fstep (p : Prog) : (sem p : FrameSem m _ _ _).fstep = fstep p := rfl
@[simp] theorem sem_resume (p : Prog) (fr : Frame) (v : Nat) :
    (sem p : FrameSem m _ _ _).resume fr v = pure (.inl (fr.resume v)) := rfl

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

/-! ## Observing runs -/

/-- An `SM` run from counter 0: the result and the final counter, or the abort message. -/
def obsSM (x : SM Nat) : Option (String ⊕ (Nat × Nat)) :=
  (x.run 0).run.map fun | .ok p => .inr p | .error e => .inl e

/-- An `LM` run at reader value 0 from the empty log: the events and the result, or the abort
message; `none` if it diverges. -/
def obsLM (x : LM Nat) : Option (List Nat × (String ⊕ Nat)) :=
  ((x.run 0).run.run []).map fun (r, l) => (l, match r with | .ok v => .inr v | .error e => .inl e)

end FVM.Tests.Core.Machine.Toy
