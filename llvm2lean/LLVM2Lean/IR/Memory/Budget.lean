import LLVM2Lean.IR.Memory.Wf
import LLVM2Lean.IR.Memory.Split
import LLVM2Lean.IR.Value.Float.Cfg
import LLVM2Lean.IR.Memory.OsSource

/-!
# Stack budget (docs: memory, "The stack budget")

LangRef's only explicit stack UB is an `alloca` with insufficient stack (`LangRef c46feed:12321-12322`);
a call's stack cost is decided by the backend and is invisible in IR. So the stack is a
*configuration*: `SemCfg` gives an optional budget and a cost model, an `alloca`, a frame push
and a call's `byval` copies charge their cost (`Mem.charge`, `Stack.charge` on the stack alone),
exceeding the budget raises `Outcome.stackOverflow`, and
`budget = none` is the unbounded default (theorems hold "assuming enough stack", `oom ↦ True`).
`Mem.used` counts the bytes charged and `Mem.peak` is their high-water mark (Quantitative
CompCert's weight); `popFrame`, `stackrestore` and `Mem.uncharge` (a call's copies, given back
when the call ends) give bytes back.

**Budget equivalence**, for any memory program (`MProg`, the memory operations of `MOp` sequenced
with data dependencies: loads, stores, allocas, frames, lifetime markers, `malloc`/`free` and the
bulk operations; `calloc`, `realloc`, module initialisation, escapes and the environment's writes
are not `MOp`s):

* `budget_sound`: a budgeted run that does not end in `stackOverflow` is the unbounded run. The
  side condition is needed: a failed charge does not raise the peak (a run with budget 34 can
  fail at peak 30).
* `budget_complete`: an unbounded run that succeeds with peak `≤ b` is the budgeted run.
* `unbounded_no_overflow`: the unbounded semantics never overflows.

The proofs go through two relations closed under `bind` (`Agree`, `Complete`); the machine-level
version (`IR/Progress/Budget.lean`; docs: termination and progress, "Stack budgets") reuses the
memory-level laws.
-/

namespace LLVM2Lean.IR
open FVM

/-- Where stack costs come from (docs: memory, "The stack budget"). At IR level only allocas and
`byval` copies cost (`FrameCost.ir`; a copy is charged as a static `alloca`, `byvalBytes`); a
backend bound plugs in `.su` frame sizes (`FrameCost.x86`). Functions are named by index. -/
structure FrameCost where
  /-- Per-function static frame size. -/
  sf : Nat → Nat
  /-- Return-address bytes pushed by a call. -/
  ra : Nat
  /-- Pushed arguments, realignment, red zone. -/
  extra : Nat → Nat
  /-- Whether static allocas are charged (false when `sf` already contains them). -/
  chargeStaticAlloca : Bool
  /-- Bytes charged for a dynamic alloca of `n` bytes. -/
  dynRound : Nat → Nat

/-- IR-level costs: allocas (and `byval` copies, charged as static allocas) only, frames free. -/
def FrameCost.ir : FrameCost := ⟨fun _ => 0, 0, fun _ => 0, true, id⟩

/-- x86-64 backend costs: `.su` frame sizes plus the 8-byte return address; dynamic allocas
rounded to 16 bytes. -/
def FrameCost.x86 (su extra : Nat → Nat) : FrameCost :=
  ⟨su, 8, extra, false, fun n => (n + 15) / 16 * 16⟩

/-- Bytes charged when pushing function `f`'s frame. -/
def FrameCost.push (c : FrameCost) (f : Nat) : Nat := c.sf f + c.ra + c.extra f

/-- Bytes charged by an alloca of `n` bytes (`static`: in the entry block with a constant
count). -/
def FrameCost.alloca (c : FrameCost) (static : Bool) (n : Nat) : Nat :=
  if static then (if c.chargeStaticAlloca then n else 0) else c.dynRound n

/-- The configuration of the semantics: a parameter, not state. `budget` and `cost` are the stack
budget and its cost model (docs: memory, "The stack budget"); `heapLimit` and `bulkLimit` are
interpreter-only limits, `none` by default, that only remove behaviours. -/
structure SemCfg where
  budget : Option Nat := none
  cost : FrameCost := FrameCost.ir
  /-- Interpreter-only cap on the live heap, in bytes; `none` by default. An
  allocation that would take the live heap above it fails: `malloc`/`calloc`/`realloc` return
  null, `operator new` is `unsupported` (its failure, `std::bad_alloc`, is not modelled). Every
  allocation may fail anyway (an internal choice, docs: library functions, "Allocations that may
  fail"), so the cap selects one behaviour of the reference semantics, the one llubi's `--max-mem`
  selects, and adds none. -/
  heapLimit : Option Nat := none
  /-- Interpreter-only cap, in bytes, on a single step whose work is linear in a size the program
  supplies: libc `calloc`/`realloc`/`memcpy`/`memmove`/`memset`, the `llvm.memcpy`/`memmove`/
  `memset` intrinsics, and a `printf` field width or precision; `none` by default.
  A step over it is `unsupported`, which claims no behaviour, so the cap only removes behaviours.
  It exists because those steps write every byte eagerly (`calloc(1, 2^40)`). -/
  bulkLimit : Option Nat := none
  /-- The exact `noalias` check on parameters: on
  by default, the configuration of the safety claims `SafeCall` and `SafeCallStrip` (`SemCfg.exact`
  names it; docs: attributes and operand bundles, "noalias"); off in `SemCfg.relaxed`, where
  `noalias` stays an assumption on the caller. -/
  noaliasExact : Bool := true
  /-- The floating-point configuration (`FpCfg`). -/
  fp : FpCfg := {}
  /-- **The opt-in target fact `ctype-signed-char`** (docs: library functions, "Character
  classes"): off by default, where a `<ctype.h>` function's argument must be an `unsigned char`
  value or `EOF`, as C17 7.4p1 requires ("In all cases the argument is an `int`, the value of which
  shall be representable as an `unsigned char` or shall equal the value of the macro `EOF`. If the
  argument has any other value, the behavior is undefined"), and the start link's ctype tables
  hold the indices `[-1, 255]`. On, glibc's extent `[-128, 255]`: a `signed char` value is defined
  too, and the tables hold 384 entries (`IR/Sem/Libc/Ctype.lean`). The first target fact that
  changes the semantics, in one direction: a call or a table read it defines is UB without it
  (`isalpha(-2)`), and none it leaves out. -/
  ctypeSignedChar : Bool := false
  /-- **The start's answers, when the run is configured** (the interpreter's `--os-config`):
  `none` by default, where the first OS entry draws them from the environment oracle; otherwise
  the numbers that entry would have drawn, so that the start is one the reference run draws
  (`Sys.startOf`, `Sys.ensureStarted`). -/
  osStart : Option (List Nat) := none
  /-- **Where the OS entries' answers come from** (the interpreter's `--os-replay` and `--stdin`):
  the environment oracle by default; otherwise a file answers, and each answer is drawn from the
  numbers that draw it at the reference run (`Sys.src`, `Sys.answerOf_encode`). -/
  osSource : OsSource := .oracle

/-- **The relaxed configuration**: the default one with the exact `noalias` check off, where
`noalias` stays a caller assumption (docs: attributes and operand bundles, "noalias as a caller
assumption"). The configuration of the named relaxation `SafeCallRelaxed` and of the interpreter's
`--relaxed` run. -/
abbrev SemCfg.relaxed : SemCfg := { noaliasExact := false }

/-- Charge `n` bytes to a thread's stack, or overflow the budget (`Mem.charge` on the stack alone:
`Mem.charge_stack`). -/
def Stack.charge (B : Option Nat) (n : Nat) (k : Stack) : Except Outcome Stack :=
  if B.all (fun b => k.used + n ≤ b) then
    .ok { k with used := k.used + n, peak := max k.peak (k.used + n) }
  else .error .stackOverflow

/-- Give back `n` bytes charged to a thread's stack (`Stack.charge`); the peak stays. -/
def Stack.uncharge (n : Nat) (k : Stack) : Except Outcome Stack :=
  .ok { k with used := k.used - n }

namespace Mem

/-- Charge `n` stack bytes, or overflow the budget. -/
def charge (B : Option Nat) (n : Nat) (m : Mem) : Except Outcome Mem :=
  if B.all (fun b => m.used + n ≤ b) then
    .ok { m with used := m.used + n, peak := max m.peak (m.used + n) }
  else .error .stackOverflow

/-- The charge reads and writes the stack alone (`Stack.charge`). -/
theorem charge_stack (B : Option Nat) (n : Nat) (m : Mem) :
    m.charge B n = (m.stack.charge B n).map m.heap.toMem := by
  unfold charge Stack.charge
  split <;> split <;>
    first | rfl | (rename_i h1 h2; exact absurd h1 h2) | (rename_i h1 h2; exact absurd h2 h1)

/-- Give back `n` stack bytes charged (`charge`); the peak stays. -/
def uncharge (n : Nat) (m : Mem) : Except Outcome Mem := .ok { m with used := m.used - n }

/-- Giving bytes back reads and writes the stack alone (`Stack.uncharge`). -/
theorem uncharge_stack (n : Nat) (m : Mem) :
    m.uncharge n = (m.stack.uncharge n).map m.heap.toMem := rfl

/-- `alloca` with its stack charge: the charge first, then the placement (`Mem.alloca`), so an
`alloca` over the budget overflows whatever the placement would give, an `alloca` that no address
below the target's bound holds included. `allocaStep` (`Sem/Step.lean`) checks the size against
`Mem.maxAlloc` before the charge, so an `alloca` of `2^63` bytes or more is UB under every budget,
and runs the charge and the placement as two steps, so that a failed placement ends in the charged
state. -/
def allocaB (cfg : SemCfg) (m : Mem) (static : Bool) (size align : Nat) (startsDead : Bool)
    (c : Nat) : Except Outcome (Ptr × Mem) := do
  let m ← m.charge cfg.budget (cfg.cost.alloca static size)
  m.alloca size align startsDead c

/-- Enter function `f`: push its frame and charge its cost. `popFrame` gives the cost back. -/
def pushFrameB (cfg : SemCfg) (m : Mem) (f : Nat) : Except Outcome Mem :=
  m.pushFrame.charge cfg.budget (cfg.cost.push f)

end Mem

/-! ## Memory programs -/

/-- One memory operation, with its result type. -/
inductive MOp : Type → Type where
  | load (t : Ty) (p : PPtr) (a : Nat) : MOp Val
  | store (t : Ty) (p : PPtr) (v : Val) (a : Nat) : MOp Unit
  | alloca (static : Bool) (size align : Nat) (startsDead : Bool) (c : Nat) : MOp Ptr
  | pushFrame (f : Nat) : MOp Unit
  | popFrame : MOp Unit
  | setHidden (h : Bool) : MOp Unit
  | stacksave (c : Nat) : MOp Ptr
  | stackrestore (tok : PPtr) : MOp Unit
  | lifetime (start : Bool) (p : PPtr) : MOp Unit
  | malloc (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) : MOp Ptr
  | free (fam : Fam) (p : PPtr) : MOp Unit
  | memcpy (dst src : PPtr) (len : Nat) : MOp Unit
  | memmove (dst src : PPtr) (len : Nat) : MOp Unit
  | memset (dst : PPtr) (v : PVal 8) (len : Nat) : MOp Unit

/-- Memory programs: operations sequenced with data dependencies (a free monad over `MOp`). -/
inductive MProg (α : Type) : Type 1 where
  | ret (a : α)
  | step {β : Type} (op : MOp β) (k : β → MProg α)

/-- A state-passing computation over memory. -/
abbrev MemM := StateT Mem (Except Outcome)

/-- Lift an operation of `Memory.Mem` into `MemM`. -/
def MemM.lift {β : Type} (f : Mem → Except Outcome (β × Mem)) : MemM β := f

/-- The meaning of one operation under a configuration. -/
def MOp.run (cfg : SemCfg) : {β : Type} → MOp β → MemM β
  | _, .load t p a => fun m => (m.load t p a).map (·, m)
  | _, .store t p v a => fun m => (m.store t p v a).map ((), ·)
  | _, .alloca s n a d c => fun m => m.allocaB cfg s n a d c
  | _, .pushFrame f => fun m => (m.pushFrameB cfg f).map ((), ·)
  | _, .popFrame => fun m => m.popFrame.map ((), ·)
  | _, .setHidden h => fun m => .ok ((), m.setFrameHidden h)
  | _, .stacksave c => fun m => m.stacksave c
  | _, .stackrestore tok => fun m => (m.stackrestore tok).map ((), ·)
  | _, .lifetime s p => fun m => (m.lifetime s p).map ((), ·)
  | _, .malloc fam n a s c => fun m => m.malloc fam n a s c
  | _, .free fam p => fun m => (m.free fam p).map ((), ·)
  | _, .memcpy d s n => fun m => (m.memcpy d s n).map ((), ·)
  | _, .memmove d s n => fun m => (m.memmove d s n).map ((), ·)
  | _, .memset d v n => fun m => (m.memset d v n).map ((), ·)

/-- The meaning of a memory program under a configuration. -/
def MProg.run (cfg : SemCfg) {α : Type} : MProg α → MemM α
  | .ret a => pure a
  | .step op k => fun m =>
    match op.run cfg m with
    | .ok (b, m') => (k b).run cfg m'
    | .error e => .error e

/-! ## The two relations -/

namespace Budget

/-- `x` (budgeted) agrees with `x'` (unbounded) except where `x` overflows. -/
def Agree {α : Type} (x x' : MemM α) : Prop :=
  ∀ m r, x m = r → r ≠ .error .stackOverflow → x' m = r

/-- An unbounded success with peak within `b` is a budgeted success, and the peak never drops. -/
def Complete {α : Type} (b : Nat) (x x' : MemM α) : Prop :=
  ∀ m y, x' m = .ok y → m.peak ≤ y.2.peak ∧ (y.2.peak ≤ b → x m = .ok y)

/-- Computations that never lower the peak. -/
def PeakMono {α : Type} (x : MemM α) : Prop := ∀ m y, x m = .ok y → m.peak ≤ y.2.peak

theorem Agree.refl {α : Type} (x : MemM α) : Agree x x := fun _ _ h _ => h

theorem Complete.refl {α : Type} (b : Nat) {x : MemM α} (h : PeakMono x) : Complete b x x :=
  fun m y hy => ⟨h m y hy, fun _ => hy⟩

/-- The `bind` of `MemM`, unfolded. -/
theorem run_bind {α β : Type} (x : MemM β) (f : β → MemM α) (m : Mem) :
    (x >>= f) m = match x m with
      | .ok (b, m') => f b m'
      | .error e => .error e := by
  show (StateT.bind x f) m = _
  simp only [StateT.bind, bind, Except.bind]
  cases x m <;> rfl

theorem Agree.bind {α β : Type} {x x' : MemM β} {f f' : β → MemM α} (hx : Agree x x')
    (hf : ∀ b, Agree (f b) (f' b)) : Agree (x >>= f) (x' >>= f') := by
  intro m r h hr
  rw [run_bind] at h ⊢
  cases hxm : x m with
  | error e =>
    rw [hxm] at h; simp only at h; subst h
    rw [hx m _ hxm (fun he => hr (by cases he; rfl))]
  | ok p =>
    obtain ⟨b, m'⟩ := p
    rw [hxm] at h
    rw [hx m _ hxm (by simp)]
    exact hf b m' r h hr

theorem Complete.bind {α β : Type} {b : Nat} {x x' : MemM β} {f f' : β → MemM α}
    (hx : Complete b x x') (hf : ∀ c, Complete b (f c) (f' c)) : Complete b (x >>= f) (x' >>= f') := by
  intro m y h
  rw [run_bind] at h ⊢
  cases hxm : x' m with
  | error e => rw [hxm] at h; cases h
  | ok p =>
    obtain ⟨c, m'⟩ := p
    rw [hxm] at h
    obtain ⟨h1, h2⟩ := hx m _ hxm
    obtain ⟨h3, h4⟩ := hf c m' y h
    exact ⟨Nat.le_trans h1 h3, fun hb => by rw [h2 (Nat.le_trans h3 hb)]; exact h4 hb⟩

/-! ## Charging -/

theorem charge_none (n : Nat) (m : Mem) :
    m.charge none n = .ok { m with used := m.used + n, peak := max m.peak (m.used + n) } := rfl

theorem agree_charge (b n : Nat) (m : Mem) (r : Except Outcome Mem) (h : m.charge (some b) n = r)
    (hr : r ≠ .error .stackOverflow) : m.charge none n = r := by
  unfold Mem.charge at h
  split at h
  · subst h; rfl
  · subst h; exact absurd rfl hr

theorem complete_charge (b n : Nat) (m m' : Mem) (h : m.charge none n = .ok m') :
    m.peak ≤ m'.peak ∧ (m'.peak ≤ b → m.charge (some b) n = .ok m') := by
  rw [charge_none] at h; cases h
  refine ⟨Nat.le_max_left _ _, fun hb => ?_⟩
  have : m.used + n ≤ b := Nat.le_trans (Nat.le_max_right _ _) hb
  simp [Mem.charge, this]

/-- The unbounded configuration never overflows. -/
theorem charge_none_ne (n : Nat) (m : Mem) : m.charge none n ≠ .error .stackOverflow := by
  simp [charge_none]

/-! ## Every operation keeps the peak, except charging -/

section Peak
variable {m m' : Mem}

@[simp] theorem peak_writeBytes (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).peak = m.peak := rfl
@[simp] theorem peak_modifyMeta (b : BlockId) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).peak = m.peak := rfl
@[simp] theorem peak_setLive (b : BlockId) (l : Live) : (m.setLive b l).peak = m.peak := rfl
@[simp] theorem peak_freeAll (bs : List BlockId) : (m.freeAll bs).peak = m.peak := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => rw [Mem.freeAll_cons, ih]; rfl
@[simp] theorem peak_endAll (bs : List BlockId) : (m.endAll bs).peak = m.peak := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => rw [Mem.endAll_cons, ih]; rfl
@[simp] theorem peak_newBlock (k : BlockMeta) : (m.newBlock k).2.peak = m.peak := rfl
@[simp] theorem peak_pushFrame : m.pushFrame.peak = m.peak := rfl

theorem peak_store {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : m.store t p v a = .ok m') :
    m'.peak = m.peak := by
  obtain ⟨_, _, -, -, -, -, rfl⟩ := Mem.store_eq_ok h; rfl

theorem peak_alloca {n a c : Nat} {d : Bool} {p : Ptr} (h : m.alloca n a d c = .ok (p, m')) :
    m'.peak = m.peak := by
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h; rfl

theorem peak_popFrame (h : m.popFrame = .ok m') : m'.peak = m.peak := by
  unfold Mem.popFrame at h; split at h
  · cases h
  · cases h; simp

theorem peak_foldl_hidden (bs : List BlockId) (hid : Bool) : ∀ {m : Mem},
    (bs.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := hid }) m).peak = m.peak := by
  induction bs with
  | nil => intro; rfl
  | cons b bs ih => intro m; rw [List.foldl_cons, ih]; rfl

theorem peak_setFrameHidden (hid : Bool) : (m.setFrameHidden hid).peak = m.peak := by
  unfold Mem.setFrameHidden; split
  · rfl
  · exact peak_foldl_hidden _ _

theorem peak_setNoModRef (bs : List BlockId) (v : Bool) : (m.setNoModRef bs v).peak = m.peak := by
  unfold Mem.setNoModRef
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem peak_stacksave {c : Nat} {p : Ptr} (h : m.stacksave c = .ok (p, m')) : m'.peak = m.peak := by
  unfold Mem.stacksave at h
  cases ha : m.alloca 0 1 false c with
  | error e => simp [ha, bind, Except.bind] at h
  | ok r =>
    obtain ⟨q, m₁⟩ := r
    simp only [ha, bind, Except.bind] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have := peak_alloca ha
      exact this
    · cases h

theorem peak_stackrestore {tok : PPtr} (h : m.stackrestore tok = .ok m') : m'.peak = m.peak := by
  cases tok with
  | poison => simp [Mem.stackrestore, bind, Except.bind] at h
  | noprov _ => simp [Mem.stackrestore, bind, Except.bind] at h
  | val t =>
    simp only [Mem.stackrestore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · simp at h

theorem peak_lifetime {s : Bool} {p : PPtr} (h : m.lifetime s p = .ok m') : m'.peak = m.peak := by
  cases p with
  | poison => cases h; rfl
  | noprov _ => simp [Mem.lifetime, Mem.ub] at h
  | val q =>
    obtain ⟨_, _, _, -, -, -, -, rfl⟩ := Mem.lifetime_eq_ok h
    cases s <;> rfl

theorem peak_malloc {fam : Fam} {n a c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam n a s c = .ok (p, m')) : m'.peak = m.peak := by
  unfold Mem.malloc at h; split at h
  · cases h; rfl
  · obtain ⟨_, -, -, rfl⟩ := Mem.alloc_eq_ok h; rfl

theorem peak_free {fam : Fam} {p : PPtr} (h : m.free fam p = .ok m') : m'.peak = m.peak := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · repeat (split at h; · cases h)
        cases h; rfl

/-- A write after the access checks of a bulk operation. -/
theorem peak_bulk {α : Type} {x : Except Outcome α} {f : α → Mem} {m' : Mem}
    (hf : ∀ a, (f a).peak = m.peak) (h : (x >>= fun a => pure (f a)) = .ok m') : m'.peak = m.peak := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact hf a

theorem peak_memcpy {d s : PPtr} {n : Nat} (h : m.memcpy d s n = .ok m') : m'.peak = m.peak := by
  by_cases hn : n = 0
  · simp [Mem.memcpy, hn] at h; subst h; rfl
  obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hn
  obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hn
  rfl

theorem peak_memmove {d s : PPtr} {n : Nat} (h : m.memmove d s n = .ok m') : m'.peak = m.peak := by
  by_cases hn : n = 0
  · simp [Mem.memmove, hn] at h; subst h; rfl
  obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hn
  obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hn
  rfl

theorem peak_memset {d : PPtr} {v : PVal 8} {n : Nat} (h : m.memset d v n = .ok m') :
    m'.peak = m.peak := by
  unfold Mem.memset at h
  by_cases hn : n = 0
  · simp only [hn, ite_true, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  simp only [hn, ite_false, bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  cases h; rfl

end Peak

/-! ## Operations and programs -/

theorem map_ok {α β : Type} {x : Except Outcome α} {f : α → β} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- Charging never lowers the peak, under any budget. -/
theorem peak_charge {B : Option Nat} {n : Nat} {m m' : Mem} (h : m.charge B n = .ok m') :
    m.peak ≤ m'.peak := by
  unfold Mem.charge at h
  split at h
  · cases h; exact Nat.le_max_left _ _
  · cases h

/-- No operation lowers the peak. -/
theorem MOp.peakMono {β : Type} (cfg : SemCfg) (op : MOp β) : PeakMono (op.run cfg) := by
  intro m y h
  cases op with
  | load => simp only [MOp.run] at h; obtain ⟨_, -, rfl⟩ := map_ok h; exact Nat.le_refl _
  | store =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h; exact Nat.le_of_eq (peak_store h').symm
  | alloca s n a d c =>
    obtain ⟨p, m'⟩ := y
    simp only [MOp.run, Mem.allocaB, bind, Except.bind] at h
    cases hc : m.charge cfg.budget (cfg.cost.alloca s n) with
    | error e => rw [hc] at h; cases h
    | ok m₁ =>
      simp only [hc] at h
      exact Nat.le_trans (peak_charge hc) (Nat.le_of_eq (peak_alloca h).symm)
  | pushFrame f =>
    simp only [MOp.run] at h
    obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_trans (Nat.le_of_eq peak_pushFrame.symm) (peak_charge h')
  | popFrame =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_popFrame h').symm
  | setHidden => simp only [MOp.run] at h; cases h; exact Nat.le_of_eq (peak_setFrameHidden _).symm
  | stacksave =>
    simp only [MOp.run] at h; obtain ⟨_, _⟩ := y; exact Nat.le_of_eq (peak_stacksave h).symm
  | stackrestore =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_stackrestore h').symm
  | lifetime =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_lifetime h').symm
  | malloc => simp only [MOp.run] at h; obtain ⟨_, _⟩ := y; exact Nat.le_of_eq (peak_malloc h).symm
  | free =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h; exact Nat.le_of_eq (peak_free h').symm
  | memcpy =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_memcpy h').symm
  | memmove =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_memmove h').symm
  | memset =>
    simp only [MOp.run] at h; obtain ⟨_, h', rfl⟩ := map_ok h
    exact Nat.le_of_eq (peak_memset h').symm

theorem MOp.agree {β : Type} (op : MOp β) (b : Nat) (c : FrameCost) :
    Agree (op.run { budget := some b, cost := c }) (op.run { budget := none, cost := c }) := by
  cases op with
  | alloca s n a d i =>
    intro m r h hr
    simp only [MOp.run, Mem.allocaB, bind, Except.bind] at h ⊢
    cases hc : m.charge (some b) (c.alloca s n) with
    | error e =>
      rw [hc] at h; subst h
      rw [agree_charge b _ _ _ hc (fun he => hr (by cases he; rfl))]
    | ok m₁ =>
      rw [hc] at h
      rw [agree_charge b _ _ _ hc (by simp)]
      exact h
  | pushFrame f =>
    intro m r h hr
    simp only [MOp.run, Mem.pushFrameB] at h ⊢
    cases hc : m.pushFrame.charge (some b) (c.push f) with
    | error e =>
      rw [hc] at h; subst h
      rw [agree_charge b _ _ _ hc (fun he => hr (by rw [he]; rfl))]
    | ok m'' =>
      rw [hc] at h; subst h
      rw [agree_charge b _ _ _ hc (by simp)]
  | _ => exact Agree.refl _

theorem MOp.complete {β : Type} (op : MOp β) (b : Nat) (c : FrameCost) :
    Complete b (op.run { budget := some b, cost := c }) (op.run { budget := none, cost := c }) := by
  cases op with
  | alloca s n a d i =>
    intro m y h
    have hmono := MOp.peakMono _ (.alloca s n a d i) m y h
    refine ⟨hmono, fun hb => ?_⟩
    simp only [MOp.run, Mem.allocaB, bind, Except.bind] at h ⊢
    cases hc : m.charge none (c.alloca s n) with
    | error e => rw [hc] at h; cases h
    | ok m₁ =>
      simp only [hc] at h
      obtain ⟨p, m'⟩ := y
      have hpk : m₁.peak ≤ m'.peak := Nat.le_of_eq (peak_alloca h).symm
      rw [(complete_charge b _ _ _ hc).2 (Nat.le_trans hpk hb)]
      exact h
  | pushFrame f =>
    intro m y h
    have hmono := MOp.peakMono _ (.pushFrame f) m y h
    refine ⟨hmono, fun hb => ?_⟩
    simp only [MOp.run, Mem.pushFrameB] at h ⊢
    obtain ⟨m'', hc, rfl⟩ := map_ok h
    rw [(complete_charge b _ _ _ hc).2 hb]
    rfl
  | load | store | popFrame | setHidden | stacksave | stackrestore | lifetime | malloc | free
  | memcpy | memmove | memset =>
    exact Complete.refl b (MOp.peakMono _ _)

theorem MProg.run_step {α β : Type} (cfg : SemCfg) (op : MOp β) (k : β → MProg α) :
    (MProg.step op k).run cfg = op.run cfg >>= fun b => (k b).run cfg := by
  funext m
  rw [run_bind]
  simp only [MProg.run]

theorem MProg.agree {α : Type} (b : Nat) (c : FrameCost) :
    ∀ p : MProg α,
      Agree (p.run { budget := some b, cost := c }) (p.run { budget := none, cost := c })
  | .ret a => Agree.refl _
  | .step op k => by
    rw [MProg.run_step, MProg.run_step]
    exact Agree.bind (MOp.agree op b c) fun x => MProg.agree b c (k x)

theorem MProg.complete {α : Type} (b : Nat) (c : FrameCost) :
    ∀ p : MProg α,
      Complete b (p.run { budget := some b, cost := c }) (p.run { budget := none, cost := c })
  | .ret a => Complete.refl b fun _ _ h => by cases h; exact Nat.le_refl _
  | .step op k => by
    rw [MProg.run_step, MProg.run_step]
    exact Complete.bind (MOp.complete op b c) fun x => MProg.complete b c (k x)

end Budget

/-! ## Budget equivalence -/

/-- **Budget soundness**: a memory program run under budget `b` that does not overflow gives
exactly the result of the unbounded run (docs: termination and progress, "Stack budgets"). -/
theorem budget_sound {α : Type} (b : Nat) (c : FrameCost) (p : MProg α) (m : Mem)
    (h : p.run { budget := some b, cost := c } m ≠ .error .stackOverflow) :
    p.run { budget := some b, cost := c } m = p.run { budget := none, cost := c } m :=
  (Budget.MProg.agree b c p m _ rfl h).symm

/-- **Budget completeness**: an unbounded run that succeeds with peak at most `b` is the
budgeted run. -/
theorem budget_complete {α : Type} (b : Nat) (c : FrameCost) (p : MProg α) (m : Mem)
    {y : α × Mem} (h : p.run { budget := none, cost := c } m = .ok y) (hb : y.2.peak ≤ b) :
    p.run { budget := some b, cost := c } m = .ok y :=
  (Budget.MProg.complete b c p m y h).2 hb

/-- The peak of a successful unbounded run bounds the starting peak. -/
theorem peak_le_run {α : Type} (c : FrameCost) (p : MProg α) (m : Mem) {y : α × Mem}
    (h : p.run { budget := none, cost := c } m = .ok y) : m.peak ≤ y.2.peak :=
  (Budget.MProg.complete 0 c p m y h).1

namespace Budget

/-! ## Only `charge` overflows -/

/-- The errors a memory operation may raise: UB, ill-formedness, unsupported constructs, and `oom`
when no address is admissible (docs: pointers, "Block addresses as internal choices"). -/
def MemErr (e : Outcome) : Prop :=
  (∃ w, e = .ub w) ∨ (∃ w, e = .illFormed w) ∨ (∃ w, e = .unsupported w) ∨ e = .oom

theorem memErr_ub (w : String) : MemErr (.ub w) := Or.inl ⟨w, rfl⟩
theorem memErr_ill (w : String) : MemErr (.illFormed w) := Or.inr (Or.inl ⟨w, rfl⟩)
theorem memErr_uns (w : String) : MemErr (.unsupported w) := Or.inr (Or.inr (Or.inl ⟨w, rfl⟩))
theorem memErr_oom : MemErr .oom := Or.inr (Or.inr (Or.inr rfl))

/-- An access through a pointer without provenance ends in a memory error (UB or `unsupported`). -/
theorem noprovAccess_memErr (a : BitVec 64) (n al : Nat) : MemErr (Mem.noprovAccess a n al) := by
  unfold Mem.noprovAccess
  repeat' first | exact memErr_ub _ | exact memErr_uns _ | split

theorem noprovFree_memErr : MemErr Mem.noprovFree := memErr_uns _

theorem not_memErr_overflow : ¬ MemErr .stackOverflow := by
  rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h) <;> cases h

theorem check_memErr {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {e : Outcome}
    (h : m.check p n a acc = .error e) : MemErr e := by
  rcases Mem.check_error_ub_or h with ⟨w, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl⟩
  · exact memErr_ub w
  · exact memErr_uns _
  · exact memErr_uns _
  · exact memErr_uns _

theorem checkRec_memErr {k? : Option Fixed} {l : Mem.Liveness} {p : Ptr} {n a : Nat}
    {acc : Mem.Access} {e : Outcome} (h : Mem.checkRec k? l p n a acc = .error e) : MemErr e := by
  rcases Mem.checkRec_error_ub_or h with ⟨w, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl⟩
  · exact memErr_ub w
  · exact memErr_uns _
  · exact memErr_uns _
  · exact memErr_uns _

/-- The C library's record check (`Mem.checkRecC`): `checkRec`'s errors, or UB. -/
theorem checkRecC_memErr {k? : Option Fixed} {l : Mem.Liveness} {p : Ptr} {n a : Nat}
    {acc : Mem.Access} {e : Outcome} (h : Mem.checkRecC k? l p n a acc = .error e) : MemErr e := by
  unfold Mem.checkRecC at h
  split at h
  · cases h; exact memErr_ub _
  · exact checkRec_memErr h

theorem alloc_memErr {m : Mem} {n a c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {e : Outcome} (h : m.alloc n a kind live c u l sp = .error e) : MemErr e := by
  unfold Mem.alloc at h
  split at h <;> cases h; exact memErr_oom

theorem alloca_memErr {m : Mem} {n a c : Nat} {d : Bool} {e : Outcome}
    (h : m.alloca n a d c = .error e) : MemErr e := by
  unfold Mem.alloca at h
  split at h
  · cases h; exact memErr_ill _
  · split at h
    · cases h; exact memErr_ub _
    · simp only [bind, Except.bind] at h
      split at h
      · rename_i e' he; cases h; exact alloc_memErr he
      · cases h

theorem load_memErr {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : m.load t p a = .error e) : MemErr e := by
  cases p with
  | poison => simp [Mem.load, Mem.deref, Mem.ub, bind, Except.bind] at h; subst h; exact memErr_ub _
  | noprov a =>
    simp [Mem.load, Mem.deref, bind, Except.bind] at h; subst h; exact noprovAccess_memErr a _ _
  | val q =>
    by_cases ht : t.storable = true
    · cases hc : m.check q t.storeSize a .read with
      | error e' => simp [Mem.load, ht, hc, bind, Except.bind] at h; subst h; exact check_memErr hc
      | ok k => simp [Mem.load, ht, hc, bind, Except.bind, pure, Except.pure] at h
    · simp [Mem.load, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      subst h; exact memErr_uns _

/-- The load the semantics runs fails with `load`'s errors or its refusal (`Mem.loadU_cases`). -/
theorem loadU_memErr {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : m.loadU t p a = .error e) : MemErr e := by
  rcases Mem.loadU_cases m t p a with he | ⟨he | he, -⟩
  · rw [he] at h; exact load_memErr h
  · rw [he] at h; cases h; exact memErr_uns _
  · rw [he] at h; cases h; exact memErr_uns _

theorem store_memErr {m : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat} {e : Outcome}
    (h : m.store t p v a = .error e) : MemErr e := by
  cases p with
  | poison => simp [Mem.store, Mem.deref, Mem.ub, bind, Except.bind] at h; subst h; exact memErr_ub _
  | noprov a =>
    simp [Mem.store, Mem.deref, bind, Except.bind] at h; subst h; exact noprovAccess_memErr a _ _
  | val q =>
    by_cases ht : t.storable = true
    · by_cases hv : t.admits v = true
      · cases hc : m.check q t.storeSize a .write with
        | error e' => simp [Mem.store, ht, hv, hc, bind, Except.bind] at h; subst h; exact check_memErr hc
        | ok k => simp [Mem.store, ht, hv, hc, bind, Except.bind, pure, Except.pure] at h
      · simp [Mem.store, ht, hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        subst h; exact memErr_ill _
    · simp [Mem.store, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
      subst h; exact memErr_uns _

theorem popFrame_memErr {m : Mem} {e : Outcome} (h : m.popFrame = .error e) : MemErr e := by
  unfold Mem.popFrame at h; split at h
  · cases h; exact memErr_ill _
  · cases h

theorem stacksave_memErr {m : Mem} {c : Nat} {e : Outcome} (h : m.stacksave c = .error e) :
    MemErr e := by
  unfold Mem.stacksave at h
  cases ha : m.alloca 0 1 false c with
  | error e' => simp [ha, bind, Except.bind] at h; subst h; exact alloca_memErr ha
  | ok r =>
    simp only [ha, bind, Except.bind] at h
    split at h
    · cases h
    · cases h; exact memErr_ill _

theorem stackrestore_memErr {m : Mem} {tok : PPtr} {e : Outcome} (h : m.stackrestore tok = .error e) :
    MemErr e := by
  cases tok with
  | poison => simp [Mem.stackrestore, bind, Except.bind] at h; subst h; exact memErr_uns _
  | noprov => simp [Mem.stackrestore, bind, Except.bind] at h; subst h; exact memErr_uns _
  | val t =>
    simp only [Mem.stackrestore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h; exact memErr_ill _
    · split at h
      · cases h
      · cases h; exact memErr_uns _

theorem lifetime_memErr {m : Mem} {s : Bool} {p : PPtr} {e : Outcome} (h : m.lifetime s p = .error e) :
    MemErr e := by
  unfold Mem.lifetime at h
  split at h
  · cases h
  · cases h; exact memErr_ub _
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h; exact memErr_oom
        · cases h
      · split at h
        · split at h
          · cases h; exact memErr_uns _
          · cases h
        · cases h; exact memErr_ub _
    · cases h; exact memErr_ub _

theorem malloc_memErr {m : Mem} {fam : Fam} {n a c : Nat} {s : Bool} {e : Outcome}
    (h : m.malloc fam n a s c = .error e) : MemErr e := by
  unfold Mem.malloc at h
  split at h
  · cases h
  · exact alloc_memErr h

theorem free_memErr {m : Mem} {fam : Fam} {p : PPtr} {e : Outcome} (h : m.free fam p = .error e) :
    MemErr e := by
  unfold Mem.free at h
  split at h
  · cases h; exact memErr_ub _
  · split at h
    · cases h
    · cases h; exact noprovFree_memErr
  · split at h
    · cases h
    · split at h
      · cases h; exact memErr_ub _
      · repeat (split at h; · cases h; exact memErr_ub _)
        cases h

/-- The shared shape of `memcpy`/`memmove`/`memset`: zero length, two derefs, checks, a write. -/
theorem deref_memErr {p : PPtr} {n al : Nat} {e : Outcome} (h : Mem.deref p n al = .error e) :
    MemErr e := by
  cases p with
  | val => cases h
  | noprov a => simp [Mem.deref] at h; subst h; exact noprovAccess_memErr a n al
  | poison => simp [Mem.deref, Mem.ub] at h; subst h; exact memErr_ub _

theorem bulkRefusal_memErr {α β : Type} {e e' : Outcome} {o : Except Outcome α} (he : MemErr e)
    (h : (Mem.bulkRefusal e o : Except Outcome β) = .error e') : MemErr e' := by
  unfold Mem.bulkRefusal at h
  split at h <;> cases h
  · exact memErr_ub _
  · exact memErr_ub _
  · exact he

theorem firstUB_memErr {e₁ e₂ : Outcome} (h₁ : MemErr e₁) (h₂ : MemErr e₂) :
    MemErr (Mem.firstUB e₁ e₂) := by
  unfold Mem.firstUB; split
  · exact memErr_ub _
  · exact memErr_ub _
  · exact h₁

theorem copySrc_memErr {m : Mem} {kd : BlockMeta} {d s : Ptr} {n : Nat} {e : Outcome}
    (h : m.copySrc kd d s n = .error e) : MemErr e := by
  rcases Mem.copySrc_error h with h | ⟨_, rfl⟩
  · exact check_memErr h
  · exact memErr_ub _

theorem memcpy_memErr {m : Mem} {d s : PPtr} {n : Nat} {e : Outcome} (h : m.memcpy d s n = .error e) :
    MemErr e := by
  unfold Mem.memcpy at h
  split at h; · cases h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · rename_i hc; cases h; exact check_memErr hc
    split at h; · rename_i hc; cases h; exact copySrc_memErr hc
    split at h
    · cases h; exact memErr_ub _
    · split at h
      · cases h; exact memErr_ub _
      · cases h
  · rename_i hd _; exact bulkRefusal_memErr (deref_memErr hd) h
  · rename_i _ hs; exact bulkRefusal_memErr (deref_memErr hs) h
  · rename_i hd hs; cases h; exact firstUB_memErr (deref_memErr hd) (deref_memErr hs)

theorem memmove_memErr {m : Mem} {d s : PPtr} {n : Nat} {e : Outcome} (h : m.memmove d s n = .error e) :
    MemErr e := by
  unfold Mem.memmove at h
  split at h; · cases h
  split at h
  · simp only [bind, Except.bind] at h
    split at h; · rename_i hc; cases h; exact check_memErr hc
    split at h; · rename_i hc; cases h; exact check_memErr hc
    cases h
  · rename_i hd _; exact bulkRefusal_memErr (deref_memErr hd) h
  · rename_i _ hs; exact bulkRefusal_memErr (deref_memErr hs) h
  · rename_i hd hs; cases h; exact firstUB_memErr (deref_memErr hd) (deref_memErr hs)

theorem memset_memErr {m : Mem} {d : PPtr} {v : PVal 8} {n : Nat} {e : Outcome}
    (h : m.memset d v n = .error e) : MemErr e := by
  unfold Mem.memset at h
  split at h; · cases h
  simp only [bind, Except.bind] at h
  split at h; · rename_i hd; cases h; exact deref_memErr hd
  split at h; · rename_i hc; cases h; exact check_memErr hc
  cases h

theorem map_memErr {α β : Type} {x : Except Outcome α} {f : α → β} {e : Outcome}
    (hx : ∀ e, x = .error e → MemErr e) (h : x.map f = .error e) : MemErr e := by
  cases hxe : x with
  | error e' => rw [hxe] at h; cases h; exact hx _ hxe
  | ok a => rw [hxe] at h; cases h

/-- **Only `charge` raises `stackOverflow`**: the errors of every memory operation are UB,
ill-formedness, unsupported constructs or `oom` (no admissible address, `MemErr`). -/
theorem MOp.memErr {β : Type} (c : FrameCost) (op : MOp β) (m : Mem) (e : Outcome)
    (h : op.run { budget := none, cost := c } m = .error e) : MemErr e := by
  cases op with
  | load => exact map_memErr (fun _ => load_memErr) h
  | store => exact map_memErr (fun _ => store_memErr) h
  | alloca s n a d c =>
    simp only [MOp.run, Mem.allocaB, bind, Except.bind, charge_none] at h
    exact alloca_memErr h
  | pushFrame f => simp [MOp.run, Mem.pushFrameB, charge_none, Except.map] at h
  | popFrame => exact map_memErr (fun _ => popFrame_memErr) h
  | setHidden => cases h
  | stacksave => exact stacksave_memErr h
  | stackrestore => exact map_memErr (fun _ => stackrestore_memErr) h
  | lifetime => exact map_memErr (fun _ => lifetime_memErr) h
  | malloc => exact malloc_memErr h
  | free => exact map_memErr (fun _ => free_memErr) h
  | memcpy => exact map_memErr (fun _ => memcpy_memErr) h
  | memmove => exact map_memErr (fun _ => memmove_memErr) h
  | memset => exact map_memErr (fun _ => memset_memErr) h

end Budget

/-- **The unbounded semantics never overflows the stack.** -/
theorem unbounded_no_overflow {α : Type} (c : FrameCost) :
    ∀ (p : MProg α) (m : Mem), p.run { budget := none, cost := c } m ≠ .error .stackOverflow := by
  intro p
  induction p with
  | ret a => intro m h; cases h
  | step op k ih =>
    intro m h
    simp only [MProg.run] at h
    split at h
    · exact ih _ _ h
    · rename_i e he
      cases h
      exact Budget.not_memErr_overflow (Budget.MOp.memErr c op m _ he)

end LLVM2Lean.IR
