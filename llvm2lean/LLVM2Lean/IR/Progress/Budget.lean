import LLVM2Lean.IR.Progress.Violation
import FVM.Core.Effects.BudgetRel
import LLVM2Lean.IR.Sem.RunSimp
import LLVM2Lean.IR.Progress.NoOverflow
import FVM.Core.Machine.StackLogic
import FVM.Core.Trace.View

/-!
# Safety within a stack budget (docs: termination and progress, "Stack budgets")

`SafeCallAt` (`Progress/Violation.lean`) is the claim *modulo resource exhaustion*: `oom` and
`stackOverflow` are not bad (`Outcome.isBad`), with or without a budget, so a run that exceeds its
stack budget satisfies it. LangRef makes an `alloca` with insufficient stack UB ("The operation
itself is undefined if there is insufficient stack space for the allocation", `LangRef c46feed:
12322-12323`). `SafeCallWithinAt cfg b` is the claim for `b` bytes of stack as `cfg.cost` counts them
(under the default `FrameCost.ir`, the live bytes of `alloca`s and `byval` copies only: an IR
bound, docs: termination and progress, "Stack budgets"): `SafeCallAt` under `budget := some b`, and
no run ends in `stackOverflow`.

**What it rules out, and what it does not.** `stackOverflow` is raised by a stack charge only
(`Stack.charge`, directly or as `Mem.charge`, `IR/Memory/Budget.lean`), from the three charges of
the semantics: `initFn`'s frame push (`Mem.pushFrameB`), a call's `byval` copies (`chargeCopies`,
after the arguments' checks, before the first copy is placed) and `allocaStep`'s charge (after the
size check, before the placement). It
is the budget being exceeded, LangRef's insufficient stack, so `SafeCallWithinAt` makes it bad. `oom` stays allowed, as
in `SafeCallAt` (docs: termination and progress, "Stack budgets"). It is raised in two places.
`Mem.alloc` raises it when no address below the target's bound (`Target.layout`, `2 ^ 47`) is
admissible for a new block (an `alloca`, `stacksave`, a `byval` copy, `malloc`, a global the
environment creates): the room is taken by every live block, heap and globals included, which the
budget does not count; a real stack is a reserved region that the heap does not take, and LangRef
does not make heap exhaustion UB (an allocation function may fail: `malloc`'s `succeed` choice).
`Mem.lifetime` raises it when `lifetime.start` finds its block's address taken: the layout the
oracle drew is not admissible for the run (docs: pointers, "Admissible layouts and address reuse"),
a branch no execution takes, on which safety must not fail.
`exit` and the traps stay defined ends, unless a live activation owes `willreturn` (`SafeCallAt`).

An `alloca` is charged before it is placed, as a step of its own (`allocaStep`): one over the
budget ends in `stackOverflow` whatever the placement would give, one that no address below the
bound holds (about `2 ^ 47` bytes or more) included, and a failed placement ends in the charged
state, so the unbounded run's `oom` end has the peak that `StackBound` bounds. A call's `byval`
copies are charged the same way, all at once before the first is placed (`chargeCopies`, in
`evalCallArgs`), external callees' included, and given back when the call ends (`releaseCopies`,
first in `fnResume`).

**Lifting** (`safeCallWithinAt_of_safeCallAt`): an unbounded `SafeCallAt` proof and a stack bound give
`SafeCallWithinAt`. The bound (`StackBound`) is on the unbounded run: every configuration it reaches
and every end has `Mem.peak ≤ b`. The budgeted run is then the
unbounded run, at every oracle: at each reachable configuration the budgeted machine step is the
unbounded one (`machineStep_complete`), so every predicate of `SafeCallAt` transfers
(`TStep.AgreeOn`). The converse holds too (`SafeCallWithinAt.safeCallAt`): a run that never overflows
is the unbounded run (`machineStep_sound`), so the budgeted claim is the stronger one.

**Why the step is complete without a monotone peak.** FVM's machine-level rule
`BudgetRel.runM_rel` (`FVM/Core/Effects/BudgetRel.lean`) needs every machine step to keep the peak
(`SemM.PeakMono`), a traversal of every state and memory update of the
semantics, the environment's included. `BudgetRel` needs it of one computation only: the budget is
read only by the three charges, `initFn`'s frame push is the last effect of its primitive (`initFn`
returns the frame), `allocaStep`'s charge is followed only by the placement and the pointer, which
keep the peak (`peakMono_alloca`), a call's copies' charge only by their placement and the rest of
the step that suspends the frame, which keep the peak (`peakMono_makeCopies`, `peakMono_hideFrame`,
`peakMono_retAttrs`), and everything before them is the same computation under both budgets
(`budget_rel`; `bindRoots` and `envStep` ignore the budget, `*_withBudget`).
At the frame push, the memory-level laws `budget_complete` and `budget_sound`
(`IR/Memory/Budget.lean`) apply to the one-operation memory program (`MOp.run_complete`,
`MOp.run_sound`); at an `alloca`'s charge, the end peak bounds the charged bytes
(`memWrite_charge_bind`). Across steps, a bound on every reachable configuration takes the place
of monotonicity. The peak never decreases in fact (only a stack charge writes it), so the bound on
every configuration is the bound on the run.

**No unbounded run ends in `stackOverflow`** (`not_haltsOverflow`): without a budget no machine
step raises it (`noSO_mstep`, `Progress/Rule2.lean`, a projection of the one `NoDivSO` lemma per
definition that also gives rule 2), so the lifting needs no hypothesis about it.

Costs: with `FrameCost.ir` (the default) `alloca`s and `byval` copies are charged by size, the
LangRef claim; with `FrameCost.x86` frames are charged instead (the copies are pushed arguments,
in the model's `extra` sizes), a machine-level claim whose frame sizes are a stated hypothesis
(docs: termination and progress, "IR stack bounds and the machine stack"). A call to an external
function charges its `byval` copies, which are the caller's, and no frame: the environment's stack
is not modelled.
-/

namespace LLVM2Lean
open FVM

namespace IR

open LLVM2Lean

/-! ## The budget as a change of configuration -/

section
variable [Who]

/-- `cfg` with stack budget `B` (docs: memory, "The stack budget"). -/
abbrev SemCfg.withBudget (cfg : SemCfg) (B : Option Nat) : SemCfg := { cfg with budget := B }

end

/-! The primitives that read the configuration but not its budget are the same computation under
every budget. Most are equal by unfolding (`rfl`); `rootArgs` recurses on a list, so it needs an
induction. -/

section Rfl
variable (cfg : SemCfg) (B : Option Nat)

section
variable {w : Who}

@[simp] theorem copyCharge_withBudget (c : Call) :
    c.copyCharge (cfg.withBudget B) = c.copyCharge cfg := rfl

theorem rootArgs_withBudget (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ i l, rootArgs (cfg.withBudget B) kinds acts act i l = rootArgs cfg kinds acts act i l
  | _, [] => rfl
  | i, (v, a) :: rest => by
    simp only [rootArgs, rootArgs_withBudget kinds acts act (i + 1) rest]; rfl

theorem bindRoots_withBudget (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    bindRoots (cfg.withBudget B) eff ps args = bindRoots cfg eff ps args := by
  simp only [bindRoots, rootArgs_withBudget]; rfl

theorem envStep_withBudget (m : Module) (e : EnvFrame) :
    envStep (cfg.withBudget B) m e = envStep cfg m e := rfl

/-- **An intrinsic under any budget**: it reads the configuration's cap, its floating-point
configuration and, for `syscall`, its OS start, never its budget (`Intrinsic.exec`). -/
@[simp] theorem intrinsicExec_withBudget (i : Intrinsic) (args : List Val) (fty : FnTy) :
    (Intrinsic.exec i args fty (cfg.withBudget B) : M Val) = Intrinsic.exec i args fty cfg := rfl

end

end Rfl

/-! ## One computation under two budgets -/

section
variable [Who]

/-- **`x` (under budget `b`) and `x'` (unbounded) agree within the budget**: a run of `x'` that ends
with a stack high-water mark of at most `b` is a run of `x` (`complete`), and a run of `x` that
does not end in `stackOverflow` is a run of `x'` (`sound`). -/
structure BudgetRel (b : Nat) {α : Type} (x x' : M α) : Prop where
  complete : ∀ o s l y, x'.run o s = .ret l y → y.2.mem.peak ≤ b → x.run o s = .ret l y
  sound : ∀ o s l y, x.run o s = .ret l y → y.1 ≠ .error .stackOverflow →
    x'.run o s = .ret l y

end

namespace BudgetRel

variable {b : Nat} {α β : Type}

section
variable {w : Who}

theorem refl (x : M α) : BudgetRel b x x := ⟨fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩

/-- The same first computation, then related continuations. -/
theorem bind_same (x : M β) {f f' : β → M α} (hf : ∀ a, BudgetRel b (f a) (f' a)) :
    BudgetRel b (x >>= f) (x >>= f') := by
  constructor
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at h; rw [T.ret_bind]
      cases r with
      | error e => exact h
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        show T.prepend l₁ ((f a).run o s₁) = _
        rw [(hf a).complete o s₁ l₂ y h₂ hy]; rfl
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at h; rw [T.ret_bind]
      cases r with
      | error e => exact h
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        show T.prepend l₁ ((f' a).run o s₁) = _
        rw [(hf a).sound o s₁ l₂ y h₂ hy]; rfl

/-- Related computations, then the same pure function of their result. -/
theorem map (g : β → α) {x x' : M β} (h : BudgetRel b x x') :
    BudgetRel b (g <$> x) (g <$> x') := by
  constructor
  · intro o s l y hy hb
    rw [SemM.run_map] at hy ⊢
    cases hx : x'.run o s with
    | div t => rw [hx] at hy; cases hy
    | ret l₁ p =>
      rw [hx, T.map_ret] at hy
      cases hy
      rw [h.complete o s _ p hx hb, T.map_ret]
  · intro o s l y hy hb
    rw [SemM.run_map] at hy ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at hy; cases hy
    | ret l₁ p =>
      rw [hx, T.map_ret] at hy
      cases hy
      obtain ⟨r, s₁⟩ := p
      have hr : r ≠ .error .stackOverflow := by
        rintro rfl; exact hb rfl
      rw [h.sound o s _ (r, s₁) hx hr, T.map_ret]

theorem bind_pure (g : β → α) {x x' : M β} (h : BudgetRel b x x') :
    BudgetRel b (x >>= fun a => pure (g a)) (x' >>= fun a => pure (g a)) := by
  simp only [bind_pure_comp]; exact h.map g

/-- Related computations, then the same update of the state outside the memory, then their result:
the end state's memory, and so its peak, is the computation's. -/
theorem bind_modify_pure {f : St → St} (hf : ∀ s, (f s).mem = s.mem) {x x' : M β}
    (h : BudgetRel b x x') :
    BudgetRel b (x >>= fun a => modify f >>= fun _ => pure a)
      (x' >>= fun a => modify f >>= fun _ => pure a) := by
  have hk : ∀ (a : β) (o : Orc) (s : St),
      (modify f >>= fun _ => pure a : M β).run o s = .ret [] (.ok a, f s) := fun _ _ _ => rfl
  constructor
  · intro o s l y hy hb
    rw [SemM.run_bind] at hy ⊢
    cases hx : x'.run o s with
    | div t => rw [hx] at hy; cases hy
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at hy
      have hpk : s₁.mem.peak ≤ b := by
        cases r with
        | error e =>
          change T.prepend l₁ (T.ret [] (Except.error e, s₁)) = _ at hy
          rw [T.prepend_ret] at hy; cases hy; exact hb
        | ok a =>
          change T.prepend l₁ ((modify f >>= fun _ => pure a : M β).run o s₁) = _ at hy
          rw [hk, T.prepend_ret] at hy; cases hy
          simpa [hf] using hb
      rw [h.complete o s l₁ (r, s₁) hx hpk, T.ret_bind]
      exact hy
  · intro o s l y hy hb
    rw [SemM.run_bind] at hy ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at hy; cases hy
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at hy
      have hr : r ≠ .error .stackOverflow := by
        rintro rfl
        change T.prepend l₁ (T.ret [] (Except.error Outcome.stackOverflow, s₁)) = _ at hy
        rw [T.prepend_ret] at hy; cases hy; exact hb rfl
      rw [h.sound o s l₁ (r, s₁) hx hr, T.ret_bind]
      exact hy

theorem ite {c : Prop} [Decidable c] {x x' y y' : M α} (h₁ : c → BudgetRel b x x')
    (h₂ : ¬ c → BudgetRel b y y') :
    BudgetRel b (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact h₁ hc
  · simp only [hc, ite_false]; exact h₂ hc

end

end BudgetRel

/-- Decompose a `BudgetRel` goal between two `do` blocks that differ only at their charges: the
same leading computation (`bind_same`), the same `if` (`ite`), `have`s (`dsimp only`). Tried at
reducible transparency, as the walker `semwalk` (`FVM/Core/Effects/Walk/Registry.lean`) tries its
rules. -/
macro "budget_rel" : tactic => `(tactic| repeat' (first
  | with_reducible exact BudgetRel.refl _
  | with_reducible refine BudgetRel.bind_same _ fun _ => ?_
  | with_reducible refine BudgetRel.ite (fun _ => ?_) (fun _ => ?_)
  | dsimp only))

/-! ## The frame push and `Mem.charge` -/

section
variable {w : Who}

/-- A memory operation as a one-operation memory program (`MProg`). -/
theorem MProg.run_single {β : Type} (c : SemCfg) (op : MOp β) (m : Mem) :
    (MProg.step op MProg.ret).run c m = op.run c m := by
  simp only [MProg.run]; cases op.run c m <;> rfl

/-- **Memory-level budget completeness of one operation** (`budget_complete`). -/
theorem MOp.run_complete {β : Type} (op : MOp β) (b : Nat) (c : FrameCost) {m : Mem}
    {y : β × Mem} (h : op.run { budget := none, cost := c } m = .ok y) (hb : y.2.peak ≤ b) :
    op.run { budget := some b, cost := c } m = .ok y := by
  have := budget_complete b c (.step op .ret) m (by rw [MProg.run_single]; exact h) hb
  rwa [MProg.run_single] at this

/-- **Memory-level budget soundness of one operation** (`budget_sound`). -/
theorem MOp.run_sound {β : Type} (op : MOp β) (b : Nat) (c : FrameCost) {m : Mem}
    (h : op.run { budget := some b, cost := c } m ≠ .error .stackOverflow) :
    op.run { budget := some b, cost := c } m = op.run { budget := none, cost := c } m := by
  have := budget_sound b c (.step op .ret) m (by rwa [MProg.run_single])
  rwa [MProg.run_single, MProg.run_single] at this

end

section Charges
variable {cfg : SemCfg} {b : Nat} {m m' : Mem}

section
variable {w : Who}

theorem pushFrameB_complete {f : Nat} (h : m.pushFrameB (cfg.withBudget none) f = .ok m')
    (hb : m'.peak ≤ b) : m.pushFrameB (cfg.withBudget (some b)) f = .ok m' := by
  have := MOp.run_complete (.pushFrame f) b cfg.cost (m := m) (y := ((), m'))
    (show (m.pushFrameB (cfg.withBudget none) f).map ((), ·) = _ by rw [h]; rfl) hb
  obtain ⟨m'', h'', heq⟩ := Budget.map_ok this
  cases heq; exact h''

theorem pushFrameB_sound {f : Nat} {r : Except Outcome Mem}
    (h : m.pushFrameB (cfg.withBudget (some b)) f = r) (hr : r ≠ .error .stackOverflow) :
    m.pushFrameB (cfg.withBudget none) f = r :=
  Budget.agree_charge b _ _ r h hr

/-- A charge under budget `b` that the unbounded charge passes within `b` passes. -/
theorem charge_complete {n : Nat} (h : m.used + n ≤ b) :
    m.charge (some b) n = m.charge none n := by
  simp [Mem.charge, h]

/-- A charge that does not overflow is the unbounded charge. -/
theorem charge_sound {n : Nat} (h : m.charge (some b) n = .ok m') : m.charge none n = .ok m' :=
  Budget.agree_charge b n m _ h (by simp)

end

end Charges

/-! ## The charging computations and the frame primitives -/

section Steps
variable (cfg : SemCfg) (b : Nat)

section
variable {w : Who}

/-- Pushing a frame (`initFn`'s charge). -/
theorem memWrite_pushFrameB (f : Nat) :
    BudgetRel b (memWrite (·.pushFrameB (cfg.withBudget (some b)) f))
      (memWrite (·.pushFrameB (cfg.withBudget none) f)) := by
  constructor
  · intro o s l y h hb
    rw [run_memWrite] at h ⊢
    cases hu : s.mem.pushFrameB (cfg.withBudget none) f with
    | error e => simp [Mem.pushFrameB, Mem.charge] at hu
    | ok mm =>
      rw [hu] at h; cases h
      rw [pushFrameB_complete hu (by simpa using hb)]
  · intro o s l y h hr
    rw [run_memWrite] at h ⊢
    cases hb' : s.mem.pushFrameB (cfg.withBudget (some b)) f with
    | error e =>
      rw [hb'] at h; cases h
      rw [pushFrameB_sound hb' (fun he => hr (by cases he; rfl))]
    | ok mm => rw [hb'] at h; cases h; rw [pushFrameB_sound hb' (by simp)]

/-- **A charge, then a computation that never lowers the peak** (`allocaStep`'s charge, then its
placement): an unbounded run whose end peak is within `b` passed the charge within `b`, since the
charge raises the peak to the bytes in use and nothing after it lowers it (the state an error
carries included: a failed placement ends in the charged state); a budgeted run that does not
overflow passed the same charge. -/
theorem memWrite_charge_bind {α : Type} (n : Nat) {k : Unit → M α}
    (hk : SemM.PeakMono (fun s : St => s.mem.peak) (k ())) :
    BudgetRel b (memWrite (·.charge (some b) n) >>= k) (memWrite (·.charge none n) >>= k) := by
  constructor
  · intro o s l y h hb
    have hu : (memWrite (·.charge none n) : M Unit).run o s =
        .ret [] (.ok (), s.setMem
          { s.mem with used := s.mem.used + n, peak := max s.mem.peak (s.mem.used + n) }) := by
      rw [run_memWrite, Budget.charge_none]
    rw [SemM.run_bind_ok hu, T.prepend_nil] at h
    have hpk := hk o _ l y h
    have hle : s.mem.used + n ≤ b :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hpk) hb
    have hB : (memWrite (·.charge (some b) n) : M Unit).run o s =
        .ret [] (.ok (), s.setMem
          { s.mem with used := s.mem.used + n, peak := max s.mem.peak (s.mem.used + n) }) := by
      rw [run_memWrite, charge_complete hle, Budget.charge_none]
    rw [SemM.run_bind_ok hB, T.prepend_nil]; exact h
  · intro o s l y h hr
    cases hc : s.mem.charge (some b) n with
    | error e =>
      have hB : (memWrite (·.charge (some b) n) : M Unit).run o s = .ret [] (.error e, s) := by
        rw [run_memWrite, hc]
      rw [SemM.run_bind_error hB] at h
      cases h
      unfold Mem.charge at hc
      split at hc
      · cases hc
      · cases hc; exact (hr rfl).elim
    | ok mm =>
      have hB : (memWrite (·.charge (some b) n) : M Unit).run o s =
          .ret [] (.ok (), s.setMem mm) := by
        rw [run_memWrite, hc]
      have hU : (memWrite (·.charge none n) : M Unit).run o s = .ret [] (.ok (), s.setMem mm) := by
        rw [run_memWrite, charge_sound hc]
      rw [SemM.run_bind_ok hB, T.prepend_nil] at h
      rw [SemM.run_bind_ok hU, T.prepend_nil]; exact h

/-- `allocaStep`'s placement and result never lower the peak: `Mem.alloca` keeps it, and a failed
placement keeps the state. -/
theorem peakMono_alloca (size align : Nat) (d : Bool) (c : Nat) :
    SemM.PeakMono (fun s : St => s.mem.peak)
      (liftMem (·.alloca size align d c) >>= fun p => (pure (Val.ptr (.val p)) : M Val)) := by
  refine SemM.peakMono_bind ?_ fun _ => SemM.peakMono_pure _
  intro o s l y h
  rw [run_liftMem] at h
  cases ha : s.mem.alloca size align d c with
  | error e => rw [ha] at h; cases h; exact Nat.le_refl _
  | ok r =>
    obtain ⟨p, mm⟩ := r
    rw [ha] at h; cases h
    exact Nat.le_of_eq (Budget.peak_alloca ha).symm

theorem allocaStep_rel (ρ : Env) (static startsDead : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (align : Nat) :
    BudgetRel b (allocaStep (cfg.withBudget (some b)) ρ static startsDead t cw count align)
      (allocaStep (cfg.withBudget none) ρ static startsDead t cw count align) := by
  rw [allocaStep.eq_1, allocaStep.eq_1]
  simp only [stackWrite_charge]
  budget_rel
  all_goals exact memWrite_charge_bind b _ (peakMono_alloca _ _ _ _)

theorem initFn_rel (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    BudgetRel b (initFn (cfg.withBudget (some b)) m f args site)
      (initFn (cfg.withBudget none) m f args site) := by
  rw [initFn.eq_1, initFn.eq_1]
  simp only [bindRoots_withBudget]
  budget_rel
  all_goals exact BudgetRel.bind_pure _ (memWrite_pushFrameB cfg b f)

/-- A variadic definition's entry (`vaInit`): the note and the layout read no budget, `initFn`'s
push charges (`initFn_rel`), the layout recorded keeps the memory. -/
theorem vaInit_rel (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    BudgetRel b (vaInit (cfg.withBudget (some b)) m f args site)
      (vaInit (cfg.withBudget none) m f args site) := by
  unfold vaInit
  budget_rel
  split <;>
  · refine BudgetRel.bind_same _ fun _ => ?_
    refine BudgetRel.bind_modify_pure ?_ (initFn_rel cfg b m _ _ _)
    intro _; rfl

theorem init_rel (m : Module) (c : CallTarget) :
    BudgetRel b (init (cfg.withBudget (some b)) m c) (init (cfg.withBudget none) m c) := by
  rw [init.eq_1, init.eq_1]
  generalize c.code = code
  cases code
  all_goals budget_rel
  all_goals first
    | with_reducible exact BudgetRel.bind_pure _ (initFn_rel cfg b m _ _ _)
    | with_reducible exact BudgetRel.bind_pure _ (vaInit_rel cfg b m _ _ _)

/-! ### A call's copies: the charge, then the peak kept -/

theorem peakMono_memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', f mm = .ok mm' → mm.peak ≤ mm'.peak) :
    SemM.PeakMono (fun s : St => s.mem.peak) (memWrite f : M Unit) := by
  intro o s l y h
  rw [run_memWrite] at h
  cases hm : f s.mem with
  | error e => rw [hm] at h; cases h; exact Nat.le_refl _
  | ok mm => rw [hm] at h; cases h; exact hf _ _ hm

theorem peakMono_memWrite_ok {f : Mem → Mem} (hf : ∀ mm, (f mm).peak = mm.peak) :
    SemM.PeakMono (fun s : St => s.mem.peak) (memWrite fun mm => .ok (f mm) : M Unit) :=
  peakMono_memWrite fun mm mm' h => by cases h; exact Nat.le_of_eq (hf mm).symm

theorem peakMono_liftMem {β : Type} {f : Mem → Except Outcome (β × Mem)}
    (hf : ∀ mm a mm', f mm = .ok (a, mm') → mm.peak ≤ mm'.peak) :
    SemM.PeakMono (fun s : St => s.mem.peak) (liftMem f : M β) := by
  intro o s l y h
  rw [run_liftMem] at h
  cases hm : f s.mem with
  | error e => rw [hm] at h; cases h; exact Nat.le_refl _
  | ok r => obtain ⟨a, mm⟩ := r; rw [hm] at h; cases h; exact hf _ _ _ hm

theorem peakMono_chooseInt : SemM.PeakMono (fun s : St => s.mem.peak) (chooseInt : M Nat) := by
  intro o s l y h
  obtain ⟨l', a, hr⟩ : ∃ l' a, SemM.run (chooseInt : M Nat) o s =
      .ret l' (.ok a, HasTicks.bump s .int) := ⟨_, _, rfl⟩
  rw [hr] at h; cases h; exact Nat.le_refl _

theorem peakMono_funcQ (m : Module) (f : FnId) :
    SemM.PeakMono (fun s : St => s.mem.peak) (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact SemM.peakMono_pure _
  · exact SemM.peakMono_throw _

theorem peakMono_declQ (m : Module) (d : DeclId) :
    SemM.PeakMono (fun s : St => s.mem.peak) (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact SemM.peakMono_pure _
  · exact SemM.peakMono_throw _

/-- The callee's return attributes are read. -/
theorem peakMono_retAttrs (m : Module) (t : CallTarget) :
    SemM.PeakMono (fun s : St => s.mem.peak) (t.retAttrs m : M ParamAttrs) := by
  unfold CallTarget.retAttrs
  cases t.code with
  | fn f => exact SemM.peakMono_bind (peakMono_funcQ m f) fun _ => SemM.peakMono_pure _
  | decl d => exact SemM.peakMono_bind (peakMono_declQ m d) fun _ => SemM.peakMono_pure _
  | block f l => exact SemM.peakMono_pure _

theorem peak_foldl_mem (f : Mem → Nat → Mem) (hf : ∀ mm y, (f mm y).peak = mm.peak) :
    ∀ (ys : List Nat) (mm : Mem), (ys.foldl f mm).peak = mm.peak
  | [], _ => rfl
  | y :: ys, mm => by rw [List.foldl_cons, peak_foldl_mem f hf ys, hf]

theorem peak_maskUnread (mm : Mem) (p : PPtr) (ur : List Nat) :
    (mm.maskUnread p ur).peak = mm.peak := by
  unfold Mem.maskUnread
  split
  · rfl
  · split
    · refine peak_foldl_mem _ (fun _ _ => ?_) _ _
      rfl
    · rfl

theorem peak_allocCopy {mm mm' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : mm.allocCopy size align bs c = .ok (p, mm')) : mm'.peak = mm.peak := by
  obtain ⟨x, -, -, rfl⟩ := Mem.allocCopy_eq_ok h
  rfl

/-- The post-read poison of a `byval` source keeps the peak. -/
theorem peakMono_poisonInits (pz : Option InitPz) :
    SemM.PeakMono (fun s : St => s.mem.peak) (poisonInits pz : M Unit) := by
  rcases pz with _ | ⟨b, sz, offs, nr⟩
  · exact SemM.peakMono_pure _
  · cases nr with
    | none => exact SemM.peakMono_pure _
    | some w => exact SemM.peakMono_throw _

/-- **The copies' placement and the store-backs keep the peak** (`makeCopies`). -/
theorem peakMono_makeCopies (pre : List ArgPre) : ∀ xs : List ArgPre,
    SemM.PeakMono (fun s : St => s.mem.peak) (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; exact SemM.peakMono_pure _
  | .val _ :: xs => by
    unfold makeCopies
    exact SemM.peakMono_bind (peakMono_makeCopies pre xs) fun _ => SemM.peakMono_pure _
  | .copy _ _ _ pz _ :: xs => by
    unfold makeCopies
    simp only [access_mem, memAccess_allocCopy]
    -- A copy the store-backs that overlap it change is `unsupported`.
    refine SemM.peakMono_bind ?_ fun _ => ?_
    · split
      · exact SemM.peakMono_pure _
      · exact SemM.peakMono_throw _
    refine SemM.peakMono_bind peakMono_chooseInt fun _ => ?_
    refine SemM.peakMono_bind (peakMono_liftMem fun _ _ _ h => Nat.le_of_eq (peak_allocCopy h).symm)
      fun q => ?_
    rw [stackWrite_noteCopy]
    refine SemM.peakMono_bind
      (peakMono_memWrite_ok (f := fun mm => { mm with copies := (mm.frames.length, q.blk) :: mm.copies })
        fun _ => rfl) fun _ => ?_
    refine SemM.peakMono_bind (peakMono_poisonInits pz) fun _ => ?_
    exact SemM.peakMono_bind (peakMono_makeCopies pre xs) fun _ => SemM.peakMono_pure _
  | .storeBack .. :: xs => by
    unfold makeCopies
    simp only [access_mem, memAccess_storeBack]
    refine SemM.peakMono_bind (peakMono_memWrite_ok fun mm => peak_maskUnread _ _ _) fun _ => ?_
    exact SemM.peakMono_bind (peakMono_makeCopies pre xs) fun _ => SemM.peakMono_pure _
  | .refused _ :: _ => by
    unfold makeCopies
    exact SemM.peakMono_throw _

theorem peakMono_forIn {γ β : Type} (xs : List γ) (b : β) {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, SemM.PeakMono (fun s : St => s.mem.peak) (f x b)) :
    SemM.PeakMono (fun s : St => s.mem.peak) (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact SemM.peakMono_pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact SemM.peakMono_bind (hf x b) fun r => by
      cases r
      · exact SemM.peakMono_pure _
      · exact ih _

/-- A call's note of a variadic definition's extra arguments (`vaNoteCall`) keeps the memory. -/
theorem peakMono_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    SemM.PeakMono (fun s : St => s.mem.peak) (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall
  repeat' (first
    | exact SemM.peakMono_pure _
    | (intro o s l y h; change T.ret [] _ = _ at h; cases h; exact Nat.le_refl _)
    | split)

theorem peakMono_get : SemM.PeakMono (fun s : St => s.mem.peak) (get : M St) := by
  intro o s l y h
  obtain ⟨l', a, hr⟩ : ∃ l' a, SemM.run (get : M St) o s = .ret l' (.ok a, s) := ⟨_, _, rfl⟩
  rw [hr] at h; cases h; exact Nat.le_refl _

/-- The marks of the hide LLVM exploits (`markNoModRef`) are flags. -/
theorem peakMono_markNoModRef (h : Bool) :
    SemM.PeakMono (fun s : St => s.mem.peak) (markNoModRef h : M Unit) := by
  unfold markNoModRef
  simp only [access_mem, memAccess_setNoModRef]
  exact SemM.peakMono_bind peakMono_get fun _ =>
    peakMono_memWrite_ok fun _ => Budget.peak_setNoModRef _ _

/-- A `tail` call's hide sets `hidden` flags and the marks of the hide LLVM exploits. -/
theorem peakMono_hideFrame (fn : Func) (ρ : Env) (h : Bool) :
    SemM.PeakMono (fun s : St => s.mem.peak) (hideFrame fn ρ h : M Unit) := by
  unfold hideFrame hideByval
  simp only [access_mem, memAccess]
  refine SemM.peakMono_bind (peakMono_memWrite_ok fun _ => Budget.peak_setFrameHidden h) fun _ => ?_
  refine SemM.peakMono_bind ?_ fun _ => peakMono_markNoModRef h
  refine SemM.peakMono_bind (peakMono_forIn _ _ fun x _ => ?_) fun _ => SemM.peakMono_pure _
  repeat' (first
    | exact SemM.peakMono_pure _
    | exact peakMono_memWrite_ok fun _ => rfl
    | refine SemM.peakMono_bind ?_ fun _ => ?_
    | split)

/-- **A call's copies' charge, then a computation that never lowers the peak** (their placement and
the rest of the step that suspends the frame): as `memWrite_charge_bind`. -/
theorem chargeCopies_bind_rel {α : Type} (n : Nat) {k : Unit → M α}
    (hk : SemM.PeakMono (fun s : St => s.mem.peak) (k ())) :
    BudgetRel b (chargeCopies (cfg.withBudget (some b)) n >>= k)
      (chargeCopies (cfg.withBudget none) n >>= k) := by
  unfold chargeCopies
  simp only [stackWrite_charge]
  try dsimp only
  split
  · exact BudgetRel.refl _
  · exact memWrite_charge_bind b n hk

/-- **`beginCall`, then a continuation that keeps the peak on a call target**: the budget is read
by the copies' charge only, before their placement (`chargeCopies_bind_rel`); an intrinsic's
arguments charge nothing. -/
theorem beginCall_bind_rel {α : Type} (m : Module) (fn : Func) (ρ : Env) (c : Call)
    {k : CallTarget ⊕ Val → M α}
    (hk : ∀ t, SemM.PeakMono (fun s : St => s.mem.peak) (k (.inl t))) :
    BudgetRel b (beginCall (cfg.withBudget (some b)) m fn ρ c >>= k)
      (beginCall (cfg.withBudget none) m fn ρ c >>= k) := by
  unfold beginCall evalCallArgs
  simp only [bind_assoc, chargeCopies_zero, copyCharge_withBudget, intrinsicExec_withBudget]
  repeat' (first
    | with_reducible exact BudgetRel.refl _
    | with_reducible refine BudgetRel.bind_same _ fun _ => ?_
    | with_reducible refine BudgetRel.ite (fun _ => ?_) (fun _ => ?_)
    | (split <;> try simp only [bind_assoc])
    | dsimp only)
  all_goals exact chargeCopies_bind_rel cfg b _ (SemM.peakMono_bind (peakMono_makeCopies _ _)
    fun _ => by
      simp only [pure_bind]
      exact SemM.peakMono_bind (peakMono_vaNoteCall _ _ _) fun _ => hk _)

/-- The step after a call target: a `tail` call's hide, the callee's return attributes, the
suspension. -/
macro "peak_mono" : tactic => `(tactic| repeat' (first
  | exact SemM.peakMono_pure _
  | exact peakMono_retAttrs _ _
  | exact peakMono_hideFrame _ _ _
  | refine SemM.peakMono_bind ?_ fun _ => ?_
  | split
  | dsimp only))

theorem fnStep_rel (m : Module) (fr : FnFrame) :
    BudgetRel b (fnStep (cfg.withBudget (some b)) m fr) (fnStep (cfg.withBudget none) m fr) := by
  rw [fnStep.eq_1, fnStep.eq_1]
  simp only [copyCharge_withBudget]
  refine BudgetRel.bind_same _ fun fn => BudgetRel.bind_same _ fun blk => ?_
  generalize blk.insts[fr.pc]? = oi
  rcases oi with _ | i
  · dsimp only
    split
    all_goals first
      | with_reducible exact BudgetRel.refl _
      | exact beginCall_bind_rel cfg b _ _ _ _ fun _ => by dsimp only; peak_mono
  · cases i
    all_goals dsimp only
    all_goals first
      | with_reducible exact BudgetRel.refl _
      | exact BudgetRel.bind_pure _ (allocaStep_rel cfg b _ _ _ _ _ _ _)
      | exact beginCall_bind_rel cfg b _ _ _ _ fun _ => by dsimp only; peak_mono

/-- **Every machine step agrees within the budget**: the only primitives that read the budget are
`initFn`'s frame push, its last effect; `allocaStep`'s charge, followed only by the placement,
which keeps the peak; and a call's copies' charge (`chargeCopies`), followed by their placement and
the rest of the step that suspends the frame, which keep the peak (`beginCall_bind_rel`). -/
theorem mstep_rel (m : Module) : ∀ x : MState CallTarget CallFrame Ret,
    BudgetRel b (mstep (sem (cfg.withBudget (some b)) m) x) (mstep (sem (cfg.withBudget none) m) x)
  | .call c st => by
    rw [mstep_call, mstep_call]
    exact (init_rel cfg b m c).map _
  | .exec (.fn fr) st => by
    rw [mstep_exec, mstep_exec]
    exact (fnStep_rel cfg b m fr).map _
  | .exec (.env e) st => by
    rw [mstep_exec, mstep_exec]
    show BudgetRel b (execK st <$> envStep _ m e) (execK st <$> envStep _ m e)
    rw [envStep_withBudget, envStep_withBudget]; exact BudgetRel.refl _
  | .ret r [] => by rw [mstep_ret_nil, mstep_ret_nil]; exact BudgetRel.refl _
  | .ret r (susp :: st) => by
    rw [mstep_ret_cons, mstep_ret_cons]
    cases susp
    · show BudgetRel b (retK st <$> fnResume m _ r) (retK st <$> fnResume m _ r)
      exact BudgetRel.refl _
    · show BudgetRel b (retK st <$> EnvFrame.resume _ r) (retK st <$> EnvFrame.resume _ r)
      exact BudgetRel.refl _

end

end Steps

/-! ## The machine step under the two budgets -/

section
variable [Who]

/-- The state a machine step ends in: the next configuration's, or the end's. -/
def resSt : MCfg ⊕ MEnd → St
  | .inl x => x.2
  | .inr r => r.2

end

section
variable {w : Who}

@[simp] theorem resSt_route (p : Except Outcome (MState CallTarget CallFrame Ret ⊕ Ret) × St) :
    resSt (route p) = p.2 := by
  obtain ⟨r, s⟩ := p; rcases r with e | x | r <;> rfl

end

section MachineStep
variable {cfg : SemCfg} {b : Nat} {m : Module} {o : Orc}

section
variable {w : Who}

/-- **Completeness of one machine step**: an unbounded step that ends with a high-water mark of at
most `b` is the step under budget `b`. -/
theorem machineStep_complete {x : MCfg} {es : List Event} {y : MCfg ⊕ MEnd}
    (h : SemM.machineStep (sem (cfg.withBudget none) m) o x = (es, y)) (hb : (resSt y).mem.peak ≤ b) :
    SemM.machineStep (sem (cfg.withBudget (some b)) m) o x = (es, y) := by
  obtain ⟨xs, xσ⟩ := x
  obtain ⟨l, ⟨r, σ'⟩, hu⟩ := SemM.mstep_noDiv (sem_total (cfg.withBudget none) m) xs o xσ
  rw [SemM.machineStep_eq_of_run hu] at h
  cases h
  rw [resSt_route] at hb
  exact SemM.machineStep_eq_of_run ((mstep_rel cfg b m xs).complete o xσ _ (r, σ') hu hb)

/-- **Soundness of one machine step**: a step under budget `b` that does not end the run in
`stackOverflow` is the unbounded step. -/
theorem machineStep_sound {x : MCfg} {es : List Event} {y : MCfg ⊕ MEnd}
    (h : SemM.machineStep (sem (cfg.withBudget (some b)) m) o x = (es, y))
    (hy : ∀ s, y ≠ .inr (.error .stackOverflow, s)) :
    SemM.machineStep (sem (cfg.withBudget none) m) o x = (es, y) := by
  obtain ⟨xs, xσ⟩ := x
  obtain ⟨l, ⟨r, σ'⟩, hb⟩ := SemM.mstep_noDiv (sem_total (cfg.withBudget (some b)) m) xs o xσ
  rw [SemM.machineStep_eq_of_run hb] at h
  cases h
  have hr : r ≠ .error .stackOverflow := by rintro rfl; exact hy σ' rfl
  exact SemM.machineStep_eq_of_run ((mstep_rel cfg b m xs).sound o xσ _ (r, σ') hb hr)

end

end MachineStep

/-! ## Safety within a budget -/

section
variable [Who]

/-- **A run ends in a stack overflow** (`Outcome.stackOverflow`: a charge exceeded the budget,
`Mem.charge`). -/
def HaltsOverflow (cfg : SemCfg) (m : Module) (o : Orc) (x₀ : MCfg) : Prop :=
  ∃ t s, (SemM.machineStep (sem cfg m) o).Halts x₀ t (.error .stackOverflow, s)

/-- **A call is safe within `b` bytes of stack**, as `cfg.cost` counts them (under the default
`FrameCost.ir`, the live bytes of `alloca`s and `byval` copies only: an IR bound, docs: termination
and progress, "Stack budgets"): under budget `b`, at every oracle, its run is `SafeCallAt` and never
ends in `stackOverflow`.

This is the claim at any configuration `cfg`. At the default `{}`, `noalias` on a definition's
parameters is checked exactly (docs: attributes and operand bundles, "noalias"): that claim is
`SafeCallWithinStrip` (`IR/Progress/Noalias.lean`), and with the alias metadata's judgement
`SafeCallWithin` (`IR/Progress/AliasMd.lean`). With `cfg.noaliasExact = false`, as at
`SemCfg.relaxed`, `noalias` is an unchecked assumption on callers (docs: attributes and operand
bundles, "noalias as a caller assumption"), and this claim may hold of a call that breaks it (as
`SafeCallRelaxed` does, `accum_alias_safe`); a module without `noalias` definitions moves from it to
the default (`SafeCallWithinStrip.of_relaxed`). -/
def SafeCallWithinAt (cfg : SemCfg) (b : Nat) (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallAt (cfg.withBudget (some b)) m c s₀ ∧
    ∀ o, ¬ HaltsOverflow (cfg.withBudget (some b)) m o (.call c [], s₀)

end

section
variable {w : Who}

/-- **Without a budget no run ends in `stackOverflow`**: no machine step raises it
(`noSO_mstep`). -/
theorem not_haltsOverflow {cfg : SemCfg} (hcfg : cfg.budget = none) (m : Module) (o : Orc)
    (x₀ : MCfg) : ¬ HaltsOverflow cfg m o x₀ := by
  rintro ⟨t, s, hh⟩
  generalize hr : ((Except.error Outcome.stackOverflow : Except Outcome Ret), s) = r at hh
  induction hh with
  | ret x es r hst =>
    subst hr
    obtain ⟨xs, xσ⟩ := x
    obtain ⟨l, ⟨r', σ'⟩, hu⟩ := SemM.mstep_noDiv (sem_total cfg m) xs o xσ
    rw [SemM.machineStep_eq_of_run hu] at hst
    rcases r' with e | x' | r'' <;> simp [route] at hst
    obtain ⟨-, rfl, rfl⟩ := hst
    exact noSO_mstep hcfg m xs o xσ l σ' hu
  | next x x' es t r _ _ ih => exact ih hr

end

section
variable [Who]

/-- **The run from `x₀` fits in `b` stack bytes**: at every oracle, every configuration it reaches
and every end has a stack high-water mark (`Mem.peak`) of at most `b`. The bound is on the absolute
`Mem.peak`, the start state's included (`reach` holds of the empty run): from a state whose `peak`
exceeds `b` (left by an earlier, deeper call) it fails even when the budgeted run does not
overflow, since `Mem.charge` tests only `used` (docs: termination and progress, "Stack budgets";
limits, "Valid programs the semantics rejects"). -/
structure StackBound (cfg : SemCfg) (m : Module) (b : Nat) (x₀ : MCfg) : Prop where
  reach : ∀ o t x, (SemM.machineStep (sem cfg m) o).Star x₀ t x → x.2.mem.peak ≤ b
  halts : ∀ o t r, (SemM.machineStep (sem cfg m) o).Halts x₀ t r → r.2.mem.peak ≤ b

end

section
variable {w : Who}

/-- `StackBound` from an invariant of the run that bounds the peak. -/
theorem StackBound.of_inv {cfg : SemCfg} {m : Module} {b : Nat} {x₀ : MCfg}
    (Inv : Orc → MCfg → Prop) (h₀ : ∀ o, Inv o x₀)
    (hstep : ∀ o x x' es, Inv o x → SemM.machineStep (sem cfg m) o x = (es, .inl x') → Inv o x')
    (hpeak : ∀ o x, Inv o x → x.2.mem.peak ≤ b)
    (hend : ∀ o x es r, Inv o x → SemM.machineStep (sem cfg m) o x = (es, .inr r) →
      r.2.mem.peak ≤ b) :
    StackBound cfg m b x₀ where
  reach o t x hs := hpeak o x (TStep.Star.inv (hstep o) hs (h₀ o))
  halts o t r hh := by
    have hx := h₀ o
    clear h₀
    induction hh with
    | ret x es r hs => exact hend o x es r hx hs
    | next x x' es t r hs _ ih => exact ih (hstep o x x' es hx hs)

end

/-! ## The lifting -/

section Lifting
variable {cfg : SemCfg} {b : Nat} {m : Module} {c : CallTarget} {s₀ : St}

section
variable {w : Who}

/-- Under a stack bound, the budgeted step sequence agrees with the unbounded one on every
configuration the unbounded run reaches. -/
theorem agreeOn_of_stackBound {x₀ : MCfg} (hb : StackBound (cfg.withBudget none) m b x₀)
    (o : Orc) :
    TStep.AgreeOn (SemM.machineStep (sem (cfg.withBudget (some b)) m) o)
      (SemM.machineStep (sem (cfg.withBudget none) m) o)
      (fun x => ∃ t, (SemM.machineStep (sem (cfg.withBudget none) m) o).Star x₀ t x) := by
  rintro x ⟨t, hs⟩
  rcases hu : SemM.machineStep (sem (cfg.withBudget none) m) o x with ⟨es, y⟩
  have hpk : (resSt y).mem.peak ≤ b := by
    rcases y with x' | r
    · exact hb.reach o _ x' (hs.trans (TStep.Star.single hu))
    · exact hb.halts o _ r (TStep.halts_of_star hs hu)
  have heq := machineStep_complete hu hpk
  refine ⟨heq, fun es' x' hst => ?_⟩
  rw [heq] at hst; cases hst
  exact ⟨_, hs.trans (TStep.Star.single hu)⟩

/-- Without a budget the step sequence agrees with the budgeted one on every configuration the
budgeted run reaches, if that run never ends in `stackOverflow`. -/
theorem agreeOn_of_noOverflow {x₀ : MCfg}
    (hno : ∀ o, ¬ HaltsOverflow (cfg.withBudget (some b)) m o x₀) (o : Orc) :
    TStep.AgreeOn (SemM.machineStep (sem (cfg.withBudget none) m) o)
      (SemM.machineStep (sem (cfg.withBudget (some b)) m) o)
      (fun x => ∃ t, (SemM.machineStep (sem (cfg.withBudget (some b)) m) o).Star x₀ t x) := by
  rintro x ⟨t, hs⟩
  rcases hB : SemM.machineStep (sem (cfg.withBudget (some b)) m) o x with ⟨es, y⟩
  have hy : ∀ s, y ≠ .inr (.error .stackOverflow, s) := by
    rintro s rfl
    exact hno o ⟨_, s, TStep.halts_of_star hs hB⟩
  have heq := machineStep_sound hB hy
  refine ⟨heq, fun es' x' hst => ?_⟩
  rw [heq] at hst; cases hst
  exact ⟨_, hs.trans (TStep.Star.single hB)⟩

/-- `cfg` without a budget is `cfg.withBudget none`. -/
theorem withBudget_none_of (hcfg : cfg.budget = none) : cfg.withBudget none = cfg := by
  cases cfg; simp only at hcfg; subst hcfg; rfl

/-- **Lifting** (docs: termination and progress, "Stack budgets"): a call that is safe without a
budget (`SafeCallAt`, stack exhaustion allowed) and whose run fits in `b` stack bytes (`StackBound`)
is safe within `b` bytes, where a stack overflow is bad. The budgeted run *is* the unbounded run: at
each configuration the unbounded run reaches, the budgeted machine step is the unbounded one
(`machineStep_complete`, through the memory-level `budget_complete` at the frame push and
`memWrite_charge_bind` at an `alloca`'s charge). -/
theorem safeCallWithinAt_of_safeCallAt (hcfg : cfg.budget = none) (hs : SafeCallAt cfg m c s₀)
    (hb : StackBound cfg m b (.call c [], s₀)) : SafeCallWithinAt cfg b m c s₀ := by
  rw [← withBudget_none_of hcfg] at hs hb
  have h0 : ∀ o, ∃ t, (SemM.machineStep (sem (cfg.withBudget none) m) o).Star (.call c [], s₀) t
      (.call c [], s₀) := fun _ => ⟨[], .refl _⟩
  refine ⟨fun o => ⟨fun hub => ?_, fun ⟨t, e, s, hh, he⟩ => ?_⟩,
    fun o ⟨t, s, hh⟩ => ?_⟩
  · have hag := agreeOn_of_stackBound hb o
    rcases hub with ⟨t, why, s, hh⟩ | hv | hv | hv | hv
    · exact (hs o).1 (.inl ⟨t, why, s, hag.halts hh (h0 o)⟩)
    · exact (hs o).1 (.inr (.inl (hag.actQuietDiv hv (h0 o))))
    · exact (hs o).1 (.inr (.inr (.inl (hv.of_agreeOn hag (h0 o)))))
    · exact (hs o).1 (.inr (.inr (.inr (.inl (hag.actNoReturn hv (h0 o))))))
    · exact (hs o).1 (.inr (.inl (hag.actQuietDiv hv.mpViol (h0 o))))
  · exact (hs o).2 ⟨t, e, s, (agreeOn_of_stackBound hb o).halts hh (h0 o), he⟩
  · exact not_haltsOverflow rfl m o _ ⟨t, s, (agreeOn_of_stackBound hb o).halts hh (h0 o)⟩

/-- **Safety within a budget implies safety without one**: a run that never overflows is the
unbounded run (`machineStep_sound`, through the memory-level `budget_sound`), so the budgeted
claim is the stronger one. -/
theorem SafeCallWithinAt.safeCallAt (hcfg : cfg.budget = none) (h : SafeCallWithinAt cfg b m c s₀) :
    SafeCallAt cfg m c s₀ := by
  rw [← withBudget_none_of hcfg]
  have h0 : ∀ o, ∃ t, (SemM.machineStep (sem (cfg.withBudget (some b)) m) o).Star
      (.call c [], s₀) t (.call c [], s₀) := fun _ => ⟨[], .refl _⟩
  refine fun o => ⟨fun hub => ?_, fun ⟨t, e, s, hh, he⟩ => ?_⟩
  · have hag := agreeOn_of_noOverflow h.2 o
    rcases hub with ⟨t, why, s, hh⟩ | hv | hv | hv | hv
    · exact (h.1 o).1 (.inl ⟨t, why, s, hag.halts hh (h0 o)⟩)
    · exact (h.1 o).1 (.inr (.inl (hag.actQuietDiv hv (h0 o))))
    · exact (h.1 o).1 (.inr (.inr (.inl (hv.of_agreeOn hag (h0 o)))))
    · exact (h.1 o).1 (.inr (.inr (.inr (.inl (hag.actNoReturn hv (h0 o))))))
    · exact (h.1 o).1 (.inr (.inl (hag.actQuietDiv hv.mpViol (h0 o))))
  · exact (h.1 o).2 ⟨t, e, s, (agreeOn_of_noOverflow h.2 o).halts hh (h0 o), he⟩

end

end Lifting

/-! ## Safety within a budget from a contract

The other route to `SafeCallWithinAt`, without `StackBound`: a total-correctness contract of the call
under the budgeted configuration itself, whose precondition says that every charge fits (the entry
rules' `FrameRoom`, `Spec/Call.lean`) and whose outcomes are neither bad, nor `exit`/traps, nor
`stackOverflow`, gives both halves at once. -/

section
variable {w : Who}

open Std.WP

/-- **`SafeCallWithinAt` from one total contract under the budget**: a total contract of
`Module.call` under `cfg.withBudget (some b)`, whose precondition holds of `s₀` and whose outcomes
(`EU`) are neither bad, nor `exit`/traps, nor `stackOverflow` (`oom` may stay allowed, as for an
`alloca`'s placement), gives safety within `b` bytes. -/
theorem safeCallWithinAt_of_triple_eu {cfg : SemCfg} {b : Nat} {m : Module} {c : CallTarget}
    {s₀ : St} {P : SemM.Assn St Event} {Q : Ret → SemM.Assn St Event}
    {EU : Outcome → St → List Event → Prop}
    (hEU : ∀ e s t, EU e s t → e.isBad = false ∧ e.leaves = false ∧ e ≠ .stackOverflow)
    (hP : ∀ o, P o s₀ []) (h : Triple (Module.call (cfg.withBudget (some b)) m c) P Q
      (EU, DivPost.total)) :
    SafeCallWithinAt cfg b m c s₀ := by
  refine ⟨safeCallAt_of_wp_total fun o => ?_, fun o ⟨t, s, hh⟩ => ?_⟩
  · exact Memory.wp_mono (fun _ _ _ _ _ => trivial)
      (fun e s t he => ⟨(hEU e s t he).1, (hEU e s t he).2.1⟩) (h.le_wp o s₀ [] (hP o))
  · have hw := h.le_wp o s₀ [] (hP o)
    rw [SemM.wp_eq] at hw
    rw [llvm_callBig_run_eq, TStep.run_of_halts _ hh] at hw
    exact (hEU _ _ _ hw).2.2 rfl

/-- The same from a contract that admits no outcome at all (`ET`, `Spec/Call.lean`). -/
theorem safeCallWithinAt_of_triple {cfg : SemCfg} {b : Nat} {m : Module} {c : CallTarget} {s₀ : St}
    {P : SemM.Assn St Event} {Q : Ret → SemM.Assn St Event} (hP : ∀ o, P o s₀ [])
    (h : Triple (Module.call (cfg.withBudget (some b)) m c) P Q
      ((fun _ _ _ => False), DivPost.total)) :
    SafeCallWithinAt cfg b m c s₀ :=
  safeCallWithinAt_of_triple_eu (fun _ _ _ h => h.elim) hP h

end

end IR

end LLVM2Lean
