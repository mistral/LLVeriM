import FVM.Core.Effects.BudgetRel
import FVM.Core.Effects.Walk
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Effects.BudgetRel`

A toy step with a stack budget over `SemM Err St Nat`: the state holds the bytes in use and their
high-water mark, a charge under budget `some b` raises `overflow` beyond `b` (before charging), and
the unbounded charge never raises it. The budgeted step and the unbounded one are related within
the budget (`SemM.BudgetRel`): the charge alone (`charge_rel`), then the charge followed by a
continuation that keeps the peak (`step_rel`, the rule `bind`), under a shared prefix
(`bind_same`), a `map` and a branch (`ite`), by the rules and by the walker; and one machine step
(`machineStep_complete`).

Then a frame semantics with a budget, the toy language of `FVM.Tests.Core.Machine.Toy` whose `init`
charges a frame (`semB`): its machine steps are related within the budget (`mstep_rel`), its
primitives never diverge, and its unbounded machine steps keep the peak (`peakMono_mstep`). So the
theorems on runs apply to its calls: the relation itself on the big step (`call_rel`), the cases
(`BudgetRel.callBig_cases`), soundness (`BudgetRel.callBig_sound`), divergence, completeness of a
run within the budget, contracts carried from one budget to the other
(`BudgetRel.callBig_triple_of_unbounded`, `BudgetRel.callBig_triple_of_bounded`), and a halting
step sequence of the unbounded machine read on the budgeted one (`BudgetRel.agreeOn_of_within`),
and a run that stays within the budget by an invariant (`RunWithin.of_inv`).
They apply to the machine from any configuration too (`BudgetRel.runM_rel`, `BudgetRel.runM_cases`,
`BudgetRel.runM_complete`). The `#guard`s show a run that overflows after a prefix of the unbounded
run's events.
-/

open Std.WP

namespace FVM.Tests.Core.Effects.BudgetRel

open FVM FVM.SemM

/-- Bytes in use and their high-water mark (ghost). -/
structure St where
  used : Nat
  peak : Nat
  deriving Repr, BEq

inductive Err where
  | overflow
  | other
  deriving Repr, BEq, DecidableEq

abbrev BM := SemM Err St Nat

/-- The overflow outcome. -/
def over (e : Err) : Prop := e = .overflow

/-- The state after charging `n` bytes. -/
def St.charged (s : St) (n : Nat) : St := ⟨s.used + n, max s.peak (s.used + n)⟩

/-- Charge `n` bytes under budget `B`: beyond the budget, raise `overflow` before charging. -/
def charge (B : Option Nat) (n : Nat) : BM Unit :=
  get >>= fun s => match B with
    | none => set (s.charged n)
    | some b => if s.used + n ≤ b then set (s.charged n) else throw .overflow

/-- Release `n` bytes: the peak stays. -/
def release (n : Nat) : BM Unit := modify fun s => { s with used := s.used - n }

/-- A step: charge a frame, emit an event, release the frame, return a value. -/
def step (B : Option Nat) : BM Nat :=
  charge B 8 >>= fun _ => SemM.emit 1 >>= fun _ => release 8 >>= fun _ => pure 7

/-! ## Runs -/

def obs (x : BM Nat) (s : St := ⟨0, 0⟩) : Option (List Nat × Bool × Nat) :=
  (x.run Orc.zero s).toOption.map fun (l, r, s) =>
    (l, (match r with | .ok _ => true | .error _ => false), s.peak)

#guard obs (step none) == some ([1], true, 8)
#guard obs (step (some 8)) == some ([1], true, 8)
#guard obs (step (some 7)) == some ([], false, 0)
#guard obs (step (some 16)) ⟨8, 8⟩ == some ([1], true, 16)
#guard obs (step none) ⟨8, 8⟩ == some ([1], true, 16)

/-! ## The charge -/

theorem run_charge_none (n : Nat) (o : Orc) (s : St) :
    (charge none n).run o s = .ret [] (.ok (), s.charged n) := rfl

theorem run_charge_some (b n : Nat) (o : Orc) (s : St) :
    (charge (some b) n).run o s =
      if s.used + n ≤ b then .ret [] (.ok (), s.charged n) else .ret [] (.error .overflow, s) := by
  by_cases h : s.used + n ≤ b <;>
    simp [charge, h, SemM.run_bind, SemM.run_get, SemM.run_set, SemM.run_throw]

/-- **The budgeted charge is related to the unbounded charge.** -/
theorem charge_rel (b n : Nat) : BudgetRel St.peak over b (charge (some b) n) (charge none n) := by
  constructor
  · intro o s l y h hb
    rw [run_charge_none] at h
    cases h
    have hn : s.used + n ≤ b := Nat.le_trans (Nat.le_max_right _ _) hb
    rw [run_charge_some, ite_eq_left hn]
  · intro o s l y h hy
    rw [run_charge_some] at h
    rw [run_charge_none]
    by_cases hn : s.used + n ≤ b
    · rw [ite_eq_left hn] at h; exact h
    · rw [ite_eq_right hn] at h
      cases h
      exact absurd (show over .overflow from rfl) hy

/-! ## The rest of the step keeps the peak -/

theorem rest_peakMono :
    PeakMono St.peak (SemM.emit 1 >>= fun _ => release 8 >>= fun _ => pure 7 : BM Nat) := by
  intro o s l y h
  simp only [release, SemM.run_bind, SemM.run_emit, SemM.run_modify, SemM.run_pure, T.ret_bind,
    T.prepend_ret] at h
  cases h
  exact Nat.le_refl _

/-- **The budgeted step is related to the unbounded step** (`bind`). -/
theorem step_rel (b : Nat) : BudgetRel St.peak over b (step (some b)) (step none) :=
  (charge_rel b 8).bind (fun _ => .refl _) (fun _ => rest_peakMono)

/-- A shared prefix, a `map` and a branch, by the rules. -/
theorem prog_rel (b : Nat) (c : Bool) :
    BudgetRel St.peak over b
      (release 4 >>= fun _ => if c then (· + 1) <$> step (some b) else pure 0)
      (release 4 >>= fun _ => if c then (· + 1) <$> step none else pure 0) :=
  .bind_same _ fun _ => .ite (fun _ => (step_rel b).map _) (fun _ => .refl _)

/-- The same, by the walker: the structural rules are registered (`@[semwalk]`), `step_rel` is a
leaf here. -/
example (b : Nat) (c : Bool) :
    BudgetRel St.peak over b
      (release 4 >>= fun _ => if c then (· + 1) <$> step (some b) else pure 0)
      (release 4 >>= fun _ => if c then (· + 1) <$> step none else pure 0) := by
  have := step_rel b
  semwalk

/-- The walker leaves open the pair it cannot relate: two different charges. -/
example (b : Nat) : BudgetRel St.peak over b (release 4 >>= fun _ => charge (some b) 8)
    (release 4 >>= fun _ => charge none 8) := by
  semwalk
  exact charge_rel b 8

/-- Soundness in the form `≠`, for an overflow that is one outcome. -/
example (b : Nat) (o : Orc) (s : St) (l : List Nat) (y : Except Err Nat × St)
    (h : (step (some b)).run o s = .ret l y) (hy : y.1 ≠ .error .overflow) :
    (step none).run o s = .ret l y :=
  BudgetRel.sound_of_ne (e := Err.overflow) (step_rel b) h hy

/-- Completeness at one run: the unbounded step from 8 bytes in use ends at peak 16, so it is the
step under budget 16. -/
example : (step (some 16)).run Orc.zero ⟨8, 8⟩ = .ret [1] (.ok 7, ⟨8, 16⟩) :=
  (step_rel 16).complete Orc.zero ⟨8, 8⟩ [1] (.ok 7, ⟨8, 16⟩) rfl (by decide)

/-! ## One machine step -/

/-- A frame semantics whose primitives are related to themselves takes, within the budget, the
step it takes unbounded: the statement of `machineStep_complete`, instantiated. -/
example {C Fr R : Type} (F : FrameSem BM C Fr R) (hF : F.PrimsNoDivAll) (b : Nat) (o : Orc)
    {x : MState C Fr R × St} {es : List Nat} {y : (MState C Fr R × St) ⊕ (Except Err R × St)}
    (h : machineStep F o x = (es, y)) (hb : St.peak (BudgetRel.resSt y) ≤ b) :
    machineStep F o x = (es, y) :=
  BudgetRel.machineStep_complete (over := over) hF (fun _ => .refl _) h hb

/-! ## A frame semantics with a budget

One frame semantics per setting (docs: machine layer, "Three rules for a frame semantics", rule 1).
`semB cfg` is the toy language of `FVM.Tests.Core.Machine.Toy` over `SemM String St Nat` with a
stack budget `cfg : Option Nat`: a push charges a frame's bytes and raises `"stackOverflow"` beyond
the budget, a return gives them back. -/

/-- The toy language's monad: an outcome is a message, a tick emits an event. -/
abbrev BudM := SemM String St Nat

instance : Tests.Core.Machine.Toy.ToyEff BudM where
  fail w := throw w
  tick v := SemM.emit v
  fail_bind _ _ := rfl

section Frames

open FVM.Tests.Core.Machine.Toy

/-- The overflow outcome of the toy language. -/
def overS (e : String) : Prop := e = "stackOverflow"

/-- Bytes charged per frame. -/
def frameCost : Nat := 8

/-- Give a frame's bytes back at a return. -/
def pop : BudM Unit := modify fun s => { s with used := s.used - frameCost }

/-- Charge a push: beyond the budget, raise `stackOverflow` before charging. -/
def push (cfg : Option Nat) : BudM Unit :=
  get >>= fun s => if cfg.any (· < s.used + frameCost) then throw "stackOverflow"
    else set (s.charged frameCost)

/-- Give the frame's bytes back when a frame step returns. -/
def popOnRet : Frame ⊕ (Nat ⊕ (Call × Frame)) → BudM Unit
  | .inr (.inl _) => pop
  | _ => pure ()

/-- The toy language with a stack budget. -/
def semB (cfg : Option Nat) : FrameSem BudM Call Frame Nat where
  init c := push cfg >>= fun _ => init prog c
  fstep fr := fstep prog fr >>= fun x => popOnRet x >>= fun _ => pure x
  resume fr v := pure (.inl (fr.resume v))

def obsB (x : BudM Nat) : Option (List Nat × (String ⊕ Nat) × Nat) :=
  (x.run Orc.zero ⟨0, 0⟩).toOption.map fun (l, r, s) =>
    (l, (match r with | .ok v => .inr v | .error e => .inl e), s.peak)

-- `fact 3` nests 4 frames: peak 32 bytes, so a budget of 32 changes nothing.
#guard obsB (callBig (semB none) (0, [3])) == some ([1, 1, 2], .inr 6, 32)
#guard obsB (callBig (semB (some 32)) (0, [3])) == some ([1, 1, 2], .inr 6, 32)
-- With 31 bytes the fourth push overflows, before any event.
#guard obsB (callBig (semB (some 31)) (0, [3])) == some ([], .inl "stackOverflow", 24)
-- `twice 3` overflows inside its second callee, after the events `[1, 1]` of the first callee and
-- of the tick of its result, a prefix of the unbounded run's events (`BudgetRel.callBig_cases`).
#guard obsB (callBig (semB (some 24)) (6, [3])) == some ([1, 1], .inl "stackOverflow", 24)
#guard obsB (callBig (semB none) (6, [3])) == some ([1, 1, 1, 1, 2, 6], .inr 7, 40)

theorem push_run (cfg : Option Nat) (o : Orc) (s : St) :
    (push cfg).run o s =
      if cfg.any (· < s.used + frameCost) then .ret [] (.error "stackOverflow", s)
      else .ret [] (.ok (), s.charged frameCost) := by
  unfold push
  rw [SemM.run_bind]
  show T.prepend [] (SemM.run (if _ then _ else _) o s) = _
  split <;> rfl

/-- **The charge**: the budgeted push is related to the unbounded one. -/
theorem push_rel (b : Nat) : BudgetRel St.peak overS b (push (some b)) (push none) := by
  constructor
  · intro o s l y h hb
    rw [push_run] at h
    simp only [Option.any_none, Bool.false_eq_true, ite_false, T.ret.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn : ¬ b < s.used + frameCost := by
      have := Nat.le_trans (Nat.le_max_right s.peak (s.used + frameCost)) hb; omega
    rw [push_run]; simp [hn]
  · intro o s l y h hy
    rw [push_run] at h ⊢
    simp only [Option.any_none, Bool.false_eq_true, ite_false]
    simp only [Option.any_some, decide_eq_true_eq] at h
    split at h
    · cases h; exact absurd rfl hy
    · exact h

/-! ### The rest of each primitive keeps the peak -/

theorem peakMono_init (c : Call) : PeakMono St.peak (init prog c : BudM _) := by
  unfold init
  split
  · exact SemM.peakMono_throw _
  · exact SemM.peakMono_pure _

theorem peakMono_fstep (fr : Frame) : PeakMono St.peak (fstep prog fr : BudM _) := by
  unfold fstep
  split
  · exact SemM.peakMono_throw _
  · split
    · rename_i i _
      cases i with
      | op => exact SemM.peakMono_pure _
      | tick => exact SemM.peakMono_bind (SemM.peakMono_emit _) fun _ => SemM.peakMono_pure _
      | call => exact SemM.peakMono_pure _
    · exact SemM.peakMono_pure _

theorem peakMono_popOnRet (x : Frame ⊕ (Nat ⊕ (Call × Frame))) :
    PeakMono St.peak (popOnRet x) := by
  rcases x with _ | _ | _
  · exact SemM.peakMono_pure _
  · intro o s l y h; cases h; exact Nat.le_refl _
  · exact SemM.peakMono_pure _

theorem peakMono_push : PeakMono St.peak (push none) := by
  intro o s l y h
  rw [push_run] at h
  simp only [Option.any_none, Bool.false_eq_true, ite_false, T.ret.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Nat.le_max_left _ _

/-- **Every unbounded machine step keeps the peak.** -/
theorem peakMono_mstep (x : MState Call Frame Nat) : PeakMono St.peak (mstep (semB none) x) := by
  match x with
  | .call c st =>
    exact SemM.peakMono_map _ (SemM.peakMono_bind peakMono_push fun _ => peakMono_init c)
  | .exec fr st =>
    exact SemM.peakMono_map _ (SemM.peakMono_bind (peakMono_fstep fr) fun x =>
      SemM.peakMono_bind (peakMono_popOnRet x) fun _ => SemM.peakMono_pure _)
  | .ret r [] => exact SemM.peakMono_pure _
  | .ret r (susp :: st) => exact SemM.peakMono_map _ (SemM.peakMono_pure _)

/-- **Every machine step is related within the budget**: the push is the only charge, followed in
`init` by a computation that keeps the peak; everything else is the same computation under both
budgets. -/
theorem mstep_rel (b : Nat) (x : MState Call Frame Nat) :
    BudgetRel St.peak overS b (mstep (semB (some b)) x) (mstep (semB none) x) := by
  match x with
  | .call c st => exact ((push_rel b).bind (fun _ => .refl _) fun _ => peakMono_init c).map _
  | .exec fr st => exact .refl _
  | .ret r [] => exact .refl _
  | .ret r (susp :: st) => exact .refl _

/-! ### The primitives never diverge -/

theorem primsNoDivAll (cfg : Option Nat) : (semB cfg).PrimsNoDivAll where
  init c o := SemM.noDiv_bind (fun s => by rw [push_run]; split <;> exact ⟨_, _, rfl⟩) fun _ s => by
    show ∃ l y, SemM.run (init prog c) o s = _
    unfold init; split <;> exact ⟨_, _, rfl⟩
  fstep fr o := by
    refine SemM.noDiv_bind (fun s => ?_) fun x => SemM.noDiv_bind (fun s => ?_) fun _ =>
      SemM.noDiv_pure _ o
    · show ∃ l y, SemM.run (fstep prog fr) o s = _
      unfold fstep
      split
      · exact ⟨_, _, rfl⟩
      · split
        · rename_i i _
          cases i <;> exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
    · rcases x with _ | _ | _ <;> exact ⟨_, _, rfl⟩
  resume _ _ o := SemM.noDiv_pure _ o

/-! ### The theorems on calls -/

/-- **The relation on the big step**: every unbounded machine step keeps the peak, so the two calls
are related as two versions of one computation (`BudgetRel.callBig_rel`). -/
theorem call_rel (b : Nat) (c : Call) :
    BudgetRel St.peak overS b (callBig (semB (some b)) c) (callBig (semB none) c) :=
  SemM.BudgetRel.callBig_rel (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) peakMono_mstep c

/-- The cases: the budgeted call is the unbounded one, or it overflows after a prefix of the
unbounded call's events (`BudgetRel.callBig_cases`). -/
example (b : Nat) (c : Call) (o : Orc) (s : St) :
    (callBig (semB (some b)) c).run o s = (callBig (semB none) c).run o s ∨
      ∃ l x l' e s', (machineStep (semB none) o).Star (.call c [], s) l x ∧
        machineStep (semB (some b)) o x = (l', .inr (.error e, s')) ∧ overS e ∧
        (callBig (semB (some b)) c).run o s = .ret (l ++ l') (.error e, s') ∧
        (callBig (semB none) c).run o s = T.prepend l ((machineStep (semB none) o).run x) :=
  SemM.BudgetRel.callBig_cases (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) o c s

/-- Soundness: a budgeted call that ends in an outcome other than the overflow, here a missing
function, is the unbounded call (`BudgetRel.callBig_sound`). -/
example (b : Nat) (c : Call) (o : Orc) (s s' : St) (l : List Nat)
    (h : (callBig (semB (some b)) c).run o s = .ret l (.error "no function", s')) :
    (callBig (semB none) c).run o s = .ret l (.error "no function", s') :=
  SemM.BudgetRel.callBig_sound (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) h
    (by simp [overS])

/-- Divergence: the budgeted call diverges only as the unbounded one does. -/
example (b : Nat) (c : Call) (o : Orc) (s : St) (t : Str Nat)
    (h : (callBig (semB (some b)) c).run o s = .div t) : (callBig (semB none) c).run o s = .div t :=
  SemM.BudgetRel.callBig_div (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) h

/-- Completeness without a monotone peak: a run that stays within the budget (`RunWithin`) is the
budgeted run, whether it halts or not. -/
example (b : Nat) (c : Call) (o : Orc) (s : St)
    (hb : RunWithin St.peak b (semB none) o (.call c [], s)) :
    (callBig (semB (some b)) c).run o s = (callBig (semB none) c).run o s :=
  SemM.BudgetRel.callBig_complete (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) hb

/-- A contract of the unbounded call holds of the budgeted call, with the overflow allowed: here an
unbounded call that raises no outcome gives a budgeted call that raises only the overflow. -/
example (b : Nat) (c : Call) (P : Assn St Nat) (Q : Nat → Assn St Nat) (D : DivPost Nat)
    (h : Triple (callBig (semB none) c) P Q (fun _ _ _ => False, D)) :
    Triple (callBig (semB (some b)) c) P Q (fun e _ _ => overS e ∨ False, D) :=
  SemM.BudgetRel.callBig_triple_of_unbounded (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) h

/-- A contract of the budgeted call that excludes the overflow holds of the unbounded call, with no
bound on the unbounded run. -/
example (b : Nat) (c : Call) (P : Assn St Nat) (Q : Nat → Assn St Nat) (D : DivPost Nat)
    (h : Triple (callBig (semB (some b)) c) P Q (fun e _ _ => ¬ overS e, D)) :
    Triple (callBig (semB none) c) P Q (fun e _ _ => ¬ overS e, D) :=
  SemM.BudgetRel.callBig_triple_of_bounded (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) h
    fun _ _ _ he hne => hne he

/-- On step sequences: within the budget, a step sequence of the unbounded machine that halts is
one of the budgeted machine (`agreeOn_of_within`, read backwards by `TStep.AgreeOn.symm`). -/
example (b : Nat) (c : Call) (o : Orc) (s : St) (t : List Nat) (r : Except String Nat × St)
    (hb : RunWithin St.peak b (semB none) o (.call c [], s))
    (h : (machineStep (semB none) o).Halts (.call c [], s) t r) :
    (machineStep (semB (some b)) o).Halts (.call c [], s) t r :=
  (SemM.BudgetRel.agreeOn_of_within (primsNoDivAll _) (mstep_rel b) hb).symm.halts h ⟨[], .refl _⟩

/-- A frame semantics whose primitives leave the state as it is. -/
def semKeep : FrameSem BudM Nat Nat Nat where
  init c := pure c
  fstep fr := pure (.inr (.inl fr))
  resume _ r := pure (.inr r)

/-- **A run within the budget, from an invariant** (`RunWithin.of_inv`): no machine step of
`semKeep` changes the state, so every configuration and end of its run has the start's peak, within
any budget that the start's peak is within. -/
example (b : Nat) (o : Orc) (x₀ : MState Nat Nat Nat × St) (h : x₀.2.peak ≤ b) :
    RunWithin St.peak b semKeep o x₀ := by
  refine RunWithin.of_inv (fun x => x.2 = x₀.2) rfl ?_ (fun x hx => hx ▸ h) ?_
  · rintro ⟨_ | _ | ⟨_, _ | _⟩, s⟩ x' es rfl hs <;> cases hs <;> rfl
  · rintro ⟨_ | _ | ⟨_, _ | _⟩, s⟩ es r rfl hs <;> cases hs <;> exact h

/-! ### The theorems on the machine, from any configuration -/

/-- **The relation on the machine** (`BudgetRel.runM_rel`), of which `call_rel` is the form from a
call on the empty stack. -/
example (b : Nat) (s : MState Call Frame Nat) :
    BudgetRel St.peak overS b (runM (semB (some b)) s) (runM (semB none) s) :=
  SemM.BudgetRel.runM_rel (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) peakMono_mstep s

/-- The cases on the machine (`BudgetRel.runM_cases`). -/
example (b : Nat) (s : MState Call Frame Nat) (o : Orc) (s₀ : St) :
    (runM (semB (some b)) s).run o s₀ = (runM (semB none) s).run o s₀ ∨
      ∃ l x l' e s', (machineStep (semB none) o).Star (s, s₀) l x ∧
        machineStep (semB (some b)) o x = (l', .inr (.error e, s')) ∧ overS e ∧
        (runM (semB (some b)) s).run o s₀ = .ret (l ++ l') (.error e, s') ∧
        (runM (semB none) s).run o s₀ = T.prepend l ((machineStep (semB none) o).run x) :=
  SemM.BudgetRel.runM_cases (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) o s s₀

/-- Completeness on the machine, from a configuration whose unbounded run stays within the budget
(`BudgetRel.runM_complete`). -/
example (b : Nat) (s : MState Call Frame Nat) (o : Orc) (s₀ : St)
    (hb : RunWithin St.peak b (semB none) o (s, s₀)) :
    (runM (semB (some b)) s).run o s₀ = (runM (semB none) s).run o s₀ :=
  SemM.BudgetRel.runM_complete (primsNoDivAll _) (primsNoDivAll _) (mstep_rel b) hb

end Frames

end FVM.Tests.Core.Effects.BudgetRel
