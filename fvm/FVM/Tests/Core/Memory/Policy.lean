import FVM.Tests.Core.Memory.Bridge
import FVM.Core.Memory.Policy

/-!
# Tests for `FVM.Core.Memory.Policy`

The toy memory of `FVM.Tests.Core.Memory.Toy` in a language state with a policy component: a budget
of writes (`PSt.budget`). The policy requests are a family with one constructor (`WReq.write`,
answered by `Unit`), so every policy here has one answer type. The policy `budget` grants a write
while the budget lasts and spends one unit; it does not read the global part. The policy `capped`
reads the global part (the toy's capacity), as an access policy that judges an access by global
facts would.

* the policed store runs as the check says, and a refusal leaves the budget and the cell as they
  were (`#guard`s);
* `budget` is blind (`budget_blind`), so a policed store is unknown code (`ViaRun.ofPolicy`,
  `policed_store_via`); `capped` is not (`capped_not_blind`), and neither is its step
  (`capped_step_not_blind`: replacing the memory turns a grant into a refusal), so neither
  `ViaRun.ofPolicy` nor `ViaRun.pres` admits it. It would be unknown code through an observing
  request of the global part (`ViaRun.ofPolicyObs`), but the toy has no request that answers its
  global part;
* any policy through an observing request (`ViaRun.observePolicy`): `below10` judges a write by
  the cell's old value, which the observing request `cellObs` reads with a load (`below10_via`);
* both verdicts, then both writes (`Policy.both`): `spendBelow` spends a unit of the budget and
  checks the capacity; at capacity it refuses with the budget unspent (`spendBelow_full`);
* the rule for a policed access (`LTriple.policed`): from budget `n + 1` and the cell owned,
  the policed store leaves budget `n` and the new value (`policed_store`); the policy step's own
  rule with the policy state named (`LTriple.policy_eq`, `budget_step`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Memory.Policy

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy MemModel MProp

/-- A language state: the toy memory and a budget of writes. -/
structure PSt where
  mem : TM
  budget : Nat

/-- The lens onto the memory. -/
def L : Lens PSt TM :=
  ⟨PSt.mem, fun m s => { s with mem := m }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The policy component: the budget. -/
def A : Lens PSt Nat :=
  ⟨PSt.budget, fun p s => { s with budget := p }, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The budget and the memory are disjoint components. -/
theorem disj : LensDisjoint L A := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Writing the budget and writing the memory commute (what `ViaRun.ofPolicy` asks). -/
theorem set_comm (p : Nat) (m : TM) (s : PSt) : A.set p (L.set m s) = L.set m (A.set p s) := rfl

/-- The requests: a write at a location, answered by nothing. -/
inductive WReq : Type → Type
  | write (l : Nat × Nat) : WReq Unit

/-- **A budget of writes**: a write is granted while the budget lasts. -/
def budget : Policy Nat (Nat × Nat) WReq String := fun p _ r =>
  match p, r with
  | 0, _ => .error "write budget spent"
  | n + 1, .write _ => .ok (n, ())

/-- **A policy that reads the global part**: a write is granted below the capacity. -/
def capped : Policy Nat (Nat × Nat) WReq String := fun p g r =>
  match r with
  | .write _ => if g.1 < g.2 then .ok (p, ()) else .error "at capacity"

/-- The policy's errors as the toy language's errors. -/
def ιp (_ : String) : TErr := .trap

/-- A store policed by the budget. -/
def policedStore (l : Nat × Nat) (v : Nat) : SemM TErr PSt Unit Unit :=
  policyStep L A ιp budget (.write l) >>= fun _ => memOp L id (TOp.store l v)

/-- A memory with block `0` of length `2`. -/
def m₀ : TM := ⟨fun b => if b = 0 then some 2 else none, fun _ _ => 0, 1, 4⟩

#guard (match (policedStore (0, 1) 7).run Orc.zero ⟨m₀, 1⟩ with
  | .ret _ (.ok (), s) => s.budget == 0 && s.mem.data 0 1 == 7
  | _ => false)

#guard (match (policedStore (0, 1) 7).run Orc.zero ⟨m₀, 0⟩ with
  | .ret _ (.error .trap, s) => s.budget == 0 && s.mem.data 0 1 == 0
  | _ => false)

/-! ## Unknown code -/

theorem budget_blind : budget.Blind := fun _ _ _ _ => rfl

/-- `capped` reads the global part: two global parts give two verdicts. -/
theorem capped_not_blind : ¬ capped.Blind := by
  intro h
  have := h 0 (0, 1) (1, 1) (.write (0, 0))
  simp [capped] at this

/-- A state the `capped` policy grants: next block `1`, capacity `4`. -/
def ps0 : PSt := ⟨m₀, 3⟩

/-- A memory at capacity: next block `4`, capacity `4`. -/
def mfull : TM := ⟨fun _ => none, fun _ _ => 0, 4, 4⟩

/-- **`capped`'s step is not blind to the memory**: from `ps0` it grants, from `ps0` with the
memory replaced by one at capacity it refuses. -/
theorem capped_step_not_blind (l : Nat × Nat) :
    ¬ MemBlind L (policyStep L A ιp capped (.write l) : SemM TErr PSt Unit Unit) := by
  intro h
  have h1 : (policyStep L A ιp capped (.write l) : SemM TErr PSt Unit Unit).run Orc.zero ps0 =
      .ret [] (.ok (), A.set 3 ps0) := rfl
  have h2 := h Orc.zero ps0 mfull [] (.ok ()) (A.set 3 ps0) h1
  have h3 : (policyStep L A ιp capped (.write l) : SemM TErr PSt Unit Unit).run Orc.zero
      (L.set mfull ps0) = .ret [] (.error TErr.trap, L.set mfull ps0) := rfl
  rw [h3] at h2
  injection h2 with _ h2
  injection h2 with h2 _
  cases h2

/-- **A store policed by a blind policy is unknown code.** -/
theorem policed_store_via (l : Nat × Nat) (v : Nat) : ViaRun L id (policedStore l v) :=
  .bind _ _ (ViaRun.ofPolicy disj budget_blind set_comm) fun _ => .op _

/-- So it keeps the invariant and the capacity, a `GRel`-stable global fact (`ViaRun.keeps`). -/
theorem policed_store_keeps_cap (l : Nat × Nat) (v c : Nat) :
    Triple (policedStore l v) (fun _ s _ => Wf (L.get s) ∧ (glob (L.get s)).2 = c)
      (fun _ _ s _ => Wf (L.get s) ∧ (glob (L.get s)).2 = c)
      (fun _ s _ => Wf (L.get s) ∧ (glob (L.get s)).2 = c, fun _ => True) :=
  (policed_store_via l v).keeps (fun g => g.2 = c) (fun _ _ h hr => hr.2.trans h) _
    fun _ => admissible_const_true

/-! ## Any policy, through an observing request -/

/-- **A policy that judges a write by the cell's old value**: granted below `10`. -/
def below10 : Policy Nat Nat WReq String := fun p v r =>
  match r with
  | .write _ => if v < 10 then .ok (p, ()) else .error "cell full"

/-- The observing request: a write's check reads the cell written, with a load. -/
def cellObs {β : Type} : WReq β → TOp Nat
  | .write l => TOp.load l

/-- **The observed step is unknown code**, though its check reads a cell. -/
theorem below10_via (l : Nat × Nat) :
    ViaRun L id (policyStepObs L id A ιp cellObs below10 (.write l) : SemM TErr PSt Unit Unit) :=
  ViaRun.observePolicy disj cellObs set_comm

#guard (match (policyStepObs L id A ιp cellObs below10 (.write (0, 1)) :
    SemM TErr PSt Unit Unit).run Orc.zero ⟨m₀, 1⟩ with
  | .ret _ (.ok (), s) => s.budget == 1 | _ => false)

#guard (match (policyStepObs L id A ιp cellObs below10 (.write (0, 1)) :
    SemM TErr PSt Unit Unit).run Orc.zero ⟨⟨m₀.len, fun _ _ => 10, 1, 4⟩, 1⟩ with
  | .ret _ (.error .trap, _) => true | _ => false)

/-! ## Both verdicts, then both writes -/

/-- The guard: a write spends a unit of the budget. -/
def spend {β : Type} (p : Nat) (_ : Nat × Nat) (_ : WReq β) : Except String (Nat → Nat) :=
  match p with
  | 0 => .error "write budget spent"
  | _ + 1 => .ok (· - 1)

/-- The check that answers: below the capacity; it writes nothing. -/
def below {β : Type} (_ : Nat) (g : Nat × Nat) (r : WReq β) :
    Except String ((Nat → Nat) × β) :=
  match r with
  | .write _ => if g.1 < g.2 then .ok (id, ()) else .error "at capacity"

/-- **Both checks**, with both verdicts taken before either writes. -/
def spendBelow : Policy Nat (Nat × Nat) WReq String := Policy.both spend below

/-- **A refusal by the second check writes nothing**: at capacity the budget is not spent. -/
theorem spendBelow_full (n : Nat) (l : Nat × Nat) (o : Orc) :
    (policyStep L A ιp spendBelow (.write l) : SemM TErr PSt Unit Unit).run o ⟨mfull, n + 1⟩ =
      .ret [] (.error .trap, ⟨mfull, n + 1⟩) :=
  run_policyStep_error (e := "at capacity") rfl

#guard (match (policyStep L A ιp spendBelow (.write (0, 1)) : SemM TErr PSt Unit Unit).run
    Orc.zero ⟨m₀, 1⟩ with
  | .ret _ (.ok (), s) => s.budget == 0 | _ => false)

#guard (match (policyStep L A ιp spendBelow (.write (0, 1)) : SemM TErr PSt Unit Unit).run
    Orc.zero ⟨m₀, 0⟩ with
  | .ret _ (.error .trap, s) => s.budget == 0 | _ => false)

/-! ## The rules -/

/-- **The policy step with the budget named**: from budget `n + 1`, the step grants and leaves
budget `n`; a fact on the memory passes. -/
theorem budget_step (n : Nat) (l : Nat × Nat) (F : MProp Nat (Nat × Nat) Nat Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr PSt Unit) (D : DivPost Unit) :
    LTriple L (policyStep L A ιp budget (.write l) : SemM TErr PSt Unit Unit)
      (fun _ s _ res => (A.get s = n + 1 ∧ True ∧ True) ∧ F res)
      (fun v _ s _ res => (v = () ∧ A.get s = n ∧ True ∧ True) ∧ F res) QE D :=
  LTriple.policy_eq disj (φ := fun _ => True) (G := fun _ _ _ => True) (fun _ _ => rfl)
    (fun _ _ _ _ _ => trivial) F

/-- **A whole policed access** (`LTriple.policed`): from budget `n + 1` and the cell owned, the
policed store leaves budget `n` and the cell holding the new value. -/
theorem policed_store (n : Nat) (l : Nat × Nat) (x v : Nat)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr PSt Unit) (D : DivPost Unit) :
    LTriple L (policedStore l v)
      (fun _ s _ res => (A.get s = n + 1 ∧ True) ∧ cellPt l Perm.full x res)
      (fun _ _ s _ res => (A.get s = n ∧ True) ∧ cellPt l Perm.full v res) QE D :=
  LTriple.policed disj (φ := fun _ => True) (ψ := fun _ _ => True) (fun _ _ => rfl)
    (fun _ => TOp.store l v) (Bridge.store_localG l x v) (fun _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ hf => hf.elim)

end FVM.Tests.Core.Memory.Policy
