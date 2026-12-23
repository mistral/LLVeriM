import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Ops.AddrsKeep
import Equiv.Whole.UBFreeVCNoHandlers

/-!
# Oracle independence (B), share J: lifting the walk's invariant to the address table

`SelfA`'s invariant `MemJ A ·.mem`
says nothing of `s.addrs`, so a pointer constant `@g` evaluated by `Const.eval` may point into `A`.
The fix strengthens the invariant by a predicate `K` of the address table (`AddrsA A`).
The address table is fixed after module initialisation: every primitive of a defined
function's step keeps it (`Equiv.Ops.AddrsKeep`, `Fixes StG.addrs`). So any `RSI I R x y` whose
two sides keep `addrs` holds under `fun s => I s ∧ K s.addrs`, for every `K` (`RSI.addrsK`). The
lemmas below are stated for an arbitrary `K` and do not depend on the wording of `AddrsA`.
The amended relation is `SelfAA A = SelfAK A (AddrsA A)`: `SelfA.toAA`
lifts a table-keeping `SelfA` piece (`init_selfAA`, `leave_selfAA`, `resume_selfAA`), and
`SelfAA.ofAddrs` lets a `SelfAA` piece read `AddrsA A` at its start state.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

/-- **The lift**: a renaming simulation whose two sides keep the address table holds under the
invariant strengthened by any predicate `K` of the address table. -/
theorem RSI.addrsK {α β : Type} {I : St → Prop} {R : α → β → Prop} {x : M α} {y : M β}
    (K : Addrs → Prop) (h : RSI I R x y) (hx : Fixes StG.addrs x) (hy : Fixes StG.addrs y) :
    RSI (fun s => I s ∧ K s.addrs) R x y := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases h o o' s s' l r t he hI.1 hI'.1 hs hr with h1 | h1 | ⟨r', t', hy', hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy', hR, ht, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩)
    · rw [hx.run hr]; exact hI.2
    · rw [hy.run hy']; exact hI'.2

/-- `Pres` form of the lift. -/
theorem Pres.addrsK {α : Type} {I : St → Prop} {x : M α} (K : Addrs → Prop) (h : Pres I x)
    (hx : Fixes StG.addrs x) : Pres (fun s => I s ∧ K s.addrs) x := by
  intro o s l r t hI hr
  exact ⟨h o s l r t hI.1 hr, by rw [hx.run hr]; exact hI.2⟩

/-- **Changing `K`**: a simulation under `I ∧ K` gives one under `I ∧ K'` for any `K'` that
implies `K`, when both sides keep the address table (`K'` is then kept too). -/
theorem RSI.addrsK_mono {α β : Type} {I : St → Prop} {R : α → β → Prop} {x : M α} {y : M β}
    {K K' : Addrs → Prop} (hK : ∀ a, K' a → K a) (h : RSI (fun s => I s ∧ K s.addrs) R x y)
    (hx : Fixes StG.addrs x) (hy : Fixes StG.addrs y) :
    RSI (fun s => I s ∧ K' s.addrs) R x y := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases h o o' s s' l r t he ⟨hI.1, hK _ hI.2⟩ ⟨hI'.1, hK _ hI'.2⟩ hs hr with
    h1 | h1 | ⟨r', t', hy', hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy', hR, ht, ⟨h3.1, ?_⟩, ⟨h4.1, ?_⟩⟩)
    · rw [hx.run hr]; exact hI.2
    · rw [hy.run hy']; exact hI'.2

/-- **The amended walk relation**: `SelfA` under `MemJ A ·.mem ∧ K ·.addrs`. -/
def SelfAK {α : Type} (A : List BlockId) (K : Addrs → Prop) (P : α → Prop) (x : M α) : Prop :=
  RSI (fun s => MemJ A s.mem ∧ K s.addrs) (fun a b => a = b ∧ P a) x x

/-- `SelfA` of a program that keeps the address table gives `SelfAK` at every `K`. -/
theorem SelfA.addrsK {α : Type} {A : List BlockId} {P : α → Prop} {x : M α} (K : Addrs → Prop)
    (h : SelfA A P x) (hx : Fixes StG.addrs x) : SelfAK A K P x :=
  RSI.addrsK K h hx hx

/-- Renamed states have the same address table (`St.blind` changes only the memory). -/
theorem StRen.addrs_eq {s s' : St} (h : StRen s s') : s.addrs = s'.addrs :=
  by have := congrArg StG.addrs h; simpa [St.blind, StG.setMem] using this

/-- **Using `K` at the start**: to prove a simulation under `I ∧ K ·.addrs` of programs that keep
the address table, it suffices to prove it under `I` with the table frozen to an `a` with `K a`
(renamed start states share their table, `StRen.addrs_eq`). This is how a share reads `AddrsA`
to show that a constant `@g` avoids `A`. -/
theorem RSI.ofAddrs {α β : Type} {I : St → Prop} {R : α → β → Prop} {x : M α} {y : M β}
    (K : Addrs → Prop) (h : ∀ a, K a → RSI (fun s => I s ∧ s.addrs = a) R x y)
    (hx : Fixes StG.addrs x) (hy : Fixes StG.addrs y) :
    RSI (fun s => I s ∧ K s.addrs) R x y := by
  intro o o' s s' l r t he hI hI' hs hr
  have hss := hs.addrs_eq
  rcases h s.addrs hI.2 o o' s s' l r t he ⟨hI.1, rfl⟩ ⟨hI'.1, hss.symm⟩ hs hr with
    h1 | h1 | ⟨r', t', hy', hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy', hR, ht, ⟨h3.1, ?_⟩, ⟨h4.1, ?_⟩⟩)
    · rw [hx.run hr]; exact hI.2
    · rw [hy.run hy', ← hss]; exact hI.2

/-- `SelfAK` from the frozen-table form. -/
theorem SelfAK.ofAddrs {α : Type} {A : List BlockId} {P : α → Prop} {x : M α} (K : Addrs → Prop)
    (h : ∀ a, K a → RSI (fun s => MemJ A s.mem ∧ s.addrs = a) (fun a b => a = b ∧ P a) x x)
    (hx : Fixes StG.addrs x) : SelfAK A K P x :=
  RSI.ofAddrs K h hx hx

section
variable [Who]

/-! ## The frame-level pieces keep the address table

The step pieces named by the shares, through `Equiv.Ops.AddrsKeep`. -/

theorem fixes_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes StG.addrs (IR.init cfg m c : M CallFrame) := Equiv.Ops.AddrsKeep.akeeps_init cfg m c

theorem fixes_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes StG.addrs (fnStep cfg m fr : M StepRes) := Equiv.Ops.AddrsKeep.akeeps_fnStep cfg m fr

theorem fixes_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes StG.addrs (fnResume m fr r) := Equiv.Ops.AddrsKeep.akeeps_fnResume m fr r

theorem fixes_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes StG.addrs (beginCall cfg m fn ρ c) := Equiv.Ops.AddrsKeep.akeeps_beginCall cfg m fn ρ c

theorem fixes_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.addrs (leave fn ρ r) :=
  Equiv.Ops.AddrsKeep.akeeps_leave fn ρ r

theorem fixes_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes StG.addrs (takeJump fn fr ρ vis pushed j) :=
  Equiv.Ops.AddrsKeep.akeeps_takeJump fn fr ρ vis pushed j

/-- **Share C under the amended invariant**: `InitStmt` gives `init` at `MemJ A ∧ K`, for every
`K` (`IR.init` keeps the address table, `akeeps_init`). -/
theorem init_selfK (hC : InitStmt) (K : Addrs → Prop) :
    ∀ (cfg : SemCfg) (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
      ∀ c : CallTarget, CTAvoidM m A c → SelfAK A K (CFAvoid m A) (IR.init cfg m c : M CallFrame) :=
  fun cfg m A hm hd c hc => (hC cfg m A hm hd c hc).addrsK K (fixes_init cfg m c)

/-! ## At `AddrsA`

`SelfAA A = SelfAK A (AddrsA A)` definitionally. The pieces stated with `SelfA` that keep the
address table (`init`, `leave`, `fnResume`) lift to `SelfAA`; a piece stated with `SelfAA` may be
proved with the table frozen to an `a` with `AddrsA A a` (`SelfAA.ofAddrs`). -/

theorem SelfAA.ofSelfAK {α : Type} {A : List BlockId} {P : α → Prop} {x : M α}
    (h : SelfAK A (AddrsA A) P x) : SelfAA A P x := h

theorem SelfAA.toSelfAK {α : Type} {A : List BlockId} {P : α → Prop} {x : M α}
    (h : SelfAA A P x) : SelfAK A (AddrsA A) P x := h

/-- `SelfA` of a program that keeps the address table gives `SelfAA`. -/
theorem SelfA.toAA {α : Type} {A : List BlockId} {P : α → Prop} {x : M α} (h : SelfA A P x)
    (hx : Fixes StG.addrs x) : SelfAA A P x :=
  h.addrsK (AddrsA A) hx

/-- `SelfAA` from the frozen-table form: a share may assume the start states' table is a fixed
`a` with `AddrsA A a`, e.g. to show that a constant `@g` or `null` avoids `A`. -/
theorem SelfAA.ofAddrs {α : Type} {A : List BlockId} {P : α → Prop} {x : M α}
    (h : ∀ a, AddrsA A a → RSI (fun s => MemJ A s.mem ∧ s.addrs = a) (fun a b => a = b ∧ P a) x x)
    (hx : Fixes StG.addrs x) : SelfAA A P x :=
  SelfAK.ofAddrs (AddrsA A) h hx

/-- **Share C at `SelfAA`**: `InitStmt` gives `init` under `MemJ A ∧ AddrsA A`. -/
theorem init_selfAA (hC : InitStmt) :
    ∀ (cfg : SemCfg) (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
      ∀ c : CallTarget, CTAvoidM m A c → SelfAA A (CFAvoid m A) (IR.init cfg m c : M CallFrame) :=
  fun cfg m A hm hd c hc => (hC cfg m A hm hd c hc).toAA (fixes_init cfg m c)

/-- **Share K's `leave` at `SelfAA`**. -/
theorem leave_selfAA (hL : LeaveStmt) :
    ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
      ∀ (fn : Func) (ρ : Env) (r : Ret), fn ∈ m.funcs.toList → EnvAvoidL A fn ρ →
        RetAvoid A r →
        SelfAA A (fun x : StepRes => match x with
            | .inl f => CFAvoid m A f | .inr (.inl r) => RetAvoid A r
            | .inr (.inr (t, f)) => CTAvoidM m A t ∧ CFAvoid m A f)
          (leave fn ρ r : M StepRes) :=
  fun m A hm hd fn ρ r hfn hρ hr => (hL m A hm hd fn ρ r hfn hρ hr).toAA (fixes_leave fn ρ r)

/-- **Share K's `fnResume` at `SelfAA`**. -/
theorem resume_selfAA (hR : ResumeStmt) :
    ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
      ∀ (fr : FnFrame) (r : Ret), CFAvoid m A (.fn fr) → RetAvoid A r →
        SelfAA A (fun x : CallFrame ⊕ Ret => match x with
            | .inl f => CFAvoid m A f | .inr r => RetAvoid A r)
          (fnResume m fr r : M (CallFrame ⊕ Ret)) :=
  fun m A hm hd fr r hf hr => (hR m A hm hd fr r hf hr).toAA (fixes_fnResume m fr r)

/-! ## The frame-level invariant `InvB`

`SelfB A = RSI (InvB A) …` adds `St.atexit.handlers = []` to `SelfAA`'s invariant. A piece that
preserves it on both sides (`IR.Preserves`) lifts (`RSI.preserve`); the frame-level pieces do:
`init`, `fnStep`, `fnResume` and `leave` keep `St.atexit` (`IR.keeps_*`), `envStep` keeps
`handlers = []` under `DeclsBuiltin`, `EnvFrame.resume` always. -/

/-- **The lift by a preserved predicate**: a renaming simulation whose two sides preserve `Q` holds
under `I ∧ Q`. -/
theorem RSI.preserve {α β : Type} {I : St → Prop} {R : α → β → Prop} {x : M α} {y : M β}
    (Q : St → Prop) (h : RSI I R x y) (hx : Preserves Q x) (hy : Preserves Q y) :
    RSI (fun s => I s ∧ Q s) R x y := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases h o o' s s' l r t he hI.1 hI'.1 hs hr with h1 | h1 | ⟨r', t', hy', hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy', hR, ht, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩)
    · have := hx.run o s hI.2; rw [hr] at this; exact this
    · have := hy.run o' s' hI'.2; rw [hy'] at this; exact this

/-- `SelfB` is `SelfAA` under `handlers = []`. -/
theorem SelfB.ofAA {α : Type} {A : List BlockId} {P : α → Prop} {x : M α} (h : SelfAA A P x)
    (hx : Preserves (fun s => s.atexit.handlers = []) x) : SelfB A P x := by
  intro o o' s s' l r t he hI hI' hs hr
  rcases RSI.preserve (fun s => s.atexit.handlers = []) h hx hx o o' s s' l r t he
      ⟨⟨hI.1, hI.2.1⟩, hI.2.2⟩ ⟨⟨hI'.1, hI'.2.1⟩, hI'.2.2⟩ hs hr with
    h1 | h1 | ⟨r', t', hy', hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r', t', hy', hR, ht, ⟨h3.1.1, h3.1.2, h3.2⟩, ⟨h4.1.1, h4.1.2, h4.2⟩⟩)

/-- `SelfB` from a `SelfAA` piece that keeps the exit state. -/
theorem SelfB.ofAA_fixes {α : Type} {A : List BlockId} {P : α → Prop} {x : M α}
    (h : SelfAA A P x) (hx : Fixes StG.atexit x) : SelfB A P x :=
  SelfB.ofAA h (preserves_of_fixes hx fun a : ExitState => a.handlers = [])

/-- `SelfB` from a `SelfA` piece that keeps the address table and the exit state. -/
theorem SelfB.ofA {α : Type} {A : List BlockId} {P : α → Prop} {x : M α} (h : SelfA A P x)
    (ha : Fixes StG.addrs x) (hx : Fixes StG.atexit x) : SelfB A P x :=
  SelfB.ofAA_fixes (h.toAA ha) hx

end

end Equiv.Whole.UBFreeOracleIndepB
