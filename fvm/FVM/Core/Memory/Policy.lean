import FVM.Core.Memory.Prog

/-!
# An access policy around a memory handler

Part of the memory layer's account of memory shared with other code (docs: memory layer,
"Memory shared with other code"; memory layer, "Access policies"). A language may judge each
memory access against state of its own before the handler runs it: the access policy. Its step
reads the policy state and what the policy request needs of the memory, and returns an error or a
new policy state and the policy request's **answer**. The access then runs the memory request that
the answer selects, the answer among its arguments. So an access is

  `policyStep ; memOp (op answer)`.

This module states that shape over any `MemModel` and gives it the rules of the program logic:

1. **The policy state** is a component of the language state, reached by a lens
   `A : Lens σ PS`; the rules ask it to be disjoint from the memory lens `L` (`LensDisjoint L A`:
   writing through either leaves what the other reads). What it holds is the language's: a part
   local to the running thread, a part that threads share, or both.
2. `Policy PS G Req Err'`: a deterministic check of a policy request `r : Req β` against the
   policy state and a value `g : G` read from the memory, giving an error or a new policy state and
   an answer of the policy request's own type `β`, as a memory request `Op β` does. One policy
   serves policy requests with different answers (accesses, frees, a call's entry and exit); a
   family whose policy requests all have one answer type gives a policy with one answer type.
3. `policyStep`: the check at the memory's global part, as a program on `σ`; `run_policyStep`,
   `wp_policyStep`. An error writes nothing: the step fails with the state it started from
   (`run_policyStep_error`).
4. `memPres_policyStep`, `policyStep_noDiv`: the step leaves the memory alone and never diverges.
   Unknown code: the step reads the global part outside the handler, so it is not in general blind
   to the memory. An **observing request** `obs r` is the memory request that reads what the check
   of the policy request `r` needs; the observed step is that memory request, then the check at its
   answer (`policyStepObs`, `policyStepAt`). When the two lenses are disjoint and writing the
   policy state and writing the memory commute, the check at a given value is blind to the memory
   (`memBlind_policyStepAt`), so the observed step is unknown code for every policy and observing
   request (`ViaRun.observePolicy`), and, for a lawful model, a program built from observed steps
   and the requests that their answers select keeps `Wf` and every `GRel`-stable global fact
   (`ViaRun.keeps`): the policy's read of the memory is a request, not a read outside the
   handler. The policy step is the case of an observing request that never fails, answers the
   global part and leaves the memory as it is (`observe_policyStepAt`, `ViaRun.ofPolicyObs`);
   under the same two conditions, a policy that does not read the global part (`Policy.Blind`)
   needs no observing request (`ViaRun.ofPolicy`).
5. `LTriple.policy`: the local rule. The owned memory passes unchanged; the policy state is
   described by a pure fact on the state (a separate assertion), not owned, and the precondition's
   facts must give the postcondition after a grant and the error assertion after a refusal.
   `LTriple.policy_eq` is its form where the precondition fixes the verdict to a grant.
6. `LTriple.policyThen`: the policy step then any continuation, proved at the answer of the grant
   that the precondition fixes; `LTriple.policed`: its case for the memory request that the answer
   selects, from that request's `LocalG` (`LTriple.memOp`): the rule for a policed access.
-/

namespace FVM.Memory

open FVM.SemM MemModel MProp Std.WP

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-- **An access policy**: a deterministic check of a policy request `r : Req β` against the policy
state and a value `g : G` read from the memory, giving an error or a new policy state and the
policy request's answer, of type `β`. The value read is the memory's global part (`policyStep`) or
the answer of the observing request that the policy request selects (`policyStepObs`). -/
abbrev Policy (PS G : Type) (Req : Type → Type) (Err' : Type) :=
  {β : Type} → PS → G → Req β → Except Err' (PS × β)

variable {PS : Type} {Req : Type → Type} {Err' : Type}

/-- **The policy step** on the language state: the check at the current policy state and global
part; on success the new policy state is written and the answer returned; on failure the error
is injected by `ιp` and the state is left as it was. No event. The policy state is reached by the
lens `A`; the rules ask it to be disjoint from the memory's (`LensDisjoint L A`). -/
def policyStep (L : Lens σ μ) (A : Lens σ PS) (ιp : Err' → ε)
    (pol : Policy PS Γ Req Err') {β : Type} (r : Req β) : SemM ε σ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match pol (A.get s) (glob (L.get s)) r with
    | .ok (p', d) => (.ok d, A.set p' s)
    | .error e => (.error (ιp e), s))

/-- **The policy step at a given value** `g` read from the memory: the check at the current policy
state and `g`, which reads no memory. -/
def policyStepAt {G : Type} (A : Lens σ PS) (ιp : Err' → ε) (pol : Policy PS G Req Err')
    {β : Type} (r : Req β) (g : G) : SemM ε σ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match pol (A.get s) g r with
    | .ok (p', d) => (.ok d, A.set p' s)
    | .error e => (.error (ιp e), s))

/-- **The observed policy step**: the memory read that the policy request needs, as a memory
request, the observing request `obs r`, then the check at its answer. The policy step is the case
of an observing request that never fails, answers the global part and leaves the memory as it is
(`observe_policyStepAt`). -/
def policyStepObs {G : Type} (L : Lens σ μ) (ι : Err → ε) (A : Lens σ PS) (ιp : Err' → ε)
    (obs : {β : Type} → Req β → Op G) (pol : Policy PS G Req Err') {β : Type} (r : Req β) :
    SemM ε σ E β :=
  memOp L ι (obs r) >>= fun g => policyStepAt A ιp pol r g

/-- A policy whose verdict does not depend on the value read from the memory. -/
def Policy.Blind {G : Type} (pol : Policy PS G Req Err') : Prop :=
  ∀ {β : Type} p g g' (r : Req β), pol p g r = pol p g' r

/-- **Both verdicts, then both writes**: a policy judged by two checks at the same policy state
and read value. The first gives an error or a change to the policy state, the second an error or
a change and the answer. On two successes the first change is applied, then the second; an error
of either writes nothing, as for every policy. A check written as a guard that changes the policy
state, followed by the check that answers, is this policy when both verdicts are taken before
either write (`run_policyStepAt_both`, `policyStep_both`). -/
def Policy.both {G : Type} (c₁ : {β : Type} → PS → G → Req β → Except Err' (PS → PS))
    (c₂ : {β : Type} → PS → G → Req β → Except Err' ((PS → PS) × β)) : Policy PS G Req Err' :=
  fun p g r => match c₁ p g r, c₂ p g r with
    | .ok u₁, .ok (u₂, d) => .ok (u₂ (u₁ p), d)
    | .error e, _ => .error e
    | .ok _, .error e => .error e

section Step

variable {L : Lens σ μ} {A : Lens σ PS} {ιp : Err' → ε} {pol : Policy PS Γ Req Err'}
  {β : Type} {r : Req β}

theorem run_policyStep (o : Orc) (s : σ) :
    (policyStep L A ιp pol r : SemM ε σ E β).run o s =
      T.ret [] (match pol (A.get s) (glob (L.get s)) r with
        | .ok (p', d) => (.ok d, A.set p' s)
        | .error e => (.error (ιp e), s)) := rfl

/-- **An error writes nothing**: when the check fails, the step fails with the state it started
from. -/
theorem run_policyStep_error {e : Err'} {o : Orc} {s : σ}
    (h : pol (A.get s) (glob (L.get s)) r = .error e) :
    (policyStep L A ιp pol r : SemM ε σ E β).run o s = T.ret [] (.error (ιp e), s) := by
  rw [run_policyStep, h]

/-- **Both verdicts, then both writes**, as a program: the policy step of `Policy.both c₁ c₂` reads
the state, takes both verdicts at the policy state and the global part it read, and on two
successes writes the first change and then the second; an error of either is thrown with nothing
written. A language's check written in this shape is the policy step. -/
theorem policyStep_both (c₁ : {β : Type} → PS → Γ → Req β → Except Err' (PS → PS))
    (c₂ : {β : Type} → PS → Γ → Req β → Except Err' ((PS → PS) × β)) :
    (policyStep L A ιp (Policy.both c₁ c₂) r : SemM ε σ E β) = (do
      let s ← get
      match c₁ (A.get s) (glob (L.get s)) r, c₂ (A.get s) (glob (L.get s)) r with
      | .ok u₁, .ok (u₂, d) =>
        modify fun t => A.set (u₁ (A.get t)) t
        modify fun t => A.set (u₂ (A.get t)) t
        pure d
      | .error e, _ => throw (ιp e)
      | .ok _, .error e => throw (ιp e)) :=
  SemM.ext fun o s => by
    rw [run_policyStep, run_bind]
    have hget : (get : SemM ε σ E σ).run o s = .ret [] (.ok s, s) := rfl
    rw [hget, T.ret_bind]
    simp only [Policy.both]
    cases c₁ (A.get s) (glob (L.get s)) r with
    | error e => cases c₂ (A.get s) (glob (L.get s)) r <;> rfl
    | ok u₁ =>
      cases c₂ (A.get s) (glob (L.get s)) r with
      | error e => rfl
      | ok ud =>
        obtain ⟨u₂, d⟩ := ud
        have hw : A.set (u₂ (A.get (A.set (u₁ (A.get s)) s))) (A.set (u₁ (A.get s)) s) =
            A.set (u₂ (u₁ (A.get s))) s := by rw [A.get_set, A.set_set]
        exact congrArg (fun t => T.ret [] ((Except.ok d : Except ε β), t)) hw.symm

theorem wp_policyStep (Q : β → Assn σ E) (EU : ε → σ → List E → Prop) (D : DivPost E)
    (o : Orc) (s : σ) (h : List E) :
    wp (policyStep L A ιp pol r : SemM ε σ E β) Q (EU, D) o s h =
      match pol (A.get s) (glob (L.get s)) r with
      | .ok (p', d) => Q d o (A.set p' s) h
      | .error e => EU (ιp e) s h := by
  rw [wp_eq, run_policyStep]
  cases pol (A.get s) (glob (L.get s)) r with
  | ok pd => obtain ⟨p', d⟩ := pd; simp
  | error e => simp

/-- **The policy step leaves the memory alone.** -/
theorem memPres_policyStep (hA : LensDisjoint L A) :
    MemPres L (policyStep L A ιp pol r : SemM ε σ E β) := by
  intro o s l res s' h
  rw [run_policyStep] at h
  revert h
  cases pol (A.get s) (glob (L.get s)) r with
  | ok pd => obtain ⟨p', d⟩ := pd; intro h; cases h; exact hA.get_setT _ _
  | error e => intro h; cases h; rfl

/-- The policy step never diverges. -/
theorem policyStep_noDiv (o : Orc) (s : σ) (t : Str E) :
    (policyStep L A ιp pol r : SemM ε σ E β).run o s ≠ .div t := by
  rw [run_policyStep]; intro h; cases h

/-- **A policy step that does not read the global part is blind to the memory**, when the two
lenses are disjoint and writing the policy state and writing the memory commute (as two fields of a
record do). -/
theorem memBlind_policyStep (hA : LensDisjoint L A) (hpol : pol.Blind)
    (hc : ∀ p m s, A.set p (L.set m s) = L.set m (A.set p s)) :
    MemBlind L (policyStep L A ιp pol r : SemM ε σ E β) := by
  intro o s m l res s' h
  rw [run_policyStep] at h ⊢
  rw [hA.getT_set, L.get_set, hpol (A.get s) (glob m) (glob (L.get s)) r]
  revert h
  cases pol (A.get s) (glob (L.get s)) r with
  | ok pd =>
    obtain ⟨p', d⟩ := pd; intro h; cases h
    exact congrArg (fun s => T.ret [] (_, s)) (hc _ _ _)
  | error e => intro h; cases h; rfl

/-- **Unknown code may police its accesses** with a policy that does not read the global part,
when the two lenses are disjoint and writing the policy state and writing the memory commute: the
policy step is a `ViaRun` piece (`pres`), so, for a lawful model, a program built from such
policed accesses keeps `Wf` and every `GRel`-stable global fact (`ViaRun.keeps`). Any policy,
given a request that never fails, answers the global part and leaves the memory as it is:
`ViaRun.ofPolicyObs`. -/
theorem ViaRun.ofPolicy {ι : Err → ε} (hA : LensDisjoint L A) (hpol : pol.Blind)
    (hc : ∀ p m s, A.set p (L.set m s) = L.set m (A.set p s)) :
    ViaRun L ι (policyStep L A ιp pol r : SemM ε σ E β) :=
  .pres _ (memBlind_policyStep hA hpol hc) policyStep_noDiv

end Step

/-! ### Any policy, through an observing request -/

section Obs

variable {G : Type} {L : Lens σ μ} {A : Lens σ PS} {ιp : Err' → ε}
  {pol : Policy PS G Req Err'} {β : Type} {r : Req β}

theorem run_policyStepAt (g : G) (o : Orc) (s : σ) :
    (policyStepAt A ιp pol r g : SemM ε σ E β).run o s =
      T.ret [] (match pol (A.get s) g r with
        | .ok (p', d) => (.ok d, A.set p' s)
        | .error e => (.error (ιp e), s)) := rfl

/-- **Both verdicts, then both writes, at a given value**: an error of either check fails with the
state the step started from; two successes write the first change, then the second. -/
theorem run_policyStepAt_both (c₁ : {β : Type} → PS → G → Req β → Except Err' (PS → PS))
    (c₂ : {β : Type} → PS → G → Req β → Except Err' ((PS → PS) × β)) (g : G) (o : Orc) (s : σ) :
    (policyStepAt A ιp (Policy.both c₁ c₂) r g : SemM ε σ E β).run o s =
      T.ret [] (match c₁ (A.get s) g r, c₂ (A.get s) g r with
        | .ok u₁, .ok (u₂, d) => (.ok d, A.set (u₂ (u₁ (A.get s))) s)
        | .error e, _ => (.error (ιp e), s)
        | .ok _, .error e => (.error (ιp e), s)) := by
  rw [run_policyStepAt]
  simp only [Policy.both]
  cases c₁ (A.get s) g r <;> cases c₂ (A.get s) g r <;> rfl

/-- **The policy step at a given value is blind to the memory**, for every policy, when the two
lenses are disjoint and writing the policy state and writing the memory commute (as two fields of
a record do). -/
theorem memBlind_policyStepAt (hA : LensDisjoint L A)
    (hc : ∀ p m s, A.set p (L.set m s) = L.set m (A.set p s)) (g : G) :
    MemBlind L (policyStepAt A ιp pol r g : SemM ε σ E β) := by
  intro o s m l res s' h
  rw [run_policyStepAt] at h ⊢
  rw [hA.getT_set]
  revert h
  cases pol (A.get s) g r with
  | ok pd =>
    obtain ⟨p', d⟩ := pd; intro h; cases h
    exact congrArg (fun s => T.ret [] (_, s)) (hc _ _ _)
  | error e => intro h; cases h; rfl

/-- **Unknown code may police its accesses with any policy**, through observing requests `obs`,
when the two lenses are disjoint and writing the policy state and writing the memory commute: the
policy's read is a memory request, and the check at the value it answers is blind to the memory
(`memBlind_policyStepAt`). So, for a lawful model, a program built from observed steps and the
requests that their answers select keeps `Wf` and every `GRel`-stable global fact
(`ViaRun.keeps`). -/
theorem ViaRun.observePolicy {ι : Err → ε} (hA : LensDisjoint L A)
    (obs : {β : Type} → Req β → Op G)
    (hc : ∀ p m s, A.set p (L.set m s) = L.set m (A.set p s)) :
    ViaRun L ι (policyStepObs L ι A ιp obs pol r : SemM ε σ E β) :=
  .bind _ _ (.op (obs r)) fun g => .pres _ (memBlind_policyStepAt hA hc g) fun _ _ _ h => by cases h

end Obs

section ObsGlob

variable {L : Lens σ μ} {A : Lens σ PS} {ιp : Err' → ε} {pol : Policy PS Γ Req Err'}
  {β : Type} {r : Req β}

/-- **The policy step is the observed step whose observing request answers the global part**: a
memory request `rg` that never fails, answers the global part and leaves the memory as it is. -/
theorem observe_policyStepAt {ι : Err → ε} {rg : Op Γ}
    (hrg : ∀ m : μ, MemModel.run rg m = .ok (glob m, m)) :
    (policyStepObs L ι A ιp (fun _ => rg) pol r : SemM ε σ E β) = policyStep L A ιp pol r :=
  SemM.ext fun o s => by
    rw [policyStepObs, run_bind, run_memOp, hrg]
    dsimp only
    rw [L.set_get]
    rfl

/-- **The policy step itself is unknown code, for every policy**, given a request that never fails,
answers the global part and leaves the memory as it is (`observe_policyStepAt`,
`ViaRun.observePolicy`), when the two lenses are disjoint and writing the policy state and writing
the memory commute: for a lawful model, a program built from policed accesses keeps `Wf` and every
`GRel`-stable global fact (`ViaRun.keeps`), and its read of the global part is that request, not a
read outside the handler. -/
theorem ViaRun.ofPolicyObs {ι : Err → ε} (hA : LensDisjoint L A) {rg : Op Γ}
    (hrg : ∀ m : μ, MemModel.run rg m = .ok (glob m, m))
    (hc : ∀ p m s, A.set p (L.set m s) = L.set m (A.set p s)) :
    ViaRun L ι (policyStep L A ιp pol r : SemM ε σ E β) :=
  observe_policyStepAt (ι := ι) hrg ▸ ViaRun.observePolicy hA (fun _ => rg) hc

end ObsGlob

/-! ## The local rules -/

section Rules

variable {L : Lens σ μ} {A : Lens σ PS} {ιp : Err' → ε} {pol : Policy PS Γ Req Err'}
  {β : Type} {r : Req β} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **The policy step's local rule.** The owned memory `F` passes unchanged, on return and on
error. The facts `Φ` on the state (the policy state and the global part, read off `σ`) must give,
on a success, `Ψ` of the answer at the state with the new policy state, and on a failure, the
error assertion. The policy state is described by a pure fact here, not an owned resource. -/
theorem LTriple.policy (hA : LensDisjoint L A) (Φ : Assn σ E) (Ψ : β → Assn σ E)
    (F : MProp Blk Loc Cell Info)
    (hok : ∀ o s hi p' d, Φ o s hi → pol (A.get s) (glob (L.get s)) r = .ok (p', d) →
      Ψ d o (A.set p' s) hi)
    (herr : ∀ o s hi e res, Φ o s hi → pol (A.get s) (glob (L.get s)) r = .error e → F res →
      QE (ιp e) s hi res) :
    LTriple L (policyStep L A ιp pol r : SemM ε σ E β) (fun o s hi res => Φ o s hi ∧ F res)
      (fun d o s hi res => Ψ d o s hi ∧ F res) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hΦ, hF⟩ => ?_⟩
  rw [wp_policyStep]
  cases hp : pol (A.get s) (glob (L.get s)) r with
  | ok pd =>
    obtain ⟨p', d⟩ := pd
    dsimp only
    rw [hA.get_setT]
    exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hok o s hi p' d hΦ hp, hF⟩
  | error e =>
    exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, herr o s hi e r₂ hΦ hp hF⟩

/-- **The policy step with the policy state named**: from policy state `p` and a global fact `φ`
that fix the verdict to a grant `(p', d)`, the step returns `d` and leaves policy state `p'`; a
fact `G` on the rest of the state that writing the policy state keeps passes too. -/
theorem LTriple.policy_eq (hA : LensDisjoint L A) {p p' : PS} {d : β} {φ : Γ → Prop}
    {G : Assn σ E} (hpol : ∀ g, φ g → pol p g r = .ok (p', d))
    (hG : ∀ o s hi q, G o s hi → G o (A.set q s) hi) (F : MProp Blk Loc Cell Info) :
    LTriple L (policyStep L A ιp pol r : SemM ε σ E β)
      (fun o s hi res => (A.get s = p ∧ φ (glob (L.get s)) ∧ G o s hi) ∧ F res)
      (fun v o s hi res => (v = d ∧ A.get s = p' ∧ φ (glob (L.get s)) ∧ G o s hi) ∧ F res)
      QE D :=
  LTriple.policy hA _ _ F
    (fun o s hi q e ⟨hp, hφ, hG'⟩ h => by
      rw [hp, hpol _ hφ] at h
      cases h
      exact ⟨rfl, A.get_set _ _, by rw [hA.get_setT]; exact hφ, hG _ _ _ _ hG'⟩)
    (fun o s hi e res ⟨hp, hφ, _⟩ h _ => by rw [hp, hpol _ hφ] at h; cases h)

/-- **The policy step, then what its answer selects.** The policy state `p` and a global fact `φ`
fix the verdict to a grant `(p', d)`; the continuation is proved at `d` alone, from policy
state `p'`. -/
theorem LTriple.policyThen (hA : LensDisjoint L A) {γ : Type} {p p' : PS} {d : β}
    {φ : Γ → Prop} (hpol : ∀ g, φ g → pol p g r = .ok (p', d)) {k : β → SemM ε σ E γ}
    {P : MProp Blk Loc Cell Info} {Q : γ → SAssn Blk Loc Cell Info σ E}
    (hk : LTriple L (k d) (fun _ s _ res => (A.get s = p' ∧ φ (glob (L.get s))) ∧ P res) Q QE D) :
    LTriple L (policyStep L A ιp pol r >>= k)
      (fun _ s _ res => (A.get s = p ∧ φ (glob (L.get s))) ∧ P res) Q QE D := by
  refine LTriple.bind (Q := fun v o s hi res =>
      (v = d ∧ A.get s = p' ∧ φ (glob (L.get s)) ∧ True) ∧ P res) ?_ fun v => ?_
  · exact (LTriple.policy_eq hA (G := fun _ _ _ => True) hpol (fun _ _ _ _ _ => trivial)
      P).conseq (fun _ _ _ _ ⟨⟨hp, hφ⟩, hpre⟩ => ⟨⟨hp, hφ, trivial⟩, hpre⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · refine (LTriple.exists (A := PLift (v = d))
      (P := fun _ _ s _ res => (A.get s = p' ∧ φ (glob (L.get s))) ∧ P res) fun hv => ?_).conseq
      (fun o s hi res ⟨⟨hv, hp, hφ, _⟩, hpre⟩ => ⟨⟨hv⟩, ⟨hp, hφ⟩, hpre⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    obtain ⟨hv⟩ := hv
    subst hv
    exact hk

variable [LawfulMemModel μ]

/-- **A policed access**: the policy step, then the memory request the answer selects, from that
request's `LocalG`. The policy state `p` and a global fact `φ` fix the verdict to a grant
`(p', d)`; `φ` must also give the request's global guard; the request's modifies relation carries
`φ` to `ψ`. -/
theorem LTriple.policed (hA : LensDisjoint L A) {γ : Type} {ι : Err → ε} {p p' : PS} {d : β}
    {φ : Γ → Prop} (hpol : ∀ g, φ g → pol p g r = .ok (p', d)) (op : β → Op γ) {G : Γ → Prop}
    {pre : MProp Blk Loc Cell Info} {post : γ → MProp Blk Loc Cell Info}
    {G' : γ → Γ → Γ → Prop} {fails : Err → Prop} {ψ : γ → Γ → Prop}
    (hloc : LocalG μ (op d) G pre post G' fails) (hG : ∀ g, φ g → G g)
    (hψ : ∀ v g g', φ g → G' v g g' → ψ v g')
    (hE : ∀ e, fails e → ∀ s hi res, pre res → QE (ι e) s hi res) :
    LTriple L (policyStep L A ιp pol r >>= fun d => (Memory.memOp L ι (op d) : SemM ε σ E γ))
      (fun _ s _ res => (A.get s = p ∧ φ (glob (L.get s))) ∧ pre res)
      (fun v _ s _ res => (A.get s = p' ∧ ψ v (glob (L.get s))) ∧ post v res) QE D :=
  LTriple.policyThen hA hpol <|
    LTriple.memOp hloc (fun _ s _ => A.get s = p' ∧ φ (glob (L.get s)))
      (fun v _ s _ => A.get s = p' ∧ ψ v (glob (L.get s)))
      (fun _ _ _ h => hG _ h.2)
      (fun v _ s _ m' h hg =>
        ⟨by rw [hA.getT_set]; exact h.1, by rw [L.get_set]; exact hψ _ _ _ h.2 hg⟩)
      (fun e hf _ s hi res _ hp => hE e hf s hi res hp)

end Rules

end FVM.Memory
