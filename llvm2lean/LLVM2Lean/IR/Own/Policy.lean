import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Spec.MemModel.Policy
import LLVM2Lean.IR.Spec.Mem

/-!
# The effect check of a plain access through the access policy

A plain `load` or `store` (not atomic) runs its effect check (`checkInstEffect`) before the
access: on the fast path (`StG.accessFree`: no activation restricts an access, no pointer carries a
root, no other thread's activation limits this thread's) nothing, otherwise the access policy's
request for the pointer the operand holds
(`checkRead_eq_policy`, `checkEffect_eq_policy`, `IR/Spec/MemModel/Policy.lean`). Both are one
specification here (`ltripleL_checkInstEffect_policed`), for a read and a write alike:

* **the verdict** (`PolPass Φ s q n write`): the policy, at the policy state of `s` and the fixed
  fields of `q`'s block, lets the access of `n` bytes through `q` pass to a policy state `p'` at
  which the fact `Φ` on the state holds again; a read is masked nowhere and reads no unmarked
  `initializes` byte. The policy may change its state (an `initializes` mark, an exact `noalias`
  shadow, a tracked write); `Φ` says what survives;
* **the step** (`ltripleL_checkInstEffect_policed`): from `Φ` and the verdict at the pointer the
  operand holds, the check answers `([], none)` (nothing masked, no unmarked `initializes` byte),
  `Φ` holds after it, and the owned memory passes unchanged (the policy state and the memory are
  disjoint, `polA_disj`). Never UB under the verdict;
* **the walk's forms**: `ltripleL_checkInstEffect_pol`, any plain access, named by `PolAt`, for a
  block that loads and stores; `ltripleL_checkLoad_policed`, `ltripleL_checkStore_policed` at a
  literal `load` or `store`; and, where the verdict changes the fact on the state (`Φ` before, `Ψ`
  after), `ltripleL_checkInstEffect_polTo`, whose case `Φ = Ψ` is `ltripleL_checkInstEffect_pol`,
  at a literal access `ltripleL_checkStore_polTo`, `ltripleL_checkLoad_polTo`. `llvm_lvcgen` takes
  them in `specs […]`;
* **verdicts**: the fast path passes every access with the state unchanged (`polPass_fast`), and
  so does an access that every live activation lets pass or exempts (`polPass_of_passesPtr`,
  `StG.passesPtr`: what the rooted entry's `ArgPassR` gives for each offset of a parameter), as
  any access whose check's run answers nothing and keeps the state (`polPass_of_run_nil`); a
  store through an `initializes` parameter passes to the state with its bytes marked
  (`polPass_marked`), a write through a `writeonly` one to the state with it noted
  (`polPass_noted`).

The read's composed row `LTriple.checkRead_policed` (check, then the operation its answer
selects) does not match the program's shape: `stepI` runs the check, then `Inst.exec`, then
`poisonInits`, with other steps between. The check is specified alone, here, and the access by
its own local specification.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-- **A plain access of an instruction**: the pointer operand, the bytes accessed, and whether it
writes, of a plain (not atomic, not volatile) `load` (a read of its type's store size) or a plain
(not atomic, not volatile) `store` (a write; a volatile one's check is an atomic one's, and a
volatile access outside the module's memory skips the check, `checkInstEffect`). -/
@[lvcgen_unfold] def plainAcc : Inst → Option (Opd × Nat × Bool)
  | .load t p _ false _ none _ => some (p, t.storeSize, false)
  | .store t _ p _ false none _ => some (p, t.storeSize, true)
  | _ => none

section
variable [Who]

/-- **The policy lets an access pass, to a state where `Φ` holds**: at the policy state of `s` and
the fixed fields of `q`'s block, the access of `n` bytes through `q` (a write when `write`) passes
to a policy state `p'` with `Φ` at `s` with `p'`; a read is masked nowhere and reads no unmarked
`initializes` byte. -/
def PolPass (Φ : St → Prop) (s : St) (q : Ptr) (n : Nat) (write : Bool) : Prop :=
  ∃ p' d, pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n write) = .ok (p', d) ∧
    (write = false → d = [] ∧ unmarkedAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) n = none) ∧
    Φ (polA.set p' s)

/-- **The policy's verdict on the plain access of an instruction**: `i` is a plain `load` or `store`
through the local at level `lvl`, which holds `.ptr (.val q)`, and the policy lets the access pass
(`PolPass`). `False` for any other instruction. The walk unfolds it at a literal instruction. -/
@[lvcgen_unfold] def PolAt (Φ : St → Prop) (s : St) (ρ : Env) (i : Inst) : Prop :=
  match plainAcc i with
  | some (.loc lvl, n, write) => ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Φ s q n write
  | _ => False

end

section
variable {w : Who}

/-- **A step that returns `a` and changes only the policy state**, from a state where `P` holds to
one where `Q` holds, keeps any owned frame and never fails (the policy state and the memory are
disjoint). -/
theorem ltripleL_polSet {α : Type} {x : M α} {a : α} (P Q : St → Prop)
    (h : ∀ o s, P s → ∃ p, x.run o s = .ret [] (.ok a, polA.set p s) ∧ Q (polA.set p s))
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL x (fun _ s _ r => P s ∧ F r) (fun v _ s _ r => v = a ∧ Q s ∧ F r) QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hF⟩ => ?_⟩
  obtain ⟨p, hx, hQ⟩ := h o s hP
  rw [wp_eq, hx]
  exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, by simp, hQ, hF⟩

/-- **The check of a plain access, run, at the policy's verdict**: through an operand that holds
`.ptr (.val q)`, the check answers `([], none)` and leaves the policy state the verdict gives (on
the fast path, the state as it was). -/
theorem checkInstEffect_run_policed {ρ : Env} {i : Inst} {p : Opd} {n : Nat} {write : Bool}
    (hi : plainAcc i = some (p, n, write)) {q : Ptr}
    (hq : (p.eval ρ : M Val) = pure (.ptr (.val q))) {Φ : St → Prop} {s : St}
    (h : PolPass Φ s q n write) (o : Orc) :
    ∃ p', (checkInstEffect ρ i : M (List Nat × Option InitPz)).run o s =
      .ret [] (.ok ([], none), polA.set p' s) ∧ Φ (polA.set p' s) := by
  obtain ⟨p', d, hp, hr, hΦ⟩ := h
  unfold plainAcc at hi
  split at hi
  · rename_i t _ _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    obtain ⟨rfl, hu⟩ := hr rfl
    simp only [checkInstEffect, hq, pure_bind, Val.asPtr_ptr, PPtr.resolveR_val]
    rw [M.run_get_bind]
    cases hA : s.accessFree with
    | true =>
      rw [pol_access_free (p := polA.get s) hA] at hp; cases hp
      refine ⟨polA.get s, ?_, hΦ⟩
      rw [polA.set_get]; simp only [↓reduceIte]; rfl
    | false =>
      refine ⟨p', ?_, hΦ⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkRead_eq_policy, run_policyStepObs]
      dsimp only [LReq.blk, ptrBlk]
      have hrd : pol (polA.get s) (s.mem.fixedOf q.blk) (.read (.val q) t.storeSize) =
          .ok (p', ([], none)) := by
        show (readAccessAt _ _ _ _).map _ = _
        have hp' : accessAt (polA.get s) (s.mem.fixedOf q.blk) (.val q) t.storeSize false =
            .ok (p', []) := hp
        rw [readAccessAt_of_ok hp', readInitsAt_of_ok hp', hu]
        rfl
      rw [hrd]
  · rename_i t _ _ _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl, rfl⟩ := hi
    simp only [checkInstEffect, hq, pure_bind, Val.asPtr_ptr, PPtr.resolveR_val]
    rw [M.run_get_bind]
    cases hA : s.accessFree with
    | true =>
      rw [pol_access_free (p := polA.get s) hA] at hp; cases hp
      refine ⟨polA.get s, ?_, hΦ⟩
      rw [polA.set_get]; simp only [↓reduceIte]; rfl
    | false =>
      refine ⟨p', ?_, hΦ⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine checkWrite_run_ok (m := d) ?_
      rw [checkEffect_eq_policy, run_policyStepObs]
      dsimp only [LReq.blk, ptrBlk]
      rw [hp]
  · cases hi

/-- **The effect check of a plain access through the policy**, for a read and a write alike: from
a fact `Φ` on the state and the policy's verdict at the pointer the operand (the local at level
`lvl`) holds (`PolPass`), the check answers `([], none)`, `Φ` holds after it, and the owned frame
`F` passes; never UB. On the fast path the verdict is the state unchanged (`polPass_fast`). -/
theorem ltripleL_checkInstEffect_policed {ρ : Env} {i : Inst} {lvl n : Nat} {write : Bool}
    (hi : plainAcc i = some (.loc lvl, n, write)) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Φ s q n write) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Φ s ∧ F r) QE D :=
  ltripleL_polSet _ Φ (fun o _ ⟨_, _, hρ, hq⟩ =>
    checkInstEffect_run_policed hi (Opd.eval_loc hρ) hq o) F QE D

/-! ## The walk's forms -/

/-- **The effect check of a plain access whose verdict changes the fact on the state**
(`llvm_lvcgen`'s form, passed in `specs […]`): from `Φ` and the policy's verdict to a state of `Ψ`
(`PolAt Ψ`, which the walk unfolds at the literal instruction), the check answers `([], none)`, `Ψ`
holds after it, and the owned frame `F` passes; never UB. The form for a walk whose policy state
changes at an access, a fact per stage: an `initializes` mark (`polPass_marked`), a noted write
(`polPass_noted`), the exact `noalias` ledgers of two parameters on one block. With `Φ = Ψ`, one
fact kept, it is `ltripleL_checkInstEffect_pol`. -/
theorem ltripleL_checkInstEffect_polTo (ρ : Env) (i : Inst) (Φ Ψ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ PolAt Ψ s ρ i) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Ψ s ∧ F r) QE D :=
  ltripleL_polSet _ Ψ (fun o _ ⟨_, h⟩ => by
    unfold PolAt at h
    split at h
    · rename_i hi
      obtain ⟨q, hρ, hq⟩ := h
      exact checkInstEffect_run_policed hi (Opd.eval_loc hρ) hq o
    · exact h.elim) F QE D

/-- **The effect check of any plain access through the policy** (`llvm_lvcgen`'s form, passed in
`specs […]`): `ltripleL_checkInstEffect_policed` with the instruction left to the walk, its access
named by `PolAt`, which the walk unfolds at the literal instruction
(`ltripleL_checkInstEffect_polTo` with one fact `Φ` kept). One specification serves the loads and
the stores of a block. -/
theorem ltripleL_checkInstEffect_pol (ρ : Env) (i : Inst) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ i : M (List Nat × Option InitPz))
      (fun _ s _ r => (Φ s ∧ PolAt Φ s ρ i) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Φ s ∧ F r) QE D :=
  ltripleL_checkInstEffect_polTo ρ i Φ Φ F QE D

/-- **A plain `load`'s effect check through the policy** (`llvm_lvcgen`'s form, passed in
`specs […]`): `ltripleL_checkInstEffect_policed` at the load, not volatile (`plainAcc`). -/
theorem ltripleL_checkLoad_policed (ρ : Env) (t : Ty) (lvl al : Nat) (md : ValMd)
    (sp : AccSpace) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.load t (.loc lvl) al false md none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Φ s q t.storeSize false) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Φ s ∧ F r) QE D :=
  ltripleL_checkInstEffect_policed rfl Φ F QE D

/-- **A plain `store`'s effect check through the policy** (`llvm_lvcgen`'s form, passed in
`specs […]`): `ltripleL_checkInstEffect_policed` at the store. -/
theorem ltripleL_checkStore_policed (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat)
    (sp : AccSpace) (Φ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Φ s q t.storeSize true) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Φ s ∧ F r) QE D :=
  ltripleL_checkInstEffect_policed rfl Φ F QE D

/-- **A plain `store`'s effect check whose verdict changes the fact on the state**
(`llvm_lvcgen`'s form, keyed on the literal store and its pointer local `lvl`):
`ltripleL_checkInstEffect_polTo` at the store. When the stores of a block whose verdicts change the
fact go through different pointer locals, one instance per store applies to that store only; two
stores through the same local both match both instances. -/
theorem ltripleL_checkStore_polTo (ρ : Env) (t : Ty) (v : Opd) (lvl al : Nat)
    (sp : AccSpace) (Φ Ψ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Ψ s q t.storeSize true) ∧ F r)
      (fun d _ s _ r => d = ([], none) ∧ Ψ s ∧ F r) QE D :=
  ltripleL_checkInstEffect_polTo ρ _ Φ Ψ F QE D

/-- **A plain `load`'s effect check whose verdict changes the fact on the state**
(`llvm_lvcgen`'s form at a literal `load` through local `lvl`), whatever held before:
`ltripleL_checkInstEffect_polTo` at the load, with no fact asked before it. -/
theorem ltripleL_checkLoad_polTo (ρ : Env) (t : Ty) (lvl al : Nat) (md : ValMd)
    (sp : AccSpace) (Ψ : St → Prop) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (checkInstEffect ρ (.load t (.loc lvl) al false md none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r => (∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Ψ s q t.storeSize false) ∧
        F r)
      (fun d _ s _ r => d = ([], none) ∧ Ψ s ∧ F r) QE D :=
  (ltripleL_checkInstEffect_polTo ρ _ (fun _ => True) Ψ F QE D).pre
    fun _ _ _ _ ⟨h, hF⟩ => ⟨⟨trivial, h⟩, hF⟩

/-! ## Verdicts -/

/-- **The fast path passes every access**, the state unchanged. -/
theorem polPass_fast {Φ : St → Prop} {s : St} (hΦ : Φ s) (h : s.accessFree = true) (q : Ptr)
    (n : Nat) (write : Bool) : PolPass Φ s q n write :=
  ⟨polA.get s, [], pol_access_free (p := polA.get s) h _ _ _ _,
    fun _ => ⟨rfl, by simp only [unmarkedAt, ← St.accessFree_eq, h, ↓reduceIte]⟩,
    by rw [polA.set_get]; exact hΦ⟩

/-- **A check whose run answers nothing and keeps the state passes the policy**, the state
unchanged, nothing masked and no unmarked `initializes` byte read: the policy's own answer read off
the check's run (`checkEffect_eq_policy`). The verdicts below whose check runs so
(`polPass_of_passesPtr`; `polPass_readsMarked`, `IR/Own/Initializes.lean`) are its instances. -/
theorem polPass_of_run_nil {Φ : St → Prop} {s : St} (hΦ : Φ s) {q : Ptr} {n : Nat}
    {write : Bool} (hc : (checkEffect (.val q) n write).run Orc.zero s = .ret [] (.ok [], s)) :
    PolPass Φ s q n write := by
  have hpol : pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n write) =
      .ok (polA.get s, []) := by
    have hc' := hc
    rw [checkEffect_eq_policy, run_policyStepObs] at hc'
    dsimp only [LReq.blk, ptrBlk] at hc'
    revert hc'
    cases pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n write) with
    | error e => intro hc'; cases hc'
    | ok pd =>
      obtain ⟨p', d⟩ := pd
      intro hc'
      simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hc'
      obtain ⟨rfl, hs⟩ := hc'
      have := congrArg polA.get hs
      rw [polA.get_set] at this
      rw [this]
  refine ⟨polA.get s, [], hpol, fun hw => ⟨rfl, ?_⟩, by rw [polA.set_get]; exact hΦ⟩
  subst hw
  exact (unmarkedInits_eq s (.val q) n).symm.trans (unmarkedInits_of_run_nil hc)

/-- **An access every live activation lets pass or exempts** (`StG.passesPtr`, what `ArgPassR`
and `StG.CallerPasses` give) passes the policy with the state unchanged, nothing masked and no
unmarked `initializes` byte read. -/
theorem polPass_of_passesPtr {Φ : St → Prop} {s : St} (hΦ : Φ s) {q : Ptr} (n : Nat)
    {write : Bool} (h : s.passesPtr q write = true) : PolPass Φ s q n write :=
  polPass_of_run_nil hΦ (checkEffect_passesPtr_run n write Orc.zero s h)

/-- **A store that every live activation admits with its marks passes the policy** to the state
`StG.markWriteAt q n`: the shadows of the `initializes` parameters `q` is based on marked its
bytes, the activations that track their writes noted it (`checkEffect_marked_run`). -/
theorem polPass_marked {Ψ : St → Prop} {s : St} {q : Ptr} (hA : s.accessFree = false)
    (h : s.admitsMarkPtr q = true) (n : Nat) (hΨ : Ψ (s.markWriteAt q n)) :
    PolPass Ψ s q n true := by
  have hc := checkEffect_marked_run hA h n Orc.zero
  rw [checkEffect_eq_policy, run_policyStepObs] at hc
  dsimp only [LReq.blk, ptrBlk] at hc
  revert hc
  cases hp : pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n true) with
  | error e => intro hc; cases hc
  | ok pd =>
    obtain ⟨p', d⟩ := pd
    intro hc
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hc
    obtain ⟨-, hs⟩ := hc
    exact ⟨p', d, hp, (fun h => nomatch h), hs ▸ hΨ⟩

/-- **A write that the activations note passes the policy** to the noted state: the access check
lets it through (`StG.admitsWritePtr`, off the fast path), each activation that tracks its writes
noting it (`checkEffect_notedPtr_run`). -/
theorem polPass_noted {Φ : St → Prop} {s : St} {q : Ptr} (n : Nat) (hA : s.accessFree = false)
    (h : s.admitsWritePtr q = true) (hΦ : Φ (s.noteWriteAt q n)) : PolPass Φ s q n true := by
  have hc := checkEffect_notedPtr_run hA h n Orc.zero
  rw [checkEffect_eq_policy, run_policyStepObs] at hc
  dsimp only [LReq.blk, ptrBlk] at hc
  revert hc
  cases hp : pol (polA.get s) (s.mem.fixedOf q.blk) (.access (.val q) n true) with
  | error e => intro hc; cases hc
  | ok pd =>
    obtain ⟨p', d⟩ := pd
    intro hc
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hc
    obtain ⟨rfl, hs⟩ := hc
    exact ⟨p', [], hp, fun h => absurd h (by decide), by rw [hs]; exact hΦ⟩

end

end LLVM2Lean.IR.Own
