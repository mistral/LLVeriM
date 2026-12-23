import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views
import LLVM2Lean.IR.Concurrency.Bind.RedrawSem

/-!
# A move's operations lie in the groups its thread's counter passes

Over the guessing heap (docs: memory model and atomic orderings, "The heaps the semantics runs
over") every operation is issued by `issueG` (`Bind/Guess.lean`), which takes the running
thread's next group (`grpNext`: `grpOf` of the thread's code and its count `GThread.grp`, the count
moved on) and appends one operation in that group. So every run of a computation of the
semantics moves the count forward only, and appends operations whose groups are the thread's at
the counts it passed (`GrpR`). This module proves it of **every definition a thread step runs**, for
every module and configuration (the list of `Bind/RedrawSem.lean`, one `@[semwalk]` lemma per
definition, closed by the walker `grp_walk`), then of the thread step (`step_grp`, `ctl_grp`) and of
a move (`move_grp`): a move of thread `i` from entry `th` to `th'` passes the counter from
`grp₀ th` to `grp₀ th'`, and each of its content views lies in a group `grpOf (Tid.enc i) n` with
`grp₀ th ≤ n < grp₀ th'` (`GrpMove`); so a move that reads moves the counter past it
(`GrpMove.post`).

**The state.** The semantics changes the state by `modify` of its fields other than the heap's
log and count (both side conditions hold by `rfl`), the thread step's one whole-state `set`
(`machStep`) writing back the state it read with its activation ids moved; the heap's own code runs
on the thread part (`liftG`), whose functions keep the count (`gOwn_grp`), and moves the count only
in `grpNext`.
-/

open Lean Elab Tactic Meta
open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

/-! ## The relation -/

/-- **The group an operation names.** -/
def opGrp : BOp → Nat
  | .read _ g _ _ | .write _ g _ _ _ | .upd _ _ g _ _ _ _ | .fence _ g _ => g

theorem opGrp_of {β : Type} (q : BReq β) (c : q.Ch) : opGrp (BOp.of q c) = q.grp := by
  cases q with
  | upd m mf g x f => obtain ⟨c, k⟩ := c; rfl
  | _ => rfl

/-- **Every operation of `ops` is in a group of thread code `t` at a count in `[a, b)`.** -/
def InGrps (t a b : Nat) (ops : List BOp) : Prop :=
  ∀ op ∈ ops, ∃ n, a ≤ n ∧ n < b ∧ opGrp op = grpOf t n

theorem InGrps.nil (t a b : Nat) : InGrps t a b [] := fun _ h => by cases h

theorem InGrps.append {t a b c : Nat} {o₁ o₂ : List BOp} (h₁ : InGrps t a b o₁)
    (h₂ : InGrps t b c o₂) (hab : a ≤ b) (hbc : b ≤ c) : InGrps t a c (o₁ ++ o₂) := by
  intro op hop
  rcases List.mem_append.1 hop with h | h
  · obtain ⟨n, h1, h2, h3⟩ := h₁ op h; exact ⟨n, h1, by omega, h3⟩
  · obtain ⟨n, h1, h2, h3⟩ := h₂ op h; exact ⟨n, by omega, h2, h3⟩

section Rel
variable {pick : Pick} {α β : Type}

/-- **From `s` to `s₁` the count of groups only grew, and the log grew by operations in the groups
of thread `ω` at the counts between.** -/
def GrpR (ω : Who) (s s₁ : StG (GMem pick)) : Prop :=
  s.mem.mem.grp ≤ s₁.mem.mem.grp ∧ ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧
    InGrps (Tid.enc ω.tid) s.mem.mem.grp s₁.mem.mem.grp ops

theorem GrpR.refl (ω : Who) (s : StG (GMem pick)) : GrpR ω s s :=
  ⟨Nat.le_refl _, [], by rw [List.append_nil], InGrps.nil _ _ _⟩

theorem GrpR.trans {ω : Who} {a b c : StG (GMem pick)} (h₁ : GrpR ω a b) (h₂ : GrpR ω b c) :
    GrpR ω a c := by
  obtain ⟨g₁, o₁, l₁, i₁⟩ := h₁
  obtain ⟨g₂, o₂, l₂, i₂⟩ := h₂
  exact ⟨Nat.le_trans g₁ g₂, o₁ ++ o₂, by rw [l₂, l₁, List.append_assoc], i₁.append i₂ g₁ g₂⟩

/-- A change that keeps the log and the count. -/
theorem GrpR.of_eq {ω : Who} {s s₁ : StG (GMem pick)} (hl : s₁.mem.log = s.mem.log)
    (hg : s₁.mem.mem.grp = s.mem.mem.grp) : GrpR ω s s₁ :=
  ⟨Nat.le_of_eq hg.symm, [], by rw [hl, List.append_nil], fun _ h => by cases h⟩

/-- **Every run of `x` from `s` that ends**, with a value or an error, **ends at a state `GrpR ω s`
admits**. -/
def GrpAt (ω : Who) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → GrpR ω s s₁

namespace GrpAt
variable {ω : Who} {s : StG (GMem pick)}

theorem of_keep {x : MG (GMem pick) α}
    (h : ∀ o l r s₁, x.run o s = .ret l (r, s₁) → s₁ = s) : GrpAt ω x s :=
  fun o l r s₁ hr => by cases h o l r s₁ hr; exact GrpR.refl _ _

theorem pure (v : α) : GrpAt ω (Pure.pure v : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem throw (e : Outcome) : GrpAt ω (MonadExcept.throw e : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem throwThe (e : Outcome) : GrpAt ω (throwThe Outcome e : MG (GMem pick) α) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem get : GrpAt ω (MonadState.get : MG (GMem pick) (StG (GMem pick))) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem getThe : GrpAt ω (getThe (StG (GMem pick)) : MG (GMem pick) _) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem getOf : GrpAt ω (MonadStateOf.get : MG (GMem pick) (StG (GMem pick))) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem emit (e : Event) : GrpAt ω (SemM.emit e : MG (GMem pick) Unit) s :=
  of_keep fun _ _ _ _ h => by cases h; rfl

theorem set {s' : StG (GMem pick)} (hl : s'.mem.log = s.mem.log)
    (hg : s'.mem.mem.grp = s.mem.mem.grp) : GrpAt ω (MonadState.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact GrpR.of_eq hl hg

theorem setOf {s' : StG (GMem pick)} (hl : s'.mem.log = s.mem.log)
    (hg : s'.mem.mem.grp = s.mem.mem.grp) :
    GrpAt ω (MonadStateOf.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact GrpR.of_eq hl hg

theorem modify {f : StG (GMem pick) → StG (GMem pick)} (hl : (f s).mem.log = s.mem.log)
    (hg : (f s).mem.mem.grp = s.mem.mem.grp) : GrpAt ω (modify f : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact GrpR.of_eq hl hg

theorem modifyThe {f : StG (GMem pick) → StG (GMem pick)} (hl : (f s).mem.log = s.mem.log)
    (hg : (f s).mem.mem.grp = s.mem.mem.grp) :
    GrpAt ω (modifyThe (StG (GMem pick)) f : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ h => by cases h; exact GrpR.of_eq hl hg

theorem choose (k : ChoiceKind) : GrpAt ω (FVM.choose k : MG (GMem pick) Nat) s := by
  intro o l r s₁ h
  cases h
  exact GrpR.of_eq rfl rfl

theorem bind {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : GrpAt ω x s)
    (hf : ∀ o l a s₁, x.run o s = .ret l (.ok a, s₁) → GrpAt ω (f a) s₁) :
    GrpAt ω (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    have h₁ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      exact h₁
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      exact h₁.trans (hf o l₁ a s₁ hxr o l₂ r s₂ h₂)

theorem tryCatch {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α}
    (hx : GrpAt ω x s) (hh : ∀ o l e s₁, x.run o s = .ret l (.error e, s₁) → GrpAt ω (h e) s₁) :
    GrpAt ω (tryCatch x h) s := by
  intro o l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    have h₁ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact h₁
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      exact h₁.trans (hh o l₁ e s₁ hxr o l₂ r s₂ h₂)

theorem map {x : MG (GMem pick) α} {f : α → β} (hx : GrpAt ω x s) : GrpAt ω (f <$> x) s := by
  rw [map_eq_pure_bind]
  exact hx.bind fun _ _ _ _ _ => pure _

theorem mapRev {x : MG (GMem pick) α} {f : α → β} (hx : GrpAt ω x s) : GrpAt ω (x <&> f) s :=
  hx.map

theorem discard {x : MG (GMem pick) α} (hx : GrpAt ω x s) : GrpAt ω (Functor.discard x) s :=
  hx.map

theorem get_bind {f : StG (GMem pick) → MG (GMem pick) β} (hf : GrpAt ω (f s) s) :
    GrpAt ω (MonadState.get >>= f) s :=
  get.bind fun _ _ _ _ h => by cases h; exact hf

theorem liftExcept (x : Except Outcome α) : GrpAt ω (liftExcept x : MG (GMem pick) α) s := by
  cases x
  · exact GrpAt.throw _
  · exact GrpAt.pure _

theorem liftExceptCore (x : Except Outcome α) :
    GrpAt ω (_root_.liftExcept x : MG (GMem pick) α) s := by
  cases x
  · exact GrpAt.throw _
  · exact GrpAt.pure _

end GrpAt

/-- **The summaries from every state are closed**: they hold of `pure`, and are closed under
`bind`, so the loops' rules follow (`SemM.Closed`). -/
instance GrpAt.closed (ω : Who) :
    SemM.Closed (ε := Outcome) (σ := StG (GMem pick)) (E := Event)
      (fun _ x => ∀ s, GrpAt (pick := pick) ω x s) where
  pure a := fun _ => GrpAt.pure a
  bind hx hf := fun s => (hx s).bind fun _ _ a s₁ _ => hf a s₁

namespace GrpAt
variable {ω : Who} {γ : Type}

theorem forIn {l : List α} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, GrpAt ω (f a b) s) (b : γ) (s : StG (GMem pick)) :
    GrpAt ω (ForIn.forIn l b f) s :=
  SemM.Closed.forIn (Φ := fun _ x => ∀ s, GrpAt ω x s) hf l b s

theorem forIn_array {xs : Array α} {f : α → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, GrpAt ω (f a b) s) (b : γ) (s : StG (GMem pick)) :
    GrpAt ω (ForIn.forIn xs b f) s :=
  SemM.Closed.forIn_array (Φ := fun _ x => ∀ s, GrpAt ω x s) hf xs b s

theorem forIn_range {r : Std.Legacy.Range} {f : Nat → γ → MG (GMem pick) (ForInStep γ)}
    (hf : ∀ a b s, GrpAt ω (f a b) s) (b : γ) (s : StG (GMem pick)) :
    GrpAt ω (ForIn.forIn r b f) s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn hf b s

theorem mapM {f : α → MG (GMem pick) β} (hf : ∀ a s, GrpAt ω (f a) s) (l : List α)
    (s : StG (GMem pick)) : GrpAt ω (l.mapM f) s :=
  SemM.Closed.mapM (Φ := fun _ x => ∀ s, GrpAt ω x s) hf l s

theorem foldlM {f : β → α → MG (GMem pick) β} (hf : ∀ b a s, GrpAt ω (f b a) s) (l : List α)
    (b : β) (s : StG (GMem pick)) : GrpAt ω (l.foldlM f b) s :=
  SemM.Closed.foldlM (Φ := fun _ x => ∀ s, GrpAt ω x s) hf l b s

theorem decode (k : ChoiceKind) (dec : Nat → α) (s : StG (GMem pick)) :
    GrpAt ω (FVM.decode k dec : MG (GMem pick) α) s := by
  rw [decode_eq_map]; exact (choose k).map

theorem chooseBool (k : ChoiceKind) (s : StG (GMem pick)) :
    GrpAt ω (FVM.chooseBool k : MG (GMem pick) Bool) s := decode k _ s

theorem chooseInt (s : StG (GMem pick)) : GrpAt ω (FVM.chooseInt : MG (GMem pick) Nat) s :=
  choose .int

theorem chooseEnv (s : StG (GMem pick)) : GrpAt ω (FVM.chooseEnv : MG (GMem pick) Nat) s :=
  choose .env

theorem either (k : ChoiceKind) {x y : MG (GMem pick) α} (hx : ∀ s, GrpAt ω x s)
    (hy : ∀ s, GrpAt ω y s) (s : StG (GMem pick)) : GrpAt ω (FVM.either k x y) s := by
  unfold FVM.either
  refine (chooseBool k s).bind fun _ _ b _ _ => ?_
  cases b
  · exact hy _
  · exact hx _

end GrpAt

attribute [semwalk] GrpAt.pure GrpAt.throw GrpAt.throwThe GrpAt.get GrpAt.getThe GrpAt.getOf
  GrpAt.emit GrpAt.set GrpAt.setOf GrpAt.modify GrpAt.modifyThe GrpAt.choose GrpAt.bind GrpAt.map
  GrpAt.mapRev GrpAt.discard GrpAt.get_bind GrpAt.tryCatch GrpAt.forIn GrpAt.forIn_array
  GrpAt.forIn_range GrpAt.mapM GrpAt.foldlM GrpAt.liftExcept GrpAt.liftExceptCore GrpAt.decode
  GrpAt.chooseBool GrpAt.chooseInt GrpAt.chooseEnv GrpAt.either

end Rel

/-! ## The tactic -/

/-- Close the goal by a hypothesis whose conclusion is a `GrpAt` (an induction hypothesis, a
computation's assumption), if one applies. -/
def applyGrpHyp (g : MVarId) : TacticM Bool := do
  let found ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let concl ← forallTelescope (← instantiateMVars d.type) fun _ b => pure b.getAppFn
      unless concl.isConstOf ``LLVM2Lean.IR.ThreadWalk.GrpAt do continue
      if let some gs ← observing? (g.apply d.toExpr) then return some gs
    return none
  match found with
  | some gs => replaceMainGoal gs; return true
  | none => return false

/-- Apply a hypothesis whose conclusion is a `GrpAt` to the goal. -/
elab "grp_hyp" : tactic => do
  unless ← applyGrpHyp (← getMainGoal) do throwError "grp_hyp: no hypothesis applies"

/-- Close a `GrpAt` goal with the walker (`semwalk`) and the registered lemmas `X_grp`. The
discharger closes the side goals of a `set` or `modify` that keeps the log and the count (`rfl`),
an issue's group (`fun _ => rfl`), applies a hypothesis (an induction hypothesis, a computation's
assumption), and closes a branch on the whole memory, which the guessing heap does not offer, by
its contradictory equation (`redraws_absurd`). -/
macro "grp_walk" : tactic =>
  `(tactic| semwalk (disch := first
    | rfl
    | exact fun _ => rfl
    | grp_hyp
    | redraws_absurd))

/-- Prove `GrpAt ω (c ..) s` by unfolding `c`. -/
macro "grp_def " c:ident : tactic => `(tactic| (unfold $c:ident; grp_walk))

/-! ## The errors -/

section Errs
variable {pick : Pick} {ω : Who} {s : StG (GMem pick)} {α : Type}

@[semwalk] theorem ub_grp (why) : GrpAt ω (ub (H := GMem pick) (α := α) why) s := GrpAt.throw _
@[semwalk] theorem unsupported_grp (why) :
    GrpAt ω (unsupported (H := GMem pick) (α := α) why) s := GrpAt.throw _

/-- Both branches of an `if` pass the count, whatever its condition. -/
theorem GrpAt.ite_of {c : Prop} [Decidable c] {a b : MG (GMem pick) α}
    (ha : GrpAt ω a s) (hb : GrpAt ω b s) : GrpAt ω (if c then a else b) s := by
  split <;> assumption

end Errs

/-! ## The guessing heap's own code -/

section Heap
variable {pick : Pick} {ω : Who} {s : StG (GMem pick)} {α β : Type}

/-- **The thread part's functions keep the count of groups.** -/
def GKeeps (f : GThread pick → Except Outcome (β × GThread pick)) : Prop :=
  ∀ g v g', f g = .ok (v, g') → g'.grp = g.grp

theorem liftG_grp {f : GThread pick → Except Outcome (β × GThread pick)} (hf : GKeeps f) :
    GrpAt ω (liftG pick f) s := by
  intro o l r s₁ h
  unfold liftG at h
  rw [SemM.run_bind, SemM.run_get] at h
  simp only [T.ret_bind, T.prepend_nil] at h
  cases hfx : f s.mem.mem with
  | error e =>
    rw [hfx] at h
    simp only [IR.liftExcept, SemM.run_bind] at h
    cases h
    exact GrpR.refl _ _
  | ok p =>
    rw [hfx] at h
    simp only [IR.liftExcept, SemM.run_bind, T.ret_bind, T.prepend_nil, SemM.run_modify] at h
    cases h
    exact GrpR.of_eq rfl (hf _ _ _ hfx)

/-- **The one issuer**: the next group taken, one operation in it appended (`gIssued`), when the
request `mk g` is in group `g`. -/
theorem issueG_grp (mk : Nat → BReq β) (hmk : ∀ g, (mk g).grp = g) :
    GrpAt ω (@issueG pick ω β mk) s := by
  intro o l r s₁ h
  rw [issueG_run] at h
  cases h
  refine ⟨Nat.le_succ _, [BOp.of (mk s.mem.mem.nextGrp) (gChoice pick o s mk)], rfl, ?_⟩
  intro op hop
  rw [List.mem_singleton] at hop
  subst hop
  exact ⟨s.mem.mem.grp, Nat.le_refl _, Nat.lt_succ_self _, by rw [opGrp_of, hmk]; rfl⟩

theorem GKeeps.ok_self {f : GThread pick → β} : GKeeps (pick := pick) fun g => .ok (f g, g) :=
  fun _ _ _ h => by cases h; rfl

end Heap

/-! ### The thread part's functions keep the count -/

theorem gk_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ y, x = .ok y ∧ f y = .ok v := by
  cases x with
  | error e => cases h
  | ok y => exact ⟨y, rfl, h⟩

theorem gk_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {v : β}
    (h : x.map f = .ok v) : ∃ y, x = .ok y ∧ f y = v := by
  cases x with
  | error e => cases h
  | ok y => cases h; exact ⟨y, rfl, rfl⟩

section
variable {pick : Pick}

theorem gk_endAll (g : GThread pick) (bs : List BlockId) : (g.endAll bs).grp = g.grp := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem gk_freeAll (g : GThread pick) (bs : List BlockId) : (g.freeAll bs).grp = g.grp := by
  induction bs generalizing g with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem gk_alloc [Who] {g g' : GThread pick} {size align : Nat} {kind : Kind} {live : Live}
    {c : Nat} {unnamed label : Bool} {space : AddrSpace} {region : Region} {copy : Bool} {p : Ptr}
    (h : g.alloc size align kind live c unnamed label space region copy = .ok (p, g')) :
    g'.grp = g.grp := by
  revert h
  simp only [GThread.alloc]
  repeat' split
  all_goals (intro h; cases h <;> rfl)

theorem gk_alloca [Who] {g g' : GThread pick} {size align : Nat} {d : Bool} {c : Nat} {p : Ptr}
    (h : g.alloca size align d c = .ok (p, g')) : g'.grp = g.grp := by
  revert h
  simp only [GThread.alloca]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · intro h
      obtain ⟨⟨p1, g1⟩, h1, h2⟩ := gk_bind_ok h
      have e := gk_alloc h1
      cases h2
      exact e

theorem gk_malloc [Who] {g g' : GThread pick} {fam : Fam} {size align : Nat} {ok : Bool} {c : Nat}
    {p : Ptr} (h : g.malloc fam size align ok c = .ok (p, g')) : g'.grp = g.grp := by
  revert h
  simp only [GThread.malloc]
  split
  · intro h; cases h; rfl
  · intro h; exact gk_alloc h

theorem gk_calloc [Who] {g g' : GThread pick} {k n : Nat} {ok : Bool} {c : Nat} {p : Ptr}
    (h : g.calloc k n ok c = .ok (p, g')) : g'.grp = g.grp := by
  revert h
  simp only [GThread.calloc]
  split
  · intro h; cases h; rfl
  · intro h
    obtain ⟨⟨p1, g1⟩, h1, h2⟩ := gk_bind_ok h
    have e := gk_malloc h1
    revert h2
    dsimp only
    split
    · intro h; cases h; exact e
    · intro h; cases h; exact e

theorem gk_allocCopy [Who] {g g' : GThread pick} {size align : Nat} {bs : List Byte} {c : Nat}
    {p : Ptr} (h : g.allocCopy size align bs c = .ok (p, g')) : g'.grp = g.grp := by
  obtain ⟨⟨p1, g1⟩, h1, h2⟩ := gk_bind_ok h
  have e := gk_alloc h1
  cases h2
  exact e

theorem gk_free {g g' : GThread pick} {fam : Fam} {p : PPtr} (h : g.free fam p = .ok g') :
    g'.grp = g.grp := by
  revert h
  simp only [GThread.free]
  repeat' split
  all_goals (intro h; cases h <;> rfl)

theorem gk_popFrame {g g' : GThread pick} (h : g.popFrame = .ok g') : g'.grp = g.grp := by
  revert h
  simp only [GThread.popFrame]
  split
  · intro h; cases h
  · intro h; cases h; exact gk_endAll _ _

theorem gk_stacksave [Who] {g g' : GThread pick} {c : Nat} {p : Ptr}
    (h : g.stacksave c = .ok (p, g')) : g'.grp = g.grp := by
  obtain ⟨⟨p1, g1⟩, h1, h2⟩ := gk_bind_ok h
  have e := gk_alloca h1
  revert h2
  dsimp only
  split
  · intro h; cases h; exact e
  · intro h; cases h

theorem gk_stackrestore {g g' : GThread pick} {tok : PPtr} (h : g.stackrestore tok = .ok g') :
    g'.grp = g.grp := by
  revert h
  unfold GThread.stackrestore
  cases tok
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (obtain ⟨t', h1, h2⟩ := gk_bind_ok h
       cases h1
       revert h2
       dsimp only
       split
       · intro h; cases h
       · split
         · intro h; cases h; exact gk_endAll _ _
         · intro h; cases h)

theorem gk_lifetime {g g' : GThread pick} {start : Bool} {p : PPtr}
    (h : g.lifetime start p = .ok g') : g'.grp = g.grp := by
  revert h
  simp only [GThread.lifetime]
  repeat' split
  all_goals (intro h; cases h <;> rfl)

end

section Heap
variable {pick : Pick} {ω : Who} {s : StG (GMem pick)} {α β : Type}

/-- **The heap's own code keeps the count**: no request of `gOwn` moves `GThread.grp`. -/
theorem gOwn_grp {β : Type} (r : CReq β) : GKeeps (pick := pick) (@gOwn pick ω β r) := by
  intro g v g' h
  cases r <;> simp only [gOwn] at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (cases h; exact gk_freeAll _ _)
    | (cases h; split <;> first | rfl | exact gk_endAll _ _)
    | exact gk_calloc h
    | exact gk_allocCopy h
    | exact gk_alloca h
    | exact gk_malloc h
    | exact gk_stacksave h
    | exact gk_alloc h
    | (obtain ⟨y, h1, h2⟩ := gk_map_ok h
       cases h2
       first
         | rfl
         | exact gk_lifetime h1
         | exact gk_free h1
         | exact gk_popFrame h1
         | exact gk_stackrestore h1)

/-- A tactic for the side goal of `liftG_grp`. -/
macro "gkeeps" : tactic => `(tactic| first
  | exact gOwn_grp _
  | (intro _ _ _ h; cases h; rfl)
  | (intro _ _ _ h; simp only [Except.map] at h; split at h <;> cases h <;> rfl))

@[semwalk] theorem liftG_grp' {f : GThread pick → Except Outcome (β × GThread pick)}
    (hf : GKeeps f) : GrpAt ω (liftG pick f) s := liftG_grp hf
@[semwalk] theorem issueG_grp' (mk : Nat → BReq β) (hmk : ∀ g, (mk g).grp = g) :
    GrpAt ω (@issueG pick ω β mk) s := issueG_grp mk hmk
@[semwalk] theorem kAccess_grp (r : CReq β) : GrpAt ω (@kAccess pick ω β r) s :=
  liftG_grp (gOwn_grp r)
@[semwalk] theorem recCheck_grp (r : CReq β) : GrpAt ω (@recCheck pick ω β r) s := by
  unfold recCheck; refine liftG_grp fun g v g' h => ?_
  cases hg : gOwn r g <;> rw [hg] at h <;> cases h; rfl
@[semwalk] theorem gRd_grp : GrpAt ω (gRd pick) s := by grp_def gRd
@[semwalk] theorem gGrp_grp : GrpAt ω (gGrp pick) s := by grp_def gGrp
@[semwalk] theorem gTopAct_grp : GrpAt ω (gTopAct (pick := pick)) s := by grp_def gTopAct
@[semwalk] theorem getMem_grp : GrpAt ω (getMem (H := GMem pick)) s := by grp_def getMem
@[semwalk] theorem setMem_grp (m) : GrpAt ω (setMem (H := GMem pick) m) s := by grp_def setMem
@[semwalk] theorem ordered_grp (r : CReq β) :
    GrpAt ω (LogHeap.ordered (S := GThread pick) (L := BOp) r) s := by
  unfold LogHeap.ordered
  refine GrpAt.get_bind ?_
  split
  · exact GrpAt.throw _
  · exact GrpAt.pure _

macro "grp_heap " c:ident : tactic => `(tactic| (unfold $c:ident; semwalk (disch := first
    | rfl
    | exact fun _ => rfl
    | gkeeps
    | grp_hyp)))

@[semwalk] theorem gLiveCheck_grp (x w z) : GrpAt ω (@gLiveCheck pick ω x w z) s := by
  grp_heap gLiveCheck
@[semwalk] theorem gLiveOf_grp (b) : GrpAt ω (@gLiveOf pick ω b) s := by grp_heap gLiveOf
@[semwalk] theorem guessRead_grp (r : CReq β) (md x) : GrpAt ω (@guessRead pick ω β r md x) s := by
  grp_heap guessRead
@[semwalk] theorem gRmw_grp (t p a f upd fail x) :
    GrpAt ω (@gRmw pick ω t p a f upd fail x) s := by grp_heap gRmw
@[semwalk] theorem gCopy_grp (r xs xd) : GrpAt ω (@gCopy pick ω r xs xd) s := by grp_heap gCopy
@[semwalk] theorem gWrite_grp (r : CReq β) : GrpAt ω (@gWrite pick ω β r) s := by grp_heap gWrite
@[semwalk] theorem gStoreBack_grp (r x) : GrpAt ω (@gStoreBack pick ω r x) s := by
  grp_heap gStoreBack
@[semwalk] theorem gWriteChk_grp (r : CReq β) (x) : GrpAt ω (@gWriteChk pick ω β r x) s := by
  grp_heap gWriteChk
@[semwalk] theorem gLifetimeEnd_grp (r p) : GrpAt ω (@gLifetimeEnd pick ω r p) s := by
  grp_heap gLifetimeEnd
@[semwalk] theorem gMark_grp (p) : GrpAt ω (@gMark pick ω p) s := by grp_heap gMark
@[semwalk] theorem gAlloc_grp (r) : GrpAt ω (@gAlloc pick ω r) s := by grp_heap gAlloc
@[semwalk] theorem gKeptMark_grp (p) : GrpAt ω (@gKeptMark pick ω p) s := by grp_heap gKeptMark
@[semwalk] theorem gAllocKept_grp (r) : GrpAt ω (@gAllocKept pick ω r) s := by
  grp_heap gAllocKept
@[semwalk] theorem gHeapMark_grp (p) : GrpAt ω (@gHeapMark pick ω p) s := by grp_heap gHeapMark
@[semwalk] theorem gHeapAlloc_grp (r) : GrpAt ω (@gHeapAlloc pick ω r) s := by
  grp_heap gHeapAlloc
@[semwalk] theorem gHeapAllocW_grp (r) : GrpAt ω (@gHeapAllocW pick ω r) s := by
  grp_heap gHeapAllocW
@[semwalk] theorem gAllocW_grp (r) : GrpAt ω (@gAllocW pick ω r) s := by grp_heap gAllocW
@[semwalk] theorem gFree_grp (r p) : GrpAt ω (@gFree pick ω r p) s := by grp_heap gFree
@[semwalk] theorem gEnds_grp (r : CReq β) (v e) : GrpAt ω (@gEnds pick ω β r v e) s := by
  grp_heap gEnds
@[semwalk] theorem gDead_grp (r : CReq β) (e) : GrpAt ω (@gDead pick ω β r e) s := by
  grp_heap gDead
@[semwalk] theorem gHide_grp (r h bs) : GrpAt ω (@gHide pick ω r h bs) s := by grp_heap gHide
@[semwalk] theorem gPush_grp (r) : GrpAt ω (@gPush pick ω r) s := by grp_heap gPush
@[semwalk] theorem gPop_grp (r) : GrpAt ω (@gPop pick ω r) s := by grp_heap gPop
@[semwalk] theorem gLifetime_grp (r st p) : GrpAt ω (@gLifetime pick ω r st p) s := by
  grp_heap gLifetime
@[semwalk] theorem gEnter_grp (r nf) : GrpAt ω (@gEnter pick ω r nf) s := by grp_heap gEnter
@[semwalk] theorem gExit_grp : GrpAt ω (@gExit pick ω) s := by grp_heap gExit
@[semwalk] theorem gOrdered_grp (r : CReq β) {k : MG (GMem pick) β} (hk : ∀ s, GrpAt ω k s) :
    GrpAt ω (gOrdered pick r k) s := by
  unfold gOrdered
  exact (hk s).bind fun _ _ _ s₁ _ => (ordered_grp (ω := ω) (s := s₁) r).bind
    fun _ _ _ _ _ => GrpAt.pure _
@[semwalk] theorem gRootMarks_grp (ms) : GrpAt ω (@gRootMarks pick ω ms) s := by
  grp_heap gRootMarks
@[semwalk] theorem gRoots_grp (r : CReq β) {k : MG (GMem pick) β} (hk : ∀ s, GrpAt ω k s) :
    GrpAt ω (@gRoots pick ω β r k) s := by grp_heap gRoots
@[semwalk] theorem gAccess_grp (r : CReq β) : GrpAt ω (@gAccess pick ω β r) s := by
  cases r
  case allocGlobal kept => cases kept <;> grp_heap gAccess
  all_goals grp_heap gAccess

/-- **The guessing heap's requests** (`access_gmem`) pass the count and append operations in the
groups it passed. -/
@[semwalk] theorem access_grp (w : Who) (r : CReq β) :
    GrpAt w (LHeap.access (H := GMem pick) w r) s := by
  rw [access_gmem]
  exact gOrdered_grp r fun _ => gRoots_grp r fun _ => gAccess_grp r

/-- The guessing heap's OS requests are the plain ones (`osReqPlain`): they pass no operation. -/
@[semwalk] theorem osReq_grp (w : Who) (r : OSReq β) :
    GrpAt ω (LHeap.osReq (H := GMem pick) w r) s := by
  show GrpAt ω (osReqPlain r) s
  cases r <;> (simp only [osReqPlain]; grp_walk)

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
@[semwalk] theorem onMain_grp [Who] {x : MG (GMem pick) α} (hx : ∀ s, GrpAt ω x s) :
    GrpAt ω (Sys.onMain x) s := by
  unfold Sys.onMain; split
  · exact hx s
  · grp_walk

end Heap

/-! ## The state and the values -/

section
variable {pk : Pick} {ω : Who} {ς : StG (GMem pk)}

@[semwalk]
theorem getAddrs_grp : GrpAt ω (getAddrs (H := GMem pk)) ς := by grp_def getAddrs
@[semwalk]
theorem memRead_grp {α : Type} (f : Mem → Except Outcome α) :
    GrpAt (α := α) ω (memRead (H := GMem pk) f) ς := by grp_def memRead
@[semwalk]
theorem memWrite_grp (f) : GrpAt ω (memWrite (H := GMem pk) f) ς := by
  grp_def memWrite
@[semwalk]
theorem stackWrite_grp (f) : GrpAt ω (stackWrite (H := GMem pk) f) ς := by
  grp_def stackWrite
@[semwalk]
theorem liftMem_grp {α : Type} (f : Mem → Except Outcome (α × Mem)) :
    GrpAt (α := α) ω (liftMem (H := GMem pk) f) ς := by grp_def liftMem
@[semwalk]
theorem raiseDeferred_grp {α : Type} (v : α) :
    GrpAt ω (raiseDeferred (H := GMem pk) v) ς := by
  unfold raiseDeferred fnNofreeAfter; grp_walk
@[semwalk]
theorem checkForeign_grp (s b x c n w d) :
    GrpAt ω (checkForeign (H := GMem pk) s b x c n w d) ς := by
  grp_def checkForeign
@[semwalk]
theorem callbacksForbidden_grp :
    GrpAt ω (callbacksForbidden (H := GMem pk)) ς := by
  grp_def callbacksForbidden


@[semwalk]
theorem throwIllFormed_grp {α : Type} (w) :
    GrpAt ω (throwIllFormed (m := MG (GMem pk)) (α := α) w) ς :=
  GrpAt.throw _
@[semwalk]
theorem Val.asInt_grp (w v) : GrpAt ω (Val.asInt (m := MG (GMem pk)) w v) ς := by
  grp_def Val.asInt
@[semwalk]
theorem Val.asIntLanes_grp (w v) :
    GrpAt ω (Val.asIntLanes (m := MG (GMem pk)) w v) ς := by
  grp_def Val.asIntLanes
@[semwalk]
theorem Val.asPtr_grp (v) :
    GrpAt ω (Val.asPtr (m := MG (GMem pk)) v) ς := by grp_def Val.asPtr
@[semwalk]
theorem Val.asVec_grp (v) :
    GrpAt ω (Val.asVec (m := MG (GMem pk)) v) ς := by grp_def Val.asVec
@[semwalk]
theorem IBinOp.run_grp (op fl w) (x y : PVal w) :
    GrpAt ω (IBinOp.run (m := MG (GMem pk)) op fl x y) ς := by grp_def IBinOp.run
@[semwalk]
theorem IBinOp.runLanes_grp (op fl w) (xs ys : List (PVal w)) :
    GrpAt ω (IBinOp.runLanes (m := MG (GMem pk)) op fl xs ys) ς := by
  grp_def IBinOp.runLanes
@[semwalk]
theorem PVal.getDefined_grp (why w) (x : PVal w) :
    GrpAt ω (PVal.getDefined (m := MG (GMem pk)) why x) ς := by grp_def PVal.getDefined
@[semwalk]
theorem Val.binOp_grp (op fl w a b) :
    GrpAt ω (Val.binOp (m := MG (GMem pk)) op fl w a b) ς := by
  grp_def Val.binOp
@[semwalk]
theorem Val.icmp_grp (p sg w a b) :
    GrpAt ω (Val.icmp (m := MG (GMem pk)) p sg w a b) ς := by
  grp_def Val.icmp
@[semwalk]
theorem Val.cast_grp (op fl w v a) :
    GrpAt ω (Val.cast (m := MG (GMem pk)) op fl w v a) ς := by
  grp_def Val.cast
@[semwalk]
theorem Val.select1_grp (t c a b) :
    GrpAt ω (Val.select1 (m := MG (GMem pk)) t c a b) ς := by
  grp_def Val.select1
@[semwalk]
theorem Val.select_grp (t c a b) :
    GrpAt ω (Val.select (m := MG (GMem pk)) t c a b) ς := by
  grp_def Val.select
@[semwalk]
theorem Val.asCond_grp (w why c) :
    GrpAt ω (Val.asCond (m := MG (GMem pk)) w why c) ς := by
  grp_def Val.asCond


end

/-! ## The semantics -/

section
variable {pk : Pick} {ω : Who} {ς : StG (GMem pk)}

@[semwalk]
theorem HeapReg.freeNote_grp (fs) : GrpAt ω (HeapReg.freeNote (H := GMem pk) fs) ς :=
  GrpAt.pure ()
@[semwalk]
theorem HeapReg.envNote_grp (sy b a) :
    GrpAt ω (HeapReg.envNote (H := GMem pk) sy b a) ς :=
  GrpAt.pure ()
@[semwalk]
theorem fnNofreeAfter_grp {α : Type} (why : Option String) (v : α) :
    GrpAt ω (fnNofreeAfter (H := GMem pk) why v) ς := by
  grp_def fnNofreeAfter
@[semwalk]
theorem checkFree_grp (b via fam) : GrpAt ω (checkFree (H := GMem pk) b via fam) ς := by
  grp_def checkFree
@[semwalk]
theorem checkStackFree_grp (bs note) :
    GrpAt ω (checkStackFree (H := GMem pk) bs note) ς := by
  grp_def checkStackFree

@[semwalk]
theorem checkEffect_grp (p n w d) : GrpAt ω (checkEffect (H := GMem pk) p n w d) ς := by
  grp_def checkEffect
@[semwalk]
theorem checkRead_grp (p n) : GrpAt ω (checkRead (H := GMem pk) p n) ς := by
  grp_def checkRead
@[semwalk]
theorem checkWrite_grp (p n) : GrpAt ω (checkWrite (H := GMem pk) p n) ς := by
  grp_def checkWrite
@[semwalk]
theorem poisonInits_grp (z) : GrpAt ω (poisonInits (H := GMem pk) z) ς := by
  grp_def poisonInits
@[semwalk]
theorem checkRmw_grp (p n) : GrpAt ω (checkRmw (H := GMem pk) p n) ς := by
  grp_def checkRmw
@[semwalk]
theorem checkAtomicRmw_grp (p n) : GrpAt ω (checkAtomicRmw (H := GMem pk) p n) ς := by
  grp_def checkAtomicRmw
@[semwalk]
theorem checkAtomicWrite_grp (p n) :
    GrpAt ω (checkAtomicWrite (H := GMem pk) p n) ς := by
  grp_def checkAtomicWrite
@[semwalk]
theorem checkEnvAccess_grp (b runs c w f) :
    GrpAt ω (checkEnvAccess (H := GMem pk) b runs c w f) ς := by
  grp_def checkEnvAccess

/-! ### `IR/Value/Aggregate.lean` -/

@[semwalk]
theorem Val.asAgg_grp (x) :
    GrpAt ω (Val.asAgg (m := MG (GMem pk)) x) ς := by grp_def Val.asAgg
@[semwalk]
theorem Val.asBytes_grp (x) :
    GrpAt ω (Val.asBytes (m := MG (GMem pk)) x) ς := by grp_def Val.asBytes
@[semwalk]
theorem Val.extractElement_grp (vt w v idx) :
    GrpAt ω (Val.extractElement (m := MG (GMem pk)) vt w v idx) ς := by
  grp_def Val.extractElement
@[semwalk]
theorem Val.insertElement_grp (vt w v e idx) :
    GrpAt ω (Val.insertElement (m := MG (GMem pk)) vt w v e idx) ς := by
  grp_def Val.insertElement
@[semwalk]
theorem Val.shuffle_grp (t v₁ v₂ mask) :
    GrpAt ω (Val.shuffle (m := MG (GMem pk)) t v₁ v₂ mask) ς := by grp_def Val.shuffle
@[semwalk]
theorem Val.extractValue_grp (a0 a1) :
    GrpAt ω (Val.extractValue (m := MG (GMem pk)) a0 a1) ς := by
  induction a1 generalizing a0 ς with
  | nil => grp_def Val.extractValue
  | cons i is ih => grp_def Val.extractValue
@[semwalk]
theorem Val.insertValue_grp (a0 a1 a2) :
    GrpAt ω (Val.insertValue (m := MG (GMem pk)) a0 a1 a2) ς := by
  induction a2 generalizing a0 ς with
  | nil => grp_def Val.insertValue
  | cons i is ih => grp_def Val.insertValue

/-! ### `IR/Sem/Gep.lean` -/

@[semwalk]
theorem gepWalk_grp (a0 a1) : GrpAt ω (gepWalk (H := GMem pk) a0 a1) ς := by
  induction a1 generalizing a0 ς with
  | nil => grp_def gepWalk
  | cons i is ih => cases a0 <;> grp_def gepWalk
@[semwalk]
theorem gepTerms_grp (srcTy x) :
    GrpAt ω (gepTerms (H := GMem pk) srcTy x) ς := by grp_def gepTerms
@[semwalk]
theorem blockSize?_grp (b) :
    GrpAt ω (blockSize? (H := GMem pk) b) ς := by grp_def blockSize?
@[semwalk]
theorem blockAddr?_grp (b) :
    GrpAt ω (blockAddr? (H := GMem pk) b) ς := by grp_def blockAddr?
@[semwalk]
theorem gep_grp (fl srcTy base idxs as) :
    GrpAt ω (gep (H := GMem pk) fl srcTy base idxs as) ς := by
  -- Each `if` whole (`ite_of`) before any `split`: the walk inlines the body's `let`s, and a
  -- `split` of an `if` rewrites the whole goal.
  unfold gep
  repeat' (first | semwalk_step | (refine GrpAt.ite_of ?_ ?_) | assumption | split | (dsimp only))
  all_goals grp_walk

/-! ### `IR/Sem/Operand.lean` -/

@[semwalk]
theorem Val.bitLanes_grp (w x) :
    GrpAt ω (Val.bitLanes (H := GMem pk) w x) ς := by grp_def Val.bitLanes
@[semwalk]
theorem Byte.resolveR_grp (b) :
    GrpAt ω (Byte.resolveR (H := GMem pk) b) ς := by grp_def Byte.resolveR
@[semwalk]
theorem Bytes.resolveR_grp (bs) :
    GrpAt ω (Bytes.resolveR (H := GMem pk) bs) ς := by grp_def Bytes.resolveR
@[semwalk]
theorem Bytes.castR_grp (t bs) :
    GrpAt ω (Bytes.castR (H := GMem pk) t bs) ς := by grp_def Bytes.castR
@[semwalk]
theorem bitcastLanesVal_grp (src dst v) :
    GrpAt ω (bitcastLanesVal (H := GMem pk) src dst v) ς := by grp_def bitcastLanesVal
@[semwalk]
theorem bitcastVal_grp (src dst v) :
    GrpAt ω (bitcastVal (H := GMem pk) src dst v) ς := by grp_def bitcastVal
@[semwalk]
theorem checkR_grp (p n a acc) :
    GrpAt ω (checkR (H := GMem pk) p n a acc) ς := by grp_def checkR
@[semwalk]
theorem exposeR_grp (q) :
    GrpAt ω (exposeR (H := GMem pk) q) ς := by grp_def exposeR
@[semwalk]
theorem PPtr.fixedR_grp (p) :
    GrpAt ω (PPtr.fixedR (H := GMem pk) p) ς := by grp_def PPtr.fixedR
@[semwalk]
theorem PPtr.castR_grp (d p) :
    GrpAt ω (PPtr.castR (H := GMem pk) d p) ς := by grp_def PPtr.castR
@[semwalk]
theorem PPtr.addrR_grp (p) :
    GrpAt ω (PPtr.addrR (H := GMem pk) p) ς := by grp_def PPtr.addrR
@[semwalk]
theorem PPtr.toIntR_grp (b p) :
    GrpAt ω (PPtr.toIntR (H := GMem pk) b p) ς := by grp_def PPtr.toIntR
@[semwalk]
theorem PPtr.stampR_grp (p) :
    GrpAt ω (PPtr.stampR (H := GMem pk) p) ς := by grp_def PPtr.stampR
@[semwalk]
theorem castVal_grp (op fl src dst v) :
    GrpAt ω (castVal (H := GMem pk) op fl src dst v) ς := by grp_def castVal
@[semwalk]
theorem Val.asIdx_grp (x) :
    GrpAt ω (Val.asIdx (H := GMem pk) x) ς := by grp_def Val.asIdx
@[semwalk]
theorem addrOf_grp (what x) :
    GrpAt ω (addrOf (H := GMem pk) what x) ς := by grp_def addrOf
@[semwalk]
theorem provRes_grp (ρ sl v) :
    GrpAt ω (provRes (H := GMem pk) ρ sl v) ς := by grp_def provRes
mutual
@[semwalk]
theorem Const.eval_grp : (c : Const) → ∀ ς : StG (GMem pk), GrpAt ω (Const.eval (H := GMem pk) c) ς
  | .vec _ cs => by intro ς; have := fun ς' => Const.evalList_grp cs ς'; grp_def Const.eval
  | .arr _ cs => by intro ς; have := fun ς' => Const.evalList_grp cs ς'; grp_def Const.eval
  | .struct _ cs => by intro ς; have := fun ς' => Const.evalList_grp cs ς'; grp_def Const.eval
  | .bin _ _ _ a b => by
    intro ς; have := fun ς' => Const.eval_grp a ς'; have := fun ς' => Const.eval_grp b ς'; grp_def Const.eval
  | .cast _ _ _ _ c => by intro ς; have := fun ς' => Const.eval_grp c ς'; grp_def Const.eval
  | .gep _ _ b cs => by
    intro ς; have := fun ς' => Const.eval_grp b ς'; have := fun ς' => Const.evalList_grp cs ς'; grp_def Const.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by intro ς; grp_def Const.eval
@[semwalk]
theorem Const.evalList_grp :
    (cs : List Const) → ∀ ς : StG (GMem pk), GrpAt ω (Const.evalList (H := GMem pk) cs) ς
  | [] => by intro ς; grp_def Const.evalList
  | c :: cs => by
    intro ς; have := fun ς' => Const.eval_grp c ς'; have := fun ς' => Const.evalList_grp cs ς'; grp_def Const.evalList
end
@[semwalk]
theorem Opd.eval_grp (ρ x) :
    GrpAt ω (Opd.eval (H := GMem pk) ρ x) ς := by grp_def Opd.eval
@[semwalk]
theorem Opd.evalList_grp (ρ os) :
    GrpAt ω (Opd.evalList (H := GMem pk) ρ os) ς := by grp_def Opd.evalList
@[semwalk]
theorem PPtr.resolveR_grp (p n al c) :
    GrpAt ω (PPtr.resolveR (H := GMem pk) p n al c) ς := by grp_def PPtr.resolveR
@[semwalk]
theorem PPtr.resolveP_grp (p n c) :
    GrpAt ω (PPtr.resolveP (H := GMem pk) p n c) ς := by grp_def PPtr.resolveP

/-! ### `IR/Sem/Float.lean` -/

@[semwalk]
theorem pick_grp {w : Nat} (fp cs) :
    GrpAt ω (pick (H := GMem pk) (w := w) fp cs) ς := by grp_def pick
@[semwalk]
theorem fbinVal_grp (fp op fl f a b) :
    GrpAt ω (fbinVal (H := GMem pk) fp op fl f a b) ς := by grp_def fbinVal
@[semwalk]
theorem fnegVal_grp (fp fl f a) :
    GrpAt ω (fnegVal (H := GMem pk) fp fl f a) ς := by grp_def fnegVal
@[semwalk]
theorem fcmpVal_grp (p fl f a b) :
    GrpAt ω (fcmpVal (H := GMem pk) p fl f a b) ς := by grp_def fcmpVal
@[semwalk]
theorem fcastVal_grp (fp op fl nneg src dst v) :
    GrpAt ω (fcastVal (H := GMem pk) fp op fl nneg src dst v) ς := by grp_def fcastVal
@[semwalk]
theorem fmaVal_grp (fp t a b c) :
    GrpAt ω (fmaVal (H := GMem pk) fp t a b c) ς := by grp_def fmaVal
@[semwalk]
theorem fmuladdVal_grp (fp t a b c) :
    GrpAt ω (fmuladdVal (H := GMem pk) fp t a b c) ς := by grp_def fmuladdVal
@[semwalk]
theorem FmaOpd.read_grp (nd f ρ o) :
    GrpAt ω (FmaOpd.read (H := GMem pk) nd f ρ o) ς := by grp_def FmaOpd.read
@[semwalk]
theorem Contraction.holds_grp (ρ c) :
    GrpAt ω (Contraction.holds (H := GMem pk) ρ c) ς := by grp_def Contraction.holds
@[semwalk]
theorem Contraction.cands_grp (nd f ρ own c) :
    GrpAt ω (Contraction.cands (H := GMem pk) nd f ρ own c) ς := by
  grp_def Contraction.cands
@[semwalk]
theorem pickAlt_grp {w : Nat} (alts) :
    GrpAt ω (pickAlt (H := GMem pk) (w := w) alts) ς := by grp_def pickAlt
@[semwalk]
theorem fbinCVal_grp (fp op fl f cs ρ a b) :
    GrpAt ω (fbinCVal (H := GMem pk) fp op fl f cs ρ a b) ς := by grp_def fbinCVal

/-! ### `IR/Sem/Inst.lean` -/

@[semwalk]
theorem ptrIcmp_grp (p samesign a b) :
    GrpAt ω (ptrIcmp (H := GMem pk) p samesign a b) ς := by grp_def ptrIcmp
@[semwalk]
theorem cmpxchgCapture_grp (t c r) :
    GrpAt ω (cmpxchgCapture (H := GMem pk) t c r) ς := by grp_def cmpxchgCapture
@[semwalk]
theorem icmpVal_grp (p samesign t a b) :
    GrpAt ω (icmpVal (H := GMem pk) p samesign t a b) ς := by grp_def icmpVal
@[semwalk]
theorem chooseInts_grp (n : Nat) : GrpAt ω (chooseInts (H := GMem pk) n) ς := by
  induction n generalizing ς with
  | zero => grp_def chooseInts
  | succ n ih => grp_def chooseInts
@[semwalk]
theorem freezeVal_grp (v) :
    GrpAt ω (freezeVal (H := GMem pk) v) ς := by grp_def freezeVal
@[semwalk]
theorem ValMd.applyLeaf_grp (md x) :
    GrpAt ω (ValMd.applyLeaf (H := GMem pk) md x) ς := by grp_def ValMd.applyLeaf
@[semwalk]
theorem ValMd.apply_grp (md v) :
    GrpAt ω (ValMd.apply (H := GMem pk) md v) ς := by grp_def ValMd.apply
@[semwalk]
theorem ValMd.applyPoison_grp (md v) :
    GrpAt ω (ValMd.applyPoison (H := GMem pk) md v) ς := by grp_def ValMd.applyPoison
@[semwalk]
theorem bitextractVal_grp (t src off) :
    GrpAt ω (bitextractVal (H := GMem pk) t src off) ς := by grp_def bitextractVal
@[semwalk]
theorem bitinsertVal_grp (bt t base v off) :
    GrpAt ω (bitinsertVal (H := GMem pk) bt t base v off) ς := by grp_def bitinsertVal
@[semwalk]
theorem volatilePre_grp (okTy what p n a acc) :
    GrpAt ω (volatilePre (H := GMem pk) okTy what p n a acc) ς := by grp_def volatilePre
@[semwalk]
theorem Inst.exec_grp (ρ i ur fp sl tgt) :
    GrpAt ω (Inst.exec (H := GMem pk) ρ i ur fp sl tgt) ς := by grp_def Inst.exec

/-! ### `IR/Sem/Eh.lean` -/

@[semwalk]
theorem Eh.excBlock_grp (what v) :
    GrpAt ω (Eh.excBlock (H := GMem pk) what v) ς := by grp_def Eh.excBlock
@[semwalk]
theorem Eh.getField_grp (p o t) :
    GrpAt ω (Eh.getField (H := GMem pk) p o t) ς := by grp_def Eh.getField
@[semwalk]
theorem Eh.setField_grp (p o t v) :
    GrpAt ω (Eh.setField (H := GMem pk) p o t v) ς := by grp_def Eh.setField
@[semwalk]
theorem Eh.getPtrField_grp (what p o) :
    GrpAt ω (Eh.getPtrField (H := GMem pk) what p o) ς := by grp_def Eh.getPtrField
@[semwalk]
theorem Eh.thrownType_grp (what p) :
    GrpAt ω (Eh.thrownType (H := GMem pk) what p) ς := by grp_def Eh.thrownType
@[semwalk]
theorem Eh.caught_grp :
    GrpAt ω (Eh.caught (H := GMem pk)) ς := by grp_def Eh.caught
@[semwalk]
theorem Eh.setCaught_grp (e) :
    GrpAt ω (Eh.setCaught (H := GMem pk) e) ς := by grp_def Eh.setCaught
@[semwalk]
theorem Eh.allocate_grp (n) :
    GrpAt ω (Eh.allocate (H := GMem pk) n) ς := by grp_def Eh.allocate
@[semwalk]
theorem Eh.release_grp (p) :
    GrpAt ω (Eh.release (H := GMem pk) p) ς := by grp_def Eh.release
@[semwalk]
theorem Eh.free_grp (obj) :
    GrpAt ω (Eh.free (H := GMem pk) obj) ς := by grp_def Eh.free
@[semwalk]
theorem Eh.throw__grp (obj tinfo dtor) :
    GrpAt ω (Eh.throw_ (H := GMem pk) obj tinfo dtor) ς := by grp_def Eh.throw_
@[semwalk]
theorem Eh.getExceptionPtr_grp (exn) :
    GrpAt ω (Eh.getExceptionPtr (H := GMem pk) exn) ς := by grp_def Eh.getExceptionPtr
@[semwalk]
theorem Eh.beginCatch_grp (exn) :
    GrpAt ω (Eh.beginCatch (H := GMem pk) exn) ς := by grp_def Eh.beginCatch
@[semwalk]
theorem Eh.endCatch_grp :
    GrpAt ω (Eh.endCatch (H := GMem pk)) ς := by grp_def Eh.endCatch
@[semwalk]
theorem Eh.checkResume_grp (e) :
    GrpAt ω (Eh.checkResume (H := GMem pk) e) ς := by grp_def Eh.checkResume
@[semwalk]
theorem Eh.atexit_grp (dtor obj) :
    GrpAt ω (Eh.atexit (H := GMem pk) dtor obj) ς := by grp_def Eh.atexit
@[semwalk]
theorem Eh.typeidFor_grp (tinfo) :
    GrpAt ω (Eh.typeidFor (H := GMem pk) tinfo) ς := by grp_def Eh.typeidFor
@[semwalk]
theorem Eh.catches_grp (m h t) :
    GrpAt ω (Eh.catches (H := GMem pk) m h t) ς := by grp_def Eh.catches
@[semwalk]
theorem Eh.firstCatch_grp (a0 a1 a2) :
    GrpAt ω (Eh.firstCatch (H := GMem pk) a0 a1 a2) ς := by
  induction a2 generalizing ς with
  | nil => grp_def Eh.firstCatch
  | cons c cs ih => cases c <;> grp_def Eh.firstCatch
@[semwalk]
theorem Eh.adjustedFor_grp (m p x) :
    GrpAt ω (Eh.adjustedFor (H := GMem pk) m p x) ς := by grp_def Eh.adjustedFor
@[semwalk]
theorem Eh.landing?_grp (m lp e) :
    GrpAt ω (Eh.landing? (H := GMem pk) m lp e) ς := by grp_def Eh.landing?
@[semwalk]
theorem Eh.exec_grp (f args) :
    GrpAt ω (Eh.exec (H := GMem pk) f args) ς := by grp_def Eh.exec

/-! ### `IR/Sem/Havoc.lean` and `IR/Sem/Sys/Base.lean`: the draws and the start, which the raw
entry reads below the intrinsics -/

@[semwalk]
theorem chooseEnvs_grp (n : Nat) : GrpAt ω (chooseEnvs (H := GMem pk) n) ς := by
  induction n generalizing ς with
  | zero => grp_def chooseEnvs
  | succ n ih => grp_def chooseEnvs
/-- A list's effects, in order (`List.forM`), pass no operation when none does. -/
@[semwalk]
theorem forM_grp {γ : Type} {f : γ → MG (GMem pk) PUnit} (hf : ∀ a s, GrpAt ω (f a) s) :
    ∀ (l : List γ) (s : StG (GMem pk)), GrpAt ω (l.forM f) s
  | [] => SemM.Closed.pure (Φ := fun _ x => ∀ s, GrpAt ω x s) _
  | a :: l => SemM.Closed.bind (Φ := fun _ x => ∀ s, GrpAt ω x s) (hf a) fun _ => forM_grp hf l
/-- The environment's answer to a question (`Sys.draw`). -/
@[semwalk]
theorem Sys.draw_grp (q : OS.Ask) : GrpAt ω (Sys.draw (H := GMem pk) q) ς := by
  unfold Sys.draw; split <;> grp_walk
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
@[semwalk]
theorem Sys.ensureStarted_grp (cfg : SemCfg) :
    GrpAt ω (Sys.ensureStarted (H := GMem pk) cfg) ς := by
  unfold Sys.ensureStarted Sys.startAnswers; grp_walk
/-- The source's word at a point of a call (`Sys.src`). -/
@[semwalk]
theorem Sys.src_grp (cfg : SemCfg) (p : Sys.Point) :
    GrpAt ω (Sys.src (H := GMem pk) cfg p) ς := by
  unfold Sys.src; split <;> grp_walk
/-- The answer to a question (`Sys.answer`). -/
@[semwalk]
theorem Sys.answer_grp (cfg : SemCfg) (q : OS.Ask) :
    GrpAt ω (Sys.answer (H := GMem pk) cfg q) ς := by
  unfold Sys.answer; split <;> grp_walk

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
@[semwalk]
theorem Sys.rawWords_grp (vs : List Val) : GrpAt ω (Sys.rawWords (H := GMem pk) vs) ς := by
  induction vs generalizing ς with
  | nil => grp_def Sys.rawWords
  | cons v vs ih => grp_def Sys.rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
@[semwalk]
theorem Sys.rawDecode_grp (mem : Bool) (num : Val) (args : List Val) :
    GrpAt ω (Sys.rawDecode (H := GMem pk) mem num args) ς := by grp_def Sys.rawDecode
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`). -/
@[semwalk]
theorem Sys.rawCopyIn_grp (bulk : Option Nat) (p : Val) (n : Nat) :
    GrpAt ω (Sys.rawCopyIn (H := GMem pk) bulk p n) ς := by grp_def Sys.rawCopyIn
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`). -/
@[semwalk]
theorem Sys.rawCopyOut_grp (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    GrpAt ω (Sys.rawCopyOut (H := GMem pk) bulk p bs) ς := by grp_def Sys.rawCopyOut
/-- A kernel critical section run through the raw entry's instance (`OSOps.run` over
`Sys.rawOps`). -/
@[semwalk]
theorem Sys.rawRun_grp (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    GrpAt ω ((Sys.rawOps (H := GMem pk) cfg).run sp a) ς := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  grp_walk
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
@[semwalk]
theorem Sys.quietRun_grp (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    GrpAt ω ((Sys.quietOps (H := GMem pk) cfg).run sp a) ς := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  grp_walk
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
@[semwalk]
theorem Sys.inRun_grp (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    GrpAt ω ((Sys.inOps (H := GMem pk) cfg).run sp a) ς := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  grp_walk
/-- What a section's run gives (`Sys.retOf`). -/
@[semwalk]
theorem Sys.retOf_grp (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    GrpAt ω (Sys.retOf (H := GMem pk) r) ς := by grp_def Sys.retOf
/-- The section of a phase at the raw entry (`Sys.rawSection`). -/
@[semwalk]
theorem Sys.rawSection_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.rawSection (H := GMem pk) cfg c) ς := by grp_def Sys.rawSection
/-- The section of a phase, copying nothing (`Sys.quietSection`). -/
@[semwalk]
theorem Sys.quietSection_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.quietSection (H := GMem pk) cfg c) ς := by grp_def Sys.quietSection
/-- The section of a phase, copying in only (`Sys.inSection`). -/
@[semwalk]
theorem Sys.inSection_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.inSection (H := GMem pk) cfg c) ς := by grp_def Sys.inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
@[semwalk]
theorem Sys.rawQuiet_grp (cfg : SemCfg) (k : Nat) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.rawQuiet (H := GMem pk) cfg k c) ς := by
  induction k generalizing c ς with
  | zero => grp_def Sys.rawQuiet
  | succ k ih => grp_def Sys.rawQuiet
/-- A call's sections after its first copying phase (`Sys.rawCopying`). -/
@[semwalk]
theorem Sys.rawCopying_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.rawCopying (H := GMem pk) cfg c) ς := by grp_def Sys.rawCopying
/-- The whole call in one step (`Sys.rawWhole`). -/
@[semwalk]
theorem Sys.rawWhole_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.rawWhole (H := GMem pk) cfg c) ς := by grp_def Sys.rawWhole
/-- **A system call through the raw entry, whole in this step** (`Sys.raw`) passes no
operation. -/
@[semwalk]
theorem Sys.raw_grp (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    GrpAt ω (Sys.raw (H := GMem pk) cfg mem num args) ς := by grp_def Sys.raw
/-- **A raw call that goes on in a later step** (`Sys.rawResume`). -/
@[semwalk]
theorem Sys.rawResume_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.rawResume (H := GMem pk) cfg c) ς := by grp_def Sys.rawResume

/-! ### `IR/Sem/Intrinsic.lean` -/

@[semwalk]
theorem intLanes_grp (t v) :
    GrpAt ω (intLanes (H := GMem pk) t v) ς := by grp_def intLanes
@[semwalk]
theorem ofLanes_grp (w isVec xs) :
    GrpAt ω (ofLanes (H := GMem pk) w isVec xs) ς := by grp_def ofLanes
@[semwalk]
theorem lanes1_grp (t f a) :
    GrpAt ω (lanes1 (H := GMem pk) t f a) ς := by grp_def lanes1
@[semwalk]
theorem lanes2_grp (t f a b) :
    GrpAt ω (lanes2 (H := GMem pk) t f a b) ς := by grp_def lanes2
@[semwalk]
theorem lanes3_grp (t f a b c) :
    GrpAt ω (lanes3 (H := GMem pk) t f a b c) ς := by grp_def lanes3
@[semwalk]
theorem immBool_grp (v) :
    GrpAt ω (immBool (H := GMem pk) v) ς := by grp_def immBool
@[semwalk]
theorem memLen_grp (w v) :
    GrpAt ω (memLen (H := GMem pk) w v) ς := by grp_def memLen
@[semwalk]
theorem assumeAlignExec_grp (aw ow p a o) :
    GrpAt ω (assumeAlignExec (H := GMem pk) aw ow p a o) ς := by grp_def assumeAlignExec
@[semwalk]
theorem checkInlineRanges_grp (i d s len) :
    GrpAt ω (checkInlineRanges (H := GMem pk) i d s len) ς := by
  grp_def checkInlineRanges
@[semwalk]
theorem vaBuild_grp (pr) : GrpAt ω (vaBuild (H := GMem pk) pr) ς := by grp_def vaBuild
@[semwalk]
theorem vaFill_grp (p bs) : GrpAt ω (vaFill (H := GMem pk) p bs) ς := by grp_def vaFill
@[semwalk]
theorem vaAreas_grp : GrpAt ω (vaAreas (H := GMem pk)) ς := by grp_def vaAreas
@[semwalk]
theorem vaStartExec_grp (p) :
    GrpAt ω (vaStartExec (H := GMem pk) p) ς := by grp_def vaStartExec
@[semwalk]
theorem vaEndExec_grp (p) :
    GrpAt ω (vaEndExec (H := GMem pk) p) ς := by grp_def vaEndExec
@[semwalk]
theorem vaCopyBytes_grp (d s) :
    GrpAt ω (vaCopyBytes (H := GMem pk) d s) ς := by grp_def vaCopyBytes
@[semwalk]
theorem vaCopyExec_grp (d s) :
    GrpAt ω (vaCopyExec (H := GMem pk) d s) ς := by grp_def vaCopyExec
@[semwalk]
theorem copyOverlapUB_grp (d s n) :
    GrpAt ω (copyOverlapUB (H := GMem pk) d s n) ς := by
  grp_def copyOverlapUB
@[semwalk]
theorem volatileAfter_grp (vol) :
    GrpAt ω (volatileAfter (H := GMem pk) vol) ς := by grp_def volatileAfter
@[semwalk]
theorem volatileBulk_grp (vol i d s n) :
    GrpAt ω (volatileBulk (H := GMem pk) vol i d s n) ς := by
  -- The leading `if`s and the state read first, its `LogIndep` once: `grp_walk` would split the
  -- matches on `d` and `s` inside them and prove the read's side goal once per case.
  unfold volatileBulk
  repeat' (first
    | (refine GrpAt.get_bind ?_)
    | (refine GrpAt.ite_of ?_ ?_))
  all_goals grp_walk
/-- `Intrinsic.exec_grp` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "grp_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; grp_walk)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem Intrinsic.exec_grp_0 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i [] fty cfg) ς := by grp_intr
theorem Intrinsic.exec_grp_1 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i [a] fty cfg) ς := by grp_intr
theorem Intrinsic.exec_grp_2 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i [a, b] fty cfg) ς := by grp_intr
theorem Intrinsic.exec_grp_3 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i [a, b, c] fty cfg) ς := by grp_intr
theorem Intrinsic.exec_grp_4 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i [a, b, c, d] fty cfg) ς := by grp_intr
theorem Intrinsic.exec_grp_5 : ∀ i : Intrinsic,
    GrpAt ω (Intrinsic.exec (H := GMem pk) i (a :: b :: c :: d :: e :: rest) fty cfg) ς := by
  grp_intr

end IntrShapes

@[semwalk]
theorem Intrinsic.exec_grp (a0 a1 a2 a3) :
    GrpAt ω (Intrinsic.exec (H := GMem pk) a0 a1 a2 a3) ς := by
  rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact Intrinsic.exec_grp_0 a0
  · exact Intrinsic.exec_grp_1 a0
  · exact Intrinsic.exec_grp_2 a0
  · exact Intrinsic.exec_grp_3 a0
  · exact Intrinsic.exec_grp_4 a0
  · exact Intrinsic.exec_grp_5 a0

/-! ### `IR/Sem/Frame.lean` -/

@[semwalk]
theorem Module.func?_grp (m f) :
    GrpAt ω (Module.func? (H := GMem pk) m f) ς := by grp_def Module.func?
@[semwalk]
theorem Module.decl?_grp (m d) :
    GrpAt ω (Module.decl? (H := GMem pk) m d) ς := by grp_def Module.decl?
@[semwalk]
theorem Func.block?_grp (fn l) :
    GrpAt ω (Func.block? (H := GMem pk) fn l) ς := by grp_def Func.block?
@[semwalk]
theorem pushAct_grp (a) :
    GrpAt ω (pushAct (H := GMem pk) a) ς := by grp_def pushAct
@[semwalk]
theorem bindRoots_grp (cfg eff ps args) :
    GrpAt ω (bindRoots (H := GMem pk) cfg eff ps args) ς := by grp_def bindRoots
@[semwalk]
theorem checkDerefBytes_grp (what attr p n) :
    GrpAt ω (checkDerefBytes (H := GMem pk) what attr p n) ς := by
  grp_def checkDerefBytes
@[semwalk]
theorem checkAttrs_grp (what a v) :
    GrpAt ω (checkAttrs (H := GMem pk) what a v) ς := by grp_def checkAttrs
@[semwalk]
theorem storeBackRead_grp (p n) :
    GrpAt ω (storeBackRead (H := GMem pk) p n) ς := by grp_def storeBackRead
@[semwalk]
theorem byvalForbidden_grp (p n al) :
    GrpAt ω (byvalForbidden (H := GMem pk) p n al) ς := by grp_def byvalForbidden
@[semwalk]
theorem abiCheck_grp (what as need p) :
    GrpAt ω (abiCheck (H := GMem pk) what as need p) ς := by grp_def abiCheck
@[semwalk]
theorem checkDeref_grp (what deref orNull v as pend) :
    GrpAt ω (checkDeref (H := GMem pk) what deref orNull v as pend) ς := by
  grp_def checkDeref
@[semwalk]
theorem checkAttrsAll_grp (what as md v pend) :
    GrpAt ω (checkAttrsAll (H := GMem pk) what as md v pend) ς := by grp_def checkAttrsAll
@[semwalk]
theorem checkAbi_grp (what as v) :
    GrpAt ω (checkAbi (H := GMem pk) what as v) ς := by grp_def checkAbi
@[semwalk]
theorem checkArg_grp (what as v) :
    GrpAt ω (checkArg (H := GMem pk) what as v) ς := by grp_def checkArg
@[semwalk]
theorem checkFinalize_grp (pr x) :
    GrpAt ω (checkFinalize (H := GMem pk) pr x) ς := by grp_def checkFinalize
@[semwalk]
theorem finalizeInit_grp (i x) :
    GrpAt ω (finalizeInit (H := GMem pk) i x) ς := by grp_def finalizeInit
@[semwalk]
theorem poisonInitializes_grp (pr) :
    GrpAt ω (poisonInitializes (H := GMem pk) pr) ς := by grp_def poisonInitializes
@[semwalk]
theorem poisonArg_grp (n v) :
    GrpAt ω (poisonArg (H := GMem pk) n v) ς := by grp_def poisonArg
@[semwalk]
theorem poisonParam_grp (a unwind x) :
    GrpAt ω (poisonParam (H := GMem pk) a unwind x) ς := by grp_def poisonParam
@[semwalk]
theorem poisonRecorded_grp (i a unwind x) :
    GrpAt ω (poisonRecorded (H := GMem pk) i a unwind x) ς := by grp_def poisonRecorded
@[semwalk]
theorem exitParams_grp (a0 a1 a2 a3 a4) :
    GrpAt ω (exitParams (H := GMem pk) a0 a1 a2 a3 a4) ς := by
  induction a3 generalizing a4 ς with
  | nil => grp_def exitParams
  | cons a as ih => grp_def exitParams
@[semwalk]
theorem freeCopy_grp (v) :
    GrpAt ω (freeCopy (H := GMem pk) v) ς := by grp_def freeCopy
@[semwalk]
theorem poisonDead_grp (a unwind x) :
    GrpAt ω (poisonDead (H := GMem pk) a unwind x) ς := by grp_def poisonDead
@[semwalk]
theorem argAtExit_grp (a unwind x) :
    GrpAt ω (argAtExit (H := GMem pk) a unwind x) ς := by grp_def argAtExit
@[semwalk]
theorem enterActive_grp (m f) :
    GrpAt ω (enterActive (H := GMem pk) m f) ς := by grp_def enterActive
@[semwalk]
theorem initFn_grp (cfg m f args site) :
    GrpAt ω (initFn (H := GMem pk) cfg m f args site) ς := by grp_def initFn
@[semwalk]
theorem vaTakeCall_grp : GrpAt ω (vaTakeCall (H := GMem pk)) ς := by grp_def vaTakeCall
@[semwalk]
theorem vaPrep_grp (fn args ins) :
    GrpAt ω (vaPrep (H := GMem pk) fn args ins) ς := by grp_def vaPrep
@[semwalk]
theorem vaInit_grp (cfg m f args site) :
    GrpAt ω (vaInit (H := GMem pk) cfg m f args site) ς := by grp_def vaInit
@[semwalk]
theorem init_grp (cfg m c) :
    GrpAt ω (init (H := GMem pk) cfg m c) ς := by grp_def init

/-! ### `IR/Sem/Step.lean` -/

@[semwalk]
theorem popFrame_grp :
    GrpAt ω (popFrame (H := GMem pk)) ς := by grp_def popFrame
@[semwalk]
theorem takeJump_grp (fn fr ρ visible pushed j) :
    GrpAt ω (takeJump (H := GMem pk) fn fr ρ visible pushed j) ς := by grp_def takeJump
@[semwalk]
theorem codeTy_grp (m x) :
    GrpAt ω (codeTy (H := GMem pk) m x) ς := by grp_def codeTy
@[semwalk]
theorem Callee.resolve_grp (m ρ fty callee) :
    GrpAt ω (Callee.resolve (H := GMem pk) m ρ fty callee) ς := by grp_def Callee.resolve
@[semwalk]
theorem Code.paramAttrs_grp (m x) :
    GrpAt ω (Code.paramAttrs (H := GMem pk) m x) ς := by grp_def Code.paramAttrs
@[semwalk]
theorem Code.retAttrs_grp (m x) :
    GrpAt ω (Code.retAttrs (H := GMem pk) m x) ς := by grp_def Code.retAttrs
@[semwalk]
theorem CallTarget.retAttrs_grp (m t) :
    GrpAt ω (CallTarget.retAttrs (H := GMem pk) m t) ς := by grp_def CallTarget.retAttrs
@[semwalk]
theorem checkCallArgs_grp (a0 a1 a2 a3) :
    GrpAt ω (checkCallArgs (H := GMem pk) a0 a1 a2 a3) ς := by
  induction a3 generalizing a2 ς with
  | nil => grp_def checkCallArgs
  | cons a as ih => grp_def checkCallArgs
@[semwalk]
theorem checkStoreBacks_grp (xs) : GrpAt ω (checkStoreBacks (H := GMem pk) xs) ς := by
  induction xs generalizing ς with
  | nil => grp_def checkStoreBacks
  | cons x xs ih => cases x <;> grp_def checkStoreBacks
@[semwalk]
theorem raiseRefused_grp (pend xs) : GrpAt ω (raiseRefused (H := GMem pk) pend xs) ς := by
  induction xs generalizing ς with
  | nil => grp_def raiseRefused
  | cons x xs ih => cases x <;> grp_def raiseRefused
@[semwalk]
theorem makeCopies_grp (pre xs) : GrpAt ω (makeCopies (H := GMem pk) pre xs) ς := by
  induction xs generalizing ς with
  | nil => grp_def makeCopies
  | cons x xs ih => cases x <;> grp_def makeCopies
@[semwalk]
theorem chargeCopies_grp (cfg n) : GrpAt ω (chargeCopies (H := GMem pk) cfg n) ς := by
  grp_def chargeCopies
@[semwalk]
theorem releaseCopies_grp (n) : GrpAt ω (releaseCopies (H := GMem pk) n) ς := by
  grp_def releaseCopies
@[semwalk]
theorem evalCallArgs_grp (cfg n a0 a1 a2 a3 pend) :
    GrpAt ω (evalCallArgs (H := GMem pk) cfg n a0 a1 a2 a3 pend) ς := by
  grp_def evalCallArgs
@[semwalk]
theorem checkReturnedArgs_grp (a0 a1 a2 a3) :
    GrpAt ω (checkReturnedArgs (H := GMem pk) a0 a1 a2 a3) ς := by
  induction a2 generalizing a3 ς with
  | nil => grp_def checkReturnedArgs
  | cons a as ih => cases a3 <;> grp_def checkReturnedArgs
@[semwalk]
theorem unwindArgs_grp (a0 a1) : GrpAt ω (unwindArgs (H := GMem pk) a0 a1) ς := by
  induction a0 generalizing a1 ς with
  | nil => grp_def unwindArgs
  | cons a as ih => cases a1 <;> grp_def unwindArgs
@[semwalk]
theorem unwindCopies_grp (a0 a1) : GrpAt ω (unwindCopies (H := GMem pk) a0 a1) ς := by
  induction a0 generalizing a1 ς with
  | nil => grp_def unwindCopies
  | cons a as ih => cases a1 <;> grp_def unwindCopies
@[semwalk]
theorem callResult_grp (c callee args v late) :
    GrpAt ω (callResult (H := GMem pk) c callee args v late) ς := by grp_def callResult
@[semwalk]
theorem hideByval_grp (fn ρ h) :
    GrpAt ω (hideByval (H := GMem pk) fn ρ h) ς := by grp_def hideByval
@[semwalk]
theorem markNoModRef_grp (h) :
    GrpAt ω (markNoModRef (H := GMem pk) h) ς := by grp_def markNoModRef
@[semwalk]
theorem hideFrame_grp (fn ρ h) :
    GrpAt ω (hideFrame (H := GMem pk) fn ρ h) ς := by grp_def hideFrame
@[semwalk]
theorem vaTailTag_grp (fn ρ tl i args) :
    GrpAt ω (vaTailTag (H := GMem pk) fn ρ tl i args) ς := by grp_def vaTailTag
@[semwalk]
theorem vaNoteCall_grp (fty code args) :
    GrpAt ω (vaNoteCall (H := GMem pk) fty code args) ς := by grp_def vaNoteCall
@[semwalk]
theorem vaExit_grp (fn) : GrpAt ω (vaExit (H := GMem pk) fn) ς := by grp_def vaExit
@[semwalk]
theorem beginCall_grp (cfg m fn ρ c) :
    GrpAt ω (beginCall (H := GMem pk) cfg m fn ρ c) ς := by grp_def beginCall
@[semwalk]
theorem allocaStep_grp (cfg ρ static startsDead t cw count align) :
    GrpAt ω (allocaStep (H := GMem pk) cfg ρ static startsDead t cw count align) ς := by
      grp_def allocaStep
@[semwalk]
theorem syncCheck_grp (a) :
    GrpAt ω (syncCheck (H := GMem pk) a) ς := by grp_def syncCheck
@[semwalk]
theorem nosyncLate_grp (m i) :
    GrpAt ω (nosyncLate (H := GMem pk) m i) ς := by grp_def nosyncLate
@[semwalk]
theorem checkInstEffect_grp (ρ x) :
    GrpAt ω (checkInstEffect (H := GMem pk) ρ x) ς := by grp_def checkInstEffect
@[semwalk]
theorem checkCasWrite_grp (ρ x v) :
    GrpAt ω (checkCasWrite (H := GMem pk) ρ x v) ς := by grp_def checkCasWrite
@[semwalk]
theorem leave_grp (fn ρ r) :
    GrpAt ω (leave (H := GMem pk) fn ρ r) ς := by grp_def leave
@[semwalk]
theorem fnStep_grp (cfg m fr) :
    GrpAt ω (fnStep (H := GMem pk) cfg m fr) ς := by grp_def fnStep
@[semwalk]
theorem padFor_grp (m fn k e) :
    GrpAt ω (padFor (H := GMem pk) m fn k e) ς := by grp_def padFor
@[semwalk]
theorem fnResume_grp (m fr r) :
    GrpAt ω (fnResume (H := GMem pk) m fr r) ς := by grp_def fnResume

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk]
theorem Libc.natArg_grp (w v) :
    GrpAt ω (Libc.natArg (H := GMem pk) w v) ς := by grp_def Libc.natArg
@[semwalk]
theorem Libc.allocSucceeds_grp :
    GrpAt ω (Libc.allocSucceeds (H := GMem pk)) ς := by grp_def Libc.allocSucceeds
@[semwalk]
theorem Libc.heapFits_grp (cfg size freed) :
    GrpAt ω (Libc.heapFits (H := GMem pk) cfg size freed) ς := by grp_def Libc.heapFits
@[semwalk]
theorem Libc.bulkGuard_grp (cfg what n) :
    GrpAt ω (Libc.bulkGuard (H := GMem pk) cfg what n) ς := by grp_def Libc.bulkGuard
@[semwalk]
theorem Libc.allocOk_grp (cfg size freed) :
    GrpAt ω (Libc.allocOk (H := GMem pk) cfg size freed) ς := by grp_def Libc.allocOk
@[semwalk]
theorem Libc.heapAlloc_grp (cfg fam size) :
    GrpAt ω (Libc.heapAlloc (H := GMem pk) cfg fam size) ς := by grp_def Libc.heapAlloc
@[semwalk]
theorem Libc.newAlloc_grp (cfg fam size) :
    GrpAt ω (Libc.newAlloc (H := GMem pk) cfg fam size) ς := by grp_def Libc.newAlloc
@[semwalk]
theorem Libc.cArea_grp (p n acc) :
    GrpAt ω (Libc.cArea (H := GMem pk) p n acc) ς := by grp_def Libc.cArea
@[semwalk]
theorem Libc.cStr_grp (p max defer) :
    GrpAt ω (Libc.cStr (H := GMem pk) p max defer) ς := by grp_def Libc.cStr
/-! #### S36: the POSIX entry, output through descriptors 1 and 2 -/

/-- Where output on a descriptor goes (`Libc.outTarget`): the OS state, on the main thread. -/
@[semwalk]
theorem Libc.outTarget_grp (fd) :
    GrpAt ω (Libc.outTarget (H := GMem pk) fd) ς := by grp_def Libc.outTarget
/-- Output to its target (`Libc.emitTo`): an event at most. -/
@[semwalk]
theorem Libc.emitTo_grp (to out) :
    GrpAt ω (Libc.emitTo (H := GMem pk) to out) ς := by grp_def Libc.emitTo

/-! #### End of S36's output block -/

@[semwalk]
theorem Libc.write_grp (out to) :
    GrpAt ω (Libc.write (H := GMem pk) out to) ς := by grp_def Libc.write
@[semwalk]
theorem Libc.writeOrFail_grp (out fd) :
    GrpAt ω (Libc.writeOrFail (H := GMem pk) out fd) ς := by grp_def Libc.writeOrFail
@[semwalk]
theorem Libc.outEnd?_grp (e) :
    GrpAt ω (Libc.outEnd? (H := GMem pk) e) ς := by grp_def Libc.outEnd?
@[semwalk]
theorem checkArgs_grp (what f params args) :
    GrpAt ω (checkArgs (H := GMem pk) what f params args) ς := by grp_def checkArgs
@[semwalk]
theorem Libc.prelude_grp (f e dc) :
    GrpAt ω (Libc.prelude (H := GMem pk) f e dc) ς := by grp_def Libc.prelude
@[semwalk]
theorem Libc.freeGuard_grp (dc pa p fam size frees noreturn) :
    GrpAt ω (Libc.freeGuard (H := GMem pk) dc pa p fam size frees noreturn) ς := by
  grp_def Libc.freeGuard
@[semwalk]
theorem Libc.freeChecked_grp (dc fam p noreturn) :
    GrpAt ω (Libc.freeChecked (H := GMem pk) dc fam p noreturn) ς := by grp_def Libc.freeChecked
@[semwalk]
theorem Libc.deleteChecked_grp (dc fam p size noreturn) :
    GrpAt ω (Libc.deleteChecked (H := GMem pk) dc fam p size noreturn) ς := by
  grp_def Libc.deleteChecked
@[semwalk]
theorem Libc.errnoStore_grp (code) :
    GrpAt ω (Libc.errnoStore (H := GMem pk) code) ς := by grp_def Libc.errnoStore
@[semwalk]
theorem Libc.errnoSet_grp (e dc failed code) :
    GrpAt ω (Libc.errnoSet (H := GMem pk) e dc failed code) ς := by grp_def Libc.errnoSet
@[semwalk]
theorem Libc.execErrno_grp (args) :
    GrpAt ω (Libc.execErrno (H := GMem pk) args) ς := by grp_def Libc.execErrno
@[semwalk]
theorem Libc.execAlloc_grp (cfg f e dc args) :
    GrpAt ω (Libc.execAlloc (H := GMem pk) cfg f e dc args) ς := by grp_def Libc.execAlloc
@[semwalk]
theorem Libc.execEnd_grp (f args) :
    GrpAt ω (Libc.execEnd (H := GMem pk) f args) ς := by grp_def Libc.execEnd
@[semwalk]
theorem Libc.execStdio_grp (cfg f e dc args) :
    GrpAt ω (Libc.execStdio (H := GMem pk) cfg f e dc args) ς := by grp_def Libc.execStdio
@[semwalk]
theorem Libc.barCheck_grp (p n) :
    GrpAt ω (Libc.barCheck (H := GMem pk) p n) ς := by grp_def Libc.barCheck
@[semwalk]
theorem Libc.scan_grp (stop q q₂ fuel i) :
    GrpAt ω (Libc.scan (H := GMem pk) stop q q₂ fuel i) ς := by
  induction fuel generalizing i ς with
  | zero => grp_def Libc.scan
  | succ n ih => grp_def Libc.scan
@[semwalk]
theorem Libc.areaBytes_grp (q n ur pz) :
    GrpAt ω (Libc.areaBytes (H := GMem pk) q n ur pz) ς := by grp_def Libc.areaBytes
@[semwalk]
theorem Libc.readArea_grp (cfg what p n) :
    GrpAt ω (Libc.readArea (H := GMem pk) cfg what p n) ς := by grp_def Libc.readArea
@[semwalk]
theorem Libc.derefFirst_grp (a b na nb) :
    GrpAt ω (Libc.derefFirst (H := GMem pk) a b na nb) ς := by grp_def Libc.derefFirst
@[semwalk]
theorem Libc.readPair_grp (cfg what a b n) :
    GrpAt ω (Libc.readPair (H := GMem pk) cfg what a b n) ς := by grp_def Libc.readPair
@[semwalk]
theorem Libc.readStr_grp (p) :
    GrpAt ω (Libc.readStr (H := GMem pk) p) ς := by grp_def Libc.readStr
@[semwalk]
theorem Libc.readStrPair_grp (a b) :
    GrpAt ω (Libc.readStrPair (H := GMem pk) a b) ς := by grp_def Libc.readStrPair
@[semwalk]
theorem Libc.execStrRead_grp (cfg op args) :
    GrpAt ω (Libc.execStrRead (H := GMem pk) cfg op args) ς := by grp_def Libc.execStrRead
@[semwalk]
theorem Libc.loadPtr_grp (q) :
    GrpAt ω (Libc.loadPtr (H := GMem pk) q) ς := by grp_def Libc.loadPtr
@[semwalk]
theorem Libc.envFind_grp (name a fuel i) :
    GrpAt ω (Libc.envFind (H := GMem pk) name a fuel i) ς := by
  induction fuel generalizing i ς with
  | zero => grp_def Libc.envFind
  | succ n ih => grp_def Libc.envFind
@[semwalk]
theorem Libc.execEnv_grp (m op args) :
    GrpAt ω (Libc.execEnv (H := GMem pk) m op args) ς := by grp_def Libc.execEnv
@[semwalk]
theorem Libc.overlapUB_grp (what d nd s ns) :
    GrpAt ω (Libc.overlapUB (H := GMem pk) what d nd s ns) ς := by grp_def Libc.overlapUB
@[semwalk]
theorem Libc.readStrN_grp (p n) :
    GrpAt ω (Libc.readStrN (H := GMem pk) p n) ς := by grp_def Libc.readStrN
@[semwalk]
theorem Libc.copyArea_grp (cfg what dst src n) :
    GrpAt ω (Libc.copyArea (H := GMem pk) cfg what dst src n) ς := by grp_def Libc.copyArea
@[semwalk]
theorem Libc.copyNew_grp (cfg what dst src n) :
    GrpAt ω (Libc.copyNew (H := GMem pk) cfg what dst src n) ς := by grp_def Libc.copyNew
@[semwalk]
theorem Libc.storeBytes_grp (d bs) :
    GrpAt ω (Libc.storeBytes (H := GMem pk) d bs) ς := by grp_def Libc.storeBytes
@[semwalk]
theorem Libc.putStr_grp (cfg what dst src bs m rd) :
    GrpAt ω (Libc.putStr (H := GMem pk) cfg what dst src bs m rd) ς := by grp_def Libc.putStr
@[semwalk]
theorem Libc.dupOut_grp (cfg e dc what src sq bs m rd) :
    GrpAt ω (Libc.dupOut (H := GMem pk) cfg e dc what src sq bs m rd) ς := by grp_def Libc.dupOut
@[semwalk]
theorem Libc.execStrWrite_grp (cfg op e dc args) :
    GrpAt ω (Libc.execStrWrite (H := GMem pk) cfg op e dc args) ς := by
  grp_def Libc.execStrWrite
@[semwalk]
theorem Libc.execString_grp (cfg f args) :
    GrpAt ω (Libc.execString (H := GMem pk) cfg f args) ς := by grp_def Libc.execString
@[semwalk]
theorem Libc.execMath_grp (cfg op t args) :
    GrpAt ω (Libc.execMath (H := GMem pk) cfg op t args) ς := by grp_def Libc.execMath

/-! ### `IR/Sem/Sys/Ops.lean`: the OS library's instance and one system call -/

/-- The caller's bytes read (`Sys.copyIn`). -/
@[semwalk]
theorem Sys.copyIn_grp (cfg : SemCfg) (p : Val) (n : Nat) :
    GrpAt ω (Sys.copyIn (H := GMem pk) cfg p n) ς := by grp_def Sys.copyIn
/-- The bytes stored for the caller (`Sys.copyOut`). -/
@[semwalk]
theorem Sys.copyOut_grp (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    GrpAt ω (Sys.copyOut (H := GMem pk) cfg p bs) ς := by grp_def Sys.copyOut
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
@[semwalk]
theorem Sys.osRun_grp (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    GrpAt ω ((Sys.osOps (H := GMem pk) cfg).run sp a) ς := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  grp_walk
/-- One section of a call (`Sys.runSection`). -/
@[semwalk]
theorem Sys.runSection_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.runSection (H := GMem pk) cfg c) ς := by grp_def Sys.runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
@[semwalk]
theorem Sys.resume_grp (cfg : SemCfg) (c : OS.Linux.Call Val) :
    GrpAt ω (Sys.resume (H := GMem pk) cfg c) ς := by grp_def Sys.resume
/-- **A system call through the kernel's table** (`Sys.exec`) passes no operation. -/
@[semwalk]
theorem Sys.exec_grp (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    GrpAt ω (Sys.exec (H := GMem pk) cfg pointer n args) ς := by grp_def Sys.exec

/-! #### S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/

/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk]
theorem Sys.posixNat_grp (args w i) :
    GrpAt ω (Sys.posixNat (H := GMem pk) args w i) ς := by grp_def Sys.posixNat
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk]
theorem Sys.posixWords_grp (op args) :
    GrpAt ω (Sys.posixWords (H := GMem pk) op args) ς := by grp_def Sys.posixWords
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
@[semwalk]
theorem Sys.checkBuffer_grp (op dc args) :
    GrpAt ω (Sys.checkBuffer (H := GMem pk) op dc args) ς := by grp_def Sys.checkBuffer
/-- What a POSIX entry does after a section (`Sys.posixFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.posixFinish_grp (op e dc r) :
    GrpAt ω (Sys.posixFinish (H := GMem pk) op e dc r) ς := by grp_def Sys.posixFinish
/-- **A POSIX entry** (`Sys.execPosix`): R2, one section, then `errno`. -/
@[semwalk]
theorem Sys.execPosix_grp (cfg op e dc args) :
    GrpAt ω (Sys.execPosix (H := GMem pk) cfg op e dc args) ς := by grp_def Sys.execPosix

/-! #### End of S36's POSIX block -/

/-! #### `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- `syscall()`'s first step (`Sys.syscallStart`): its checks, then the raw entry's section. -/
@[semwalk]
theorem Sys.syscallStart_grp (cfg tys args) :
    GrpAt ω (Sys.syscallStart (H := GMem pk) cfg tys args) ς := by grp_def Sys.syscallStart
/-- What `syscall()` does after a section (`Sys.syscallFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.syscallFinish_grp (e dc r) :
    GrpAt ω (Sys.syscallFinish (H := GMem pk) e dc r) ς := by grp_def Sys.syscallFinish
/-- **`syscall()`** (`Sys.execSyscall`): one section, then `errno`. -/
@[semwalk]
theorem Sys.execSyscall_grp (cfg e dc args) :
    GrpAt ω (Sys.execSyscall (H := GMem pk) cfg e dc args) ς := by grp_def Sys.execSyscall

/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector reads)
-/

@[semwalk]
theorem Libc.startVec_grp (n ro) :
    GrpAt ω (Libc.startVec (H := GMem pk) n ro) ς := by grp_def Libc.startVec
@[semwalk]
theorem Libc.execStart_grp (op args) :
    GrpAt ω (Libc.execStart (H := GMem pk) op args) ς := by grp_def Libc.execStart
@[semwalk]
theorem Libc.execCtype_grp (cfg m op args) :
    GrpAt ω (Libc.execCtype (H := GMem pk) cfg m op args) ς := by grp_def Libc.execCtype
@[semwalk]
theorem Libc.convEnd_grp (e dc q len k ep code) :
    GrpAt ω (Libc.convEnd (H := GMem pk) e dc q len k ep code) ς := by grp_def Libc.convEnd
@[semwalk]
theorem Libc.execConv_grp (e dc op args) :
    GrpAt ω (Libc.execConv (H := GMem pk) e dc op args) ς := by grp_def Libc.execConv
@[semwalk]
theorem Libc.chkReach_grp (op args) :
    GrpAt ω (Libc.chkReach (H := GMem pk) op args) ς := by grp_def Libc.chkReach
@[semwalk]
theorem Libc.chkBound_grp (op args) :
    GrpAt ω (Libc.chkBound (H := GMem pk) op args) ς := by grp_def Libc.chkBound
@[semwalk]
theorem Libc.execChkBase_grp (cfg op e dc args) :
    GrpAt ω (Libc.execChkBase (H := GMem pk) cfg op e dc args) ς := by grp_def Libc.execChkBase
@[semwalk]
theorem Libc.execChk_grp (cfg op e dc args) :
    GrpAt ω (Libc.execChk (H := GMem pk) cfg op e dc args) ς := by grp_def Libc.execChk
@[semwalk]
theorem Libc.loadSaved_grp (sp) :
    GrpAt ω (Libc.loadSaved (H := GMem pk) sp) ς := by grp_def Libc.loadSaved
@[semwalk]
theorem Libc.tokStep_grp (s d cell sp) :
    GrpAt ω (Libc.tokStep (H := GMem pk) s d cell sp) ς := by grp_def Libc.tokStep
@[semwalk]
theorem Libc.execLibState_grp (cfg m op args) :
    GrpAt ω (Libc.execLibState (H := GMem pk) cfg m op args) ς := by grp_def Libc.execLibState
@[semwalk]
theorem Libc.exec_grp (cfg m f e dc args) :
    GrpAt ω (Libc.exec (H := GMem pk) cfg m f e dc args) ς := by grp_def Libc.exec

/-! ### `IR/Sem/Havoc.lean`, continued -/
@[semwalk]
theorem envGuard_grp (lim n) :
    GrpAt ω (envGuard (H := GMem pk) lim n) ς := by grp_def envGuard
@[semwalk]
theorem envEffects_grp (a args held frags roots scan frames lim) :
    GrpAt ω (envEffects (H := GMem pk) a args held frags roots scan frames lim) ς := by
  grp_def envEffects
@[semwalk]
theorem envHold_grp (first inits ps args) :
    GrpAt ω (envHold (H := GMem pk) first inits ps args) ς := by grp_def envHold
@[semwalk]
theorem envRelease_grp (ps args mem) :
    GrpAt ω (envRelease (H := GMem pk) ps args mem) ς := by grp_def envRelease
@[semwalk]
theorem envTargets_grp :
    GrpAt ω (envTargets (H := GMem pk)) ς := by grp_def envTargets

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk]
theorem freshEnvBlock_grp (kind size c align esc z fill) :
    GrpAt ω (freshEnvBlock (H := GMem pk) kind size c align esc z fill) ς := by
  grp_def freshEnvBlock
@[semwalk]
theorem envPtr_grp :
    GrpAt ω (envPtr (H := GMem pk)) ς := by grp_def envPtr
@[semwalk]
theorem envVal_grp (ptrOk a x) :
    GrpAt ω (envVal (H := GMem pk) ptrOk a x) ς := by grp_def envVal
@[semwalk]
theorem envResult_grp (fa args ra x) :
    GrpAt ω (envResult (H := GMem pk) fa args ra x) ς := by grp_def envResult
@[semwalk]
theorem envExcEffects_grp (a args frags lim) :
    GrpAt ω (envExcEffects (H := GMem pk) a args frags lim) ς := by grp_def envExcEffects
@[semwalk]
theorem envErrnoEffect_grp (a) :
    GrpAt ω (envErrnoEffect (H := GMem pk) a) ς := by grp_def envErrnoEffect
@[semwalk]
theorem beginExit_grp (e how) :
    GrpAt ω (beginExit (H := GMem pk) e how) ς := by grp_def beginExit
@[semwalk]
theorem exitStep_grp (m e how) :
    GrpAt ω (exitStep (H := GMem pk) m e how) ς := by grp_def exitStep
@[semwalk]
theorem EnvFrame.firstChecks_grp (dc e) :
    GrpAt ω (EnvFrame.firstChecks (H := GMem pk) dc e) ς := by grp_def EnvFrame.firstChecks
@[semwalk]
theorem EnvFrame.step_grp (cfg m dc e) :
    GrpAt ω (EnvFrame.step (H := GMem pk) cfg m dc e) ς := by
  -- No whole memory here (`wholeMem_gmem`): the step refuses at once.
  unfold EnvFrame.step; simp only [wholeMem_gmem]; grp_walk
@[semwalk]
theorem EnvFrame.resume_grp (e x) :
    GrpAt ω (EnvFrame.resume (H := GMem pk) e x) ς := by grp_def EnvFrame.resume

/-! ### `IR/Sem/Env.lean` -/

@[semwalk]
theorem builtinResult_grp (e dc args v) :
    GrpAt ω (builtinResult (H := GMem pk) e dc args v) ς := by grp_def builtinResult
@[semwalk]
theorem exitLimits_grp (b : Bool) :
    GrpAt ω (exitLimits (H := GMem pk) b) ς := by grp_def exitLimits
@[semwalk]
theorem withLimits_grp {α : Type} (e : EnvFrame) {x : MG (GMem pk) α} {stays : α → Bool}
    (hx : ∀ ς', GrpAt ω x ς') : GrpAt ω (withLimits e x stays) ς := by grp_def withLimits
@[semwalk]
theorem envStep_grp (cfg m e) :
    GrpAt ω (envStep (H := GMem pk) cfg m e) ς := by grp_def envStep

/-! ### `IR/Sem/Run.lean` -/

@[semwalk]
theorem allocCode_grp (n unnamed) :
    GrpAt ω (allocCode (H := GMem pk) n unnamed) ς := by grp_def allocCode
@[semwalk]
theorem initModule_grp (m) :
    GrpAt ω (initModule (H := GMem pk) m) ς := by grp_def initModule

/-! ### `IR/Concurrency/ThreadLib.lean` -/

@[semwalk]
theorem threadId?_grp (t) :
    GrpAt ω (threadId? (H := GMem pk) t) ς := by grp_def threadId?
@[semwalk]
theorem threadPrelude_grp (f e dc) :
    GrpAt ω (threadPrelude (H := GMem pk) f e dc) ς := by grp_def threadPrelude
@[semwalk]
theorem storeArg_grp (p t v align) :
    GrpAt ω (storeArg (H := GMem pk) p t v align) ς := by grp_def storeArg
@[semwalk]
theorem startCode_grp (m start) :
    GrpAt ω (startCode (H := GMem pk) m start) ς := by grp_def startCode
@[semwalk]
theorem startPending_grp (m code) :
    GrpAt ω (startPending (H := GMem pk) m code) ς := by grp_def startPending
@[semwalk]
theorem freeThreadStack_grp :
    GrpAt ω (freeThreadStack (H := GMem pk)) ς := by grp_def freeThreadStack
@[semwalk]
theorem errnoNew_grp : GrpAt ω (errnoNew (H := GMem pk)) ς := by grp_def errnoNew
@[semwalk]
theorem errnoInit_grp (p) : GrpAt ω (errnoInit (H := GMem pk) p) ς := by grp_def errnoInit
@[semwalk]
theorem errnoEnd_grp : GrpAt ω (errnoEnd (H := GMem pk)) ς := by grp_def errnoEnd
@[semwalk]
theorem mutexTag_grp (q) :
    GrpAt ω (mutexTag (H := GMem pk) q) ς := by grp_def mutexTag
@[semwalk]
theorem syncAcc_grp (e ρ i) :
    GrpAt ω (syncAcc (H := GMem pk) e ρ i) ς := by grp_def syncAcc
@[semwalk]
theorem syncInt_grp (w v) :
    GrpAt ω (syncInt (H := GMem pk) w v) ς := by grp_def syncInt
@[semwalk]
theorem syncCasRes_grp (w x) :
    GrpAt ω (syncCasRes (H := GMem pk) w x) ς := by grp_def syncCasRes
@[semwalk]
theorem syncRet_grp (m e st v) :
    GrpAt ω (syncRet (H := GMem pk) m e st v) ς := by grp_def syncRet

/-! ### The thread library (`SyncObjects/{Owner,Ops,Mutex,Cond,Guard,Step}.lean`) at LLVM's
accesses -/

section
variable {e : EnvFrame} {ks : List CondKey} {L : FVM.SyncObjects.Layout Ptr} {σ' C R : Type}
  {ret : BitVec 32 → MG (GMem pk) (Next σ' (LShared.Sh (GMem pk)) C R)}
  {k : FVM.SyncObjects.SyncStep Ptr → C}

@[semwalk]
theorem syncOps_acc_grp (a) : GrpAt ω ((syncOps (H := GMem pk) e).acc a) ς :=
  syncAcc_grp _ _ _
@[semwalk]
theorem syncOps_int_grp (w v) : GrpAt ω ((syncOps (H := GMem pk) e).int w v) ς :=
  syncInt_grp _ _
@[semwalk]
theorem syncOps_casRes_grp (w v) :
    GrpAt ω ((syncOps (H := GMem pk) e).casRes w v) ς :=
  syncCasRes_grp _ _
@[semwalk]
theorem syncOps_tag_grp (q) : GrpAt ω ((syncOps (H := GMem pk) e).tag q) ς :=
  mutexTag_grp _
@[semwalk]
theorem syncZero_grp (k q) :
    GrpAt ω (syncZero (H := GMem pk) k q) ς := by grp_def syncZero
@[semwalk]
theorem syncKindWord_grp (q) :
    GrpAt ω (syncKindWord (H := GMem pk) q) ς := by grp_def syncKindWord
@[semwalk]
theorem syncMutexKind_grp (q) :
    GrpAt ω (syncMutexKind (H := GMem pk) q) ς := by grp_def syncMutexKind
@[semwalk]
theorem syncChecksNoOwner_grp (q) :
    GrpAt ω (syncChecksNoOwner (H := GMem pk) q) ς := by grp_def syncChecksNoOwner
@[semwalk]
theorem syncKindWhy_grp (name n k q) :
    GrpAt ω (syncKindWhy (H := GMem pk) name n k q) ς := by grp_def syncKindWhy
@[semwalk]
theorem syncKindLate_grp (k n kind seen) :
    GrpAt ω (syncKindLate (H := GMem pk) k n kind seen) ς := by grp_def syncKindLate
/-- **A note at the guessing heap** reads the object's words and answers `unknown`, the heap
unchanged (`instHeapRegGThread`). -/
@[semwalk]
theorem syncNote_grp (name n k q) :
    GrpAt ω (syncNote (H := GMem pk) name n k q) ς := by
  obtain ⟨why, hw⟩ : ∃ why, ∀ (g : GMem pk) z,
      HeapReg.syncNote g name n k q z = some (.ok (.unknown why, none)) := ⟨_, fun _ _ => rfl⟩
  unfold syncNote; simp only [hw]; grp_walk
@[semwalk]
theorem syncOps_note_grp (name n k q) :
    GrpAt ω ((syncOps (H := GMem pk) e).note name n k q) ς := syncNote_grp name n k q
@[semwalk]
theorem ownerWord?_grp (i : Nat) :
    GrpAt ω (FVM.SyncObjects.ownerWord? (ε := Outcome) (σ := StG (GMem pk)) (E := Event) i) ς :=
  by grp_def FVM.SyncObjects.ownerWord?
@[semwalk]
theorem Mutex.unlockCheck_grp (w old : BitVec 32) :
    GrpAt ω (FVM.SyncObjects.Mutex.unlockCheck (ε := Outcome) (σ := StG (GMem pk))
      (E := Event) w old) ς := by
  grp_def FVM.SyncObjects.Mutex.unlockCheck
@[semwalk]
theorem syncOps_mutexKind_grp (q) :
    GrpAt ω ((syncOps (H := GMem pk) e).mutexKind q) ς :=
  syncMutexKind_grp q
@[semwalk]
theorem syncOps_checksNoOwner_grp (q) :
    GrpAt ω ((syncOps (H := GMem pk) e).checksNoOwner q) ς :=
  syncChecksNoOwner_grp q
@[semwalk]
theorem Mutex.init_grp (q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.init (syncOps (H := GMem pk) e) q k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.init
@[semwalk]
theorem Mutex.initFields_grp (q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.initFields (syncOps (H := GMem pk) e) L q ret) ς := by
  grp_def FVM.SyncObjects.Mutex.initFields
@[semwalk]
theorem Mutex.mark_grp (name q) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Mutex.mark (syncOps (H := GMem pk) e) name q k) ς := by
  grp_def FVM.SyncObjects.Mutex.mark
@[semwalk]
theorem Mutex.destroy_grp (name q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.destroy (syncOps (H := GMem pk) e) L name q k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.destroy
@[semwalk]
theorem Mutex.markUnchecked_grp (q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.markUnchecked (syncOps (H := GMem pk) e) q ret) ς := by
  grp_def FVM.SyncObjects.Mutex.markUnchecked
@[semwalk]
theorem Mutex.checkUsers_grp (q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.checkUsers (syncOps (H := GMem pk) e) L q ret) ς := by
  grp_def FVM.SyncObjects.Mutex.checkUsers
@[semwalk]
theorem Mutex.relock_grp (q w) (retry : C) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.relock (syncOps (H := GMem pk) e) q w ret retry) ς := by
  grp_def FVM.SyncObjects.Mutex.relock
@[semwalk]
theorem Mutex.lockThen_grp (w q old ok) (retry : C) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.lockThen (syncOps (H := GMem pk) e) w q old ok ret
      retry) ς := by
  grp_def FVM.SyncObjects.Mutex.lockThen
@[semwalk]
theorem Mutex.lock_grp (i q) (retry : C) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.lock (syncOps (H := GMem pk) e) i q ret retry) ς := by
  grp_def FVM.SyncObjects.Mutex.lock
@[semwalk]
theorem Mutex.lockByKind_grp (i q) (retry taken : C) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.lockByKind (syncOps (H := GMem pk) e) i q ret retry taken) ς := by
  grp_def FVM.SyncObjects.Mutex.lockByKind
@[semwalk]
theorem Mutex.ownerCheck_grp (q m) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Mutex.ownerCheck (syncOps (H := GMem pk) e) L q m k) ς := by
  grp_def FVM.SyncObjects.Mutex.ownerCheck
@[semwalk]
theorem Mutex.ownerSet_grp (i q m) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.ownerSet (syncOps (H := GMem pk) e) L i q m k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.ownerSet
@[semwalk]
theorem Mutex.holdersRead_grp (q m) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Mutex.holdersRead (syncOps (H := GMem pk) e) L q m k) ς := by
  grp_def FVM.SyncObjects.Mutex.holdersRead
@[semwalk]
theorem Mutex.holdersWrite_grp (q n m) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.holdersWrite (syncOps (H := GMem pk) e) L q n m k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.holdersWrite
@[semwalk]
theorem Mutex.ownerClear_grp (q) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Mutex.ownerClear (syncOps (H := GMem pk) e) L q k) ς := by
  grp_def FVM.SyncObjects.Mutex.ownerClear
@[semwalk]
theorem Mutex.trylock_grp (i q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.trylock (syncOps (H := GMem pk) e) L i q k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.trylock
@[semwalk]
theorem Mutex.unlock_grp (i q) :
    GrpAt ω (FVM.SyncObjects.Mutex.unlock (syncOps (H := GMem pk) e) i q) ς := by
  grp_def FVM.SyncObjects.Mutex.unlock
@[semwalk]
theorem Mutex.releaseWord_grp (q) :
    GrpAt ω (FVM.SyncObjects.Mutex.releaseWord (syncOps (H := GMem pk) e) q) ς := by
  grp_def FVM.SyncObjects.Mutex.releaseWord
@[semwalk]
theorem Mutex.unlockRelease_grp (q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.unlockRelease (syncOps (H := GMem pk) e) q ret) ς := by
  grp_def FVM.SyncObjects.Mutex.unlockRelease
@[semwalk]
theorem Mutex.unlockStatus_grp (i q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Mutex.unlockStatus (syncOps (H := GMem pk) e) L i q k ret) ς := by
  grp_def FVM.SyncObjects.Mutex.unlockStatus
/-- **The wait queues at the guessing heap** are read and replaced through the state, which the
walker's side conditions close by definition (`syncQueues`). -/
@[semwalk]
theorem syncQueues_get_grp : GrpAt ω (syncQueues (H := GMem pk) e ks).get ς := by
  dsimp only [syncQueues]; grp_walk
@[semwalk]
theorem syncQueues_set_grp (qs) : GrpAt ω ((syncQueues (H := GMem pk) e ks).set qs) ς := by
  dsimp only [syncQueues]; grp_walk
@[semwalk]
theorem syncQueues_ghost_grp (k) :
    GrpAt ω ((syncQueues (H := GMem pk) e ks).ghost k) ς := by
  dsimp only [syncQueues]; grp_walk
@[semwalk]
theorem Cond.init_grp (c) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.init (syncOps (H := GMem pk) e) c k) ς := by
  grp_def FVM.SyncObjects.Cond.init
@[semwalk]
theorem Cond.initRecord_grp (c) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Cond.initRecord (syncOps (H := GMem pk) e) L c ret) ς := by
  grp_def FVM.SyncObjects.Cond.initRecord
@[semwalk]
theorem Cond.destroy_grp (name c) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.destroy (syncOps (H := GMem pk) e) L name c k) ς := by
  grp_def FVM.SyncObjects.Cond.destroy
@[semwalk]
theorem Cond.destroyBusy_grp (c) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.destroyBusy (syncOps (H := GMem pk) e) c k) ς := by
  grp_def FVM.SyncObjects.Cond.destroyBusy
@[semwalk]
theorem Cond.blocked_grp (c old) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.blocked (syncOps (H := GMem pk) e) (syncQueues e ks) L c old) ς := by
  grp_def FVM.SyncObjects.Cond.blocked
@[semwalk]
theorem Cond.mark_grp (c q v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.mark (syncOps (H := GMem pk) e) L c q v k) ς := by
  grp_def FVM.SyncObjects.Cond.mark
@[semwalk]
theorem Cond.clash_grp (c v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.clash (syncOps (H := GMem pk) e) L c v k) ς := by
  grp_def FVM.SyncObjects.Cond.clash
@[semwalk]
theorem Cond.clashCounter_grp (c v r) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.clashCounter (syncOps (H := GMem pk) e) (syncQueues e ks) c v r) ς := by
  grp_def FVM.SyncObjects.Cond.clashCounter
@[semwalk]
theorem Cond.spur_grp (c q v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.spur (syncOps (H := GMem pk) e) L c q v k) ς := by
  grp_def FVM.SyncObjects.Cond.spur
@[semwalk]
theorem Cond.destroyCounter_grp (c) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Cond.destroyCounter (syncOps (H := GMem pk) e) c ret) ς := by
  grp_def FVM.SyncObjects.Cond.destroyCounter
@[semwalk]
theorem WaitQueue.pick_grp : ∀ (c : Nat) (l : List Tid) (ς : StG (GMem pk)),
    GrpAt ω (FVM.SyncObjects.WaitQueue.pick (ε := Outcome) (σ := StG (GMem pk)) (E := Event) c l) ς
  | 0, _, _ => by rw [FVM.SyncObjects.WaitQueue.pick]; grp_walk
  | _ + 1, [], _ => by rw [FVM.SyncObjects.WaitQueue.pick]; grp_walk
  | c + 1, _ :: _, _ => by
    have ih := WaitQueue.pick_grp c
    rw [FVM.SyncObjects.WaitQueue.pick]; grp_walk
@[semwalk]
theorem WaitQueue.notify_grp (pr q c?) :
    GrpAt ω (FVM.SyncObjects.WaitQueue.notify (syncQueues (H := GMem pk) e ks) pr q c?) ς := by
  unfold FVM.SyncObjects.WaitQueue.notify FVM.SyncObjects.QueueOps.ghostIf FVM.SyncObjects.WaitQueue.order
  grp_walk
@[semwalk]
theorem WaitQueue.resume_grp (pr i q timed) (retry : C)
    {ret' : FVM.SyncObjects.WaitEnd → MG (GMem pk) (Next σ' (LShared.Sh (GMem pk)) C R)}
    (hr : ∀ w ς', GrpAt ω (ret' w) ς') :
    GrpAt ω (FVM.SyncObjects.WaitQueue.resume (syncQueues (H := GMem pk) e ks) pr i q timed retry ret') ς := by
  unfold FVM.SyncObjects.WaitQueue.resume FVM.SyncObjects.QueueOps.ghostIf; grp_walk
@[semwalk]
theorem Cond.signal_grp (name c n?) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Cond.signal (syncOps (H := GMem pk) e) (syncQueues e ks) name c n? ret) ς := by
  grp_def FVM.SyncObjects.Cond.signal
@[semwalk]
theorem Cond.wait_grp (c q) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.wait (syncOps (H := GMem pk) e) L c q k) ς := by
  grp_def FVM.SyncObjects.Cond.wait
@[semwalk]
theorem Cond.waitStatus_grp (i c q) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Cond.waitStatus (syncOps (H := GMem pk) e) L i c q k ret) ς := by
  grp_def FVM.SyncObjects.Cond.waitStatus
@[semwalk]
theorem Cond.read_grp (c q first) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.read (syncOps (H := GMem pk) e) c q first k) ς := by
  grp_def FVM.SyncObjects.Cond.read
@[semwalk]
theorem Cond.bind_grp (c q v first) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.bind (syncOps (H := GMem pk) e) L c q v first k) ς := by
  grp_def FVM.SyncObjects.Cond.bind
@[semwalk]
theorem Cond.use_grp (c q v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.use (syncOps (H := GMem pk) e) L c q v k) ς := by
  grp_def FVM.SyncObjects.Cond.use
@[semwalk]
theorem Cond.clear_grp (c q v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.clear (syncOps (H := GMem pk) e) L c q v k) ς := by
  grp_def FVM.SyncObjects.Cond.clear
@[semwalk]
theorem Cond.unuse_grp (c q) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.unuse (syncOps (H := GMem pk) e) L c q k) ς := by
  grp_def FVM.SyncObjects.Cond.unuse
@[semwalk]
theorem Cond.release_grp (i c q v) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.release (syncOps (H := GMem pk) e) (syncQueues e ks) i c q v k) ς := by
  grp_def FVM.SyncObjects.Cond.release
@[semwalk]
theorem Cond.wake_grp (i c q) :
    GrpAt (α := (Next σ' _ C R)) ω (FVM.SyncObjects.Cond.wake (syncOps (H := GMem pk) e) (syncQueues e ks) i c q k) ς := by
  grp_def FVM.SyncObjects.Cond.wake
@[semwalk]
theorem Cond.leave_grp (c) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Cond.leave (syncOps (H := GMem pk) e) L c ret) ς := by
  grp_def FVM.SyncObjects.Cond.leave
@[semwalk]
theorem Guard.check_grp (g) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Guard.check (syncOps (H := GMem pk) e) g k ret) ς := by
  grp_def FVM.SyncObjects.Guard.check
@[semwalk]
theorem Guard.claim_grp (i g) (hr : ∀ v ς', GrpAt ω (ret v) ς') :
    GrpAt ω (FVM.SyncObjects.Guard.claim (syncOps (H := GMem pk) e) L i g k ret) ς := by
  grp_def FVM.SyncObjects.Guard.claim
@[semwalk]
theorem Guard.release_grp (g) {fin : MG (GMem pk) (Next σ' _ C R)}
    (hf : ∀ ς', GrpAt ω fin ς') :
    GrpAt ω (FVM.SyncObjects.Guard.release (syncOps (H := GMem pk) e) g fin) ς := by
  grp_def FVM.SyncObjects.Guard.release
@[semwalk]
theorem Guard.abort_grp (g) {fin : MG (GMem pk) (Next σ' _ C R)}
    (hf : ∀ ς', GrpAt ω fin ς') :
    GrpAt ω (FVM.SyncObjects.Guard.abort (syncOps (H := GMem pk) e) L g fin) ς := by
  grp_def FVM.SyncObjects.Guard.abort
@[semwalk]
theorem SyncStep.run_grp (i) (hr : ∀ v ς', GrpAt ω (ret v) ς') (s) :
    GrpAt ω (FVM.SyncObjects.SyncStep.run (syncOps (H := GMem pk) e) (syncQueues e ks) L i k ret s) ς := by
  cases s <;> grp_def FVM.SyncObjects.SyncStep.run

end

@[semwalk]
theorem syncStep_grp (m i e st x) :
    GrpAt ω (syncStep (H := GMem pk) m i e st x) ς :=
  SyncStep.run_grp _ (fun _ _ => syncRet_grp _ _ _ _) x
@[semwalk]
theorem syncPending_grp (m f e args) :
    GrpAt ω (syncPending (H := GMem pk) m f e args) ς := by grp_def syncPending
@[semwalk]
theorem syncNoAttr_grp (what attr) :
    GrpAt ω (syncNoAttr (H := GMem pk) what attr) ς := by grp_def syncNoAttr
@[semwalk]
theorem syncObj_grp (what v) :
    GrpAt ω (syncObj (H := GMem pk) what v) ς := by grp_def syncObj
@[semwalk]
theorem syncLate_grp {α : Type} (m f e args attr) {x : MG (GMem pk) α} (hx : ∀ ς', GrpAt ω x ς') :
    GrpAt ω (syncLate m f e args attr x) ς := by grp_def syncLate
@[semwalk]
theorem syncNoted_grp {α : Type} (e f n k q) {x : MG (GMem pk) α} (hx : ∀ ς', GrpAt ω x ς') :
    GrpAt ω (syncNoted e f n k q x) ς := by
  unfold syncNoted FVM.SyncObjects.noted; grp_walk
@[semwalk]
theorem syncCall_grp (m i f args e st) :
    GrpAt ω (syncCall (H := GMem pk) m i f args e st) ς := by grp_def syncCall
@[semwalk]
theorem createFailChecks_grp (e dc args attrNull) :
    GrpAt ω (createFailChecks (H := GMem pk) e dc args attrNull) ς := by grp_def createFailChecks
@[semwalk]
theorem createChecks_grp (m e dc args attrNull start) :
    GrpAt ω (createChecks (H := GMem pk) m e dc args attrNull start) ς := by grp_def createChecks
@[semwalk]
theorem joinNote_grp (t u) : GrpAt ω (joinNote (H := GMem pk) t u) ς := by
  grp_def joinNote
@[semwalk]
theorem joinDone_grp (t) : GrpAt ω (joinDone (H := GMem pk) t) ς := by grp_def joinDone
@[semwalk]
theorem joinChecks_grp (t u e args) :
    GrpAt ω (joinChecks (H := GMem pk) t u e args) ς := by grp_def joinChecks
@[semwalk]
theorem failedStore_grp (e dc p) :
    GrpAt ω (failedStore (H := GMem pk) e dc p) ς := by grp_def failedStore
@[semwalk]
theorem joinedChecks_grp (e dc p) :
    GrpAt ω (joinedChecks (H := GMem pk) e dc p) ς := by grp_def joinedChecks
@[semwalk]
theorem singleFirst?_grp (m) : GrpAt ω (singleFirst? (H := GMem pk) m) ς := by
  grp_def singleFirst?
@[semwalk]
theorem singleClear_grp (e dc p) :
    GrpAt ω (singleClear (H := GMem pk) e dc p) ς := by grp_def singleClear
@[semwalk]
theorem answerStep_grp (m a e st) :
    GrpAt ω (answerStep (H := GMem pk) m a e st) ς := by grp_def answerStep

/-- **A thread-library call**; a spawned child's state is not the step's. -/
@[semwalk]
theorem threadCall_grp (m t f dc e st) :
    GrpAt ω (threadCall (H := GMem pk) m t f dc e st) ς := by grp_def threadCall

/-! ### `IR/Concurrency/Thread.lean` -/

@[semwalk]
theorem entrySetup_grp (m f args) :
    GrpAt Who.main (entrySetup (H := GMem pk) m f args) ς := by grp_def entrySetup


end


/-! ## LLVM's thread step -/

section Step
variable {pk : Pick} {cfg : SemCfg} {m : Module} {ω : Who} {ς : StG (GMem pk)}

@[semwalk]
theorem mstep_grp (s : MState CallTarget CallFrame Ret) :
    GrpAt ω (mstep (sem (H := GMem pk) cfg m) s) ς := by
  match s with
  | .call c st => exact GrpAt.map (init_grp cfg m c)
  | .exec (.fn fr) st => exact GrpAt.map (fnStep_grp cfg m fr)
  | .exec (.env e) st => exact GrpAt.map (envStep_grp cfg m e)
  | .ret r [] => exact GrpAt.pure _
  | .ret r (.fn fr :: st) => exact GrpAt.map (fnResume_grp m fr r)
  | .ret r (.env e :: st) => exact GrpAt.map (EnvFrame.resume_grp e r)

@[semwalk]
theorem threadActNext_grp (i n₀ n₁ : Nat) : GrpAt ω (threadActNext (H := GMem pk) i n₀ n₁) ς := by
  grp_def threadActNext
@[semwalk]
theorem mainStatus_grp (v : Val) : GrpAt ω (mainStatus (H := GMem pk) v) ς := by grp_def mainStatus
@[semwalk]
theorem threadEnd_grp (t : Tid) (r : Ret) : GrpAt ω (threadEnd (H := GMem pk) t r) ς := by
  grp_def threadEnd
/-- **The machine step**: the machine's, then the state read after it written back with its
activation ids moved (the log and the count kept). -/
theorem grp_inert_bind {α β : Type} {x : MG (GMem pk) α} {f : α → MG (GMem pk) β}
    (hx : Inert x) (hf : ∀ a, GrpAt ω (f a) ς) : GrpAt ω (x >>= f) ς := by
  obtain ⟨r, hr⟩ := hx
  intro o l r' s₁ h
  rw [SemM.run_bind, hr] at h
  cases r with
  | error e => simp only [T.ret_bind] at h; cases h; exact GrpR.refl _ _
  | ok a =>
    simp only [T.ret_bind, T.prepend_nil] at h
    exact hf a o l r' s₁ h

/-- **Reading the state, an inert check, and writing back the state read with a change that keeps
the log and the count**: the thread step's whole-state write (`machStep`). -/
theorem grp_get_check_set {β γ : Type} {k : StG (GMem pk) → MG (GMem pk) β}
    {A : StG (GMem pk) → MG (GMem pk) γ} {g : StG (GMem pk) → γ → StG (GMem pk)} (x : β)
    (hA : ∀ t, Inert (A t)) (hgl : ∀ t n, (g t n).mem.log = t.mem.log)
    (hgg : ∀ t n, (g t n).mem.mem.grp = t.mem.mem.grp)
    (hk : ∀ t, k t = (A t >>= fun n => (set (g t n) : MG (GMem pk) PUnit) >>= fun _ =>
      Pure.pure x)) :
    GrpAt ω (MonadState.get >>= k) ς := by
  refine GrpAt.get_bind ?_
  rw [hk]
  exact grp_inert_bind (hA ς) fun n =>
    GrpAt.bind (by first | exact GrpAt.setOf (hgl ς n) (hgg ς n) | exact GrpAt.set (hgl ς n) (hgg ς n))
      fun _ _ _ _ _ => GrpAt.pure _

/-- **The machine step**: the machine's, then the state read after it written back with its
activation ids moved (the log and the count kept). -/
@[semwalk]
theorem machStep_grp (t : Tid) (s : MState CallTarget CallFrame Ret) :
    GrpAt ω (machStep (H := GMem pk) cfg m t s) ς := by
  unfold machStep
  refine GrpAt.get_bind ?_
  refine GrpAt.bind (mstep_grp s) fun _ _ x _ _ => ?_
  refine grp_get_check_set (A := fun s₁ => (if t ≠ .root then
      (unless s₁.atexit == ς.atexit do
        unsupported "exit handlers or exit processing in a thread other than the main one" :
        MG (GMem pk) Unit) else Pure.pure PUnit.unit) >>= fun _ =>
      threadActNext t.enc ς.nextAct s₁.nextAct)
    (g := fun s₁ n => { s₁ with nextAct := n, deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pk)).isNone t s₁.spawned s₁.stack x s₁.deferWhy })
    x (fun s₁ => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => by split <;> (try split) <;> (first | rfl | simp only [pure_bind]))
  refine Inert.bind ?_ fun _ => threadActNext_inert _ _ _
  split
  · split
    · exact Inert.pure _
    · exact Inert.throw _
  · exact Inert.pure _

/-- **The thread step's body from a control**, its set-up's computation passing the count. -/
theorem tstepT_grp (t : Tid) {c : TCtlG (GMem pk)}
    (hc : ∀ su, c = .init su → ∀ ς, GrpAt ω su ς) :
    GrpAt ω (tstepT (H := GMem pk) cfg m t c) ς := by
  unfold tstepT
  refine GrpAt.bind (GrpAt.modify rfl rfl) fun _ _ _ s₁ _ => ?_
  cases c with
  | init setup =>
    refine GrpAt.map ?_
    unfold initStep
    split
    · exact GrpAt.bind (hc setup rfl _) fun _ _ _ _ _ => GrpAt.pure _
    · exact GrpAt.bind errnoNew_grp fun _ _ _ _ _ => GrpAt.bind (hc setup rfl _) fun _ _ _ _ _ =>
        GrpAt.bind (errnoInit_grp _) fun _ _ _ _ _ => GrpAt.pure _
  | mach ms =>
    dsimp only
    split
    · exact threadCall_grp _ _ _ _ _ _
    · exact GrpAt.bind (machStep_grp t ms) fun _ _ x _ _ => by cases x <;> grp_walk
  | answer a e st => exact answerStep_grp _ _ _ _
  | sync ss e st => exact syncStep_grp _ _ _ _ _
  | wait p k => exact GrpAt.pure _

end Step

/-! ## The step and the move -/

section Move
variable {pick : Pick} {m : Module} {i : Tid}

/-- **The set-up's computation passes the count** of thread `i`, at a set-up control. -/
def InitGrp (i : Tid) (c : TCtlG (GMem pick)) : Prop :=
  ∀ su, c = .init su → ∀ s, GrpAt (Who.ofTid i) su s

/-- The start's set-up (`entrySetup`, run as the main thread) passes the root's count. -/
theorem initGrp_entrySetup (f : FnId) (args : List Val) :
    InitGrp (pick := pick) .root (.init (entrySetup m f args)) := by
  intro su h s
  cases h
  exact entrySetup_grp m f args

/-- Every control but a set-up. -/
theorem initGrp_of_ne {c : TCtlG (GMem pick)} (h : ∀ su, c ≠ .init su) : InitGrp i c :=
  fun su hc => absurd hc (h su)

/-- **Every run of thread `i`'s step at `c` from its own state `st`, with any shared part `x`**
(quantified as `StepSigQ`), passes the count and appends operations in the groups of `i` at the
counts it passed. -/
def StepGrp (pick : Pick) (m : Module) (i : Tid) (c : TCtlG (GMem pick)) (st : StG (GMem pick)) :
    Prop :=
  ∀ o (x : GSh) l r s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) = .ret l (r, s₁) →
    st.mem.mem.grp ≤ s₁.mem.mem.grp ∧ ∃ ops, ((Pg pick m).L.get s₁).log = x.log ++ ops ∧
      InGrps (Tid.enc i) st.mem.mem.grp s₁.mem.mem.grp ops

/-- **The thread step passes the count** (`tstep`: the body, then `raiseDeferred`). -/
theorem step_grp {c : TCtlG (GMem pick)} {st : StG (GMem pick)} (hsp : m.spawns = true)
    (hc : InitGrp i c) : StepGrp pick m i c st := by
  intro o x l r s₁ hr
  have hstep : (Pg pick m).step i c = (haveI : Who := Who.ofTid i;
      tstepT (H := GMem pick) {} m i c >>= raiseDeferred) := by
    show tstep {} m i c = _
    simp only [tstep, hsp, ↓reduceIte]
  rw [hstep] at hr
  have h : GrpAt (Who.ofTid i) (haveI : Who := Who.ofTid i;
      tstepT (H := GMem pick) {} m i c >>= raiseDeferred) ((Pg pick m).L.set x st) :=
    GrpAt.bind (tstepT_grp i hc) fun _ _ nx _ _ => raiseDeferred_grp nx
  obtain ⟨h1, ops, h2, h3⟩ := h o l r s₁ hr
  exact ⟨h1, ops, h2, h3⟩

/-- **The step's count, in the `StepCtl` form** (`Q nx s₁` on the step's run). -/
theorem ctl_grp {c : TCtlG (GMem pick)} {st : StG (GMem pick)} (hsp : m.spawns = true)
    (hc : InitGrp i c) :
    ∀ o (x : GSh) l nx s₁, ((Pg pick m).step i c).run o ((Pg pick m).L.set x st) =
      .ret l (.ok nx, s₁) → st.mem.mem.grp ≤ s₁.mem.mem.grp :=
  fun o x l _ s₁ hr => (step_grp hsp hc o x l _ s₁ hr).1

/-- **The views of an operation's accesses are in its group.** -/
theorem acc_grp {op : BOp} {a : BAcc} (ha : a ∈ op.accs) : a.bmode.grp = opGrp op := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨X, hX⟩ := accs_bmode op.req.2.1 op.req.2.2
  rw [(hX i a hi).2.2]
  cases op <;> rfl

/-- A content view's group is its access's. -/
theorem accView_content_grp {a : BAcc} {c : ByteLoc} {wr upd : Bool} {md : AccMode} {g : Nat}
    (hv : accView a = .content c wr upd md g) : g = a.bmode.grp := by
  rcases a with ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, v, ⟨mb, s, k⟩⟩ | ⟨l, vr, vw, ⟨mb, s, k⟩⟩ | ⟨mb, s, k⟩
  · change LView.of (O := Unit) (.rd mb l v) = _ at hv
    simp only [LView.of] at hv
    split at hv
    · injection hv with _ _ _ _ h5; exact h5.symm
    · cases hv
  · change LView.of (O := Unit) (.wr mb l v) = _ at hv
    simp only [LView.of] at hv
    split at hv
    · injection hv with _ _ _ _ h5; exact h5.symm
    · cases hv
  · change LView.of (O := Unit) (.upd mb l vr vw) = _ at hv
    simp only [LView.of] at hv
    split at hv
    · injection hv with _ _ _ _ h5; exact h5.symm
    · cases hv
  · change LView.of (O := Unit) (.fence mb) = _ at hv
    simp only [LView.of] at hv
    repeat' split at hv
    all_goals cases hv

theorem accView_grp {op : BOp} {a : BAcc} (ha : a ∈ op.accs) {c : ByteLoc} {wr upd : Bool}
    {md : AccMode} {g : Nat} (hv : accView a = .content c wr upd md g) : g = opGrp op :=
  (accView_content_grp hv).trans (acc_grp ha)

/-- **The content views of operations are in their groups.** -/
theorem opsSig_grp {ops : List BOp} {c : ByteLoc} {wr upd : Bool} {md : AccMode} {g : Nat}
    (h : LView.content c wr upd md g ∈ opsSig ops) : ∃ op ∈ ops, g = opGrp op := by
  unfold opsSig at h
  obtain ⟨h, -⟩ := List.mem_filter.1 h
  obtain ⟨a, ha, hv⟩ := List.mem_map.1 h
  obtain ⟨op, hop, ha⟩ := List.mem_flatMap.1 ha
  exact ⟨op, hop, accView_grp ha hv⟩

/-- **A move passes its thread's count, and its content views lie in the groups it passed**. -/
def GrpMove (i : Tid) (th th' : ThrG pick) (vs : List LView) : Prop :=
  grp₀ th ≤ grp₀ th' ∧ ∀ c wr upd md g, LView.content c wr upd md g ∈ vs →
    ∃ n, grp₀ th ≤ n ∧ n < grp₀ th' ∧ g = grpOf (Tid.enc i) n

/-- **A move with a content view moves the count past it.** -/
theorem GrpMove.post {th th' : ThrG pick} {vs : List LView} (h : GrpMove i th th' vs)
    (p : List LView → Bool) (hp : p vs = true → ∃ c wr upd md g, LView.content c wr upd md g ∈ vs) :
    grp₀ th + (if p vs then 1 else 0) ≤ grp₀ th' := by
  cases hb : p vs with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact h.1
  | true =>
    simp only [↓reduceIte]
    obtain ⟨c, wr, upd, md, g, hm⟩ := hp hb
    obtain ⟨n, h1, h2, -⟩ := h.2 c wr upd md g hm
    omega

/-- The entry of the moving thread after a move is at the step's end state. -/
theorem grp_after_get_self {th : ThrG pick} {k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    (hk : k.get i = some th) (l : List Event) (s₁ : StG (GMem pick)) (nx : NxG pick)
    {th' : ThrG pick} (h : (k.after (Pg pick m) i th l s₁ nx).get i = some th') : th'.st = s₁ := by
  have hid := Cfg.get_id hk
  have hs : (k.save (Pg pick m) i { th with kids := nx.kids th.kids } l s₁ (nx.status th.next)).get i =
      some { ({ th with kids := nx.kids th.kids } : ThrG pick) with st := s₁, hist := th.hist ++ l, status := nx.status th.next } :=
    Cfg.get_upd_self hk hid
  unfold Cfg.after at h
  simp only [Cfg.get, List.find?_append] at h hs
  rw [hs] at h
  simp only [Option.some_or, Option.some.injEq] at h
  rw [← h]

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **A running thread's move passes its count, its content views in the groups it passed**
(the corollary `MixPost` of `Bind/ThreadWalk/Mix.lean` reads: `GrpMove.post`). -/
theorem move_grp {th : ThrG pick} {c : TCtlG (GMem pick)} (hsp : m.spawns = true)
    (hat : th.status = .run c) (hc : InitGrp i c) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k') {th' : ThrG pick}
    (hth' : k'.get i = some th') : GrpMove i th th' (movSig sm race obs l) := by
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  dsimp only at hmv
  rw [hat] at hmv
  simp only [Option.some.injEq] at hmv
  cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
  | div d => rw [hr] at hmv; cases hmv
  | ret l₀ x =>
    rw [hr] at hmv
    obtain ⟨r, s₁⟩ := x
    obtain ⟨hg, ops, hl, hops⟩ := step_grp (st := th.st) hsp hc (po.thr i) k.mem l₀ r s₁ hr
    have hM := movSig_tagMem sm race obs (pick := pick) (m := m) (i := i) hl
    cases r with
    | error e =>
      simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq] at hmv
      obtain ⟨-, h, -⟩ := hmv
      cases h
    | ok nx =>
      simp only [Cfg.answerT, Cfg.answer] at hmv
      split at hmv
      · simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        obtain ⟨-, h, -⟩ := hmv
        cases h
      · simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        obtain ⟨rfl, -, rfl⟩ := hmv
        have hst := grp_after_get_self hk l₀ s₁ nx hth'
        have hg' : grp₀ th' = s₁.mem.mem.grp := by rw [grp₀, hst]
        refine ⟨by rw [hg']; exact hg, fun c' wr upd md g hv => ?_⟩
        rw [movSig_append, movSig_append, movSig_tagEv, hM, movSig_nx, List.nil_append] at hv
        rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨op, hop, rfl⟩ := opsSig_grp hv
          obtain ⟨n, h1, h2, h3⟩ := hops op hop
          exact ⟨n, h1, by rw [hg']; exact h2, h3⟩
        · cases nx <;> simp [nxSig] at hv

end Move

end LLVM2Lean.IR.ThreadWalk
