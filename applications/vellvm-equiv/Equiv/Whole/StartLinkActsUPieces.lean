import Equiv.Ops.AddrsKeep

/-!
# Per-piece facts for `activeActsU`

`ActsU_stmt` (`StartLinkStepCtl`; the assembly does not need the environment).
Per-piece preservation of the counts `St.acts.length` / `St.active.length` along the unlinked run.

* (b) `checkEffect` keeps `acts.length` (`accessVerdict`'s activations are the old ones, shadows
  updated, position by position).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActsUPieces
set_option autoImplicit false

/-! ## List lengths of the activation updates -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem accessAll_ok_length {blk : BlockId} {cands : List (List Root)}
    {x n : Nat} {w mk : Bool} :
    ∀ {ps : List Act} {r : List Act × List Nat},
      Act.accessAll blk cands x n w mk ps = .ok r → r.1.length = ps.length
  | [], r, h => by simp [Act.accessAll] at h; subst h; rfl
  | a :: as, r, h => by
    have ih := @accessAll_ok_length blk cands x n w mk as
    simp only [Act.accessAll] at h
    split at h <;>
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨⟨as', p2⟩, h2, h⟩ := except_bind_ok h
      cases h
      simp [ih h2]

theorem unerrno_length : ∀ (as as' : List Act), as'.length = as.length →
    (Act.unerrno as as').length = as.length
  | [], as', h => by cases as' <;> simp_all [Act.unerrno]
  | _ :: _, [], h => by simp at h
  | a :: as, a' :: as', h => by
    simp only [Act.unerrno, List.length_cons] at h ⊢
    rw [unerrno_length as as' (by omega)]

theorem unrelax_length : ∀ (as as' : List Act), as'.length = as.length →
    (Act.unrelax as as').length = as.length
  | [], as', h => by cases as' <;> simp_all [Act.unrelax]
  | _ :: _, [], h => by simp at h
  | a :: as, a' :: as', h => by
    simp only [Act.unrelax, List.length_cons] at h ⊢
    rw [unrelax_length as as' (by omega)]

theorem keepRights_length : ∀ (as as' : List Act), (Act.keepRights as as').length = as.length
  | [], as' => by cases as' <;> simp [Act.keepRights]
  | a :: as, [] => by simp [Act.keepRights]
  | a :: as, a' :: as' => by
    simp only [Act.keepRights, List.length_cons]
    rw [keepRights_length as as']

/-! ## The access verdict keeps the number of activations -/

/-- Closes a goal whose hypothesis `h` says an `Except` program that throws, or returns `none`,
returned `.ok (some _)`. -/
macro "except_absurd " h:ident : tactic => `(tactic| first
  | cases $h:ident
  | (simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
      reduceCtorEq] at $h:ident)
  | (simp at $h:ident))

theorem accessCheckIn_length {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheckIn s b x cands n w mk = .ok (some r)) : r.2.1.length = s.acts.length := by
  unfold accessCheckIn at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  repeat' (first | (split at h) | (cases h; done))
  all_goals first
    | (cases h; done)
    | (simp at h; done)
    | skip
  all_goals
    rename_i heq _
    cases h
    simp [accessAll_ok_length heq]

theorem accessCheck_length {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n w mk = .ok (some r)) : r.2.1.length = s.acts.length := by
  unfold accessCheck at h
  split at h
  · rcases hc : accessCheckIn s.errnoView b x cands n w mk with e | (_ | ⟨k, acts, pz⟩) <;>
      rw [hc] at h <;> try cases h
    have := accessCheckIn_length hc
    simp only [StG.errnoView, StG.setActs, List.length_map] at this
    exact unerrno_length _ _ this
  · exact accessCheckIn_length h

theorem accessVerdict_length {s : St} {q : Ptr} {n : Nat} {w mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdict s q n w mk = .ok (some r)) : r.2.1.length = s.acts.length := by
  rw [St.accessVerdict_eq] at h
  unfold accessVerdictIn at h
  rcases hc : accessCheck s q.blk q.off.toNat (s.rootSets q) n w mk with e | (_ | ⟨k, acts, pz⟩) <;>
    simp only [hc, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq,
      Option.some.injEq] at h
  subst h
  exact accessCheck_length hc

/-! ## `checkEffect` keeps the number of activations -/

theorem fixesFrom_modify {ε σ E β : Type} {f : σ → β} {v : β} {g : σ → σ}
    (hg : ∀ t, f t = v → f (g t) = v) : FixesFrom f v (modify g : SemM ε σ E Unit) := by
  intro o s l r s' hv h
  have : (modify g : SemM ε σ E Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hg s hv

theorem fixes_checkEffect_actsLen (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes (fun s : St => s.acts.length) (checkEffect p n w d) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold checkEffect
  refine FixesFrom.get_bind fun s hs => ?_
  simp only [checkForeign_mem, pure_bind]
  have hp : ∀ {α : Type} (a : α), FixesFrom (fun s : St => s.acts.length) v (pure a : M α) :=
    fun a => FixesFrom.of_fixes (Fixes.pure' a)
  have hu : ∀ {α : Type} (why : String), FixesFrom (fun s : St => s.acts.length) v (ub why : M α) :=
    fun why => FixesFrom.of_fixes (Fixes.throw' _)
  split
  · exact hp _
  cases p with
  | val q =>
    simp only
    split
    · split
      · split
        · exact hu _
        · exact hp _
        · refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ => hp _
          simp only [St.acts_setActs, keepRights_length]
          rw [hs]
      · exact hu _
    · exact hp _
    · rename_i r hr
      refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ => hp _
      simp only [St.acts_setActs]
      have := accessVerdict_length hr
      simp only at this
      rw [this, hs]
  | _ => exact hp _

/-! ## (a) The pop of a function frame: one activation and one active function less -/

theorem run_popFrame [Who] (o : Orc) (s : St) :
    (popFrame : M Unit).run o s = match s.mem.popFrame with
      | .ok m => .ret [] (.ok (), ((s.setMem m).setActive s.active.tail).setActs s.acts.tail)
      | .error e => .ret [] (.error e, s) := by
  rw [popFrame_mem]
  cases hp : s.mem.popFrame with
  | ok m =>
    rw [run_bind_ret (by rw [run_memWrite, hp]), run_modify]; rfl
  | error e =>
    exact FVM.SemM.run_bind_error (by rw [run_memWrite, hp])

/-- A pop that returns drops exactly the innermost activation and active function. -/
theorem popFrame_ok [Who] {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (popFrame : M Unit).run o s = .ret l (.ok u, s')) :
    s'.acts = s.acts.tail ∧ s'.active = s.active.tail := by
  rw [run_popFrame] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- A pop that fails leaves the state as it was. -/
theorem popFrame_error [Who] {o : Orc} {s s' : St} {l : List Event} {e : Outcome}
    (h : (popFrame : M Unit).run o s = .ret l (.error e, s')) : s' = s := by
  rw [run_popFrame] at h
  split at h
  · cases h
  · cases h; rfl

end Equiv.Whole.StartLinkActsUPieces
