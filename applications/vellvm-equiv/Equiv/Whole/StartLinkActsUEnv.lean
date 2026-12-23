import Equiv.Whole.StartLinkActsUPieces

/-!
# The environment's activation writers, for `activeActsU`

Part (B) of `activeActsU` (`ActsU_stmt`, StartLinkStepCtl); part (A) covers `initFn`/`vaInit`.
What each writer of `St.acts`/`St.active` on the environment's side does, on a run that returns,
stated with exact lists where the code gives them (as `StartLinkActsUPieces.popFrame_ok`):

* `exitLimits b` (Sem/Env.lean:62): `run_exitLimits`, `exitLimits_ok`: `s'.acts = s.acts.tail`
  unless `b` (then `s' = s`); `active` unchanged.
* `withLimits e x stays` (Sem/Env.lean:77): `run_withLimits`, `withLimits_ret` (the body runs from
  `s.setActs (e.attrs.envAct mark :: s.acts)`; on `.ok a`, the end state is the body's, with its
  innermost activation popped unless `stays a`; on an outcome, the body's). `withLimits_ok_len`:
  a body that keeps the number of activations and `active` on its ok runs gives
  `s'.active = s.active` and `s'.acts.length = s.acts.length` (`+ 1` when `stays a`).
* `StG.releaseFrame` (Sem/Callback.lean:839): `releaseFrame_acts`, `releaseFrame_active` (by `rfl`).
* `StG.popExt` (Sem/Callback.lean:1779): `popExt_active` (by `rfl`), `popExt_acts`.
* `envRelease ps args mem` (Sem/Callback.lean:859): `envRelease_ok`: `s'.active = s.active`; with
  `s₁ := if (heldArgs ps args).isEmpty then s else s.releaseFrame` (the frame's activation popped),
  either `s₁`'s innermost activation is an `initializes` one (`Act.envInit`) and
  `s'.acts.length + 1 = s₁.acts.length` (its checks rewrite the shadows of the activations, not
  their number, `checkFinalize_ok`), or `s'.acts = s₁.acts`.

The ok-run triple `OkT P x Q` (every run of `x` from a `P` state that returns `a` ends in a `Q a`
state) carries the invariants through the loops of `envRelease`, whose `checkFinalize` changes the
activations in between (an outcome there leaves the views `Act.exitView`, so no `Fixes`).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActsUEnv
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [Who]

/-! ## Ok-run triples -/

/-- **Every run of `x` from a `P` state that returns `a` ends in a `Q a` state.** -/
def OkT {α : Type} (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  ∀ o s l a s', P s → x.run o s = .ret l (.ok a, s') → Q a s'

namespace OkT
variable {α β : Type} {P : St → Prop}

theorem pure' {Q : α → St → Prop} (a : α) (h : ∀ s, P s → Q a s) : OkT P (pure a : M α) Q := by
  intro o s l b s' hs hr; cases hr; exact h s hs

theorem throw' {Q : α → St → Prop} (e : Outcome) : OkT P (throw e : M α) Q := by
  intro o s l b s' hs hr; cases hr

theorem bind {x : M α} {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop}
    (hx : OkT P x R) (hf : ∀ a, OkT (R a) (f a) Q) : OkT P (x >>= f) Q := by
  intro o s l b s₂ hs h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    cases r₁ with
    | error e => simp only [T.ret_bind] at h; cases h
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf a o s₁ l₂ b s₂ (hx o s l₁ a s₁ hs hxr) h₂

theorem get_bind {g : St → M α} {Q : α → St → Prop}
    (hg : ∀ s₀, P s₀ → OkT (· = s₀) (g s₀) Q) : OkT P (get >>= g) Q := by
  intro o s l b s' hs h
  rw [SemM.run_bind_ok (run_get o s), T.prepend_nil] at h
  exact hg s hs o s l b s' rfl h

theorem modify' {g : St → St} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (g s)) :
    OkT P (modify g : M Unit) Q := by
  intro o s l b s' hs hr
  rw [run_modify] at hr; cases hr; exact h s hs

theorem of_fixes {γ : Type} {f : St → γ} {v : γ} {x : M α} (h : Fixes f x) :
    OkT (fun s => f s = v) x (fun _ s => f s = v) :=
  fun _ _ _ _ _ hs hr => (h.run hr).trans hs

theorem pre {P' : St → Prop} {Q : α → St → Prop} {x : M α} (h : OkT P x Q)
    (hp : ∀ s, P' s → P s) : OkT P' x Q :=
  fun o s l a s' hs hr => h o s l a s' (hp s hs) hr

theorem post {Q Q' : α → St → Prop} {x : M α} (h : OkT P x Q) (hq : ∀ a s, Q a s → Q' a s) :
    OkT P x Q' :=
  fun o s l a s' hs hr => hq a s' (h o s l a s' hs hr)

/-- An invariant of ok runs is closed under `pure` and `bind`. -/
instance closed (P : St → Prop) :
    SemM.Closed (ε := Outcome) (σ := St) (E := Event) (fun _ x => OkT P x fun _ => P) where
  pure a := pure' a fun _ h => h
  bind hx hf := bind hx hf

theorem forIn_list {δ γ : Type} {xs : List δ} {b : γ} {g : δ → γ → M (ForInStep γ)}
    (hg : ∀ x b, OkT P (g x b) fun _ => P) : OkT P (forIn xs b g) fun _ => P :=
  SemM.Closed.forIn (Φ := fun _ x => OkT P x fun _ => P) hg xs b

end OkT

/-! ## The number of activations and the active functions -/

/-- The number of activations and the active functions. -/
abbrev actsAct (s : St) : Nat × List FnId := (s.acts.length, s.active)

theorem fixes_pair {α γ δ : Type} {f : St → γ} {g : St → δ} {x : M α} (hf : Fixes f x)
    (hg : Fixes g x) : Fixes (fun s => (f s, g s)) x :=
  Fixes.of_run fun _ _ _ _ _ hr => by rw [hf.run hr, hg.run hr]

theorem fixes_checkEffect_active (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.active (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps <;> exact Fixes.throw' _

theorem fixes_checkEffect_aa (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes actsAct (checkEffect p n w d : M (List Nat)) :=
  fixes_pair (StartLinkActsUPieces.fixes_checkEffect_actsLen p n w d)
    (fixes_checkEffect_active p n w d)

/-- A heap request writes the heap and the counters only (`LHeapFrame.access`). -/
theorem fixes_access_aa {β : Type} (w : Who) (r : CReq β) :
    Fixes actsAct (LHeap.access (H := Mem) w r) :=
  (LHeapFrame.access w r).comp (fun s : StG Unit => (s.acts.length, s.active))

theorem fixes_poisonInitializes_aa (pr : ParamShadow) :
    Fixes actsAct (poisonInitializes pr : M Unit) := by
  unfold poisonInitializes
  repeat' (first
    | refine Fixes.bind ?_ fun _ => ?_
    | refine Fixes.forIn_list fun _ _ => ?_
    | exact Fixes.pure' _
    | exact fixes_access_aa _ _
    | split)

theorem unexit_length : ∀ (as as' : List Act), (Act.unexit as as').length = as'.length
  | _ :: as, _ :: as' => by simp only [Act.unexit, List.length_cons, unexit_length as as']
  | [], as' => by cases as' <;> rfl
  | _ :: _, [] => rfl

/-- **`checkFinalize` keeps the number of activations and `active` on its ok runs**: it judges the
exit writes under the views of the activations below the innermost one (`Act.exitView`), then
puts the innermost one back over the updated ones (`Act.unexit`, of the same length). -/
theorem checkFinalize_ok (pr : ParamShadow) (x : Option Val) (v : Nat × List FnId) :
    OkT (fun s => actsAct s = v) (checkFinalize pr x : M Unit) (fun _ s => actsAct s = v) := by
  unfold checkFinalize
  split
  · refine OkT.get_bind fun s₀ hs₀ => ?_
    split
    · rename_i a rest hacts
      split
      · split
        · exact OkT.pure' _ fun s h => h ▸ hs₀
        · dsimp only
          split
          · exact OkT.pure' _ fun s h => h ▸ hs₀
          · refine OkT.bind (R := fun _ t => actsAct t = (rest.length, s₀.active))
              (OkT.modify' fun s h => by subst h; simp [actsAct]) fun _ => ?_
            refine OkT.bind (OkT.of_fixes (Fixes.forIn_list fun _ _ => ?_)) fun _ => ?_
            · exact Fixes.bind (Fixes.discard (fixes_checkEffect_aa _ _ _ _)) fun _ => Fixes.pure' _
            · refine OkT.modify' fun t ht => ?_
              rw [← hs₀]
              simp only [actsAct, Prod.mk.injEq] at ht ⊢
              simp [unexit_length, ht.1, ht.2, hacts]
      · exact OkT.pure' _ fun s h => h ▸ hs₀
    · exact OkT.pure' _ fun s h => h ▸ hs₀
  · exact OkT.pure' _ fun s h => h

/-! ## `exitLimits` and `withLimits` -/

theorem run_exitLimits (b : Bool) (o : Orc) (s : St) :
    (exitLimits b : M Unit).run o s = .ret [] (.ok (), if b then s else s.setActs s.acts.tail) := by
  unfold exitLimits
  cases b
  · simp only [access_actExit_mem, pure_bind, run_modify, Bool.false_eq_true, ↓reduceIte]
  · rfl

/-- **`exitLimits` pops the innermost activation**, unless it stays open. -/
theorem exitLimits_ok {b : Bool} {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (exitLimits b : M Unit).run o s = .ret l (.ok u, s')) :
    s'.acts = (if b then s.acts else s.acts.tail) ∧ s'.active = s.active := by
  rw [run_exitLimits] at h
  cases h
  cases b <;> exact ⟨rfl, rfl⟩

theorem run_withLimits {α : Type} (e : EnvFrame) (x : M α) (stays : α → Bool) (o : Orc) (s : St) :
    (withLimits e x stays).run o s =
      ((x.run o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts))) >>= fun p => match p with
        | (.ok r, s₁) => .ret [] (.ok r, if stays r then s₁ else s₁.setActs s₁.acts.tail)
        | (.error er, s₁) => pure (.error er, s₁)) := by
  unfold withLimits
  rw [SemM.run_bind_ok (run_access_actMark _ o s), T.prepend_nil,
    SemM.run_bind_ok (run_modify _ o s), T.prepend_nil, SemM.run_bind]
  congr 1
  funext p
  obtain ⟨r, s₁⟩ := p
  cases r with
  | error er => rfl
  | ok r =>
    simp only
    rw [SemM.run_bind_ok (run_exitLimits _ o s₁)]
    simp

/-- **A run of `withLimits` that ends** is a run of its body from the state with the call's
activation pushed (`FnAttrs.envAct`, at the block count as its mark), its innermost activation
popped at a return unless the result `stays` it open. -/
theorem withLimits_ret {α : Type} {e : EnvFrame} {x : M α} {stays : α → Bool} {o : Orc}
    {s s' : St} {l : List Event} {r : Except Outcome α}
    (h : (withLimits e x stays).run o s = .ret l (r, s')) :
    ∃ s₁, x.run o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) = .ret l (r, s₁) ∧
      (match r with
       | .ok a => s' = if stays a then s₁ else s₁.setActs s₁.acts.tail
       | .error _ => s' = s₁) := by
  rw [run_withLimits] at h
  cases hx : x.run o (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) with
  | div d => rw [hx] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hx] at h
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret, List.append_nil, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨s₁, rfl, rfl⟩
    | error er =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, List.append_nil, T.ret.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨s₁, rfl, rfl⟩

/-- **`withLimits` around a body that keeps the counts** (on its ok runs) keeps them, but for the
activation a result that `stays` leaves open. -/
theorem withLimits_ok_len {α : Type} {e : EnvFrame} {x : M α} {stays : α → Bool}
    (hx : ∀ o t l a t', x.run o t = .ret l (.ok a, t') →
      t'.acts.length = t.acts.length ∧ t'.active = t.active)
    {o : Orc} {s s' : St} {l : List Event} {a : α}
    (h : (withLimits e x stays).run o s = .ret l (.ok a, s')) :
    s'.active = s.active ∧
      s'.acts.length = (if stays a then s.acts.length + 1 else s.acts.length) := by
  obtain ⟨s₁, h₁, h₂⟩ := withLimits_ret h
  obtain ⟨hl, ha⟩ := hx _ _ _ _ _ h₁
  simp only [St.acts_setActs, List.length_cons] at hl
  simp only at h₂
  rw [h₂]
  split
  · exact ⟨ha, hl⟩
  · refine ⟨ha, ?_⟩
    simp only [St.acts_setActs, List.length_tail, hl]
    omega

/-! ## `releaseFrame`, `popExt` -/

theorem releaseFrame_acts (s : St) : s.releaseFrame.acts =
    (if (s.acts.head?.filter Act.isEnvFrame).isSome then s.acts.tail else s.acts) := rfl

theorem releaseFrame_active (s : St) : s.releaseFrame.active = s.active := rfl

theorem popExt_active (s : St) : s.popExt.active = s.active := rfl

theorem popExt_acts (s : St) : s.popExt.acts = (match s.acts with
    | a :: as => if a.ext.isSome && a.id == 0 then as else a :: as
    | [] => []) := rfl

/-! ## `envRelease` -/

/-- The state after the frame's activation is released, when it holds arguments. -/
def relState (ps : List ParamAttrs) (args : List Val) (s : St) : St :=
  if (heldArgs ps args).isEmpty then s else s.releaseFrame

/-- What `envRelease` leaves of the activations, from `s₁ = relState`. -/
def EnvRelPost (s₁ s' : St) : Prop :=
  s'.active = s₁.active ∧
    match s₁.acts.head?.filter (·.envInit) with
    | some _ => s'.acts.length + 1 = s₁.acts.length
    | none => s'.acts = s₁.acts

/-- The part of `envRelease` after the release: the `initializes` activation's exit. -/
theorem envRelease_tail_ok (ps : List ParamAttrs) (args : List Val) (mem : MemEffects) (s₁ : St) :
    OkT (· = s₁) (do
      let __do_lift ← get
      match Option.filter (fun x => x.envInit) __do_lift.acts.head? with
        | some a => do
          let __s ←
            forIn a.params [] fun pr __s => do
                let __do_lift ← LHeap.access (H := Mem) ‹Who› (CReq.liveOf pr.blk)
                if (__do_lift.live == Live.alive) = true then pure (ForInStep.yield (pr :: __s))
                  else pure (ForInStep.yield __s)
          forIn __s PUnit.unit fun pr __s => do
              let __do_lift ← get
              match
                  __do_lift.exitAt pr args[pr.idx]?
                    (!mem.argmem.allows true || (paramAt ps pr.idx).readonly ||
                      (paramAt ps pr.idx).readnone) with
                | ExitAt.twoWays => (fun _ => ForInStep.yield PUnit.unit) <$> (unsupported exitAtWhy : M PUnit)
                | ExitAt.write => do
                  checkFinalize pr args[pr.idx]?
                  (fun _ => ForInStep.yield PUnit.unit) <$> poisonInitializes pr
          modify fun s => s.setActs s.acts.tail
        | _ => pure () : M Unit) (fun _ s' => EnvRelPost s₁ s') := by
  refine OkT.get_bind fun s₀ hs₀ => ?_
  subst hs₀
  split
  · rename_i a ha
    have hne : s₀.acts ≠ [] := by
      intro h0; rw [h0] at ha; simp at ha
    refine OkT.bind (R := fun _ t => actsAct t = actsAct s₀)
      ((OkT.of_fixes (Fixes.forIn_list fun _ _ => ?_)).pre fun _ h => by rw [h]) fun _ => ?_
    · exact Fixes.bind (fixes_access_aa _ _) fun _ => by split <;> exact Fixes.pure' _
    · refine OkT.bind (R := fun _ t => actsAct t = actsAct s₀)
        (OkT.forIn_list fun pr _ => ?_) fun _ => ?_
      · refine OkT.get_bind fun t ht => ?_
        split
        · exact (OkT.of_fixes (Fixes.map (Fixes.throw' _))).pre fun _ h => by rw [h]; exact ht
        · exact (OkT.bind (checkFinalize_ok _ _ _) fun _ =>
            OkT.of_fixes (Fixes.map (fixes_poisonInitializes_aa _))).pre fun _ h => by rw [h]; exact ht
      · refine OkT.modify' fun t ht => ?_
        simp only [actsAct, Prod.mk.injEq] at ht
        refine ⟨ht.2, ?_⟩
        simp only [ha]
        simp only [St.acts_setActs, List.length_tail, ht.1]
        have := List.length_pos_iff.mpr hne
        omega
  · rename_i hn
    refine OkT.pure' _ fun s h => ?_
    subst h
    refine ⟨rfl, ?_⟩
    split
    · rename_i a' ha'
      exact (hn _ ha').elim
    · rfl

/-- **`envRelease` on its ok runs** (Sem/Callback.lean:859): `active` unchanged; from the state
`relState` (the frame's activation released when it holds arguments), the `initializes`
activation's exit pops it, and nothing else changes the activations. -/
theorem envRelease_ok {ps : List ParamAttrs} {args : List Val} {mem : MemEffects} {o : Orc}
    {s s' : St} {l : List Event} {u : Unit}
    (h : (envRelease ps args mem : M Unit).run o s = .ret l (.ok u, s')) :
    EnvRelPost (relState ps args s) s' := by
  unfold envRelease at h
  unfold relState
  split at h
  · rename_i he
    simp only [he, ↓reduceIte]
    simp only at h
    exact envRelease_tail_ok ps args mem s o s l u s' rfl h
  · rename_i he
    simp only [he]
    rw [SemM.run_bind_ok (run_modify _ o s), T.prepend_nil] at h
    exact envRelease_tail_ok ps args mem _ o _ l u s' rfl h

end Equiv.Whole.StartLinkActsUEnv
