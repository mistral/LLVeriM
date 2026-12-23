import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# A barrier whose observer right carries a phase (`BarProtocol.obsGate`)

A toy barrier of the phase rule (`PoolLogic.PhaseRule`): one member slot, two phases, one observer
right, its over slots moving (so no member drops it), and its observer right carrying a phase
(`obsGate := true`). The member arrives at both phases; the holder of the observer right only tests
the barrier. The observer right is at phase `0`, then `1` after a true test of phase `0`, then past
every phase (`BarProtocol.obsAt`), and the member arrives at phase `1` only holding the right at
phase `1` or later (`BarProtocol.ObsGate`). So the tester is never lapped: in every state the rule
admits, the barrier is at the right's phase or the next (`BarOk.obs_lag`), and the state where both
phases have completed while the right is still at phase `0` is excluded.
-/

namespace FVM.Tests.Concurrency.PoolLogic.ObsPhase

open FVM FVM.Memory FVM.Concurrency MProp

/-- **The toy barrier**: one member slot, two phases at levels `0` and `1`, not strict, nothing
handed in or taken out, one observer right carrying a phase, over slots that move. -/
def protoG : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := n
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  observers := 1
  moves := true
  obsGate := true

/-- Its observer right carries a phase. -/
theorem protoG_phased : protoG.obsPhased = true := by decide

/-- **The observer right's entries**: idle at phase `0`, then at phase `1`, then past every phase
(`π.phases + 1 = 3`), as an observer right that carries no phase always is. -/
theorem protoG_obsAt : protoG.obsAt 0 = 0 ∧ protoG.obsAt 1 = 1 ∧ protoG.obsAt 2 = 3 := by decide

/-- The same barrier without the gate: its observer right is past every phase from the start. -/
theorem ungated_obsAt : ({ protoG with obsGate := false } : BarProtocol Nat (Nat × Nat) Nat Nat).obsAt 0 = 3 := by
  decide

/-- **The tester is not lapped**: in any state that agrees with the barrier, the observer right at
phase `n` (before the last) has the barrier at `n` or `n + 1`, so that a test of `n`, by number or by
parity, answers whether phase `n` has completed (`BarSel.answer_of_selects`). -/
theorem obs_not_lapped {o : Bar} {sl : Nat → Option BarSlot} (h : BarOk protoG o sl) {t : Tid}
    {n : Nat} (hs : sl (protoG.oIdx 0) = some (.idle t n)) (hn : n < 2) :
    n = o.phase ∨ n + 1 = o.phase :=
  h.obs_lag (by decide) hs hn

/-- **The lapped state is excluded**: with the observer right still at phase `0`, the barrier is not
past both phases. -/
theorem lapped_excluded {o : Bar} {sl : Nat → Option BarSlot} {t : Tid}
    (hs : sl (protoG.oIdx 0) = some (.idle t 0)) (ho : o.phase = 2) : ¬ BarOk protoG o sl :=
  fun h => by
    have := h.obs_lag (c := 0) (by decide) hs (by decide)
    omega

/-- **The member's arrival at phase `1` is gated**: a view holding the observer right at phase `0`
does not pass the gate. -/
theorem gate_closed (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (hV : V b (protoG.oIdx 0) = some (protoG, 0)) : ¬ protoG.ObsGate V b 1 := fun hg => by
  obtain ⟨e, he, hle⟩ := hg protoG_phased (by decide) 0 (by decide)
  rw [hV] at he
  cases he
  omega

/-- **The gate opens once the tester has seen phase `0` complete**: a view holding the observer
right at phase `1` passes it. -/
theorem gate_open (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (hV : V b (protoG.oIdx 0) = some (protoG, 1)) : protoG.ObsGate V b 1 := fun _ _ c hc => by
  have e : c = 0 := by
    have : protoG.observers = 1 := rfl
    omega
  subst e
  exact ⟨1, hV, Nat.le_refl 1⟩

/-! ## At the default: no observer gate

At the default of `BarProtocol.obsGate`, `false`, the observer rights carry no phase, and each
reader of the field is what it was before the gate: a creator's observer rights start past every
phase (`BarView.add`, `BarProtocol.startSlots`), an arrival's conditions are the three checks'
(`BarProtocol.ArrAsks`), the agreement holds every observer right past every phase (`BarOk.obs`),
which gives `lag` (`BarProtocol.lag_of_obs`) and the gate at an arrival
(`BarProtocol.gate_of_obs`), and in a view that agrees with the barriers the test by an observer
whose right carries a phase never applies (`barWaitAssn`, `barRequestAssn`). -/

section Default

variable {Blk Loc Cell Info : Type} {π : BarProtocol Blk Loc Cell Info}

/-- At the default, the observer rights carry no phase. -/
theorem obsPhased_default (hg : π.obsGate = false) : π.obsPhased = false := by
  simp [BarProtocol.obsPhased, hg]

/-- **A creator's view at the default** (`BarView.add`): every observer right past every phase. -/
theorem add_default (hg : π.obsGate = false) (V : BarView Blk Loc Cell Info) (b : Tid) :
    V.add b π = fun b' s => if b' = b then
      (if s < π.slots + π.rights then some (π, 0)
        else if s - (π.slots + 2 * π.rights) < π.observers ∧ π.slots + 2 * π.rights ≤ s then
          some (π, π.phases + 1)
        else none)
      else V b' s := by
  unfold BarView.add; rw [BarProtocol.obsAt_of_not (obsPhased_default hg)]

/-- **A new barrier's entries at the default** (`BarProtocol.startSlots`): every observer right
idle past every phase. -/
theorem startSlots_default (hg : π.obsGate = false) (t : Tid) :
    π.startSlots t = fun s =>
      if s < π.slots + π.rights then some (.idle t 0)
      else if s - (π.slots + 2 * π.rights) < π.observers ∧ π.slots + 2 * π.rights ≤ s then
        some (.idle t (π.phases + 1))
      else none := by
  unfold BarProtocol.startSlots; rw [BarProtocol.obsAt_of_not (obsPhased_default hg)]

/-- **An arrival's conditions at the default** (`BarProtocol.ArrAsks`): the three checks', the
observer gate asking nothing. -/
theorem arrAsks_default (hg : π.obsGate = false) (V : BarView Blk Loc Cell Info) (b : Tid)
    (sl n : Nat) (opt : ArrOpt) :
    π.ArrAsks V b sl n opt ↔ (∀ B, opt.txBound = some B → π.upSum n ≤ B) ∧
      (opt.needTested = true → 0 < n → π.polls (n - 1) sl = true) ∧
      (opt.noComplete = true → ∃ s', s' ≠ sl ∧ s' < π.slots ∧ V b s' = some (π, n)) := by
  have hgate : π.ObsGate V b n := fun hp => by rw [obsPhased_default hg] at hp; cases hp
  unfold BarProtocol.ArrAsks
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hgate⟩⟩

/-- **The agreement's observer rights at the default** (`BarOk.obs`, `BarPre.obs`): each is gone or
held idle past every phase. -/
theorem obs_default (hg : π.obsGate = false) (sl : Nat → Option BarSlot) (c : Nat) :
    (sl (π.oIdx c) = none ∨ ∃ t m, sl (π.oIdx c) = some (.idle t (π.obsAt m))) ↔
      (sl (π.oIdx c) = none ∨ ∃ t, sl (π.oIdx c) = some (.idle t (π.phases + 1))) := by
  simp only [BarProtocol.obsAt_of_not (obsPhased_default hg), exists_const]

end Default

section Assn

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ E C R X : Type}

/-- **No observer right a thread holds is at a phase, at the default**: in a ghost state that agrees
with the barriers (`BarsOk`), whose protocols are all at the default, every observer right in a
thread's view is past every phase. -/
theorem view_obs_default {bg : BarGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}
    {jn : Tid → Tid → Prop} (hb : BarsOk bg k jn)
    (hg : ∀ b (π : BarProtocol Blk Loc Cell Info), bg.protocol b = some π → π.obsGate = false)
    (t b : Tid) (c : Nat) (π : BarProtocol Blk Loc Cell Info) (n : Nat)
    (hv : bg.view t b (π.oIdx c) = some (π, n)) (hc : c < π.observers) : π.phases < n := by
  obtain ⟨hp, sg, hsl, -, hent⟩ := BarGhost.view_eq_some hv
  obtain ⟨o, -, hok⟩ := hb.object b π hp
  rcases hok.obs c hc with e | ⟨t', m, e⟩ <;> rw [hsl] at e <;> cases e
  rw [BarProtocol.obsAt_of_not (obsPhased_default (hg b π hp))] at hent
  simp only [BarSlot.entry] at hent
  omega

/-- **A test at the default** (`barWaitAssn`): in a view whose observer rights of `b` are past
every phase (`view_obs_default`), a test is by a member or by an observer whose right carries no
phase, as before the gate. -/
theorem barWaitAssn_test_default
    {Inv : Tid → X → Perms X → BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X → BarView Blk Loc Cell Info → Wait μ C R → SAssn Blk Loc Cell Info σ E}
    {carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop}
    {i : Tid} {x : X} {P : Perms X} {V : BarView Blk Loc Cell Info} {b : Tid} {sel : BarSel}
    {k : Bool → C} {o : Orc} {s : σ} {l : List E} {a : Res Blk Loc Cell Info}
    (hV : ∀ c (π : BarProtocol Blk Loc Cell Info) n, V b (π.oIdx c) = some (π, n) →
      c < π.observers → π.phases < n) :
    barWaitAssn Inv Wt carryIn i x P V (.bar (.test b sel k)) o s l a ↔
      ((∃ sl π n, V b sl = some (π, π.phases + 2 + n) ∧ sel.Selects n ∧
          Inv i x P V (k false) o s l a ∧
          Wt i x P (V.arriveSet π b sl n) (.bar (.phase b n (k true))) o s l a) ∨
        ∃ c π, V b (π.oIdx c) = some (π, π.phases + 1) ∧ c < π.observers ∧
          Inv i x P V (k false) o s l a ∧ Inv i x P V (k true) o s l a) := by
  simp only [barWaitAssn]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases hw with h1 | h2 | ⟨c, π, n, hv, hc, hn, -⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (hV c π n hv hc) (by omega)
  · rcases hw with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- **A test request at the default** (`barRequestAssn`), as `barWaitAssn_test_default`. -/
theorem barRequestAssn_test_default
    {Inv : Tid → X → Perms X × BarView Blk Loc Cell Info → C → SAssn Blk Loc Cell Info σ E}
    {Wt : Tid → X → Perms X × BarView Blk Loc Cell Info → Wait μ C R →
      SAssn Blk Loc Cell Info σ E}
    {carryIn : BarProtocol Blk Loc Cell Info → Nat → Nat → BarView Blk Loc Cell Info → Prop}
    {i : Tid} {x : X} {v : Perms X × BarView Blk Loc Cell Info} {b : Tid} {sel : BarSel}
    {k : Bool → C} {o : Orc} {s : σ} {l : List E} {a : Res Blk Loc Cell Info}
    (hV : ∀ c (π : BarProtocol Blk Loc Cell Info) n, v.2 b (π.oIdx c) = some (π, n) →
      c < π.observers → π.phases < n) :
    barRequestAssn carryIn Inv Wt i x v (.test b sel k) o s l a ↔
      ((∃ sl π n, v.2 b sl = some (π, π.phases + 2 + n) ∧ sel.Selects n ∧
          Inv i x v (k false) o s l a ∧
          Wt i x (v.1, v.2.arriveSet π b sl n) (.bar (.phase b n (k true))) o s l a) ∨
        ∃ c π, v.2 b (π.oIdx c) = some (π, π.phases + 1) ∧ c < π.observers ∧
          Inv i x v (k false) o s l a ∧ Inv i x v (k true) o s l a) := by
  simp only [barRequestAssn]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rcases hw with h1 | h2 | ⟨c, π, n, hv, hc, hn, -⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (hV c π n hv hc) (by omega)
  · rcases hw with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

end Assn

/-- **The toy barrier at the default** (`obsGate` left out, so `false`): its observer right carries
no phase, though its over slots move, so that `BarProtocol.ObsLag.of_moves` does not apply. -/
def protoU : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := n
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  observers := 1
  moves := true

/-- **A requirer at the default fills `lag`** from `obs` (`BarProtocol.lag_of_obs`, its hypothesis
`hg` by `rfl`), naming none of the gate's definitions; so for `BarPre`. -/
theorem barOk_lag_default {o : Bar} {sl : Nat → Option BarSlot} (h : BarOk protoU o sl) :
    BarOk protoU o sl :=
  { h with lag := BarProtocol.lag_of_obs h.obs }

theorem barPre_lag_default {o : Bar} {sl : Nat → Option BarSlot} (h : BarPre protoU o sl) :
    BarPre protoU o sl :=
  { h with lag := BarProtocol.lag_of_obs h.obs }

/-- **An arrival at the default** (`BarOk.arrive`, `BarOk.held_arrive`), called without the
observer gate on the barrier's entries: its default fills it from `obs` (`BarProtocol.gate_of_obs`,
`hg` by `rfl`). -/
theorem arrive_default {o : Bar} {sl : Nat → Option BarSlot} (h : BarOk protoU o sl) {s : Nat}
    {i : Tid} {a : BarArr} (hss : s < protoU.slots) (hs : sl s = some (.idle i o.phase))
    (hph : o.phase < protoU.phases) (hkey : protoU.strict = true → a.key = protoU.key o.phase)
    (hpoll : protoU.polls o.phase s = false) :
    BarOk protoU ({ o with
        arrived := o.arrived ++ [(i, a)], tx := o.tx + protoU.up o.phase s } : Bar).settle
      (protoU.arriveSlots sl s i o.phase) ∧
    ∀ r, (protoU.hand o.phase s ∗ protoU.holds o sl) r →
      protoU.holds ({ o with
          arrived := o.arrived ++ [(i, a)], tx := o.tx + protoU.up o.phase s } : Bar).settle
        (protoU.arriveSlots sl s i o.phase) r :=
  ⟨h.arrive hss hs hph hkey hpoll, h.held_arrive hss hs hph hkey hpoll⟩

/-- The same arrival with the gate passed explicitly (`BarProtocol.gate_of_obs`). -/
theorem arrive_default' {o : Bar} {sl : Nat → Option BarSlot} (h : BarOk protoU o sl) {s : Nat}
    {i : Tid} {a : BarArr} (hss : s < protoU.slots) (hs : sl s = some (.idle i o.phase))
    (hph : o.phase < protoU.phases) (hkey : protoU.strict = true → a.key = protoU.key o.phase)
    (hpoll : protoU.polls o.phase s = false) :
    BarOk protoU ({ o with
        arrived := o.arrived ++ [(i, a)], tx := o.tx + protoU.up o.phase s } : Bar).settle
      (protoU.arriveSlots sl s i o.phase) :=
  h.arrive hss hs hph hkey hpoll (BarProtocol.gate_of_obs h.obs)

end FVM.Tests.Concurrency.PoolLogic.ObsPhase
