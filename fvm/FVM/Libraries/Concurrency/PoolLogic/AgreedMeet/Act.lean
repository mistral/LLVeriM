import FVM.Libraries.Concurrency.PoolLogic.AgreedMeet.Defs

/-!
# Agreed groups closed at a meeting: what a step does to them

Provisional: no language uses this module yet, so a release may change it without an alias.

A running thread's step under the rule (`AgMSpec`, `PoolLogic.AgreedMeet`) uses at most one group
(`AgMUse`), as its specification names it: it **writes** group `γ` when it holds the slot of a
member past the opening meeting and not past the closing one (`AgMWrites`), and then borrows the
group's cells at the values `u` they hold, knowing that the cells it wrote hold the value; it
**takes its share** of `γ` when its own slot is past the closing meeting, which it attends
(`AgMTakes`), and it has not taken it yet. What it borrows is `AgMV.lent`, nothing when the
condition fails. The step then does one thing (`AgMAct`) and gives back what that asks
(`AgMAct.back`):
* `stay u' ws`: the borrowed cells, each at its old value or at the group's, the cells it says it
  wrote (`ws`) at the group's value; nothing when it borrowed nothing;
* `take`: nothing; the thread keeps its share;
* `opn γ u₀`: the opener, its own slot before the opening meeting, hands the group's cells in full
  at `u₀` to the ghost state.

The ghost state follows (`AgMAct.st`), and so does the thread's view (`AgMAct.view`); the other
threads' views stay (`AgMG.act`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-- **What a step uses of the groups**: the cells of group `γ`, or its share of `γ`. -/
inductive AgMUse where
  /-- the step writes group `γ` -/
  | w (γ : Tid × Nat)
  /-- the step takes its share of group `γ` -/
  | take (γ : Tid × Nat)

/-- **What a step does to the groups.** -/
inductive AgMAct (Loc Cell : Type) where
  /-- gives the borrowed cells back at `u'`, the cells the thread wrote now `ws` -/
  | stay (u' : Loc → Cell) (ws : Loc → Prop)
  /-- keeps the share it borrowed -/
  | take
  /-- opens group `γ`, its cells at `u₀` -/
  | opn (γ : Tid × Nat) (u₀ : Loc → Cell)

variable {Blk Loc Cell Info : Type}

/-- **A thread at rendezvous view `rv` may write group `γ`**, of protocol `π` and plan entry `A`:
it holds the slot of a member of `A` past the opening meeting and not past the closing one, and
every slot of the rendezvous it holds is under `π`. -/
def AgMWrites (ap : AgPlan Blk Loc Cell Info) (rv : RdvView Blk Loc Cell Info) (γ : Tid × Nat)
    (π : RdvProtocol Blk Loc Cell Info) (A : AgMeet Blk Loc Cell Info) : Prop :=
  ap.grp π γ.2 = some A ∧ (∃ m p, rv γ.1 m = some (π, p) ∧ m ∈ A.M ∧ A.openAt < p ∧ p ≤ γ.2) ∧
    ∀ t π' p', rv γ.1 t = some (π', p') → π' = π

/-- **Thread `i` at rendezvous view `rv` may take its share of group `γ`**, of protocol `π` and
plan entry `A`: its own slot is past the closing meeting, which it attends. -/
def AgMTakes (ap : AgPlan Blk Loc Cell Info) (rv : RdvView Blk Loc Cell Info) (i : Tid)
    (γ : Tid × Nat) (π : RdvProtocol Blk Loc Cell Info) (A : AgMeet Blk Loc Cell Info) : Prop :=
  ap.grp π γ.2 = some A ∧ (∃ p, rv γ.1 i = some (π, p) ∧ γ.2 < p) ∧ i ∈ π.live γ.2

/-- **What a step borrows**, for thread `i` at views `rv` and `a`, using `use`, at values `u`: the
group's cells at `u` with the fact that those it wrote hold the value, when it may write; its
share, when it may take it and has not; nothing otherwise. -/
def AgMV.lent (ap : AgPlan Blk Loc Cell Info) (rv : RdvView Blk Loc Cell Info) (a : AgMV Loc)
    (i : Tid) (use : Option AgMUse) (u : Option (Loc → Cell)) : MProp Blk Loc Cell Info :=
  match use with
  | some (.w γ) => fun r =>
    (∃ π A, AgMWrites ap rv γ π A ∧ ∃ u₁, u = some u₁ ∧
      ownPt A.W (fun _ => Perm.full) u₁ r ∧ ∀ l, (a γ).ws l → u₁ l = A.V l) ∨
    ((¬ ∃ π A, AgMWrites ap rv γ π A) ∧ emp r)
  | some (.take γ) => fun r =>
    (∃ π A, AgMTakes ap rv i γ π A ∧ (a γ).taken = false ∧ A.out i r) ∨
    ((¬ ∃ π A, AgMTakes ap rv i γ π A ∧ (a γ).taken = false) ∧ emp r)
  | none => emp

/-- **What a step gives back**, for each act, from views `rv` and `a`, having used `use` at `u`. -/
def AgMAct.back (ap : AgPlan Blk Loc Cell Info) (rv : RdvView Blk Loc Cell Info) (a : AgMV Loc)
    (i : Tid) (use : Option AgMUse) (u : Option (Loc → Cell)) :
    AgMAct Loc Cell → MProp Blk Loc Cell Info
  | .stay u' ws => match use with
    | some (.w γ) => fun r =>
      (∃ π A, AgMWrites ap rv γ π A ∧ ∃ u₁, u = some u₁ ∧
        ownPt A.W (fun _ => Perm.full) u' r ∧ (∀ l, A.W l → u' l = u₁ l ∨ u' l = A.V l) ∧
        ∀ l, ws l → A.W l ∧ u' l = A.V l) ∨
      ((¬ ∃ π A, AgMWrites ap rv γ π A) ∧ emp r)
    | some (.take _) => fun _ => False
    | none => emp
  | .take => match use with
    | some (.take γ) => fun r => emp r ∧ ∃ π A, AgMTakes ap rv i γ π A ∧ (a γ).taken = false
    | _ => fun _ => False
  | .opn γ u₀ => match use with
    | none => fun r => ∃ π A p, rv γ.1 i = some (π, p) ∧ ap.grp π γ.2 = some A ∧ p ≤ A.openAt ∧
        A.opener = i ∧ (a γ).op = false ∧ ownPt A.W (fun _ => Perm.full) u₀ r
    | some _ => fun _ => False

open Classical in
/-- **The thread's view after the act**: a write sets the cells it wrote, when it could write; a
take marks the share taken; an opening marks the group opened. -/
noncomputable def AgMAct.view (ap : AgPlan Blk Loc Cell Info) (rv : RdvView Blk Loc Cell Info)
    (a : AgMV Loc) (use : Option AgMUse) : AgMAct Loc Cell → AgMV Loc
  | .stay _ ws => match use with
    | some (.w γ) => if ∃ π A, AgMWrites ap rv γ π A then
        fun δ => if δ = γ then { a γ with ws := ws } else a δ else a
    | _ => a
  | .take => match use with
    | some (.take γ) => fun δ => if δ = γ then { a γ with taken := true } else a δ
    | _ => a
  | .opn γ _ => fun δ => if δ = γ then { a γ with op := true } else a δ

open Classical in
/-- **The ghost state after thread `i`'s act**, with `rg` the rendezvous's ghost state. -/
noncomputable def AgMAct.st (ap : AgPlan Blk Loc Cell Info) (rg : RdvGhost Blk Loc Cell Info)
    (G : AgMG Blk Loc Cell Info) (i : Tid) (use : Option AgMUse) :
    AgMAct Loc Cell → AgMG Blk Loc Cell Info
  | .stay u' ws => match use with
    | some (.w γ) => match G.st γ with
      | some s => if ∃ π A, AgMWrites ap (rg.view i) γ π A then
          G.set γ { s with u := u', ws := AgGrp.wsAt s.ws i ws } else G
      | none => G
    | _ => G
  | .take => match use with
    | some (.take γ) => match G.st γ with
      | some s => G.set γ { s with split := true, taken := fun t => if t = i then true else s.taken t }
      | none => G
    | _ => G
  | .opn γ u₀ => match rg.protocol γ.1 with
    | some π => match ap.grp π γ.2 with
      | some A => G.opn γ π A u₀
      | none => G
    | none => G

namespace AgMG

variable {σ μ E C R : Type} {ap : AgPlan Blk Loc Cell Info} {G : AgMG Blk Loc Cell Info}
  {rg : RdvGhost Blk Loc Cell Info} {k : Cfg σ μ E C R}

/-! ## The rendezvous's slots and meetings, as the groups read them -/

/-- A view entry names the protocol and a slot held by the viewer. -/
theorem slot_of_view {u r t : Tid} {π : RdvProtocol Blk Loc Cell Info} {p : Nat}
    (h : rg.view u r t = some (π, p)) :
    rg.protocol r = some π ∧ ∃ sg, rg.slot r t = some sg ∧ sg.who t = u ∧ sg.pos = p := by
  unfold RdvGhost.view at h
  cases hp : rg.protocol r with
  | none => simp [hp] at h
  | some π' =>
    cases hs : rg.slot r t with
    | none => simp [hp, hs] at h
    | some sg =>
      simp only [hp, hs] at h
      split at h
      · rename_i hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, sg, rfl, hw, rfl⟩
      · cases h

/-- **A slot a running thread holds is idle**, held by it at the position its view says: a
waiting slot's member waits for a meeting (`MeetsOk.slot_waits`). -/
theorem slot_idle (hmo : MeetsOk rg k) {i : Tid} {th : Thr σ μ E C R} {c : C}
    (hth : k.get i = some th) (hst : th.status = .run c) {r m : Tid}
    {π : RdvProtocol Blk Loc Cell Info} {p : Nat} (hv : rg.view i r m = some (π, p)) :
    rg.protocol r = some π ∧ rg.slot r m = some (.idle i p) := by
  obtain ⟨hp, sg, hs, hwho, hpos⟩ := slot_of_view hv
  refine ⟨hp, ?_⟩
  cases sg with
  | idle u p' =>
    simp only [RSlot.who] at hwho; simp only [RSlot.pos] at hpos; rw [hs, hwho, hpos]
  | wait j' v' =>
    simp only [RSlot.who] at hwho
    obtain ⟨n', -, hw⟩ := hmo.slot_waits r m j' v' hs
    have hiw : th.status.rdvWait = none := by rw [hst]; rfl
    rw [hwho] at hw
    simp [Cfg.rdvWait, hth, hiw] at hw

/-- **A member that reached a later meeting has seen an earlier one it attends complete**: past it,
or quit having seen it complete (`MeetOk.passed`, `MeetOk.over`). -/
theorem fin_of_reached {π : RdvProtocol Blk Loc Cell Info} {o : Rdv} {sl : Tid → Option RSlot}
    {nm : Nat → Option Nat} {fin : Nat → Bool} {gat : Nat → Option Gather}
    (hm : MeetOk π o sl nm fin gat) {j₀ j : Nat} {t : Tid} (hlt : j₀ < j)
    (hj₀ : j₀ < π.meetings) (ht : t ∈ π.live j₀) (hr : RSlot.reached j (sl t)) :
    fin j₀ = true := by
  have htm := π.mem_of_live hj₀ ht
  cases hs : sl t with
  | none =>
    rcases hm.over t hs j₀ hj₀ htm with hf | ⟨hn, -⟩
    · exact hf
    · exact absurd ht hn
  | some sg =>
    rw [hs] at hr
    apply hm.passed t j₀ hj₀ htm
    rw [hs]
    cases sg with
    | idle h p => simp only [RSlot.reached] at hr; simp only [RSlot.past]; omega
    | wait j' v => simp only [RSlot.reached] at hr; simp only [RSlot.past]; omega

/-- **A group whose opening meeting completed is opened**, under its protocol and plan entry: its
opener reached the opening meeting (`MeetOk.finAll`, `Ok.closed`). -/
theorem Ok.st_of_fin (h : G.Ok ap rg k) {γ : Tid × Nat} {π : RdvProtocol Blk Loc Cell Info}
    {A : AgMeet Blk Loc Cell Info} {o : Rdv} (hp : rg.protocol γ.1 = some π)
    (hA : ap.grp π γ.2 = some A)
    (hm : MeetOk π o (rg.slot γ.1) (rg.num γ.1) (rg.fin γ.1) (rg.gat γ.1))
    (hf : rg.fin γ.1 A.openAt = true) : ∃ s, G.st γ = some s ∧ s.π = π ∧ s.A = A := by
  have hlt := ap.lt π γ.2 A hA
  cases hs : G.st γ with
  | none =>
    exact absurd (hm.finAll _ hf A.opener (π.mem_of_live (by omega) (ap.opener_live π γ.2 A hA)))
      (h.closed γ.1 π γ.2 A hp hA hs)
  | some s =>
    obtain ⟨hp', hA'⟩ := h.plan γ s hs
    have e1 : s.π = π := (Option.some.inj (hp.symm.trans hp')).symm
    rw [e1] at hA'
    exact ⟨s, rfl, e1, (Option.some.inj (hA.symm.trans hA')).symm⟩

/-! ## What the ghost state holds, its views and its agreement across a change of one group -/

/-- An opened group's view is what it shows the thread. -/
theorem view_of_some {γ : Tid × Nat} {s : AgMSt Blk Loc Cell Info} (hγ : G.st γ = some s)
    (t : Tid) : G.view t γ = s.tv t := by
  simp [view, hγ]

/-- A group not opened shows nothing. -/
theorem view_of_none {γ : Tid × Nat} (hγ : G.st γ = none) (t : Tid) :
    G.view t γ = AgMTv.none := by
  simp [view, hγ]

/-- Thread `t`'s view after group `γ` changed. -/
theorem view_set (γ : Tid × Nat) (s' : AgMSt Blk Loc Cell Info) (t : Tid) (δ : Tid × Nat) :
    (G.set γ s').view t δ = if δ = γ then s'.tv t else G.view t δ := by
  by_cases hδ : δ = γ
  · subst hδ; simp [view, set]
  · simp [view, set, hδ]

/-- Thread `t`'s view after group `γ` opened. -/
theorem view_opn (γ : Tid × Nat) (π : RdvProtocol Blk Loc Cell Info)
    (A : AgMeet Blk Loc Cell Info) (u₀ : Loc → Cell) (t : Tid) (δ : Tid × Nat) :
    (G.opn γ π A u₀).view t δ =
      if δ = γ then ⟨fun _ => False, false, decide (A.opener = t)⟩ else G.view t δ := by
  by_cases hδ : δ = γ
  · subst hδ; simp [view, opn, AgMSt.tv]
  · simp [view, opn, hδ]

/-- **An opened group's part**, out of what the ghost state holds. -/
theorem held_pick (h : G.Ok ap rg k) {γ : Tid × Nat} {s : AgMSt Blk Loc Cell Info}
    (hγ : G.st γ = some s) : G.held = (s.cells γ.2 ∗ G.rest γ) := by
  unfold held rest
  rw [sepAll_pick _ (h.listed _ _ hγ) h.nodup]
  simp only [part, hγ]

/-- After group `γ` changed, the ghost state holds its new part beside the rest. -/
theorem held_set (h : G.Ok ap rg k) {γ : Tid × Nat} {s s' : AgMSt Blk Loc Cell Info}
    (hγ : G.st γ = some s) : (G.set γ s').held = (s'.cells γ.2 ∗ G.rest γ) := by
  unfold held rest
  rw [show (G.set γ s').ids = G.ids from rfl, sepAll_pick _ (h.listed _ _ hγ) h.nodup]
  congr 1
  · simp [part, set]
  · refine sepAll_congr fun δ _ => ?_
    by_cases hδ : δ = γ
    · subst hδ; simp
    · simp [upd, hδ, part, set]

/-- After group `γ` opened, the ghost state holds its cells beside what it held. -/
theorem held_opn (h : G.Ok ap rg k) {γ : Tid × Nat} (hγ : G.st γ = none)
    (π : RdvProtocol Blk Loc Cell Info) (A : AgMeet Blk Loc Cell Info) (u₀ : Loc → Cell) :
    (G.opn γ π A u₀).held = (ownPt A.W (fun _ => Perm.full) u₀ ∗ G.held) := by
  have hn : γ ∉ G.ids := fun hm => by have := h.ids_some γ hm; rw [hγ] at this; cases this
  unfold held
  simp only [opn, sepAll]
  congr 1
  · simp [part, AgMSt.cells]
  · refine sepAll_congr fun δ hδ => ?_
    have : δ ≠ γ := fun e => hn (e ▸ hδ)
    simp [part, this]

/-- **A change of an opened group keeps the agreement**, when the group keeps its protocol and plan
entry and its new state meets the agreement's conditions on one group. -/
theorem Ok.set (h : G.Ok ap rg k) {γ : Tid × Nat} {s s' : AgMSt Blk Loc Cell Info}
    (hγ : G.st γ = some s) (hπ : s'.π = s.π) (hA : s'.A = s.A)
    (hag : ∀ t l, s'.ws t l → s'.A.W l ∧ s'.u l = s'.A.V l)
    (hfull : ∀ l, s'.A.W l →
      (∃ m ∈ s'.A.M, s'.A.Wm m l ∧ RSlot.reached γ.2 (rg.slot γ.1 m)) → s'.u l = s'.A.V l)
    (hsplit : s'.split = true → ∀ m ∈ s'.A.M, RSlot.reached γ.2 (rg.slot γ.1 m))
    (htk : ∀ t, s'.taken t = true → s'.split = true ∧ t ∈ s'.π.live γ.2)
    (habs : ∀ t, k.get t = none → (∀ l, ¬ s'.ws t l) ∧ s'.taken t = false ∧ s'.A.opener ≠ t) :
    (G.set γ s').Ok ap rg k := by
  refine ⟨h.nodup, fun δ s₁ hδ => ?_, fun δ hδ => ?_, fun δ s₁ hδ => ?_,
    fun r π j A hp hA' hn => ?_, fun δ s₁ t l hδ hw => ?_, fun δ s₁ hδ l hl hm => ?_,
    fun δ s₁ hδ hs => ?_, fun δ s₁ t hδ ht => ?_, fun t ht δ s₁ hδ => ?_⟩
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; exact h.listed _ _ hγ
    · exact h.listed _ _ hδ
  · change (if δ = γ then some s' else G.st δ).isSome = true
    split
    · rfl
    · exact h.ids_some δ hδ
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; rw [hπ, hA]; exact h.plan _ s hγ
    · exact h.plan _ _ hδ
  · change (if (r, j) = γ then some s' else G.st (r, j)) = none at hn
    split at hn
    · cases hn
    · exact h.closed r π j A hp hA' hn
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact hag t l hw
    · exact h.agreed _ _ t l hδ hw
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact hfull l hl hm
    · exact h.full _ _ hδ l hl hm
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact hsplit hs
    · exact h.splitAll _ _ hδ hs
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact htk t ht
    · exact h.taken _ _ t hδ ht
  · change (if δ = γ then some s' else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact habs t ht
    · exact h.absent t ht _ _ hδ

/-- **Opening a group not opened keeps the agreement**, under its rendezvous's protocol and plan
entry, when its cells hold the value once a member reached the closing meeting and its opener
exists. -/
theorem Ok.opn (h : G.Ok ap rg k) {γ : Tid × Nat} (hγ : G.st γ = none)
    {π : RdvProtocol Blk Loc Cell Info} {A : AgMeet Blk Loc Cell Info} {u₀ : Loc → Cell}
    (hp : rg.protocol γ.1 = some π) (hA : ap.grp π γ.2 = some A)
    (hfull : ∀ l, A.W l → (∃ m ∈ A.M, A.Wm m l ∧ RSlot.reached γ.2 (rg.slot γ.1 m)) → u₀ l = A.V l)
    (habs : ∀ t, k.get t = none → A.opener ≠ t) : (G.opn γ π A u₀).Ok ap rg k := by
  have hn : γ ∉ G.ids := fun hm => by have := h.ids_some γ hm; rw [hγ] at this; cases this
  refine ⟨List.nodup_cons.2 ⟨hn, h.nodup⟩, fun δ s₁ hδ => ?_, fun δ hδ => ?_,
    fun δ s₁ hδ => ?_, fun r π' j A' hp' hA' hn' => ?_, fun δ s₁ t l hδ hw => ?_,
    fun δ s₁ hδ l hl hm => ?_, fun δ s₁ hδ hs => ?_, fun δ s₁ t hδ ht => ?_,
    fun t ht δ s₁ hδ => ?_⟩
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h.listed _ _ hδ)
  · change (if δ = γ then some _ else G.st δ).isSome = true
    split
    · rfl
    · rename_i e
      rcases List.mem_cons.1 hδ with e' | hm
      · exact absurd e' e
      · exact h.ids_some δ hm
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact ⟨hp, hA⟩
    · exact h.plan _ _ hδ
  · change (if (r, j) = γ then some _ else G.st (r, j)) = none at hn'
    split at hn'
    · cases hn'
    · exact h.closed r π' j A' hp' hA' hn'
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · cases hδ; exact False.elim hw
    · exact h.agreed _ _ t l hδ hw
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · rename_i e; subst e; cases hδ; exact hfull l hl hm
    · exact h.full _ _ hδ l hl hm
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · cases hδ; cases hs
    · exact h.splitAll _ _ hδ hs
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · cases hδ; cases ht
    · exact h.taken _ _ t hδ ht
  · change (if δ = γ then some _ else G.st δ) = some s₁ at hδ
    split at hδ
    · cases hδ; exact ⟨fun _ hl => hl, rfl, habs t ht⟩
    · exact h.absent t ht _ _ hδ

/-! ## A step's act -/

/-- **A step's act on the groups**, for a running thread `i` of a configuration whose rendezvous
agree with their ghost state: what the ghost state holds gives what the step borrows beside a rest;
what the step gives back, beside the rest, is what the ghost state holds after the act, which
agrees with the rendezvous and the configuration; the thread's view follows the act, the others'
stay. -/
theorem act (h : G.Ok ap rg k) (hmo : MeetsOk rg k) {i : Tid} {th : Thr σ μ E C R} {c : C}
    (hth : k.get i = some th) (hst : th.status = .run c) (use : Option AgMUse) :
    ∃ (u : Option (Loc → Cell)) (Rst : MProp Blk Loc Cell Info),
      (∀ r, G.held r → (AgMV.lent ap (rg.view i) (G.view i) i use u ∗ Rst) r) ∧
      ∀ (e : AgMAct Loc Cell) (r : Res Blk Loc Cell Info),
        (AgMAct.back ap (rg.view i) (G.view i) i use u e ∗ Rst) r →
        (AgMAct.st ap rg G i use e).held r ∧ (AgMAct.st ap rg G i use e).Ok ap rg k ∧
        (AgMAct.st ap rg G i use e).view i = AgMAct.view ap (rg.view i) (G.view i) use e ∧
        ∀ j, j ≠ i → (AgMAct.st ap rg G i use e).view j = G.view j := by
  cases use with
  | none =>
    refine ⟨none, G.held, fun r hr => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, hr⟩,
      fun e r hr => ?_⟩
    cases e with
    | stay u' ws =>
      obtain ⟨a, b, hab, ha, hb⟩ := hr
      have ha' : a = Res.emp := ha
      subst ha'
      rw [Res.Join.emp_left_iff.1 hab]
      exact ⟨hb, h, rfl, fun _ _ => rfl⟩
    | take => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
    | opn γ u₀ =>
      obtain ⟨a, b, hab, ⟨π, A, p, hv, hA, hpA, hopf, hop, hpt⟩, hb⟩ := hr
      obtain ⟨hp, hsi⟩ := slot_idle hmo hth hst hv
      obtain ⟨o, -, hmk⟩ := hmo.object _ π hp
      have hγ : G.st γ = none := by
        cases hs : G.st γ with
        | none => rfl
        | some s =>
          exfalso
          obtain ⟨hp', hA'⟩ := h.plan γ s hs
          have e1 : s.π = π := (Option.some.inj (hp.symm.trans hp')).symm
          rw [e1, hA] at hA'
          have e2 : s.A = A := (Option.some.inj hA').symm
          rw [view_of_some hs] at hop
          simp [AgMSt.tv, e2, hopf] at hop
      have hst' : AgMAct.st ap rg G i none (.opn γ u₀) = G.opn γ π A u₀ := by
        simp only [AgMAct.st, hp, hA]
      rw [hst']
      refine ⟨?_, h.opn hγ hp hA (fun _ _ ⟨m, hm, _, hmr⟩ => ?_) (fun t ht e => ?_), ?_,
        fun j hji => ?_⟩
      · rw [held_opn h hγ]; exact ⟨a, b, hab, hpt, hb⟩
      · exfalso
        have hlt := ap.lt π γ.2 A hA
        have hf := fin_of_reached hmk hlt.1 (by omega) (ap.M_live π γ.2 A hA m hm).1 hmr
        have := hmk.finAll _ hf A.opener (π.mem_of_live (by omega) (ap.opener_live π γ.2 A hA))
        rw [hopf, hsi] at this
        simp only [RSlot.reached] at this
        omega
      · rw [hopf] at e; rw [← e, hth] at ht; cases ht
      · funext δ
        rw [view_opn]
        simp only [AgMAct.view]
        by_cases hδ : δ = γ
        · subst hδ; simp [view_of_none hγ, hopf, AgMTv.none]
        · simp [hδ]
      · funext δ
        rw [view_opn]
        by_cases hδ : δ = γ
        · subst hδ; simp [view_of_none hγ, hopf, AgMTv.none, Ne.symm hji]
        · simp [hδ]
  | some us =>
    cases us with
    | w γ =>
      by_cases hw : ∃ π A, AgMWrites ap (rg.view i) γ π A
      · obtain ⟨π, A, hwA⟩ := id hw
        obtain ⟨hA, ⟨m, p, hv, hmA, hlo, hhi⟩, hall⟩ := id hwA
        obtain ⟨hp, hsm⟩ := slot_idle hmo hth hst hv
        obtain ⟨o, -, hmk⟩ := hmo.object _ π hp
        have hlt := ap.lt π γ.2 A hA
        have hml := (ap.M_live π γ.2 A hA m hmA).1
        have hf : rg.fin γ.1 A.openAt = true :=
          hmk.passed m A.openAt (by omega) (π.mem_of_live (by omega) hml)
            (by rw [hsm]; exact hlo)
        obtain ⟨s, hs, hsπ, hsA⟩ := h.st_of_fin hp hA hmk hf
        have hsp : s.split = false := by
          cases e : s.split
          · rfl
          · have := h.splitAll γ s hs e m (by rw [hsA]; exact hmA)
            rw [hsm] at this; simp only [RSlot.reached] at this; omega
        have hc : ∀ (u' : Loc → Cell) (ws' : Tid → Loc → Prop),
            ({ s with u := u', ws := ws' } : AgMSt Blk Loc Cell Info).cells γ.2 =
              ownPt A.W (fun _ => Perm.full) u' := by
          intro u' ws'; simp [AgMSt.cells, hsp, hsA]
        refine ⟨some s.u, G.rest γ, fun r hr => ?_, fun e r hr => ?_⟩
        · have hcs : s.cells γ.2 = ownPt A.W (fun _ => Perm.full) s.u := hc s.u s.ws
          rw [held_pick h hs, hcs] at hr
          obtain ⟨a, b, hab, ha, hb⟩ := hr
          refine ⟨a, b, hab, Or.inl ⟨π, A, hwA, s.u, rfl, ha, fun l hl => ?_⟩, hb⟩
          rw [view_of_some hs] at hl
          have := h.agreed γ s i l hs hl
          rw [hsA] at this
          exact this.2
        · cases e with
          | stay u' ws =>
            obtain ⟨a, b, hab, ha, hb⟩ := hr
            rcases ha with ⟨π', A', hw', u₁, hu₁, hpt, hu, hws⟩ | ⟨hn, -⟩
            · obtain ⟨hA', ⟨m', p', hv', -, -, -⟩, -⟩ := hw'
              have e1 : π' = π := hall m' π' p' hv'
              rw [e1] at hA'
              have e2 : A' = A := Option.some.inj (hA'.symm.trans hA)
              rw [e2] at hpt hu hws
              cases hu₁
              have hst' : AgMAct.st ap rg G i (some (.w γ)) (.stay u' ws) =
                  G.set γ { s with u := u', ws := AgGrp.wsAt s.ws i ws } := by
                simp only [AgMAct.st, hs, hw, ite_true]
              rw [hst']
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [held_set h hs, hc]; exact ⟨a, b, hab, hpt, hb⟩
              · refine h.set hs rfl rfl (fun t l hwl => ?_) (fun l hW hm => ?_)
                  (fun hs' => h.splitAll γ s hs hs') (fun t ht => h.taken γ s t hs ht)
                  (fun t ht => ?_)
                · change (if t = i then ws else s.ws t) l at hwl
                  show s.A.W l ∧ u' l = s.A.V l
                  rw [hsA]
                  by_cases hti : t = i
                  · rw [ite_eq_left hti] at hwl; exact hws l hwl
                  · rw [ite_eq_right hti] at hwl
                    obtain ⟨hW, hV⟩ := h.agreed γ s t l hs hwl
                    rw [hsA] at hW hV
                    refine ⟨hW, ?_⟩
                    rcases hu l hW with e | e
                    · rw [e]; exact hV
                    · exact e
                · have h1 := h.full γ s hs l hW hm
                  change s.A.W l at hW
                  show u' l = s.A.V l
                  rw [hsA] at h1 hW ⊢
                  rcases hu l hW with e | e
                  · rw [e]; exact h1
                  · exact e
                · obtain ⟨h1, h2, h3⟩ := h.absent t ht γ s hs
                  have hti : t ≠ i := fun e => by rw [e, hth] at ht; cases ht
                  refine ⟨fun l hl => h1 l ?_, h2, h3⟩
                  change (if t = i then ws else s.ws t) l at hl
                  rwa [ite_eq_right hti] at hl
              · funext δ
                rw [view_set]
                simp only [AgMAct.view, hw, ite_true]
                by_cases hδ : δ = γ
                · subst hδ; simp [view_of_some hs, AgMSt.tv, AgGrp.wsAt]
                · simp [hδ]
              · intro j hji
                funext δ
                rw [view_set]
                by_cases hδ : δ = γ
                · subst hδ; simp [view_of_some hs, AgMSt.tv, AgGrp.wsAt, hji]
                · simp [hδ]
            · exact absurd hw hn
          | take => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
          | opn γ' u₀ => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
      · refine ⟨none, G.held,
          fun r hr => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, Or.inr ⟨hw, rfl⟩, hr⟩,
          fun e r hr => ?_⟩
        cases e with
        | stay u' ws =>
          obtain ⟨a, b, hab, ha, hb⟩ := hr
          rcases ha with ⟨π, A, hw', -⟩ | ⟨-, ha⟩
          · exact absurd ⟨π, A, hw'⟩ hw
          · have ha' : a = Res.emp := ha
            subst ha'
            rw [Res.Join.emp_left_iff.1 hab]
            have hst' : AgMAct.st ap rg G i (some (.w γ)) (.stay u' ws) = G := by
              cases hgs : G.st γ with
              | none => simp [AgMAct.st, hgs]
              | some s => simp [AgMAct.st, hgs, hw]
            rw [hst']
            refine ⟨hb, h, ?_, fun _ _ => rfl⟩
            simp [AgMAct.view, hw]
        | take => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
        | opn γ' u₀ => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
    | take γ =>
      by_cases ht : ∃ π A, AgMTakes ap (rg.view i) i γ π A ∧ (G.view i γ).taken = false
      · obtain ⟨π, A, hT, htk⟩ := id ht
        obtain ⟨hA, ⟨p, hv, hjp⟩, hil⟩ := id hT
        obtain ⟨hp, hsi⟩ := slot_idle hmo hth hst hv
        obtain ⟨o, -, hmk⟩ := hmo.object _ π hp
        have hlt := ap.lt π γ.2 A hA
        have hfj : rg.fin γ.1 γ.2 = true :=
          hmk.passed i γ.2 hlt.2 (π.mem_of_live hlt.2 hil) (by rw [hsi]; exact hjp)
        have hall : ∀ t ∈ A.M, RSlot.reached γ.2 (rg.slot γ.1 t) := fun t ht' =>
          hmk.finAll _ hfj t (π.mem_of_live hlt.2 (ap.M_live π γ.2 A hA t ht').2)
        obtain ⟨m₀, hm₀⟩ := List.exists_mem_of_ne_nil _ (ap.M_ne π γ.2 A hA)
        have hf0 : rg.fin γ.1 A.openAt = true :=
          fin_of_reached hmk hlt.1 (by omega) (ap.M_live π γ.2 A hA m₀ hm₀).1 (hall m₀ hm₀)
        obtain ⟨s, hs, hsπ, hsA⟩ := h.st_of_fin hp hA hmk hf0
        have hsti : s.taken i = false := by rw [view_of_some hs] at htk; exact htk
        have hfull : ∀ l, A.W l → s.u l = A.V l := by
          intro l hl
          obtain ⟨m, hm, hWm⟩ := ap.cover π γ.2 A hA l hl
          have := h.full γ s hs l (by rw [hsA]; exact hl) ⟨m, by rw [hsA]; exact hm,
            by rw [hsA]; exact hWm, hall m hm⟩
          rw [hsA] at this; exact this
        -- the shares left once `i` took its own
        have hc : ({ s with split := true, taken := fun t => if t = i then true else s.taken t } :
            AgMSt Blk Loc Cell Info).cells γ.2 = sepAll (π.live γ.2)
              (upd (fun t => if s.taken t then emp else A.out t) i emp) := by
          simp only [AgMSt.cells, ↓reduceIte]
          rw [hsπ, hsA]
          refine sepAll_congr fun t _ => ?_
          by_cases hti : t = i
          · subst hti; simp [upd]
          · simp [upd, hti]
        have hsep : ∀ a, s.cells γ.2 a →
            sepAll (π.live γ.2) (fun t => if s.taken t then emp else A.out t) a := by
          intro a ha
          cases hsp : s.split
          · simp only [AgMSt.cells, hsp, Bool.false_eq_true, ↓reduceIte] at ha
            rw [hsA] at ha
            obtain ⟨h1, h2, h3⟩ := ha
            have hV : ownPt A.W (fun _ => Perm.full) A.V a :=
              ⟨fun l hl => by rw [h1 l hl, hfull l hl], h2, h3⟩
            refine sepAll_mono (fun t _ r' hr' => ?_) a (ap.split π γ.2 A hA a hV)
            have htf : s.taken t = false := by
              cases e : s.taken t
              · rfl
              · rw [(h.taken γ s t hs e).1] at hsp; cases hsp
            simpa [htf] using hr'
          · simp only [AgMSt.cells, hsp, ↓reduceIte] at ha
            rw [hsπ, hsA] at ha
            exact ha
        refine ⟨none, sepAll (π.live γ.2) (upd (fun t => if s.taken t then emp else A.out t) i emp)
          ∗ G.rest γ, fun r hr => ?_, fun e r hr => ?_⟩
        · rw [held_pick h hs] at hr
          obtain ⟨a, b, hab, ha, hb⟩ := hr
          have ha' := hsep a ha
          rw [sepAll_pick _ hil (π.live_nodup hlt.2)] at ha'
          obtain ⟨a₁, a₂, h₁₂, ha₁, ha₂⟩ := ha'
          have ha₁' : A.out i a₁ := by simpa [hsti] using ha₁
          obtain ⟨c', hc₁, hc₂⟩ := Res.Join.assoc h₁₂ hab
          exact ⟨a₁, c', hc₂, Or.inl ⟨π, A, hT, htk, ha₁'⟩, a₂, b, hc₁, ha₂, hb⟩
        · cases e with
          | stay u' ws => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
          | take =>
            obtain ⟨a, b, hab, ⟨ha, -⟩, hb⟩ := hr
            have ha' : a = Res.emp := ha
            subst ha'
            rw [Res.Join.emp_left_iff.1 hab]
            have hst' : AgMAct.st ap rg G i (some (.take γ)) .take = G.set γ
                { s with split := true, taken := fun t => if t = i then true else s.taken t } := by
              simp only [AgMAct.st, hs]
            rw [hst']
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [held_set h hs, hc]; exact hb
            · refine h.set hs rfl rfl (fun t l hw => h.agreed γ s t l hs hw)
                (fun l hl hm => h.full γ s hs l hl hm)
                (fun _ m hm => hall m (by rw [← hsA]; exact hm))
                (fun t htt => ?_) (fun t htt => ?_)
              · change (if t = i then true else s.taken t) = true at htt
                refine ⟨rfl, ?_⟩
                show t ∈ s.π.live γ.2
                by_cases hti : t = i
                · rw [hti, hsπ]; exact hil
                · rw [ite_eq_right hti] at htt; exact (h.taken γ s t hs htt).2
              · obtain ⟨h1, h2, h3⟩ := h.absent t htt γ s hs
                have hti : t ≠ i := fun e => by rw [e, hth] at htt; cases htt
                refine ⟨h1, ?_, h3⟩
                change (if t = i then true else s.taken t) = false
                rw [ite_eq_right hti]; exact h2
            · funext δ
              rw [view_set]
              simp only [AgMAct.view]
              by_cases hδ : δ = γ
              · subst hδ; simp [view_of_some hs, AgMSt.tv]
              · simp [hδ]
            · intro j hji
              funext δ
              rw [view_set]
              by_cases hδ : δ = γ
              · subst hδ; simp [view_of_some hs, AgMSt.tv, hji]
              · simp [hδ]
          | opn γ' u₀ => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
      · refine ⟨none, G.held,
          fun r hr => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, Or.inr ⟨ht, rfl⟩, hr⟩,
          fun e r hr => ?_⟩
        cases e with
        | stay u' ws => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim
        | take =>
          obtain ⟨a, b, -, ⟨-, π, A, hT, htk⟩, -⟩ := hr
          exact absurd ⟨π, A, hT, htk⟩ ht
        | opn γ' u₀ => obtain ⟨a, b, -, ha, -⟩ := hr; exact (ha : False).elim

end AgMG

end FVM.Concurrency
