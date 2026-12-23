import FVM.Libraries.Memory.Binding.LogicRaceK
import FVM.Libraries.Memory.Binding.LogicRaceSync

/-!
# Race freedom at a ghost component that holds resources: the holders

At a ghost component that holds resources (`PGhost.Hold`: a barrier's phases, a rendezvous's
rounds), a resource moves between threads through the component: a member hands it in when it
arrives, another takes it out when it leaves. Race freedom then needs to know which accesses the
holder of a resource has seen. The component's held resource is split into **holders**
(`HoldSplit`: a barrier's slots, a rendezvous's slots), each tagged with the phase or round whose
synchronising arrivals it waits on (`Ph`); a phase **knows** an access when a synchronising
arrival at it happens after the access (`PhaseKnows`), and a thread that leaves the phase then
knows it too (`knowsS_of_leave`). The component's moves move resources only in four ways
(`Flow`): none, a hand-in by the moving thread to holders of one phase, a take-out from them, or a
regrouping of the holders of some phases among themselves, phase by phase (a move that completes
several meetings at once), the moving thread's part kept.
Provisional: no released language uses it yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

* `AboutAtS`, `KnowsS`: `AboutAt`, `Knows` (`FVM.Libraries.Memory.Binding.LogicRace`) with the
  synchronisation events (`PoolEv.isOrd`) and the order with barriers and rendezvous (`RunHBS`).
* `Ph`, `PoolEv.SyncOf`, `PoolEv.LeaveOf`, `PhaseKnows`, `knowsS_of_leave`.
* `Flow`, `HoldSplit`: what a component provides, for the moves it allows (`HoldSplit.Adm`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory MemModel MProp

section Know

variable {E Loc V Md : Type} [ModeClass Md]

/-- Position `q` is about thread `j`, synchronisation events included: one of `j`'s core or
synchronisation events (`PoolEv.isOrd`), or a join of `j`. -/
def AboutAtS (Lf : List (Ev E (Access Loc V Md))) (q : Nat) (j : Tid) : Prop :=
  (∃ e, Lf[q]? = some (j, e) ∧ e.isOrd = true) ∨ ∃ y, Lf[q]? = some (y, .join j)

/-- **Thread `j` knows position `a` from `n` on**, with barriers and rendezvous: `a` happens before
(`RunHBS`) every position from `n` on that is about `j`. -/
def KnowsS (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (j : Tid) (a : Nat) : Prop :=
  ∀ q, n ≤ q → AboutAtS Lf q j → RunHBS Lf a q

theorem KnowsS.mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {j : Tid} {a : Nat}
    (h : KnowsS Lf n j a) (hn : n ≤ n') : KnowsS Lf n' j a :=
  fun q hq hab => h q (Nat.le_trans hn hq) hab

/-- **A barrier's phase or a rendezvous's round**: what a holder waits on. -/
inductive Ph where
  /-- phase `m` of barrier `β` -/
  | bar (β : Tid) (m : Nat)
  /-- round `m` of rendezvous `r` -/
  | rdv (r : Tid) (m : Nat)
  deriving DecidableEq

/-- **The event synchronises at the phase or round**: a synchronising arrival at the phase, a
synchronising meeting of the round. A synchronising drop is not one: it orders the leaves of the
first phase it counts in, which may come after the phase it is logged at (`RunStepS.drop`), and the
hold logic's drops hand in nothing.

**The hold logic thus uses no drop's order**, even where the graph's drop edge is to the phase the
drop is logged at (a barrier whose arrivals name no count, `Bar.CountFree`). This is a
coarser sound form, needed because a drop orders a later phase and a leave carrying `none` has no
edge from it. A language that needs a drop's order there would add a drop witness that reads the
leaves' `d`. -/
def _root_.FVM.Concurrency.PoolEv.SyncOf {M : Type} (pe : PoolEv E M) : Ph → Prop
  | .bar β m => ∃ nd, pe = .arrive β m .sync nd
  | .rdv r m => pe = .rdv r (.meet m .sync)

/-- **The event leaves the phase or round**: a leave of the phase or a test that found it completed
(which lets its thread out of the phase as a leave does), a gathering of the round. -/
def _root_.FVM.Concurrency.PoolEv.LeaveOf {M : Type} (pe : PoolEv E M) : Ph → Prop
  | .bar β m => (∃ d, pe = .leave β m d) ∨ ∃ n d, pe = .test β n (some m) d
  | .rdv r m => pe = .rdv r (.gathered m)

/-- **Phase or round `ph` knows position `a` from `n` on**: a synchronising arrival at it before
`n` happens after `a`, so every leave of it does. -/
def PhaseKnows (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (ph : Ph) (a : Nat) : Prop :=
  ∃ q x pe, q < n ∧ Lf[q]? = some (x, pe) ∧ pe.SyncOf ph ∧ RunHBS Lf a q

theorem PhaseKnows.mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {ph : Ph} {a : Nat}
    (h : PhaseKnows Lf n ph a) (hn : n ≤ n') : PhaseKnows Lf n' ph a :=
  let ⟨q, x, pe, hq, h1, h2, h3⟩ := h
  ⟨q, x, pe, Nat.lt_of_lt_of_le hq hn, h1, h2, h3⟩

/-- **A synchronising arrival is an event the order relates.** -/
theorem PoolEv.isOrd_of_syncOf {M : Type} {pe : PoolEv E M} {ph : Ph} (h : pe.SyncOf ph) :
    pe.isOrd = true := by
  cases ph with
  | bar β m => obtain ⟨nd, rfl⟩ := h; rfl
  | rdv r m => subst h; rfl

/-- **A leave is an event the order relates.** -/
theorem PoolEv.isOrd_of_leaveOf {M : Type} {pe : PoolEv E M} {ph : Ph} (h : pe.LeaveOf ph) :
    pe.isOrd = true := by
  cases ph with
  | bar β m => rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | rdv r m => subst h; rfl

/-- **A synchronising arrival before a leave of its phase or round orders them.** -/
theorem runStepS_of_sync_leave {Lf : List (Ev E (Access Loc V Md))} {q q' : Nat} {x y : Tid}
    {pe pe' : PoolEv E (Access Loc V Md)} {ph : Ph} (hqq : q < q') (h : Lf[q]? = some (x, pe))
    (hs : pe.SyncOf ph) (h' : Lf[q']? = some (y, pe')) (hl : pe'.LeaveOf ph) :
    RunStepS Lf q q' := by
  cases ph with
  | bar β m =>
    obtain ⟨nd, rfl⟩ := hs
    rcases (hl : (∃ d, pe' = .leave β m d) ∨ ∃ n d, pe' = .test β n (some m) d) with
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact .bar hqq h h'
    · exact .barTest hqq h h'
  | rdv r m =>
    have hs' : pe = .rdv r (.meet m .sync) := hs
    have hl' : pe' = .rdv r (.gathered m) := hl
    subst hs' hl'
    exact .rdv hqq h h'

/-- **A thread that leaves a phase or round that knows `a` knows `a` from then on**: the knowing
arrival precedes the leave (`RunStepS.bar`, `barTest`, `rdv`), which precedes the thread's later
core and synchronisation events and its joins (`RunStepS.sb`, `join`). -/
theorem knowsS_of_leave {Lf : List (Ev E (Access Loc V Md))} {n q : Nat} {ph : Ph} {a : Nat}
    {j : Tid} {pe : PoolEv E (Access Loc V Md)} (hk : PhaseKnows Lf n ph a) (hq : n ≤ q)
    (hlq : Lf[q]? = some (j, pe)) (hl : pe.LeaveOf ph) : KnowsS Lf (q + 1) j a := by
  obtain ⟨q₀, x, pe₀, hq₀, h₀, hs, hab⟩ := hk
  have hlv : RunHBS Lf a q :=
    .tail hab (runStepS_of_sync_leave (Nat.lt_of_lt_of_le hq₀ hq) h₀ hs hlq hl)
  intro q' hq' hab'
  rcases hab' with ⟨e, he, hord⟩ | ⟨y, hy⟩
  · exact .tail hlv (.sb (by omega) hlq he (PoolEv.isOrd_of_leaveOf hl) hord)
  · exact .tail hlv (.join (by omega) hlq (PoolEv.isOrd_of_leaveOf hl) hy)

/-- **A thread that knows `a` orders its own later synchronising arrival after `a`.** -/
theorem KnowsS.runHBS {Lf : List (Ev E (Access Loc V Md))} {n q : Nat} {j : Tid} {a : Nat}
    {pe : PoolEv E (Access Loc V Md)} (hk : KnowsS Lf n j a) (hq : n ≤ q)
    (h : Lf[q]? = some (j, pe)) (hord : pe.isOrd = true) : RunHBS Lf a q :=
  hk q hq (.inl ⟨pe, h, hord⟩)

end Know

section Split

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type}

/-- **How a component's move moves resources** between the moving thread `i` (its part `ri`
before, `ri'` after) and the holders (pieces `κ` before, `κ'` after, tags `tg`, `tg'`), the move
logging `l`:
* `keep`: the thread's part stays, and every holder keeps its piece and tag, or holds nothing
  before and after;
* `give`: the thread hands `d` in to the holders `T` of one phase or round `ph`, which the move's
  event of `i` synchronises at unless `d` is empty;
* `take`: the thread takes `d` out of the holders `T` of `ph`, which the move's event of `i` leaves
  unless `d` is empty;
* `regroup`: the thread's part stays, and the holders of each block `B.2` of `Bs` re-split what
  they hold among themselves, each holding nothing or tagged with the block's phase or round `B.1`
  before and after, each block's total kept.
Holders outside `T` (outside every block, for `regroup`) keep their piece and tag, or hold nothing
before and after. -/
inductive Flow {Hx : Type} (tg tg' : Hx → Option Ph) (κ κ' : Hx → Res Blk Loc Cell Info)
    (ri ri' : Res Blk Loc Cell Info) (i : Tid) (l : List (Ev E M)) : Prop where
  /-- nothing moves -/
  | keep : ri' = ri →
      (∀ hx, (κ' hx = κ hx ∧ tg' hx = tg hx) ∨ (κ hx = Res.emp ∧ κ' hx = Res.emp)) →
      Flow tg tg' κ κ' ri ri' i l
  /-- the thread hands `d` in to the holders `T` of `ph` -/
  | give (ph : Ph) (T : List Hx) (d S S' : Res Blk Loc Cell Info) : T.Nodup →
      Res.Join ri' d ri → JoinAll κ T S → JoinAll κ' T S' → Res.Join S d S' →
      (∀ hx, hx ∉ T →
        (κ' hx = κ hx ∧ tg' hx = tg hx) ∨ (κ hx = Res.emp ∧ κ' hx = Res.emp)) →
      (∀ hx ∈ T, κ hx = Res.emp ∨ tg hx = some ph) →
      (∀ hx ∈ T, κ' hx = Res.emp ∨ tg' hx = some ph) →
      (d = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.SyncOf ph) →
      Flow tg tg' κ κ' ri ri' i l
  /-- the thread takes `d` out of the holders `T` of `ph` -/
  | take (ph : Ph) (T : List Hx) (d S S' : Res Blk Loc Cell Info) : T.Nodup →
      Res.Join ri d ri' → JoinAll κ T S → JoinAll κ' T S' → Res.Join S' d S →
      (∀ hx, hx ∉ T →
        (κ' hx = κ hx ∧ tg' hx = tg hx) ∨ (κ hx = Res.emp ∧ κ' hx = Res.emp)) →
      (∀ hx ∈ T, κ hx = Res.emp ∨ tg hx = some ph) →
      (∀ hx ∈ T, κ' hx = Res.emp ∨ tg' hx = some ph) →
      (d = Res.emp ∨ ∃ pe, (i, pe) ∈ l ∧ pe.LeaveOf ph) →
      Flow tg tg' κ κ' ri ri' i l
  /-- the thread's part kept, and the holders of each block `B.2` re-split within it, all holding
  nothing or tagged with the block's phase `B.1` before and after, each block's total kept -/
  | regroup (Bs : List (Ph × List Hx)) : ri' = ri → (Bs.flatMap Prod.snd).Nodup →
      (∀ B ∈ Bs, ∃ S, JoinAll κ B.2 S ∧ JoinAll κ' B.2 S) →
      (∀ hx, hx ∉ Bs.flatMap Prod.snd →
        (κ' hx = κ hx ∧ tg' hx = tg hx) ∨ (κ hx = Res.emp ∧ κ' hx = Res.emp)) →
      (∀ B ∈ Bs, ∀ hx ∈ B.2, κ hx = Res.emp ∨ tg hx = some B.1) →
      (∀ B ∈ Bs, ∀ hx ∈ B.2, κ' hx = Res.emp ∨ tg' hx = some B.1) →
      Flow tg tg' κ κ' ri ri' i l

/-- **The holders of a component**: names `Hx`, the live ones `ids`, each one's tag, and when
pieces agree with the ghost state (`Ok`); the held resource splits into pieces over the live
holders, an untagged holder holds nothing, a holder that is not live holds nothing, a holder that
leaves or arrives holds nothing then,
moves that are not the component's keep the holders, and the component's moves of the requests it
admits (`Adm`) move resources as `Flow` says. -/
structure HoldSplit (K : PGhost X σ μ E C R Blk Loc Cell Info) where
  /-- holder names -/
  Hx : Type
  /-- names are compared -/
  [dec : DecidableEq Hx]
  /-- the live holders -/
  ids : K.St → Cfg σ μ E C R → List Hx
  /-- each holder's phase or round, `none` when it holds nothing -/
  tag : K.St → Cfg σ μ E C R → Hx → Option Ph
  /-- pieces that agree with the ghost state and the configuration -/
  Ok : K.St → Cfg σ μ E C R → (Hx → Res Blk Loc Cell Info) → Prop
  /-- the requests whose answers the holders account for -/
  Adm : BarReq C → Prop
  /-- the live holders are distinct -/
  nodup : ∀ g k, (ids g k).Nodup
  /-- the held resource splits into pieces over the live holders -/
  split : ∀ g k h, K.Ok g k → K.Hold g k h → ∃ κ, Ok g k κ ∧ JoinAll κ (ids g k) h
  /-- an untagged live holder holds nothing -/
  emp_of_none : ∀ g k κ hx, Ok g k κ → hx ∈ ids g k → tag g k hx = none →
    κ hx = Res.emp
  /-- a holder that is not live holds nothing -/
  emp_out : ∀ g k κ hx, Ok g k κ → hx ∉ ids g k → κ hx = Res.emp
  /-- a configuration with the same barriers keeps the holders -/
  keep_cfg : ∀ g k k' κ, Ok g k κ → k'.bars = k.bars →
    Ok g k' κ ∧ ids g k' = ids g k ∧ tag g k' = tag g k
  /-- a spawn keeps the holders -/
  keep_spawn : ∀ g k i n x q κ, Ok g k κ →
    Ok (K.spawn g i n x q) k κ ∧ ids (K.spawn g i n x q) k = ids g k ∧
      tag (K.spawn g i n x q) k = tag g k
  /-- a join keeps the holders -/
  keep_join : ∀ g k i t κ, Ok g k κ →
    Ok (K.join g i t) k κ ∧ ids (K.join g i t) k = ids g k ∧ tag (K.join g i t) k = tag g k
  /-- a detach keeps the holders -/
  keep_detach : ∀ g k i t κ, Ok g k κ →
    Ok (K.detach g i t) k κ ∧ ids (K.detach g i t) k = ids g k ∧
      tag (K.detach g i t) k = tag g k
  /-- **the component's moves**: an admitted request's answer, from the named invariant with
  pieces over the live holders, reaches one with pieces over the new live holders, the others'
  parts kept, a holder live before or after only on one side holding nothing, and resources moved
  as `Flow` says -/
  move : ∀ (p : Prog σ μ ε E C R M) (sp : PSpec p X K) (po : POrc) (g : K.St)
    (k k' : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C) (l : List (Ev E M))
    (rS c h : Res Blk Loc Cell Info) (ρ : Tid → Res Blk Loc Cell Info)
    (κ : Hx → Res Blk Loc Cell Info),
    PInvXK sp po g k rS c h ρ → Ok g k κ → JoinAll κ (ids g k) h → Adm r →
    k.get i = some th → th.status = .blocked (.bar r) →
    k.barMove (ε := ε) i th r = some (.ret l (.ok (), k')) →
    ∃ (g' : K.St) (h' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info)
      (κ' : Hx → Res Blk Loc Cell Info),
      PInvXK sp po g' k' rS c h' ρ' ∧ Ok g' k' κ' ∧ JoinAll κ' (ids g' k') h' ∧
      (∀ j, j ≠ i → ρ' j = ρ j) ∧
      (∀ hx, hx ∈ ids g k → hx ∉ ids g' k' → κ hx = Res.emp) ∧
      (∀ hx, hx ∈ ids g' k' → hx ∉ ids g k → κ' hx = Res.emp) ∧
      Flow (tag g k) (tag g' k') κ κ' (ρ i) (ρ' i) i l

end Split

end FVM.Memory.Binding
