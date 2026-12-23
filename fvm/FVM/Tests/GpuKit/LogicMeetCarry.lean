import FVM.Tests.GpuKit.LogicSync
import FVM.Tests.Concurrency.PoolLogic.MeetCarry

/-!
# Tests of `FVM.Libraries.GpuKit.LogicSync`: an election carries a barrier at the launch rule

The election of the pool logic's test (`PoolLogic.MeetCarry`) in a launch: a meeting elects a
leader and carries it the entries of a barrier, which the leader completes and frees. The launch
(`toy v`, for inputs `v`) declares no barrier and one rendezvous, strict and without exit order,
which the host creates as its child `0`; it spawns two threads, its children `1` and `2`
(`Launch.tid`, the members `A` and `B` of `LogicSync`'s first launch), and joins them.

A launch's barriers have no completion rights (`SyncLaunchSpec.proto_rights`), so the barrier is
the thread `A`'s own: `A` creates it (its child `0`, `bA`) with the protocol of the pool logic's
test (`MeetCarry.bp`: one member, one phase of level `1`, one completion right), then meets with
`B`, handing in both entries; `B` knows the barrier by its id, `A`'s first creation. The meeting
carries as in the pool logic's test (`mIn`, `mOut`, `mSplit`, at members `A`, `B` and barrier
`bA`), which the launch rule passes through (`syncLaunchSpec`'s `meetIn`, `meetOut`,
`meet_split`). The leader, the member with the larger input (`A` on a tie), spends the right,
arrives, leaves, frees the barrier and finishes with `some 1`; the other finishes with `some 0`.

The language's part is the thread specification (`tspec v`, a `SyncSpec` of the thread program
alone); the launch rule (`syncLaunchSpec`, from `tl v`) gives, under every interleaving: no barrier
or rendezvous fault (`toy_no_bar_fault`), and each thread's result, `1` for the leader and `0` for
the other (`toy_result`). The launch is also run under three schedules (`launchOuts`).
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicMeetCarry

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 Solo levelOk_of_solo solo_set
  idle_of_solo)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BNone SV)
open FVM.Tests.GpuKit.LogicSync (tA tB tA_ne_tB vOf gath rp start_solo launchOuts v₀)
open FVM.Tests.Concurrency.PoolLogic.MeetCarry (lead bp bp_rIdx WA W0 wB wB_self wB_ne wB_inv
  w0_inv wB_mcarried add_wa without_self_none union_bnone wa_spend w0_arrive w0_levelOk w0_holdsAll
  w0_clear_idle mIn mOut mSplit gatherAll_AB)

/-! ## The launch -/

/-- The barrier `A` creates: its child `0`. -/
abbrev bA : Tid := tA.child 0

/-- **The leader of the meeting** is the member with the larger input, `A` on a tie. -/
theorem lead_gath (v : Nat → Nat) : lead (gath v) = if v 0 < v 1 then tB else tA := by
  show (if [vOf v tA].headD 0 < [vOf v tB].headD 0 then tB else tA) = _
  simp [vOf, tA_ne_tB.symm]

/-- A thread's controls: `A` creates the barrier, then meets at `r` bringing `y` (`mk r y`); a
member meets at `r` bringing `y`, barrier `b` being the one the meeting carries (`w b r y`); the
leader spends the right of `b` (`cpl b`), arrives at `b` (`arr b`), frees `b` (`fr b`); a thread
ends with `y` (`fin y`). -/
inductive TC where
  /-- create the barrier, then meet at `r` bringing `y` -/
  | mk (r : Tid) (y : Nat)
  /-- meet at `r` bringing `y`, for barrier `b` -/
  | w (b r : Tid) (y : Nat)
  /-- spend the completion right of `b` -/
  | cpl (b : Tid)
  /-- arrive at `b` and wait for its phase -/
  | arr (b : Tid)
  /-- free `b` -/
  | fr (b : Tid)
  /-- end with `y` -/
  | fin (y : Nat)

/-- **What a step of thread `i` ends in**: `A` creates a barrier of one member, not strict; a
member meets with member list `[A, B]`, bringing its input, and resumes as the leader if the gather
elects it, else ends with `0`; the leader makes a completion at the barrier (lowering its pending
count by 1, without waiting), arrives (raising it by 1, waiting for the phase), frees the barrier
and ends with `1`; a thread ends with `some` of its value. -/
def nxOf : Tid → TC → Next TM TM TC (Option Nat)
  | _, .mk r y => .block (.bar (.new 1 false (fun b => .w b r y) true))
  | i, .w b r y => .block (.bar (.rdv (.meet r [] [tA, tB] [y] .sync
      fun g => if lead g = i then .cpl b else .fin 0)))
  | _, .cpl b => .block (.bar (.arrive b [] (.arr b)
      { kd := .sync, tx := -1, wait := false, arrives := false }))
  | _, .arr b => .block (.bar (.arrive b [] (.fr b) { kd := .sync, tx := 1 }))
  | _, .fr b => .block (.bar (.free b (.fin 1)))
  | _, .fin y => .done (some y)

/-- The thread program: pure steps. -/
def tprog : Prog TM TM TErr Nat TC (Option Nat) Unit :=
  { L := L, step := fun i c => pure (nxOf i c), kind := TErr.kind }

/-- **The launch**, for inputs `v`: no barrier, one rendezvous (strict, no exit order), two
threads; thread `0` (`A`) creates the barrier and meets with `v 0`, thread `1` (`B`) meets with
`v 1`, for barrier `bA`; the status `none`. -/
def toy (v : Nat → Nat) : Launch TM TM TErr Nat TC (Option Nat) Unit where
  plan := []
  threads := 2
  tp := tprog
  init i ids := if i = 0 then .mk (ids.getD 0 .root) (v 0) else .w bA (ids.getD 0 .root) (v 1)
  st _ _ := mem₀
  ok := none
  check := none
  rdvs := [{ strict := true, exitOrd := false }]

-- The threads' ids are the host's children after the rendezvous.
example (v : Nat → Nat) : (toy v).tid 0 = tA ∧ (toy v).tid 1 = tB := ⟨rfl, rfl⟩

/-! ## The threads' specification -/

/-- What thread `i` knows at a control, with view `V`. `A` before its creation: it brings `v 0`,
holds its rendezvous slot alone, no barrier entry, at count `0`. A member before the meeting: it is
`A` or `B`, brings its input, holds its rendezvous slot alone and the entries of `bA` it meets with
(`wB`). The leader, from the completion to the free: it is elected, holds the entries of `bA` as
each step leaves them, and its rendezvous slot has no meeting ahead. At the end: its value is `1`
for the leader and `0` for the other, and no entry or slot of either kind has work ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : SV) : TC → Prop
  | .mk r y => i = tA ∧ y = v 0 ∧ Solo (rp v) V.2.2.1 r tA 0 ∧ BNone V.2.1 ∧ V.2.2.2 = 0
  | .w b r y => (i = tA ∨ i = tB) ∧ y = vOf v i ∧ Solo (rp v) V.2.2.1 r i 0 ∧ b = bA ∧
      V.2.1 = wB tA bA i
  | .cpl b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = bA ∧ V.2.1 = WA bA ∧ V.2.2.1.Idle
  | .arr b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = bA ∧ V.2.1 = W0 bA 0 ∧ V.2.2.1.Idle
  | .fr b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = bA ∧ V.2.1 = W0 bA 1 ∧ V.2.2.1.Idle
  | .fin y => (i = tA ∨ i = tB) ∧ y = (if lead (gath v) = i then 1 else 0) ∧ V.2.1.Idle ∧
      V.2.2.1.Idle

/-- A member waits for the meeting, its rendezvous slot moved past it and its barrier entries
handed in, to resume as the leader if elected, else at its end; the leader waits for the barrier's
phase, its slot moved past it, to resume at the free. -/
def WtP (v : Nat → Nat) (i : Tid) (V : SV) : Wait TM TC (Option Nat) → Prop
  | .bar (.rdv (.gathered r _ _ f)) => (i = tA ∨ i = tB) ∧ Solo (rp v) V.2.2.1 r i 1 ∧
      BNone V.2.1 ∧ ∀ g, f g = (if lead g = i then .cpl bA else .fin 0)
  | .bar (.phase b n c) => c = .fr b ∧ b = bA ∧ n = 0 ∧ V.2.1 = W0 bA 1 ∧ V.2.2.1.Idle ∧
      lead (gath v) = i ∧ (i = tA ∨ i = tB)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (c : TC) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- A thread's result, when it is `some n`, is `1` for the leader and `0` for the other. -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (r : Option Nat) : SA :=
  fun _ _ _ => pf (∀ n, r = some n → n = if lead (gath v) = i then 1 else 0)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (w : Wait TM TC (Option Nat)) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- The postcondition of a step: `syncNextAssn` at the default barrier carry and the meetings'
carry `mIn` at members `A`, `B` and barrier `bA`. -/
abbrev NB (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) : Next TM TM TC (Option Nat) → SA :=
  syncNextAssn (Iv v) (Po v) (Wt' v) (fun _ _ _ W => W = BarView.empty) (mIn tA tB bA) L i x V

/-- **Every step ends as its assertion says**: `A`'s creation (at the id its count names, its child
`0`), the meeting (`A` handing in both entries, the level rule across kinds: the entries held are
of a higher level), the completion, the arrival (the phase rule, and no meeting ahead), the free
(every entry held), the end. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : TC) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    NB v i x V (nxOf i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | mk r y =>
    obtain ⟨P, BV, RV, kd⟩ := V
    obtain ⟨rfl, hy, hS, hB, hc⟩ := hp
    change kd = 0 at hc
    change BNone BV at hB
    subst hc
    exact ⟨trivial, fun _ => ⟨bp, rfl, rfl, ⟨Or.inl rfl, by rw [hy]; simp [vOf], hS, rfl,
      by rw [add_wa hB]; exact (wB_self _ _).symm⟩, ha⟩⟩
  | w b r y =>
    obtain ⟨hi, hy, hS, rfl, hV⟩ := hp
    refine ⟨trivial, ?_, V.2.1, fun _ _ _ h => h, by rw [hV]; exact wB_mcarried _ _ i, ?_,
      rp v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨hi, solo_set _ hS 1, without_self_none _, fun _ => rfl⟩, ha⟩⟩
    · -- the level rule across kinds: the barrier entries held are of a higher level
      intro π p j hp' _ _ _ _ b' s' π' n' hb' _
      rw [hS.1] at hp'
      cases hp'
      rw [hV] at hb'
      obtain ⟨rfl, -⟩ := wB_inv hb'
      exact Nat.zero_lt_one
    · -- what `A` hands in is what `mIn` asks, at a meeting both members attend
      intro π p j hp' _ _ _ _
      rw [hS.1] at hp'
      cases hp'
      refine ⟨?_, fun _ => rfl⟩
      show V.2.1 = if i = tA ∧ [tA, tB] = [tA, tB] then WA bA else BarView.empty
      rw [hV]
      simp [wB]
    · rcases hi with h | h <;> simp [h, rp]
  | cpl b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    refine ⟨trivial, ?_, rfl, 0, bp, 0, by rw [hV, bp_rIdx]; simp [WA], Nat.one_pos, rfl,
      (fun _ h => by cases h), Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      ⟨⟨hi, hl, rfl, by rw [hV]; exact wa_spend _, hR⟩, ha⟩⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | arr b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    refine ⟨trivial, ?_, rfl, 0, bp, 0, by rw [hV]; simp [W0], Nat.one_pos, Nat.one_pos,
      fun _ => rfl, by rw [hV]; exact w0_levelOk _ _ _, rfl, rfl,
      BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl, BarView.empty, BarView.empty_sub _,
      BarView.empty_carried _, rfl, Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      ⟨⟨rfl, rfl, rfl, by rw [hV, BarView.without_empty]; exact w0_arrive _, hR, hl, hi⟩, ha⟩⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | fr b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    exact ⟨trivial, ⟨bp, by rw [hV]; exact w0_holdsAll _⟩,
      ⟨hi, (ite_eq_left hl).symm, by rw [hV]; exact w0_clear_idle _, hR⟩, ha⟩
  | fin y =>
    obtain ⟨_, hy, h1, h2⟩ := hp
    exact ⟨⟨h1, h2⟩, fun _ hn => by cases hn; exact hy, ha⟩

/-- **The thread specification**, by its parts: the meetings carry as `mIn`, `mOut` and `mSplit`
say at members `A`, `B` and barrier `bA`; the step triples (`nx_ok`), stable assertions, the
barrier's leave (the leader resumes at its free) and the meeting's (the leader takes both entries
and resumes at its completion, the other at its end). -/
def tspec (v : Nat → Nat) : SyncSpec tprog Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  meetIn := mIn tA tB bA
  meetOut := mOut tA tB bA
  meet_split := mSplit tA_ne_tB bA
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := NB v i x V) (nxOf i c)).conseq (nx_ok v i x V c)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave i x V b n c sl π o s h a hv _ G hG _ ha := by
    -- the barrier's leave: the phase is over, the leader resumes at its free
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨rfl, rfl, rfl, hV, hR, hl, hi⟩, he⟩, hp⟩ := ha
    rw [hV] at hv
    obtain ⟨rfl, -, -, -⟩ := w0_inv hv
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    exact ⟨⟨hi, hl, rfl, hV, hR⟩, hp⟩
  gathered i x V r n val f π j g o s h a hv _ Ws G hG _ ha := by
    -- the meeting's leave: the leader takes both entries and resumes at the completion, the
    -- other takes nothing and resumes at its end
    obtain ⟨a₁, a₂, hj, ⟨⟨hi, hS, hN, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    obtain ⟨rfl, hj1⟩ := Prod.mk.inj (Option.some.inj hv)
    obtain rfl : j = 0 := by omega
    obtain ⟨rfl, hp⟩ := hp
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    obtain ⟨hGe, hWs⟩ := hG
    obtain ⟨hA, hB⟩ := hWs rfl
    have hall : BarView.gatherAll ((rp v).live 0) Ws = WA bA := gatherAll_AB hA hB
    rw [hall] at hGe
    rw [hf, union_bnone hN, hGe]
    by_cases hl : lead (gath v) = i
    · simp only [ite_eq_left hl]
      exact ⟨⟨hi, hl, rfl, rfl, idle_of_solo _ hS⟩, hp⟩
    · simp only [ite_eq_right hl]
      exact ⟨⟨hi, (ite_eq_right hl).symm, BarView.empty_idle, idle_of_solo _ hS⟩, hp⟩

/-! ## The launch rule -/

/-- **The launch's specification by the language**: the threads' specification, the
rendezvous's protocol `rp v`, no barrier of the launch, no resource. -/
def tl (v : Nat → Nat) : SyncLaunchSpec (toy v) Unit where
  ts := tspec v
  y _ := ()
  proto _ := FVM.Tests.Concurrency.PoolLogic.SyncRule.bp
  slot _ _ := none
  pre _ := emp
  proto_ok _ _ hb := by simp [toy] at hb
  slot_lt _ _ _ _ h := by cases h
  slot_inj _ _ _ _ _ _ h _ := by cases h
  slot_all _ _ hk _ := absurd hk (Nat.not_lt_zero _)
  rproto _ := rp v
  rproto_ok k r hr := by
    match k with
    | 0 => simp [toy] at hr; subst hr; exact ⟨rfl, rfl⟩
    | k + 1 => simp [toy] at hr
  rmembers _ t _ ht := by
    change t ∈ [tA, tB] at ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, Nat.zero_lt_two, rfl⟩
    · exact ⟨1, Nat.one_lt_two, rfl⟩
  start i ids o m a hi _ _ hids ha := by
    change ids = [ch 0] at hids
    subst hids
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change pf (IvP v tA (Perms.empty,
        slotView (fun _ => FVM.Tests.Concurrency.PoolLogic.SyncRule.bp) _ [],
        rdvSlotView (fun _ => rp v) [ch 0] tA, 0) (.mk (ch 0) (v 0))) a
      rw [slotView_nil]
      exact ⟨⟨rfl, rfl, start_solo (show tA ∈ (rp v).slots by simp [rp]), fun _ _ => rfl, rfl⟩,
        ha⟩
    · change pf (IvP v tB (Perms.empty,
        slotView (fun _ => FVM.Tests.Concurrency.PoolLogic.SyncRule.bp) _ [],
        rdvSlotView (fun _ => rp v) [ch 0] tB, 0) (.w bA (ch 0) (v 1))) a
      rw [slotView_nil]
      exact ⟨⟨Or.inr rfl, by simp [vOf, tA_ne_tB.symm],
        start_solo (show tB ∈ (rp v).slots by simp [rp]), rfl, (wB_ne tA_ne_tB.symm).symm⟩, ha⟩
  S₀ _ s _ := (tspec v).S (L.get s) ∗ sepAll (List.range 2) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

-- The launch rule passes the thread specification's carry of meetings through.
example (v : Nat → Nat) : (syncLaunchSpec (tl v)).meetIn = mIn tA tB bA := rfl

/-- The host owns `S₀` at the start, whatever its oracle: the launch has no set-up. -/
theorem own_setup (v : Nat → Nat) (o : Orc) :
    own ((tl v).S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (emp ∗ sepAll [0, 1] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **No barrier or rendezvous fault under every interleaving of the launch.** -/
theorem toy_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tl v) po mem₀ mem₀_wf (own_setup v _) hr he

/-- **Each thread ends with `1` if the meeting elected it and `0` if not**: under every
interleaving, a thread finished and not joined whose result is `some n` (a launched thread's; the
host's is `none`) has `n = 1` exactly when it is the leader, the leader's `1` coming only after its
free. From the launch's invariant after the set-up (`sync_launch_start`) and the pool logic's
adequacy. -/
theorem toy_result (v : Nat → Nat) (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {t : Tid} {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get t = some th) (hd : th.status = .done r) (hj : th.joined = false) {n : Nat}
    (hn : r = some n) : n = if lead (gath v) = t then 1 else 0 := by
  rcases sync_launch_start (tl v) po mem₀ mem₀_wf (own_setup v _) hr with
    rfl | ⟨_, _, hck, -, -⟩ | ⟨_, _, _, _, -, h₀, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · cases hck
  · obtain ⟨x, -, hown⟩ := adequacy_done (syncLaunchSpec (tl v)).toSyncPSpec h₀ hr' hth hd hj
    cases x with
    | host =>
      have h1 : r = (toy v).ok := own_elim hown fun _ h => h.1
      rw [hn] at h1; cases h1
    | thread _ => exact own_elim hown fun _ h => h.1 n hn

/-! ## Runs of the launch -/

-- `B` leads with the larger input, `A` with the larger one or on a tie: the host ends with `none`,
-- the leader with `some 1`, the other with `some 0`
#guard launchOuts (toy v₀) [.root, tA, tB] [] == [some none, some (some 0), some (some 1)]
#guard launchOuts (toy fun n => 10 - n) [.root, tA, tB] (.replicate 20 1) ==
  [some none, some (some 1), some (some 0)]
#guard launchOuts (toy fun _ => 5) [.root, tA, tB] (.replicate 8 0 ++ .replicate 20 1) ==
  [some none, some (some 1), some (some 0)]

/--
info: 'FVM.Tests.GpuKit.LogicMeetCarry.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicMeetCarry.toy_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_result

end FVM.Tests.GpuKit.LogicMeetCarry
