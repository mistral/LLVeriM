import FVM.Libraries.GpuKit.LogicSync
import FVM.Tests.GpuKit.LogicSync
import FVM.Tests.Concurrency.PoolLogic.SyncHandRun

/-!
# Tests of `FVM.Libraries.GpuKit.LogicSync`: hand-overs through a launch

On data first: a thread `A` (index `a`) spawns `B` (index `b`) and finishes holding `B`'s join
permission, which the thread specification's hand-overs say `A`'s index hands over. Through the
launch (`syncLaunchSpec`, whose hand-overs are the thread specification's lifted, `liftHd`), the
thread that joins `A` receives `B`'s permission at the launch's index of `B`, as the thread
specification says (`syncJoined_lift`), and the host hands nothing over. In a launch, `A` is not a
launched thread: a launched thread's index hands nothing over (`hands_launched`), since its joiner
is the host. `A` is a thread that a launched thread spawns, and its joiner a launched thread, as in
the launch below; a launched thread cannot leave a child to the host.

The launch rule's theorems hold at any hand-overs: the launch of `Tests.GpuKit.LogicSync` (two
threads meeting at a rendezvous), its specification taken at hand-overs `some esU` (a launched
thread hands nothing over, `hands_launched`), has no barrier or rendezvous fault and the host's end
through `sync_launch_no_bar_fault` and `sync_launch_done_of`, and its invariant after the set-up,
the agreement with hand-overs included, by `sync_launch_ready`.

**A launch that hands over** (`lh`, `tlHand`): no barrier, no rendezvous, one launched thread `T`,
which spawns `A`; `A` spawns `B` and finishes holding `B`'s join permission, which its index hands
over (`esL`); `T` joins `A`, receives `B`'s permission (`syncJoined` in the thread specification's
`join`) and joins `B`. `T`'s index hands nothing over, as `hands_launched` asks. Under every
interleaving of the launch: no join fault, `T`'s join of `B` included (`hand_no_join_fault`), and
the host's end through `sync_launch_done_of` (`hand_done_of`). The launch is also run under three
schedules (`launchOuts`): every thread ends, `T` with `A`'s `1` plus `B`'s `2`.

**At the default `none`** the launch has no hand-overs (`liftHd none` is `none`), so
`syncLaunchSpec` builds a `SyncSpec` at the default, whose join leaves the joiner its view without
the joined thread's permission; the launch rule's theorems (`sync_launch_ready`,
`sync_launch_start`, `SyncLaunchSpec.no_join_host`, `SyncLaunchSpec.host_not_joined`) are
statements about the pool logic of that `SyncSpec`; the field `hands_launched` holds at once, so
`LaunchSpec.toSync`, `GeoLaunchSpec.toGeoSync` and `GeoSyncLaunchSpec.toSyncLaunchSpec` give the
specifications they gave without the parameter.
-/

namespace FVM.Tests.GpuKit.LogicHand

open FVM FVM.Concurrency FVM.GpuKit

/-- The toy's roles: the thread that joins `A` (in a launch, a launched thread), `A`, and `A`'s
child `B`. -/
inductive Role where
  /-- the thread that joins `A` -/
  | joiner
  /-- `A`, which spawns `B` and finishes without joining it -/
  | a
  /-- `B`, `A`'s child -/
  | b
  deriving DecidableEq

/-- `A`'s id. -/
def aId : Tid := Tid.root.child 0

/-- `B`'s id: `A`'s first child. -/
def bId : Tid := aId.child 0

/-- The thread specification's hand-overs: `A` hands over `B`'s permission. -/
def es : Role → Option (Perms Role)
  | .a => some fun u => if u = bId then some .b else none
  | _ => none

/-- The joiner's permissions before the join: `A`'s. -/
def P : Perms Role := fun u => if u = aId then some .a else none

/-- **Through the launch**: after the join of `A`, the joiner's launch view holds `B`'s
permission at the launch's index of `B`, and no longer `A`'s. -/
example {Blk Loc Cell Info : Type} (W : BarView Blk Loc Cell Info) (U : RdvView Blk Loc Cell Info)
    (n : Nat) :
    (syncJoined (liftHd (some es)) (liftP P, W, U, n) aId).1 bId = some (.thread .b) ∧
      (syncJoined (liftHd (some es)) (liftP P, W, U, n) aId).1 aId = none := by
  rw [syncJoined_lift]
  have h1 : (P.handed aId ((P aId).elim Perms.empty (estOf es))) bId = some .b := by decide
  have h2 : (P.handed aId ((P aId).elim Perms.empty (estOf es))) aId = none := by decide
  refine ⟨?_, ?_⟩
  · show ((P.handed aId ((P aId).elim Perms.empty (estOf es))) bId).map LaunchIdx.thread = _
    rw [h1]; rfl
  · show ((P.handed aId ((P aId).elim Perms.empty (estOf es))) aId).map LaunchIdx.thread = _
    rw [h2]; rfl

/-- The host hands nothing over. -/
example : estOf (liftEs es) .host = Perms.empty := rfl

/-- A launched thread's hand-over is the thread specification's, lifted. -/
example : estOf (liftEs es) (.thread .a) = liftP (estOf es .a) := estOf_lift es .a

/-! ## The launch rule's theorems at hand-overs -/

open FVM.Memory FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.GpuKit.LogicSync (TC tprog toy tspec tl own_setup)
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (mem₀_wf)

/-- The toy launch's hand-overs: nothing at its one index. -/
def esU : Unit → Option (Perms Unit) := fun _ => none

/-- The toy launch's thread specification at the hand-overs `some esU`: `tspec`'s parts; a thread
joins nothing, and a finishing step holds what it hands over, nothing. -/
def tspecH (v : Nat → Nat) : SyncSpec tprog Unit (some esU) :=
  { tspec v with
    join := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha => sep_elim_left ha fun _ h => False.elim h.1
    hands_end := fun _ _ _ _ _ _ _ _ nx _ _ _ _ => by
      cases nx with
      | done _ => exact Perms.empty_sub _
      | _ => trivial }

/-- **The toy launch at hand-overs**: `tl`'s, at the thread specification `tspecH`; its one index
hands nothing over. -/
def tlH (v : Nat → Nat) : SyncLaunchSpec (toy v) Unit (some esU) :=
  { tl v with
    ts := tspecH v
    hands_launched := fun _ _ _ h => by cases h; rfl }

/-- **The invariant after the set-up, at hand-overs**: the agreement's acyclic holders and no
finished thread included. -/
example (v : Nat → Nat) (po : POrc) :
    PInv (syncLaunchSpec (tlH v)).toSyncPSpec po (syncStart Unit Nat (Nat × Nat) Nat Nat)
      (afterSetup mem₀ mem₀ [] : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)) :=
  sync_launch_ready (tlH v) po mem₀ [] mem₀_wf (by
    change own (emp ∗ sepAll [0, 1] fun _ => emp) mem₀
    simp only [sepAll, sep_emp]
    exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩)

/-- **No barrier or rendezvous fault at hand-overs**, a stuck pool's included, under every
interleaving: `sync_launch_no_bar_fault` at `some esU`. -/
theorem toyH_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tlH v) po mem₀ mem₀_wf (own_setup v (po.thr .root)) hr he

/-- **The host's end per index at hand-overs**: `sync_launch_done_of` at `some esU`. -/
theorem toyH_done_of (v : Nat → Nat) (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hdone : th.status = .done r) :
    r = none ∧ own ((tspec v).S k.mem ∗ sepAll (List.range 2) fun _ => emp) k.mem :=
  sync_launch_done_of (tlH v) (fun _ _ _ _ _ _ _ _ hp => hp.2) po rfl mem₀ mem₀_wf
    (own_setup v (po.thr .root)) hr hth hdone

/-! ## A launched thread that joins through a hand-over -/

open FVM.Tests.Concurrency.PoolLogic.Logic (L SA)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf S0 withS_S0 join_emp NoSlot idle_of_noSlot)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BNone bp)
open FVM.Tests.Concurrency.PoolLogic.SyncHandRun (bnone_idle rdv_without_empty)
open FVM.Tests.GpuKit.LogicSync (launchOuts)

/-- The launched thread `T`, the launch's thread `0`: the host's child `0`, the launch declaring no
barrier and no rendezvous. -/
abbrev lT : Tid := Tid.root.child 0

/-- `A`: `T`'s first child. -/
abbrev lA : Tid := lT.child 0

/-- `B`: `A`'s first child. -/
abbrev lB : Tid := lA.child 0

/-- The thread specification's hand-overs: `A` hands over `B`'s permission; `T`, the launched
thread, and `B` nothing. -/
def esL : Role → Option (Perms Role)
  | .a => some fun u => if u = lB then some .b else none
  | _ => none

/-- The controls: `T` spawns `A` (`t0`), joins `A` (`t1`), joins `B` holding `A`'s result `y`
(`t2 y`), finishes with `w` (`t3 w`); `A` spawns `B` (`a0`), then finishes (`a1`); `B` finishes
(`b0`). -/
inductive HC where
  /-- `T` spawns `A` -/
  | t0
  /-- `T` joins `A` -/
  | t1
  /-- `T` joins `B`, holding `A`'s result `y` -/
  | t2 (y : Option Nat)
  /-- `T` finishes with `w` -/
  | t3 (w : Nat)
  /-- `A` spawns `B` -/
  | a0
  /-- `A` finishes, holding `B`'s join permission -/
  | a1
  /-- `B` finishes -/
  | b0

/-- **What a step at a control ends in**: `T` spawns `A`, joins it, joins `B` and finishes with
`some` of the sum of their results; `A` spawns `B` and finishes with `some 1`; `B` with `some 2`. -/
def nxH : HC → Next TM TM HC (Option Nat)
  | .t0 => .spawn .a0 mem₀ fun _ => .t1
  | .t1 => .block (.join lA fun y => .t2 y)
  | .t2 y => .block (.join lB fun z => .t3 (y.getD 0 + z.getD 0))
  | .t3 w => .done (some w)
  | .a0 => .spawn .b0 mem₀ fun _ => .a1
  | .a1 => .done (some 1)
  | .b0 => .done (some 2)

/-- The thread program: pure steps. -/
def hprog : Prog TM TM TErr Nat HC (Option Nat) Unit :=
  { L := L, step := fun _ c => pure (nxH c), kind := TErr.kind }

/-- **The launch**: no barrier, no rendezvous, one thread, `T`; the status `none`. -/
def lh : Launch TM TM TErr Nat HC (Option Nat) Unit where
  plan := []
  threads := 1
  tp := hprog
  init _ _ := .t0
  st _ _ := mem₀
  ok := none
  check := none

-- `T` is the launch's thread `0`.
example : lh.tid 0 = lT := rfl

/-- A thread's view at the combined component, over the roles. -/
abbrev SVR := SyncV Role Nat (Nat × Nat) Nat Nat

/-- The result a thread of each role ends with: `T` `some 3`, `A` `some 1`, `B` `some 2`. -/
def resH : Role → Option Nat
  | .joiner => some 3
  | .a => some 1
  | .b => some 2

/-- What thread `i` of role `x` knows at a control, with view `V`; no thread holds a slot. `T`
before spawning `A`: it is `T`, at count `0`, without `B`'s permission; before joining `A`: it holds
`A`'s permission and not `B`'s; before joining `B`: `A`'s result is `some 1` and it holds `B`'s
permission, which the join of `A` handed it; at the end: its value is `3`. `A` before spawning `B`:
it is `A`, at count `0`; before finishing: it holds `B`'s permission. -/
def IvH (i : Tid) (x : Role) (V : SVR) : HC → Prop
  | .t0 => i = lT ∧ x = .joiner ∧ V.2.2.2 = 0 ∧ V.1 lB = none ∧ BNone V.2.1 ∧
      NoSlot V.2.2.1
  | .t1 => x = .joiner ∧ V.1 lA = some .a ∧ V.1 lB = none ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .t2 y => x = .joiner ∧ y = some 1 ∧ V.1 lB = some .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .t3 w => x = .joiner ∧ w = 3 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .a0 => i = lA ∧ x = .a ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .a1 => x = .a ∧ V.1 lB = some .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .b0 => x = .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- `T` waits to join `A`, holding `A`'s permission and not `B`'s, to resume at the join of `B`
with `A`'s result; or to join `B`, holding `B`'s permission, to resume at its end. -/
def WtH (x : Role) (V : SVR) : Wait TM HC (Option Nat) → Prop
  | .join t f => x = .joiner ∧ BNone V.2.1 ∧ NoSlot V.2.2.1 ∧
      ((t = lA ∧ V.1 lA = some .a ∧ V.1 lB = none ∧ ∀ y, f y = .t2 y) ∨
        (t = lB ∧ V.1 lB = some .b ∧ ∀ z, f z = .t3 (1 + z.getD 0)))
  | _ => False

/-- The thread program's step postcondition, nothing carried. -/
abbrev NBH (i : Tid) (x : Role) (V : SVR) : Next TM TM HC (Option Nat) → SA :=
  syncNextAssn (fun i x V c _ _ _ => pf (IvH i x V c)) (fun _ x r _ _ _ => pf (r = resH x))
    (fun _ x V w _ _ _ => pf (WtH x V w)) (fun _ _ _ W => W = BarView.empty)
    (fun _ _ _ _ W => W = BarView.empty) L i x V

/-- **Every step of the thread program** ends as its assertion says: the spawns (each child passed
nothing), the joins (holding the permission, every slot over), the ends. -/
theorem nxH_ok (i : Tid) (x : Role) (V : SVR) (c : HC) (a : Res Nat (Nat × Nat) Nat Nat)
    (hp : IvH i x V c) (ha : emp a) {o : Orc} {s : TM} {hi : List Nat} :
    NBH i x V (nxH c) o s hi a := by
  cases c with
  | t0 =>
    obtain ⟨rfl, rfl, hc, hb, hB, hN⟩ := hp
    intro _ _
    have hct : lT.child V.2.2.2 = lA := by rw [hc]
    rw [hct]
    exact ⟨.a, Perms.empty, BarView.empty, RdvView.empty, Perms.empty_sub _,
      BarView.empty_sub _, RdvView.empty_sub _, a, Res.emp, join_emp a,
      ⟨⟨rfl, Perms.add_self (V.1.without Perms.empty) lA .a,
        by simp [Perms.add, show lB ≠ lA by decide, hb],
        by rw [BarView.without_empty]; exact hB, by rw [rdv_without_empty]; exact hN⟩, ha⟩,
      ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩
  | t1 =>
    obtain ⟨rfl, hA, hb, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, ⟨_, hA⟩,
      ⟨rfl, hB, hN, .inl ⟨rfl, hA, hb, fun _ => rfl⟩⟩, ha⟩
  | t2 y =>
    obtain ⟨rfl, rfl, hb, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, ⟨_, hb⟩,
      ⟨rfl, hB, hN, .inr ⟨rfl, hb, fun _ => rfl⟩⟩, ha⟩
  | t3 w =>
    obtain ⟨rfl, rfl, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩
  | a0 =>
    obtain ⟨rfl, rfl, hc, hB, hN⟩ := hp
    intro _ _
    have hct : lA.child V.2.2.2 = lB := by rw [hc]
    rw [hct]
    exact ⟨.b, Perms.empty, BarView.empty, RdvView.empty, Perms.empty_sub _,
      BarView.empty_sub _, RdvView.empty_sub _, a, Res.emp, join_emp a,
      ⟨⟨rfl, Perms.add_self (V.1.without Perms.empty) lB .b,
        by rw [BarView.without_empty]; exact hB, by rw [rdv_without_empty]; exact hN⟩, ha⟩,
      ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩
  | a1 =>
    obtain ⟨rfl, -, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩
  | b0 =>
    obtain ⟨rfl, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩

/-- **The thread specification at hand-overs `some esL`**: `A`'s finishing step holds `B`'s
permission (`hands_end`), and `T`'s join of `A` resumes with it (`join`, at `syncJoined`). -/
def tsH : SyncSpec hprog Role (some esL) where
  S := S0
  Inv i x V c _ _ _ := pf (IvH i x V c)
  Post _ x r _ _ _ := pf (r = resH x)
  Wt _ x V w _ _ _ := pf (WtH x V w)
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := NBH i x V) (nxH c)).conseq (fun _ _ _ a h => nxH_ok i x V c a h.1 h.2)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x V t f xt r _ _ _ _ _ _ a hv ha := by
    obtain ⟨_, _, hj, ⟨hw, he⟩, hp, he'⟩ := ha
    subst he he'
    obtain ⟨rfl, hB, hN, ⟨rfl, hA, hb, hf⟩ | ⟨rfl, hb, hf⟩⟩ := hw
    · -- the join of `A`: `T` resumes with `B`'s permission, which `A` hands over
      rw [hA] at hv
      cases hv
      subst hp
      rw [hf]
      refine ⟨⟨rfl, rfl, ?_, hB, hN⟩, Res.Join.emp_left_iff.1 hj⟩
      show (V.1.handed lA ((V.1 lA).elim Perms.empty (estOf esL))) lB = some .b
      rw [hA]
      simp [Perms.handed, estOf, esL, hb, show lB ≠ lA by decide]
    · -- the join of `B`: `T` resumes at its end
      rw [hb] at hv
      cases hv
      subst hp
      rw [hf]
      exact ⟨⟨rfl, rfl, hB, hN⟩, Res.Join.emp_left_iff.1 hj⟩
  hands_end i x V c _ _ _ _ nx _ _ hown hr := by
    simp only [hprog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    have hp : IvH i x V c := own_elim hown fun _ h => sep_elim_right h fun _ h => h.1
    cases c with
    | a1 =>
      -- `A` finishes holding `B`'s permission, which it hands over
      obtain ⟨rfl, hb, -⟩ := hp
      intro u y hy
      simp only [estOf, esL, Option.getD_some] at hy
      split at hy
      · rename_i hu
        cases hy
        rw [hu]
        exact hb
      · cases hy
    | t3 w =>
      obtain ⟨rfl, -⟩ := hp
      exact Perms.empty_sub _
    | b0 =>
      obtain ⟨rfl, -⟩ := hp
      exact Perms.empty_sub _
    | _ => trivial
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  gathered := by
    intros
    rename_i ha
    exact sep_elim_left ha fun _ h => False.elim h.1

/-- **The launch's specification at hand-overs**: the thread specification `tsH`, no barrier, no
rendezvous, no resource; the launched thread's index, `joiner`, hands nothing over
(`hands_launched`), the thread it spawns, `A`, does. -/
def tlHand : SyncLaunchSpec lh Role (some esL) where
  ts := tsH
  y _ := .joiner
  proto _ := bp
  slot _ _ := none
  pre _ := emp
  proto_ok _ _ hb := by simp [lh] at hb
  slot_lt _ _ _ _ h := by cases h
  slot_inj _ _ _ _ _ _ h _ := by cases h
  slot_all _ _ hk _ := absurd hk (Nat.not_lt_zero _)
  rproto _ := noRdvProto
  rproto_ok _ _ hr := by simp [lh] at hr
  rmembers _ _ hk _ := absurd hk (Nat.not_lt_zero _)
  start i ids _ _ a hi hlen _ _ ha := by
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    obtain rfl : ids = [] := List.eq_nil_of_length_eq_zero hlen
    change pf (IvH lT .joiner (Perms.empty, slotView (fun _ => bp) _ [],
      rdvSlotView (fun _ => noRdvProto) [] lT, 0) .t0) a
    rw [slotView_nil, rdvSlotView_nil]
    exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ha⟩
  S₀ _ s _ := tsH.S (L.get s) ∗ sepAll (List.range 1) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h
  hands_launched _ _ _ h := by cases h; rfl

/-- The host owns `S₀` at the start, whatever its oracle: the launch has no set-up. -/
theorem own_setupHand (o : Orc) : own (tlHand.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (emp ∗ sepAll [0] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **No join fault under every interleaving of the launch**: `T`'s join of `B`, a thread `T` did
not spawn, included. -/
theorem hand_no_join_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl HC) (Option Nat)}
    {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg lh) po (Cfg.init mem₀ mem₀ .setup) l k) {why : JoinFail}
    (he : MoveFault (launchProg lh) po k i l' (.join t why) k') : False :=
  sync_launch_no_join_fault tlHand po mem₀ mem₀_wf (own_setupHand _) hr he

/-- **The host's end at hand-overs**, `sync_launch_done_of` at `some esL`: once the host has
finished, under every interleaving, its status is `none` and the shared resource is back; the host
joins `T`, which finishes only after joining `A` and then `B` through the permission `A` handed
over. -/
theorem hand_done_of (po : POrc) {k : Cfg TM TM Nat (LaunchCtl HC) (Option Nat)}
    {l : List (Ev Nat Unit)} (hr : Reach (launchProg lh) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl HC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hdone : th.status = .done r) :
    r = none ∧ own (tsH.S k.mem ∗ sepAll (List.range 1) fun _ => emp) k.mem :=
  sync_launch_done_of tlHand (fun _ _ _ _ _ _ _ _ hp => hp.2) po rfl mem₀ mem₀_wf
    (own_setupHand _) hr hth hdone

-- three schedules: the host ends with `none`, `T` with `some 3`, `A` with `some 1`, `B` with
-- `some 2`
#guard launchOuts lh [Tid.root, lT, lA, lB] [] == [some none, some (some 3), some (some 1),
  some (some 2)]
#guard launchOuts lh [Tid.root, lT, lA, lB] [1, 1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 0] ==
  [some none, some (some 3), some (some 1), some (some 2)]
#guard launchOuts lh [Tid.root, lT, lA, lB] [3, 2, 1, 2, 0, 1, 3, 2, 1, 0, 0, 0] ==
  [some none, some (some 3), some (some 1), some (some 2)]

/-! ## At the default `none` -/

section Default

open Lean.Order Std.WP FVM.Memory FVM.SemM MemModel MProp

variable {σ μ ε E C R M : Type} {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {Y : Type} {lc : Launch σ μ ε E C R M}

/-- Without hand-overs, the launch has none. -/
example : liftHd (none : Option (Y → Option (Perms Y))) = none := rfl

/-- Without hand-overs, a launch's step owes them nothing. -/
example (x : LaunchIdx Y) (v : SyncV (LaunchIdx Y) Blk Loc Cell Info)
    (nx : Next σ μ (LaunchCtl C) R) : HandEndO (liftHd none) x v nx = True := rfl

/-- Without hand-overs, `hands_launched` holds at once: no `es` to read `estOf` at. -/
example (y : Nat → Y) (n : Nat) : ∀ (es : Y → Option (Perms Y)) i, i < n →
    (none : Option (Y → Option (Perms Y))) = some es → estOf es (y i) = Perms.empty :=
  fun _ _ _ h => nomatch h

/-- **`syncLaunchSpec` at the default** is a `SyncSpec` at the default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    SyncSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) (launchProg lc)
      (LaunchIdx Y) none :=
  syncLaunchSpec sp

/-- Its pool specification is the one of a `SyncSpec` at the default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    (syncLaunchSpec sp).toSyncPSpec = SyncSpec.toSyncPSpec (hd := none) (syncLaunchSpec sp) := rfl

/-- Its join leaves the joiner its view without the joined thread's permission. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    ∀ i x v t f xt r o s h o' s' h' a, v.1 t = some xt →
      ((syncLaunchSpec sp).Wt i x v (.join t f) o s h ∗
        (syncLaunchSpec sp).Post t xt r o' s' h') a →
      (syncLaunchSpec sp).Inv i x (v.1.erase t, v.2.1, v.2.2.1, v.2.2.2) (f r) o s h a :=
  (syncLaunchSpec sp).join

/-- **`sync_launch_ready` at the default**, stated at a `SyncSpec` at the default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    (po : POrc) {m : μ} (s : σ) (h : List E) (hwf : Wf m)
    (hS : own (sp.ts.S m ∗ sepAll (List.range lc.threads) sp.pre) m) :
    PInv (SyncSpec.toSyncPSpec (hd := none) (syncLaunchSpec sp)) po
      (syncStart Y Blk Loc Cell Info) (afterSetup m s h : Cfg σ μ E (LaunchCtl C) R) :=
  sync_launch_ready sp po s h hwf hS

/-- **`sync_launch_start` at the default**, stated at a `SyncSpec` at the default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    (po : POrc) {m : μ} (s₀ : σ) (hwf : Wf m)
    (h : own (sp.S₀ (po.thr .root) (lc.tp.L.set m s₀) []) m)
    {k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (hr : Reach (launchProg lc) po (Cfg.init m s₀ .setup) l k) :
    k = Cfg.init m s₀ .setup ∨ (∃ r th, lc.check = some r ∧ k.thr = [th] ∧ th.status = .done r) ∨
    ∃ m₁ s₁ h₁ l₁, lc.check = none ∧
      PInv (SyncSpec.toSyncPSpec (hd := none) (syncLaunchSpec sp)) po
        (syncStart Y Blk Loc Cell Info) (afterSetup m₁ s₁ h₁ : Cfg σ μ E (LaunchCtl C) R) ∧
      Reach (launchProg lc) po (afterSetup m₁ s₁ h₁) l₁ k :=
  sync_launch_start sp po s₀ hwf h hr

/-- **`SyncLaunchSpec.no_join_host` at the default**, from the invariant of a `SyncSpec` at the
default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    {po : POrc} {g : SyncG (LaunchIdx Y) Blk Loc Cell Info} {k : Cfg σ μ E (LaunchCtl C) R}
    (hk : PInv (SyncSpec.toSyncPSpec (hd := none) (syncLaunchSpec sp)) po g k)
    (hix : g.1.ix Tid.root = .host) {i : Tid} {th : Thr σ μ E (LaunchCtl C) R}
    {f : R → LaunchCtl C} (hth : k.get i = some th) (hst : th.status = .blocked (.join .root f)) :
    False :=
  sp.no_join_host hk hix hth hst

/-- **`SyncLaunchSpec.host_not_joined` at the default**, from the invariant of a `SyncSpec` at the
default. -/
example (sp : SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y)
    {po : POrc} {g₀ : SyncG (LaunchIdx Y) Blk Loc Cell Info}
    {k₀ k : Cfg σ μ E (LaunchCtl C) R} {l : List (Ev E M)}
    (h₀ : PInv (SyncSpec.toSyncPSpec (hd := none) (syncLaunchSpec sp)) po g₀ k₀)
    (hix : g₀.1.ix Tid.root = .host) (hroot : Tid.root ∈ k₀.thr.map Thr.id)
    (hj₀ : k₀.joinedB Tid.root = false) (hr : Reach (launchProg lc) po k₀ l k) :
    k.joinedB Tid.root = false :=
  sp.host_not_joined h₀ hix hroot hj₀ hr

/-- **`LaunchSpec.toSync` builds a `SyncLaunchSpec` at the default**, whose threads'
specification is the barrier one's, lifted. -/
example (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y none :=
  sp.toSync

example (sp : LaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y) :
    sp.toSync.ts = sp.ts.toSyncSpec := rfl

/-- **`GeoLaunchSpec.toGeoSync` builds a `GeoSyncLaunchSpec` at the default**, whose threads'
specification is the barrier one's, lifted. -/
example {g : Geometry}
    (gs : GeoLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y)
    (hg : g.rdvPlan = []) :
    GeoSyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y none :=
  gs.toGeoSync hg

example {g : Geometry}
    (gs : GeoLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y)
    (hg : g.rdvPlan = []) : (gs.toGeoSync hg).ts = gs.ts.toSyncSpec := rfl

/-- **`GeoSyncLaunchSpec.toSyncLaunchSpec` at the default** builds a `SyncLaunchSpec` at the
default, with the same threads' specification. -/
example {g : Geometry}
    (gs : GeoSyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y) :
    SyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc Y none :=
  gs.toSyncLaunchSpec

example {g : Geometry}
    (gs : GeoSyncLaunchSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) lc g Y) :
    gs.toSyncLaunchSpec.ts = gs.ts := rfl

end Default

/--
info: 'FVM.Tests.GpuKit.LogicHand.toyH_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toyH_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicHand.toyH_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toyH_done_of

/--
info: 'FVM.Tests.GpuKit.LogicHand.hand_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hand_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicHand.hand_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hand_done_of

end FVM.Tests.GpuKit.LogicHand
