import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.GpuKit.Book
import FVM.Tests.Concurrency.PoolLogic.Logic

/-!
# Tests of `FVM.Libraries.GpuKit.Logic`: a launch of two groups of two threads

The launch (`toy`), over the memory layer's toy: the host creates two strict barriers of two
members, without exit order, spawns four threads and joins them; thread `i` is in group `i / 2`
and holds slot `i % 2` of its group's barrier (`tl.slot`). Each thread arrives once at its barrier
(phase 0, key `[0]`), leaves it (`exitDrop`) and ends with `0`. The barriers' protocol (`proto`):
one phase, nothing handed in or taken out.

The language's part is the thread specification (`tspec`, a `BarSpec` of the thread program
alone): a thread holds its slot alone before its arrival, at phase 1 after it, none once it has
left. The launch declares no rendezvous, so its specification (`tl`, a `LaunchSpec`) is one of the
launch rule (`LaunchSpec.toSync`), whose threads hold no rendezvous slot: under every
interleaving, no barrier fault (`stuck` included) and no join fault (`toy_no_bar_fault`,
`toy_no_join_fault`), and the host's end (`toy_done`, `toy_done_of`), each a theorem of a
barrier-only launch, and the rule's own theorems at the lifted specification (`toy_done_ready`,
`toy_sync_no_bar_fault`). The same launch over its geometry (`tgeo`, `tg`): the geometry's slots
are the hand-written ones, and the slots' obligations come from the geometry
(`toy_geo_no_bar_fault`); the geometry declares no rendezvous, so the specification is one of the
rule over the geometry (`GeoLaunchSpec.toGeoSync`, `toy_geo_sync_no_bar_fault`). The host's
skeleton's requests are checked on small cases, and the theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.Logic

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA mem₀_wf)

/-! ## The host's skeleton -/

#guard match (hostJoinIds [Tid.root.child 2] (fun _ => 0) 9 : Next Unit Unit Nat Nat) with
  | .block (.join t _) => t == Tid.root.child 2
  | _ => false

#guard match (hostJoinIds [] (fun _ => 0) 9 : Next Unit Unit Nat Nat) with
  | .done r => r == 9
  | _ => false

#guard match (hostSpawnId 2 1 0 () (fun _ => 1) 5 : Next Unit Unit Nat Nat) with
  | .spawn c _ k _ => c == 0 && k Tid.root == 1
  | _ => false

#guard match (hostSpawnId 2 2 0 () (fun _ => 1) 5 : Next Unit Unit Nat Nat) with
  | .cont c => c == 5
  | _ => false

/-! ## The launch -/

/-- A thread's controls: it arrives at its barrier `b`, leaves it, ends. -/
inductive TC where
  /-- arrive at barrier `b` -/
  | arrive (b : Tid)
  /-- leave barrier `b` -/
  | leave (b : Tid)
  /-- end -/
  | fin

/-- A thread's step: one arrival, its end's drop (`exitDrop`), the end. -/
def tstep : Tid → TC → SemM TErr TM Nat (Next TM TM TC Nat)
  | _, .arrive b => pure (.block (.bar (.arrive b [0] (.leave b))))
  | _, .leave b => pure (exitDrop { bars := [b] } .unsync (fun _ => .fin) .fin)
  | _, .fin => pure (.done 0)

/-- The thread program. -/
def tprog : Prog TM TM TErr Nat TC Nat Unit := { L := L, step := tstep, kind := TErr.kind }

/-- **The launch**: two barriers of two members, four threads, thread `i` at its group's barrier. -/
def toy : Launch TM TM TErr Nat TC Nat Unit where
  plan := [{ size := 2, strict := true, exitOrd := false },
    { size := 2, strict := true, exitOrd := false }]
  threads := 4
  tp := tprog
  init i bars := .arrive (bars.getD (i / 2) .root)
  st _ _ := mem₀
  ok := 0
  check := none

/-! ## The threads' specification -/

/-- The barriers' protocol: two slots, one phase, strict, key `[0]`, nothing handed in. -/
def proto : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- A view holding slot `s` of `b` alone, at phase `n`. -/
def Solo (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid) (s n : Nat) : Prop :=
  V b s = some (proto, n) ∧ ∀ b' s', ¬ (b' = b ∧ s' = s) → V b' s' = none

/-- Thread `i`'s assertions: its slot alone at phase 0, then 1, then no slot; no resource. -/
def Iv : Tid → Nat → Perms Nat → BarView Nat (Nat × Nat) Nat Nat → TC → SA
  | _, i, _, V, .arrive b => fun _ _ _ a => Solo V b (i % 2) 0 ∧ emp a
  | _, i, _, V, .leave b => fun _ _ _ a => Solo V b (i % 2) 1 ∧ emp a
  | _, _, _, V, .fin => fun _ _ _ a => (∀ b s, V b s = none) ∧ emp a

/-- A thread waits only for phase 0 of its barrier, to leave it next. -/
def Wt' : Tid → Nat → Perms Nat → BarView Nat (Nat × Nat) Nat Nat → Wait TM TC Nat → SA
  | _, i, _, V, .bar (.phase b 0 c) => fun _ _ _ a => c = .leave b ∧ Solo V b (i % 2) 1 ∧ emp a
  | _, _, _, _, _ => fun _ _ _ _ => False

/-- No shared resource. -/
def S0 : TM → MProp Nat (Nat × Nat) Nat Nat := fun _ => emp

/-- No shared resource around an assertion is the assertion. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- A step that returns `a` at once, by its postcondition at `a`. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **The threads' specification**, of the thread program alone. -/
def tspec : BarSpec tprog Nat where
  S := S0
  Inv := Iv
  Post _ _ _ := fun _ _ _ a => emp a
  Wt := Wt'
  QE _ _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  triple i x P V c := by
    simp only [withS_S0]
    cases c with
    | arrive b =>
      refine tpure _ fun o s h a ⟨hS, ha⟩ => ⟨trivial, rfl, x % 2, proto, 0, hS.1,
        Nat.mod_lt _ (by decide), by decide, fun _ => rfl,
        (fun b' s' π' n' hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'), rfl, rfl,
        BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
        BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, a,
        Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, ha, rfl, ?_, rfl⟩
      rw [BarView.without_empty]
      exact ⟨by simp [BarView.arriveSet_eq_set (π := proto) rfl, BarView.set], fun b' s' hne => by
        simp [BarView.arriveSet_eq_set (π := proto) rfl, BarView.set, hne, hS.2 b' s' hne]⟩
    | leave b =>
      refine tpure _ fun o s h a ⟨hS, ha⟩ => ⟨trivial, x % 2, proto, hS.1, rfl,
        fun s' hne => hS.2 b s' fun h => hne h.2, fun b' s' => ?_, ha⟩
      by_cases he : b' = b ∧ s' = x % 2
      · simp [BarView.set, he]
      · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he
    | fin =>
      exact tpure _ fun o s h a ⟨hV, ha⟩ => ⟨(fun b s π n h => by rw [hV] at h; cases h), ha⟩
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ c _ _ _ _ _ _ _ _ h := by cases c <;> exact h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ w _ _ _ _ _ _ _ _ h := by
    rcases w with ⟨t, f⟩ | ⟨q, c⟩ | (⟨n, st, f, eo⟩ | ⟨b, key, c, opt⟩ | ⟨b, n, c⟩ | ⟨b, kd, c⟩) |
      ⟨t, c⟩ <;> (try cases n) <;> exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    obtain ⟨_, _, _, hf, _⟩ := ha; exact hf.elim
  wake _ _ _ _ _ _ _ _ _ _ _ h := h.elim
  leave _ x _ V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    cases n with
    | succ n => obtain ⟨_, _, _, hf, _⟩ := ha; exact hf.elim
    | zero =>
      obtain ⟨a₁, a₂, hj, ⟨rfl, hS, h₁⟩, h₂⟩ := ha
      have hsl : sl = x % 2 := by
        by_cases hne : sl = x % 2
        · exact hne
        · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
      subst hsl
      rw [hS.1] at hv; cases hv
      change a₂ = Res.emp at h₂
      change a₁ = Res.emp at h₁
      subst h₁ h₂
      exact ⟨hS, Res.Join.emp_left_iff.1 hj⟩

/-! ## The launch rule -/

-- The toy launch declares no rendezvous: it creates its barriers as before.
example (t : Tid) (bars : List Tid) :
    launchStep toy t (.create bars) = pure (hostCreateN toy.plan bars .create (.spawn bars 0 [])) :=
  launchStep_create toy rfl t bars

/-- **The launch's specification by the language**: thread `i` of index `i`, holding slot `i % 2`
of barrier `i / 2`, no resource. -/
def tl : LaunchSpec toy Nat where
  ts := tspec
  y i := i
  proto _ := proto
  slot i k := if i / 2 = k then some (i % 2) else none
  pre _ := emp
  proto_ok k b hb := by
    match k with
    | 0 => simp [toy] at hb; subst hb; exact ⟨rfl, rfl, by decide⟩
    | 1 => simp [toy] at hb; subst hb; exact ⟨rfl, rfl, by decide⟩
    | k + 2 => simp [toy] at hb
  slot_lt i k s hi h := by
    change i < 4 at hi
    split at h
    · rename_i hk; cases h; exact ⟨by change k < 2; omega, by change i % 2 < 2; omega⟩
    · cases h
  slot_inj i i' k s hi hi' h h' := by
    split at h <;> split at h' <;> simp_all <;> omega
  slot_all k s hk hs := by
    change k < 2 at hk
    change s < 2 at hs
    refine ⟨2 * k + s, by change 2 * k + s < 4; omega, ?_⟩
    simp only [show (2 * k + s) / 2 = k by omega, show (2 * k + s) % 2 = s by omega, ↓reduceIte]
  start i bars t o m a hi hlen hnd ha := by
    have hk : i / 2 < bars.length := by rw [hlen]; change i / 2 < 2; change i < 4 at hi; omega
    have hb : bars.getD (i / 2) .root = bars[i / 2] := by simp [List.getElem?_eq_getElem hk]
    change Solo _ (bars.getD (i / 2) .root) (i % 2) 0 ∧ emp a
    rw [hb]
    refine ⟨⟨by rw [slotView_getElem _ hnd hk]; simp, fun b' s' hne => ?_⟩, ha⟩
    by_cases hm : b' ∈ bars
    · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hm
      rw [slotView_getElem _ hnd hk']
      by_cases hc : i / 2 = k ∧ i % 2 = s'
      · obtain ⟨rfl, rfl⟩ := hc; exact absurd ⟨rfl, rfl⟩ hne
      · have : ¬ ((if i / 2 = k then some (i % 2) else none) = some s') := by
          split <;> simp_all
        simp [this]
    · exact slotView_not_mem _ hm s'
  S₀ _ s _ := tspec.S (L.get s) ∗ sepAll (List.range toy.threads) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host owns the threads' resources after the set-up: none. -/
theorem own_start : own (tspec.S mem₀ ∗ sepAll (List.range toy.threads) tl.pre) mem₀ := by
  change own (emp ∗ sepAll [0, 1, 2, 3] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- The host owns `S₀` at the start, whatever its oracle: the toy has no set-up, so `S₀` is what
it owns after it. -/
theorem own_setup (o : Orc) : own (tl.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (tspec.S (L.get (L.set mem₀ mem₀)) ∗ _) mem₀
  rw [L.get_set]
  exact own_start

/-- The toy's first step, its set-up, goes on to the barriers' creation; with a failed check it
ends the host with the check's status. -/
example : launchStep toy .root .setup = (pure () >>= fun _ => pure (.cont (.create []))) := rfl
example : launchStep { toy with check := some 7 } .root .setup = pure (.done 7) := rfl

/-- **No barrier fault, `stuck` included, under every interleaving of the launch.** -/
theorem toy_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  launch_no_bar_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg toy) po k i l' (.join t why) k') : False :=
  launch_no_join_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-! ## The host's end -/

/-- **The host's end in the toy launch**: once the host has finished, under every interleaving,
its status is `0` and every thread's postcondition is back beside the shared resource. -/
theorem toy_done (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) Nat} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) Nat} {r : Nat} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = 0 ∧ own (tspec.S k.mem ∗ sepAll (List.range 4) tl.doneR) k.mem :=
  launch_done tl po rfl mem₀ mem₀_wf (own_setup _) hr hth hd

/-- **The host's end from the configuration after the set-up**, `Cfg.init` at the barriers'
creation (`afterSetup_nil`): the launch rule without a set-up stage, at the lifted specification,
whose shared resource and threads' postconditions are `tl`'s. -/
theorem toy_done_ready (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l : List (Ev Nat Unit)} (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ (.create [])) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) Nat} {r : Nat} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = 0 ∧ own (tspec.S k.mem ∗ sepAll (List.range 4) tl.doneR) k.mem :=
  sync_launch_done_ready tl.toSync po mem₀ [] mem₀_wf own_start hr hth hd

/-- **The host's end per index in the toy launch**: each thread's postcondition is `emp`, so the
shared resource is back beside nothing per thread. -/
theorem toy_done_of (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) Nat} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) Nat} {r : Nat} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = 0 ∧ own (tspec.S k.mem ∗ sepAll (List.range 4) fun _ => emp) k.mem :=
  launch_done_of tl (fun _ _ _ _ _ _ _ _ ha => ha) po rfl mem₀ mem₀_wf (own_setup _) hr hth hd

/-! ## The lifted specification

The lifted thread specification is `tspec`'s at no rendezvous slot, at any count; its threads'
postconditions are `tl`'s; the rule's theorems apply to it as to any `SyncLaunchSpec`. -/

-- At the empty rendezvous view the lifted running assertion is `tspec`'s, at any count.
example (t : Tid) (y : Nat) (P : Perms Nat) (V : BarView Nat (Nat × Nat) Nat Nat) (n : Nat)
    (c : TC) (o : Orc) (s : TM) (h : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) :
    (tspec.toSyncSpec).Inv t y (P, V, RdvView.empty, n) c
      o s h a ↔ tspec.Inv t y P V c o s h a :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

-- A thread holding a rendezvous slot has no lifted running assertion.
example (t r : Tid) (y : Nat) (P : Perms Nat) (V : BarView Nat (Nat × Nat) Nat Nat)
    (U : RdvView Nat (Nat × Nat) Nat Nat) (n : Nat) (hU : U r t = some (noRdvProto, 0)) (c : TC)
    (o : Orc) (s : TM) (h : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) :
    ¬ (tspec.toSyncSpec).Inv t y (P, V, U, n) c o s h a :=
    fun ⟨hE, _⟩ => by
  change U = RdvView.empty at hE
  rw [hE] at hU; cases hU

example : tl.toSync.doneR = tl.doneR := LaunchSpec.toSync_doneR tl

/-- **No barrier or rendezvous fault under every interleaving**, by the launch rule at the lifted
specification. -/
theorem toy_sync_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault tl.toSync po mem₀ mem₀_wf (own_setup (po.thr .root)) hr he

/-! ## The same launch over its geometry -/

/-- **The toy's geometry**: a grid of two groups of two threads, one strict barrier per group. -/
def tgeo : Geometry :=
  ⟨[.plain [2],
    { ext := [2], bars := 1, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false }]⟩

#guard toy.plan == tgeo.barPlan && toy.threads == tgeo.threads
-- The geometry's slots are the hand-written ones, and thread `3` holds slot `1` of barrier `1`.
#guard (List.range 4).all fun i => (List.range 3).all fun k => tgeo.slot i k == tl.slot i k
#guard tgeo.barAt 1 == some (1, 1, 0) && tgeo.slot 3 (tgeo.barIdx 1 (tgeo.unitOf 1 3) 0) == some 1

/-- The geometry's slots agree with `tl`'s on the toy's threads and barriers. -/
theorem slot_eq : ∀ i, i < 4 → ∀ k, k < 2 → tgeo.slot i k = tl.slot i k := by decide

/-- **The launch's specification over its geometry**: `tl`'s thread specification, protocol and
resources; the slots' obligations come from the geometry (`GeoLaunchSpec.toLaunchSpec`). -/
def tg : GeoLaunchSpec toy tgeo Nat where
  plan_eq := by decide
  threads_eq := rfl
  threads_pos := by decide
  ts := tspec
  y i := i
  proto _ := proto
  pre _ := emp
  proto_ok l u j hl hu hj := by
    match l with
    | 0 => exact absurd hj (Nat.not_lt_zero j)
    | 1 => exact ⟨rfl, rfl⟩
    | l + 2 => exact absurd hl (by change ¬ l + 2 < 2; omega)
  start i bars t o m a hi hlen hnd ha := by
    rw [slotView_congr _ fun k s hk => by
      rw [slot_eq i hi k (by rw [hlen] at hk; exact hk)]]
    exact tl.start i bars t o m a hi hlen hnd ha
  S₀ := tl.S₀
  QE₀ := tl.QE₀
  setup_ok := tl.setup_ok

/-- **No barrier fault under every interleaving**, from the specification over the geometry. -/
theorem toy_geo_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  launch_no_bar_fault tg.toLaunchSpec po mem₀ mem₀_wf (own_setup (po.thr .root)) hr he

/-- The toy's geometry declares no rendezvous. -/
theorem tgeo_rdvPlan : tgeo.rdvPlan = [] := rfl

/-- **No barrier or rendezvous fault under every interleaving**, by the launch rule over the
geometry, at the lifted specification over it. -/
theorem toy_geo_sync_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tg.toGeoSync tgeo_rdvPlan).toSyncLaunchSpec po mem₀ mem₀_wf
    (own_setup (po.thr .root)) hr he

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.Logic.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.Logic.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.Logic.toy_geo_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_geo_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.Logic.toy_geo_sync_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_geo_sync_no_bar_fault

/--
info: 'FVM.Concurrency.BarSpec.toSyncSpec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BarSpec.toSyncSpec

/--
info: 'FVM.GpuKit.LaunchSpec.toSync' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LaunchSpec.toSync

/--
info: 'FVM.Tests.GpuKit.Logic.toy_done' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done

/--
info: 'FVM.GpuKit.launch_done' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_done

/--
info: 'FVM.GpuKit.launch_done_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_done_of

/--
info: 'FVM.GpuKit.launch_safety_kind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_safety_kind

/--
info: 'FVM.GpuKit.launch_no_bar_fault' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_no_bar_fault

/--
info: 'FVM.GpuKit.launch_no_join_fault' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms launch_no_join_fault

/--
info: 'FVM.GpuKit.GeoLaunchSpec.toGeoSync' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GeoLaunchSpec.toGeoSync

end FVM.Tests.GpuKit.Logic
