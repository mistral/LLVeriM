import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.GpuKit.Book
import FVM.Tests.Concurrency.PoolLogic.SyncRule

/-!
# Tests of `FVM.Libraries.GpuKit.LogicSync`: a collective sum of two threads

The launch (`toy v`, for inputs `v`), a collective sum's shape in miniature over the memory
layer's toy: the host declares no barrier and one rendezvous, strict and without exit order
(`RdvNew`), which it creates as its child `0`; it spawns two threads, its
children `1` and `2` (`Launch.tid`), and joins them. Thread `i` meets at the rendezvous with its
input `v i`, member list `[tid 0, tid 1]`, adds up the gather's payloads, quits the rendezvous
(`exitQuit`) and finishes with `some` of the sum; the host's result is the launch's status,
`none`. Nothing is handed in or taken out (`pre` and `post` are `emp`): the values travel in the
rendezvous's payloads.

The language's part is the thread specification (`tspec v`, a `SyncSpec` of the thread program
alone): a thread holds its own rendezvous slot alone, at position `0` before the meeting and `1`
after it, none once it has quit, and no barrier slot. The launch rule (`syncLaunchSpec`, from the
launch's specification `tl v`) gives, under every interleaving: no barrier or rendezvous fault, a
stuck pool's included (`toy_no_bar_fault`), no join fault (`toy_no_join_fault`), the host's end
with the launch's status and every thread's postcondition (`toy_done`, `toy_done_of`), and each
thread's result, the sum `v 0 + v 1` (`toy_result`).

Results are `Option Nat` so that the host's status and a thread's result are told apart: the
host's end hands back each thread's postcondition at some result (`SyncLaunchSpec.doneR`), and the
pool logic's adequacy gives a finished thread's postcondition at its index, the host's or a
thread's, which the launch's invariant does not name; `toy_result` reads `some n` in either.

The second launch (`toy₂ v`) declares a strict barrier of both threads too, of level `1`, above
the rendezvous's: a thread meets, arrives at the barrier, quits the rendezvous, leaves the barrier
and finishes, with the same theorems (`toy₂_no_bar_fault`, `toy₂_done_of`, `toy₂_result`).

The first launch is also built over its geometry, one level of one unit of two threads with one
rendezvous (`geo`, `tlg v`, through `GeoSyncLaunchSpec.toSyncLaunchSpec`), with the same theorems
(`toy_geo_no_bar_fault`, `toy_geo_result`).

Safety by kind has an instance: the first launch with errors by kind (`tlK v`), whose threads'
error assertion and the set-up's are `kindQE` of the thread program's classifier, meets the
hypotheses of `sync_launch_safety_kind` by `rfl`, so every thread error has an allowed kind
(`toy_safety_kind`, `toy_safety_kind_ready`); the invariant after its set-up is an instance of
`SyncSpec.init`.

The launches run: since the theorems hold of every interleaving, they would hold of threads that
never finish too, so both launches are run from the host's first configuration under three
schedules, three interleavings (`launchOuts`, `launchTags`), and each stops with no fault, the host
at the launch's status and both threads at `some` of the sum. The theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicSync

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 NoSlot idle_of_noSlot Solo
  levelOk_of_solo solo_set idle_of_solo fixedGather fixed_rule)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (tot BNone SV bp BSolo bsolo_proto bsolo_set
  bsolo_levelOk)

/-! ## The launch -/

/-- Thread `A`, the launch's thread `0`: the host's child `1`, after the rendezvous. -/
abbrev tA : Tid := ch 1

/-- Thread `B`, the launch's thread `1`: the host's child `2`. -/
abbrev tB : Tid := ch 2

/-- `A` and `B` are distinct. -/
theorem tA_ne_tB : tA ≠ tB := by decide

/-- A thread's controls: it meets at `r` bringing `y`, quits `r` holding `y`, ends with `y`. -/
inductive TC where
  /-- meet at rendezvous `r`, bringing `y` -/
  | meet (r : Tid) (y : Nat)
  /-- quit rendezvous `r`, holding `y` -/
  | quit (r : Tid) (y : Nat)
  /-- end with `y` -/
  | fin (y : Nat)

/-- **What a thread's step ends in**: a meeting with member list `[A, B]`, bringing its value,
resuming with the sum of the gather's payloads; the quit of its rendezvous (`exitQuit`); its end
with `some` of its value. -/
def nxOf : Tid → TC → Next TM TM TC (Option Nat)
  | _, .meet r y => .block (.bar (.rdv (.meet r [] [tA, tB] [y] .sync fun g => .quit r (tot g))))
  | _, .quit r y => exitQuit { rdvs := [r] } .unsync (fun _ => .fin y) (.fin y)
  | _, .fin y => .done (some y)

/-- The thread program: pure steps. -/
def tprog : Prog TM TM TErr Nat TC (Option Nat) Unit :=
  { L := L, step := fun i c => pure (nxOf i c), kind := TErr.kind }

/-- **The launch**, for inputs `v`: no barrier, one rendezvous (strict, no exit order), two
threads, thread `i` meeting at the rendezvous with `v i`; the status `none`. -/
def toy (v : Nat → Nat) : Launch TM TM TErr Nat TC (Option Nat) Unit where
  plan := []
  threads := 2
  tp := tprog
  init i ids := .meet (ids.getD 0 .root) (v i)
  st _ _ := mem₀
  ok := none
  check := none
  rdvs := [{ strict := true, exitOrd := false }]

-- The threads' ids are the host's children after the rendezvous.
example (v : Nat → Nat) : (toy v).tid 0 = tA ∧ (toy v).tid 1 = tB := ⟨rfl, rfl⟩

-- The host's first creation is the rendezvous, strict and without exit order.
example (v : Nat → Nat) : launchStep (toy v) .root (.create []) =
    pure (.block (.bar (.rdv (.new true (fun t => .create [t]) false)))) := rfl

-- A thread's quit is the rendezvous's quit, resuming at its end.
example (r : Tid) (y : Nat) : nxOf tA (.quit r y) = .block (.bar (.rdv (.quit r .unsync (.fin y))))
  := rfl

/-! ## The protocol -/

/-- Thread `t`'s input: `A` brings `v 0`, `B` brings `v 1`. -/
def vOf (v : Nat → Nat) (t : Tid) : Nat := if t = tA then v 0 else v 1

/-- What the meeting gathers: each member's input, in member order. -/
def gath (v : Nat → Nat) : Gather := fixedGather [tA, tB] fun t => [vOf v t]

/-- **The rendezvous's protocol**: members `A` and `B`, one meeting of both, strict, without exit
order, level `0`, each member bringing its input; nothing handed in or taken out but the facts
that each brings its input and that the meeting gathers both (`gath`). -/
def rp (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem _ := [tA, tB]
  pre _ t w := pf (w = [vOf v t])
  post _ _ g := pf (g = gath v)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the meeting gathers both inputs; each member adds them up
#guard gath (fun n => n + 10) == [(tA, [10]), (tB, [11])]
#guard tot (gath fun n => n + 10) == 21

/-- **What a member computes from the meeting**: the sum of the two inputs. -/
theorem tot_gather (v : Nat → Nat) : tot (gath v) = v 0 + v 1 := by
  simp [tot, gath, fixedGather, vOf, tA_ne_tB.symm]

/-! ## The threads' specification -/

/-- The combined component over the toy, with unit indices, for the threads' controls. -/
abbrev SG := syncGhost (σ := TM) (μ := TM) (E := Nat) (C := TC) (R := Option Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit

/-- A barrier view with no slot has no phase ahead. -/
theorem bidle_of_bnone {W : BarView Nat (Nat × Nat) Nat Nat} (h : BNone W) : W.Idle :=
  fun b s _ _ h' => by rw [h b s] at h'; cases h'

/-- A slot alone, dropped: no slot. -/
theorem noSlot_unset {π : RdvProtocol Nat (Nat × Nat) Nat Nat}
    {W : RdvView Nat (Nat × Nat) Nat Nat} {r t : Tid} {p : Nat} (hS : Solo π W r t p) :
    NoSlot (W.set r t none) := fun r' t' => by
  by_cases h : r' = r ∧ t' = t
  · simp only [RdvView.set, ite_eq_left h]
  · simp only [RdvView.set, ite_eq_right h]; exact hS.2 r' t' h

/-- What thread `t` knows at a control, with view `V`: no barrier slot; before the meeting, it is
`A` or `B`, brings its input and holds its rendezvous slot alone at position `0`; before the quit,
its value is the sum and it holds its slot alone past the meeting; at its end, its value is the sum
and it holds no slot. -/
def IvP (v : Nat → Nat) (t : Tid) (V : SV) : TC → Prop
  | .meet r y => (t = tA ∨ t = tB) ∧ y = vOf v t ∧ Solo (rp v) V.2.2.1 r t 0 ∧ BNone V.2.1
  | .quit r y => y = v 0 + v 1 ∧ Solo (rp v) V.2.2.1 r t 1 ∧ BNone V.2.1
  | .fin y => y = v 0 + v 1 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- A thread waits only for the meeting, its slot moved past it, to resume at its quit with the
sum of the gather. -/
def WtP (v : Nat → Nat) (t : Tid) (V : SV) : Wait TM TC (Option Nat) → Prop
  | .bar (.rdv (.gathered r _ _ f)) =>
    Solo (rp v) V.2.2.1 r t 1 ∧ BNone V.2.1 ∧ ∀ g, f g = .quit r (tot g)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (c : TC) : SA :=
  fun _ _ _ => pf (IvP v t V c)

/-- A thread's result, when it is `some n`, is the sum. -/
def Po (v : Nat → Nat) (_ : Tid) (_ : Unit) (r : Option Nat) : SA :=
  fun _ _ _ => pf (∀ n, r = some n → n = v 0 + v 1)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (w : Wait TM TC (Option Nat)) : SA :=
  fun _ _ _ => pf (WtP v t V w)

/-- **Every step ends as its assertion says**: the meeting (the meeting rule, and the level rule
across kinds, vacuous without a barrier slot), the quit (no meeting ahead, no exit order), the
end. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : TC) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK SG L (Iv v) (Po v) (Wt' v) i x V (nxOf i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | meet r y =>
    obtain ⟨hi, hy, hS, hB⟩ := hp
    refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
      ⟨rp v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨solo_set _ hS 1, hB, fun _ => rfl⟩, ha⟩⟩
    · intro _ _ _ _ _ _ _ _ b s _ _ hb _
      rw [hB b s] at hb; cases hb
    · rcases hi with h | h <;> simp [h, rp]
  | quit r y =>
    obtain ⟨hy, hS, hB⟩ := hp
    exact ⟨rp v, 1, hS.1,
      .of_not_ahead fun ⟨_, h1, h2, _⟩ => by simp only [rp] at h2; omega,
      ⟨hy, hB, noSlot_unset hS⟩, ha⟩
  | fin y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨fun _ hn => by cases hn; exact hy, ha⟩

/-- **Every step ends as the component allows**: a thread ends holding no slot of either kind. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : SV) (c : TC) (h : IvP v i V c) :
    SyncEndOk V (nxOf i c) := by
  cases c with
  | fin y => exact ⟨bidle_of_bnone h.2.1, idle_of_noSlot h.2.2⟩
  | _ => trivial

/-- **The threads' specification**, of the thread program alone, for inputs `v`: the step
triples from what each step ends in (`nx_ok`, `end_ok`), assertions stable since they read no
memory, and the leave of the meeting: the thread resumes at its quit with the sum. -/
def tspec (v : Nat → Nat) : SyncSpec tprog Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := syncNextAssn (Iv v) (Po v) (Wt' v)
      (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty) L i x V)
      (nxOf i c)).conseq
      (fun o s hi a h => syncNextAssn_of_nxK (end_ok v i V c h.1) (nx_ok v i x V c o s hi a h))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  gathered _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, _, hj, ⟨⟨hS, hB, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨tot_gather v, hS, hB⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-! ## The launch rule -/

/-- A member of a single rendezvous `r` starts with its own slot alone, at position `0`. -/
theorem start_solo {π : RdvProtocol Nat (Nat × Nat) Nat Nat} {r t : Tid} (ht : t ∈ π.slots) :
    Solo π (rdvSlotView (fun _ => π) [r] t) r t 0 := by
  refine ⟨?_, fun r' t' hne => ?_⟩
  · show rdvSlotView _ [r] t [r][0] t = _
    rw [rdvSlotView_getElem _ (show [r].Nodup by simp) (show 0 < [r].length from Nat.zero_lt_one)]
    simp [ht]
  · simp only [rdvSlotView, rdvSelView]
    rw [ite_eq_right]
    rintro ⟨hk, -, rfl⟩
    refine hne ⟨?_, rfl⟩
    simpa using List.idxOf_lt_length_iff.1 hk

/-- **The launch's specification by the language**: the threads' specification, the
rendezvous's protocol `rp v`, no barrier, no resource. -/
def tl (v : Nat → Nat) : SyncLaunchSpec (toy v) Unit where
  ts := tspec v
  y _ := ()
  proto _ := bp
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
    change pf (IvP v ((toy v).tid i) (Perms.empty, slotView (fun _ => bp) _ [],
      rdvSlotView (fun _ => rp v) [ch 0] ((toy v).tid i), 0) (.meet (ch 0) (v i))) a
    rw [slotView_nil]
    have hB : BNone BarView.empty := fun _ _ => rfl
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨⟨Or.inl rfl, by simp [vOf, show (toy v).tid 0 = tA from rfl],
        start_solo (show tA ∈ (rp v).slots by simp [rp]), hB⟩, ha⟩
    · exact ⟨⟨Or.inr rfl, by simp [vOf, show (toy v).tid 1 = tB from rfl, tA_ne_tB.symm],
        start_solo (show tB ∈ (rp v).slots by simp [rp]), hB⟩, ha⟩
  S₀ _ s _ := (tspec v).S (L.get s) ∗ sepAll (List.range 2) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host owns `S₀` at the start, whatever its oracle: the launch has no set-up. -/
theorem own_setup (v : Nat → Nat) (o : Orc) :
    own ((tl v).S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (emp ∗ sepAll [0, 1] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **No barrier or rendezvous fault, a stuck pool's included, under every interleaving of the
launch.** -/
theorem toy_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tl v) po mem₀ mem₀_wf (own_setup v _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg (toy v)) po k i l' (.join t why) k') : False :=
  sync_launch_no_join_fault (tl v) po mem₀ mem₀_wf (own_setup v _) hr he

/-! ## The host's end and the threads' results -/

/-- **The host's end**: once the host has finished, under every interleaving, its status is the
launch's, `none`, and every thread's postcondition is back beside the shared resource. -/
theorem toy_done (v : Nat → Nat) (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done r) :
    r = none ∧ own ((tspec v).S k.mem ∗ sepAll (List.range 2) (tl v).doneR) k.mem :=
  sync_launch_done (tl v) po rfl mem₀ mem₀_wf (own_setup v _) hr hth hd

/-- **The host's end per index**: each thread's postcondition owns nothing, so the shared resource
is back beside nothing per thread. -/
theorem toy_done_of (v : Nat → Nat) (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done r) :
    r = none ∧ own ((tspec v).S k.mem ∗ sepAll (List.range 2) fun _ => emp) k.mem :=
  sync_launch_done_of (tl v) (fun _ _ _ _ _ _ _ _ hp => hp.2) po rfl mem₀ mem₀_wf
    (own_setup v _) hr hth hd

/-- **Each thread ends with the sum**: under every interleaving, a thread finished and not joined
whose result is `some n` (a launched thread's; the host's is `none`) has `n = v 0 + v 1`. From the
launch's invariant after the set-up (`sync_launch_start`) and the pool logic's adequacy. -/
theorem toy_result (v : Nat → Nat) (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)}
    {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {t : Tid} {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get t = some th) (hd : th.status = .done r) (hj : th.joined = false) {n : Nat}
    (hn : r = some n) : n = v 0 + v 1 := by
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

/-! ## A barrier too

The same sum in a launch that also declares a strict barrier of both threads, without exit
order (`toy₂ v`): the host creates the barrier (its child `0`), then the rendezvous (its child `1`),
and spawns the threads, its children `2` and `3`. Thread `i` meets at the rendezvous as before,
then arrives at the barrier (phase `0`, key `[0]`), quits the rendezvous and leaves the barrier
(`exitQuit`, then `exitDrop`), and finishes with `some` of the sum. The barrier's protocol is the
one of the pool logic's test (`SyncRule.bp`), of level `1`, above the rendezvous's `0`: a thread
waits at the meeting holding its barrier slot, whose phase is not over (`RdvCross`); it waits at
the barrier once its rendezvous slot has no meeting ahead (`BarCross`). -/

/-- Thread `A` of the second launch, its thread `0`: the host's child `2`. -/
abbrev tA₂ : Tid := ch 2

/-- Thread `B` of the second launch, its thread `1`: the host's child `3`. -/
abbrev tB₂ : Tid := ch 3

/-- `A` and `B` are distinct. -/
theorem tA₂_ne_tB₂ : tA₂ ≠ tB₂ := by decide

/-- A thread's controls in the second launch, for barrier `b` and rendezvous `r`. -/
inductive TC₂ where
  /-- meet at `r`, bringing `y` -/
  | meet (b r : Tid) (y : Nat)
  /-- arrive at `b`, holding `y` -/
  | arrive (b r : Tid) (y : Nat)
  /-- quit `r`, holding `y` -/
  | quit (b r : Tid) (y : Nat)
  /-- leave `b`, holding `y` -/
  | drop (b : Tid) (y : Nat)
  /-- end with `y` -/
  | fin (y : Nat)

/-- **What a thread's step ends in** in the second launch: the meeting, resuming with the sum of
the gather; the arrival at the barrier; the quit of the rendezvous (`exitQuit`); the leave of the
barrier (`exitDrop`); the end with `some` of its value. -/
def nxOf₂ : Tid → TC₂ → Next TM TM TC₂ (Option Nat)
  | _, .meet b r y =>
    .block (.bar (.rdv (.meet r [] [tA₂, tB₂] [y] .sync fun g => .arrive b r (tot g))))
  | _, .arrive b r y => .block (.bar (.arrive b [0] (.quit b r y)))
  | _, .quit b r y => exitQuit { bars := [b], rdvs := [r] } .unsync (fun _ => .drop b y) (.drop b y)
  | _, .drop b y => exitDrop { bars := [b] } .unsync (fun _ => .fin y) (.fin y)
  | _, .fin y => .done (some y)

/-- The second launch's thread program: pure steps. -/
def tprog₂ : Prog TM TM TErr Nat TC₂ (Option Nat) Unit :=
  { L := L, step := fun i c => pure (nxOf₂ i c), kind := TErr.kind }

/-- **The second launch**, for inputs `v`: a strict barrier of two members, one rendezvous, two
threads, thread `i` meeting with `v i`; the status `none`. -/
def toy₂ (v : Nat → Nat) : Launch TM TM TErr Nat TC₂ (Option Nat) Unit where
  plan := [{ size := 2, strict := true, exitOrd := false }]
  threads := 2
  tp := tprog₂
  init i ids := .meet (ids.getD 0 .root) (ids.getD 1 .root) (v i)
  st _ _ := mem₀
  ok := none
  check := none
  rdvs := [{ strict := true, exitOrd := false }]

-- The threads' ids are the host's children after the barrier and the rendezvous.
example (v : Nat → Nat) : (toy₂ v).tid 0 = tA₂ ∧ (toy₂ v).tid 1 = tB₂ := ⟨rfl, rfl⟩

/-- Thread `t`'s input in the second launch: `A` brings `v 0`, `B` brings `v 1`. -/
def vOf₂ (v : Nat → Nat) (t : Tid) : Nat := if t = tA₂ then v 0 else v 1

/-- What the second launch's meeting gathers: each member's input, in member order. -/
def gath₂ (v : Nat → Nat) : Gather := fixedGather [tA₂, tB₂] fun t => [vOf₂ v t]

/-- **The second launch's rendezvous protocol**: `rp v` with members `A` and `B` of the second
launch. -/
def rp₂ (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA₂, tB₂]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem _ := [tA₂, tB₂]
  pre _ t w := pf (w = [vOf₂ v t])
  post _ _ g := pf (g = gath₂ v)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

/-- What a member computes from the meeting: the sum of the two inputs. -/
theorem tot_gather₂ (v : Nat → Nat) : tot (gath₂ v) = v 0 + v 1 := by
  simp [tot, gath₂, fixedGather, vOf₂, tA₂_ne_tB₂.symm]

/-- The combined component over the toy for the second launch's controls. -/
abbrev SG₂ := syncGhost (σ := TM) (μ := TM) (E := Nat) (C := TC₂) (R := Option Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit

/-- A barrier slot alone, dropped: no barrier slot. -/
theorem bnone_unset {W : BarView Nat (Nat × Nat) Nat Nat} {b : Tid} {s n : Nat}
    (hS : BSolo W b s n) : BNone (W.set b s none) := fun b' s' => by
  by_cases h : b' = b ∧ s' = s
  · simp only [BarView.set, ite_eq_left h]
  · simp only [BarView.set, ite_eq_right h]; exact hS.2 b' s' h

/-- What thread `t` knows at a control of the second launch, with view `V`: before the meeting, it
is `A` or `B`, brings its input, holds its rendezvous slot alone at position `0` and one barrier
slot alone at phase `0`; before the arrival, its value is the sum and its rendezvous slot is past
the meeting; before the quit, its barrier slot is past the phase too; before the leave, it holds
no rendezvous slot; at its end, no slot of either kind. -/
def IvP₂ (v : Nat → Nat) (t : Tid) (V : SV) : TC₂ → Prop
  | .meet b r y => (t = tA₂ ∨ t = tB₂) ∧ y = vOf₂ v t ∧ Solo (rp₂ v) V.2.2.1 r t 0 ∧
      ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .arrive b r y => y = v 0 + v 1 ∧ Solo (rp₂ v) V.2.2.1 r t 1 ∧
      ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .quit b r y => y = v 0 + v 1 ∧ Solo (rp₂ v) V.2.2.1 r t 1 ∧ ∃ s, BSolo V.2.1 b s 1
  | .drop b y => y = v 0 + v 1 ∧ NoSlot V.2.2.1 ∧ ∃ s, BSolo V.2.1 b s 1
  | .fin y => y = v 0 + v 1 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- A thread of the second launch waits for the meeting, to resume at its arrival with the sum of
the gather; or for the barrier's phase, to resume at its quit with the sum. -/
def WtP₂ (v : Nat → Nat) (t : Tid) (V : SV) : Wait TM TC₂ (Option Nat) → Prop
  | .bar (.rdv (.gathered r _ _ f)) => Solo (rp₂ v) V.2.2.1 r t 1 ∧
      ∃ b s, s < 2 ∧ BSolo V.2.1 b s 0 ∧ ∀ g, f g = .arrive b r (tot g)
  | .bar (.phase b _ c) => ∃ r, c = .quit b r (v 0 + v 1) ∧ Solo (rp₂ v) V.2.2.1 r t 1 ∧
      ∃ s, BSolo V.2.1 b s 1
  | _ => False

/-- The second launch's thread assertions: what they know, owning nothing. -/
def Iv₂ (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (c : TC₂) : SA :=
  fun _ _ _ => pf (IvP₂ v t V c)

/-- The second launch's thread assertions when blocked, owning nothing. -/
def Wt₂ (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (w : Wait TM TC₂ (Option Nat)) : SA :=
  fun _ _ _ => pf (WtP₂ v t V w)

/-- **Every step of the second launch's threads ends as its assertion says**: the meeting (the
level rule across kinds: the barrier slot held is of a higher level), the arrival (the phase rule,
and no meeting ahead), the quit, the leave, the end. -/
theorem nx_ok₂ (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : TC₂) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv₂ v i x V c o s hi a) :
    nxK SG₂ L (Iv₂ v) (Po v) (Wt₂ v) i x V (nxOf₂ i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | meet b r y =>
    obtain ⟨hi, hy, hS, sl, hsl, hB⟩ := hp
    refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
      ⟨rp₂ v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨solo_set _ hS 1, b, sl, hsl, hB, fun _ => rfl⟩, ha⟩⟩
    · -- the level rule across kinds: the barrier slot held is of a higher level
      intro π p _ hp' _ _ _ _ b' s' π' n' hb' _
      rw [hS.1] at hp'
      cases hp'
      rw [bsolo_proto hB hb']
      exact Nat.zero_lt_one
    · rcases hi with h | h <;> simp [h, rp₂]
  | arrive b r y =>
    obtain ⟨rfl, hR, sl, hsl, hB⟩ := hp
    refine ⟨?_, rfl, sl, bp, 0, hB.1, hsl, Nat.one_pos, fun _ => rfl, bsolo_levelOk hB _, rfl, rfl,
    BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl, ⟨r, rfl, hR, sl, bsolo_set hB 1⟩, ha⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r' t' π' p h'
    exact π'.above_of_not_ahead (idle_of_solo (rp₂ v) hR r' t' π' p h') _
  | quit b r y =>
    obtain ⟨hy, hS, hB⟩ := hp
    exact ⟨rp₂ v, 1, hS.1,
      .of_not_ahead fun ⟨_, h1, h2, _⟩ => by simp only [rp₂] at h2; omega,
      ⟨hy, noSlot_unset hS, hB⟩, ha⟩
  | drop b y =>
    obtain ⟨hy, hN, sl, hB⟩ := hp
    exact ⟨sl, bp, hB.1, rfl, fun s' hne => hB.2 b s' fun h => hne h.2, ⟨hy, bnone_unset hB, hN⟩,
      ha⟩
  | fin y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨fun _ hn => by cases hn; exact hy, ha⟩

/-- Every step of the second launch's threads ends as the component allows. -/
theorem end_ok₂ (v : Nat → Nat) (i : Tid) (V : SV) (c : TC₂) (h : IvP₂ v i V c) :
    SyncEndOk V (nxOf₂ i c) := by
  cases c with
  | fin y => exact ⟨bidle_of_bnone h.2.1, idle_of_noSlot h.2.2⟩
  | _ => trivial

/-- **The second launch's thread specification**: the step triples (`nx_ok₂`, `end_ok₂`), stable
assertions, the barrier's leave (the thread resumes at its quit) and the meeting's (it resumes at
its arrival with the sum). -/
def tspec₂ (v : Nat → Nat) : SyncSpec tprog₂ Unit where
  S := S0
  Inv := Iv₂ v
  Post := Po v
  Wt := Wt₂ v
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := syncNextAssn (Iv₂ v) (Po v) (Wt₂ v)
      (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty) L i x V)
      (nxOf₂ i c)).conseq
      (fun o s hi a h => syncNextAssn_of_nxK (end_ok₂ v i V c h.1) (nx_ok₂ v i x V c o s hi a h))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  leave _ _ _ _ _ _ _ _ _ _ _ _ hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, _, hj, ⟨⟨r, rfl, hR, sl', hB⟩, he⟩, hp⟩ := ha
    obtain rfl := bsolo_proto hB hv
    refine ⟨⟨rfl, hR, sl', hB⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp
  gathered _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, _, hj, ⟨⟨hS, b, sl, hsl, hB, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨tot_gather₂ v, hS, sl, hsl, hB⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-- Thread `i` starts with slot `i` of the single barrier `b` alone, at phase `0`. -/
theorem start_bsolo {b : Tid} {i : Nat} :
    BSolo (slotView (fun _ => bp) (fun k s => (if k = 0 then some i else none) = some s) [b])
      b i 0 := by
  refine ⟨?_, fun b' s' hne => ?_⟩
  · show slotView _ _ [b] [b][0] i = _
    rw [slotView_getElem _ (show [b].Nodup by simp) (show 0 < [b].length from Nat.zero_lt_one)]
    simp
  · by_cases hm : b' = b
    · subst hm
      rw [show slotView _ _ [b'] b' s' = slotView _ _ [b'] [b'][0] s' from rfl,
        slotView_getElem _ (show [b'].Nodup by simp) (show 0 < [b'].length from Nat.zero_lt_one)]
      have : s' ≠ i := fun h => hne ⟨rfl, h⟩
      simp [Ne.symm this]
    · exact slotView_not_mem _ (by simpa using hm) s'

/-- **The second launch's specification by the language**: thread `i` holds slot `i` of the
barrier, of protocol `bp`, and its own slot of the rendezvous, of protocol `rp₂ v`; no resource. -/
def tl₂ (v : Nat → Nat) : SyncLaunchSpec (toy₂ v) Unit where
  ts := tspec₂ v
  y _ := ()
  proto _ := bp
  slot i k := if k = 0 then some i else none
  pre _ := emp
  proto_ok k b hb := by
    match k with
    | 0 => simp [toy₂] at hb; subst hb; exact ⟨rfl, rfl, by decide⟩
    | k + 1 => simp [toy₂] at hb
  slot_lt i k s hi h := by
    change i < 2 at hi
    split at h
    · rename_i hk; subst hk; cases h; exact ⟨Nat.zero_lt_one, hi⟩
    · cases h
  slot_inj i i' k s _ _ h h' := by
    by_cases hk : k = 0 <;> simp [hk] at h h' <;> omega
  slot_all k s hk hs := by
    change k < 1 at hk
    change s < 2 at hs
    exact ⟨s, hs, by simp [show k = 0 by omega]⟩
  rproto _ := rp₂ v
  rproto_ok k r hr := by
    match k with
    | 0 => simp [toy₂] at hr; subst hr; exact ⟨rfl, rfl⟩
    | k + 1 => simp [toy₂] at hr
  rmembers _ t _ ht := by
    change t ∈ [tA₂, tB₂] at ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨0, Nat.zero_lt_two, rfl⟩
    · exact ⟨1, Nat.one_lt_two, rfl⟩
  start i ids o m a hi _ _ hids ha := by
    change List.drop 1 ids = [ch 1] at hids
    obtain _ | ⟨b, rest⟩ := ids
    · cases hids
    change rest = [ch 1] at hids
    subst hids
    change i < 2 at hi
    change pf (IvP₂ v ((toy₂ v).tid i) (Perms.empty,
      slotView (fun _ => bp) (fun k s => (if k = 0 then some i else none) = some s) [b],
      rdvSlotView (fun _ => rp₂ v) [ch 1] ((toy₂ v).tid i), 0) (.meet b (ch 1) (v i))) a
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨⟨Or.inl rfl, by simp [vOf₂, show (toy₂ v).tid 0 = tA₂ from rfl],
        start_solo (show tA₂ ∈ (rp₂ v).slots by simp [rp₂]), 0, Nat.zero_lt_two, start_bsolo⟩,
        ha⟩
    · exact ⟨⟨Or.inr rfl, by simp [vOf₂, show (toy₂ v).tid 1 = tB₂ from rfl, tA₂_ne_tB₂.symm],
        start_solo (show tB₂ ∈ (rp₂ v).slots by simp [rp₂]), 1, Nat.one_lt_two, start_bsolo⟩,
        ha⟩
  S₀ _ s _ := (tspec₂ v).S (L.get s) ∗ sepAll (List.range 2) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host of the second launch owns `S₀` at the start, whatever its oracle. -/
theorem own_setup₂ (v : Nat → Nat) (o : Orc) :
    own ((tl₂ v).S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (emp ∗ sepAll [0, 1] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **No barrier or rendezvous fault, a stuck pool's included, under every interleaving of the
second launch.** -/
theorem toy₂_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC₂) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy₂ v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy₂ v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tl₂ v) po mem₀ mem₀_wf (own_setup₂ v _) hr he

/-- **The host's end in the second launch**: its status is `none`, every thread's postcondition
back beside the shared resource. -/
theorem toy₂_done_of (v : Nat → Nat) (po : POrc)
    {k : Cfg TM TM Nat (LaunchCtl TC₂) (Option Nat)} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy₂ v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC₂) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done r) :
    r = none ∧ own ((tspec₂ v).S k.mem ∗ sepAll (List.range 2) fun _ => emp) k.mem :=
  sync_launch_done_of (tl₂ v) (fun _ _ _ _ _ _ _ _ hp => hp.2) po rfl mem₀ mem₀_wf
    (own_setup₂ v _) hr hth hd

/-- **Each thread of the second launch ends with the sum**, under every interleaving. -/
theorem toy₂_result (v : Nat → Nat) (po : POrc)
    {k : Cfg TM TM Nat (LaunchCtl TC₂) (Option Nat)} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy₂ v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {t : Tid} {th : Thr TM TM Nat (LaunchCtl TC₂) (Option Nat)} {r : Option Nat}
    (hth : k.get t = some th) (hd : th.status = .done r) (hj : th.joined = false) {n : Nat}
    (hn : r = some n) : n = v 0 + v 1 := by
  rcases sync_launch_start (tl₂ v) po mem₀ mem₀_wf (own_setup₂ v _) hr with
    rfl | ⟨_, _, hck, -, -⟩ | ⟨_, _, _, _, -, h₀, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · cases hck
  · obtain ⟨x, -, hown⟩ := adequacy_done (syncLaunchSpec (tl₂ v)).toSyncPSpec h₀ hr' hth hd hj
    cases x with
    | host =>
      have h1 : r = (toy₂ v).ok := own_elim hown fun _ h => h.1
      rw [hn] at h1; cases h1
    | thread _ => exact own_elim hown fun _ h => h.1 n hn

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_done' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done_of

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_result

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy₂_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy₂_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy₂_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy₂_done_of

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy₂_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy₂_result

/-! ## Over a geometry

The first launch (`toy v`) is the launch of a geometry (`geo`): one level, of one unit of two
threads, with one rendezvous per unit, strict and without exit order (the level's defaults), and no
barrier. The language's specification over the geometry (`tlg v`, a `GeoSyncLaunchSpec`) asks the
rendezvous's protocol over the unit's members (`Geometry.members`) and the threads' start at the
geometry's ids (`Geometry.tidOf`); `GeoSyncLaunchSpec.toSyncLaunchSpec` gives the launch's
specification, with the same theorems (`toy_geo_no_bar_fault`, `toy_geo_result`). -/

/-- **The geometry**: one level, of one unit of two threads, one rendezvous per unit. -/
def geo : Geometry :=
  ⟨[{ ext := [2], strict := false, exitOrd := false, rdvs := 1, rdvStrict := true,
      rdvExitOrd := false }]⟩

-- The launch creates the geometry's barriers and rendezvous and spawns its threads.
example (v : Nat → Nat) : (toy v).plan = geo.barPlan ∧ (toy v).rdvs = geo.rdvPlan ∧
    (toy v).threads = geo.threads := ⟨rfl, rfl, rfl⟩

-- Its counts, its threads' ids, its unit's members, its rendezvous.
example : geo.threads = 2 ∧ geo.nbars = 0 ∧ geo.nrdvs = 1 ∧ geo.nobjs = 1 := by decide
example : geo.tidOf 0 = tA ∧ geo.tidOf 1 = tB := ⟨rfl, rfl⟩
example : geo.members 0 0 = [tA, tB] ∧ geo.members 0 1 = [tA, tB] := by decide
example : geo.rdvNum 0 0 0 = 0 ∧ geo.rdv 0 1 0 = ch 0 ∧ geo.rdvsOf 1 = [ch 0] := by decide
#guard geo.rdvAt 0 == some (0, 0, 0)
#guard geo.rdvAt 1 == none
#guard geo.rdvsIn [ch 0] 1 == [ch 0]

/-- **The launch's specification over the geometry**: as `tl v`, with the rendezvous's protocol
`rp v`, whose members are the unit's. -/
def tlg (v : Nat → Nat) : GeoSyncLaunchSpec (toy v) geo Unit where
  plan_eq := rfl
  rdvs_eq := rfl
  threads_eq := rfl
  threads_pos := by decide
  ts := tspec v
  y _ := ()
  proto _ := bp
  pre _ := emp
  proto_ok l _ j hl _ hj := by
    obtain rfl : l = 0 := by have : l < 1 := hl; omega
    exact absurd hj (Nat.not_lt_zero j)
  rproto _ := rp v
  rproto_ok l i _ hl hi _ := by
    obtain rfl : l = 0 := by have : l < 1 := hl; omega
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have : i < 2 := hi; omega
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  start i ids o m a hi _ _ hids ha := by
    change ids = [ch 0] at hids
    subst hids
    change i < 2 at hi
    change pf (IvP v (geo.tidOf i) (Perms.empty, slotView (fun _ => bp) _ [],
      rdvSlotView (fun _ => rp v) [ch 0] (geo.tidOf i), 0) (.meet (ch 0) (v i))) a
    rw [slotView_nil]
    have hB : BNone BarView.empty := fun _ _ => rfl
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨⟨Or.inl rfl, by simp [vOf, show geo.tidOf 0 = tA from rfl],
        start_solo (show tA ∈ (rp v).slots by simp [rp]), hB⟩, ha⟩
    · exact ⟨⟨Or.inr rfl, by simp [vOf, show geo.tidOf 1 = tB from rfl, tA_ne_tB.symm],
        start_solo (show tB ∈ (rp v).slots by simp [rp]), hB⟩, ha⟩
  S₀ _ s _ := (tspec v).S (L.get s) ∗ sepAll (List.range 2) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

-- Thread `A` holds its own slot of the rendezvous, at position `0` (`rdvView_rdv`).
example (v : Nat → Nat) (t : Tid) :
    rdvSlotView (tlg v).rproto [ch 0] tA (ch 0) t = if t = tA then some (rp v, 0) else none :=
  (tlg v).rdvView_rdv (l := 0) (i := 0) (j := 0) (by decide) (by decide) (by decide) t

/-- **No barrier or rendezvous fault, a stuck pool's included**, from the specification over the
geometry. -/
theorem toy_geo_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tlg v).toSyncLaunchSpec po mem₀ mem₀_wf (own_setup v _) hr he

/-- **Each thread ends with the sum**, from the specification over the geometry, as
`toy_result`. -/
theorem toy_geo_result (v : Nat → Nat) (po : POrc)
    {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {t : Tid} {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get t = some th) (hd : th.status = .done r) (hj : th.joined = false) {n : Nat}
    (hn : r = some n) : n = v 0 + v 1 := by
  rcases sync_launch_start (tlg v).toSyncLaunchSpec po mem₀ mem₀_wf (own_setup v _) hr with
    rfl | ⟨_, _, hck, -, -⟩ | ⟨_, _, _, _, -, h₀, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · cases hck
  · obtain ⟨x, -, hown⟩ :=
      adequacy_done (syncLaunchSpec (tlg v).toSyncLaunchSpec).toSyncPSpec h₀ hr' hth hd hj
    cases x with
    | host =>
      have h1 : r = (toy v).ok := own_elim hown fun _ h => h.1
      rw [hn] at h1; cases h1
    | thread _ => exact own_elim hown fun _ h => h.1 n hn

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_geo_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_geo_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_geo_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_geo_result

/-! ## Safety by kind

The first launch with errors by kind (`tlK v`): its threads' specification (`tspecK v`) is `tspec v`
whose error assertion is `kindQE` of the thread program's classifier (`TErr.kind`) and a trap
assertion that asks nothing (`trapQ`), and the set-up's error assertion is the same. The
hypotheses of safety by kind hold by `rfl`, so every thread error of the launch, under every
interleaving, has an allowed kind (`toy_safety_kind`, and `toy_safety_kind_ready` from the
configuration after the set-up). The thread program errs nowhere, so its triples are `tspec v`'s,
their error assertion weakened. -/

/-- The trap assertion of the specifications by kind: a trap asks nothing. -/
def trapQ : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat := fun _ _ _ _ => True

/-- **The threads' specification with errors by kind**: `tspec v`, its error assertion `kindQE` of
the thread program's classifier at every index, view and control; its triples are `tspec v`'s,
whose error assertion, `False`, is stronger. -/
def tspecK (v : Nat → Nat) : SyncSpec tprog Unit :=
  { tspec v with
    QE := fun _ _ _ _ => kindQE tprog.kind trapQ
    triple := fun i x V c => ((tspec v).triple i x V c).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => False.elim h) }

/-- **The launch's specification with errors by kind**: `tl v` over `tspecK v`, the set-up's error
assertion `kindQE` of the thread program's classifier too. -/
def tlK (v : Nat → Nat) : SyncLaunchSpec (toy v) Unit :=
  { tl v with
    ts := tspecK v
    QE₀ := kindQE tprog.kind trapQ
    setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h }

-- The invariant after the set-up, the host alone at its first creation (`SyncSpec.init` at the
-- launch's specification).
example (v : Nat → Nat) (po : POrc) :
    PInv (syncLaunchSpec (tlK v)).toSyncPSpec po (syncStart Unit Nat (Nat × Nat) Nat Nat)
      (afterSetup mem₀ mem₀ [] : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)) :=
  SyncSpec.init (syncLaunchSpec (tlK v)) po (s₀ := mem₀) (c₀ := LaunchCtl.create [])
    LaunchIdx.host mem₀_wf (own_mono (fun r hr => sep_mono (fun _ ha => ⟨rfl, Nat.zero_le _,
      by simp, by simp, rfl, by rw [List.take_nil, slotView_nil],
      by rw [List.drop_nil, rdvSelView_nil], rfl, ha⟩) r hr) (own_setup v (po.thr .root)))

/-- **Every thread error has an allowed kind, under every interleaving of the launch**: safety by
kind at `tlK v`, whose error assertions are `kindQE` by definition. -/
theorem toy_safety_kind (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i : Tid}
    {e : TErr} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.err e) k') : (TErr.kind e).allowed = true :=
  sync_launch_safety_kind (tlK v) (fun _ _ _ _ => rfl) rfl po mem₀ mem₀_wf
    (own_setup v (po.thr .root)) hr he

/-- **Every thread error has an allowed kind after the set-up**: from the host's first creation,
where it owns the threads' resources (`own_setup`), under every interleaving. -/
theorem toy_safety_kind_ready (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i : Tid}
    {e : TErr} (hr : Reach (launchProg (toy v)) po (afterSetup mem₀ mem₀ []) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.err e) k') : (TErr.kind e).allowed = true :=
  sync_launch_safety_kind_ready (tlK v) (fun _ _ _ _ => rfl) po mem₀ [] mem₀_wf
    (own_setup v (po.thr .root)) hr he

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_safety_kind' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_safety_kind

/--
info: 'FVM.Tests.GpuKit.LogicSync.toy_safety_kind_ready' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_safety_kind_ready

/-! ## Runs of the launches

The launch theorems hold of every interleaving, so they would hold of a launch whose threads never
finish too. These runs show that both launches finish: the scheduler-driven run of each from the
host's first configuration (`launchOuts`), at the inputs `10` and `11` (`v₀`), stops with no fault
under three schedules, with the host finished at the launch's status, `none`, and both threads at
`some` of the sum, `21`. The schedules give three interleavings (`launchTags`): the host runs until
it waits on its first join, then always the first ready thread, so `A` meets first; a thread runs
as soon as it is spawned, before the host goes on; the host runs until it waits, then the second
ready thread, so `B` meets first. -/

/-- The runs' inputs: thread `0` brings `10`, thread `1` brings `11`. -/
def v₀ : Nat → Nat := fun n => n + 10

/-- **The results of the threads `ts`** when the scheduler-driven run of the launch `lc` from the
host's first configuration, under schedule `sch`, stops: `some r` for a thread finished with `r`,
`none` for one not finished; `[]` if the run stops in a fault. -/
def launchOuts {C' : Type} (lc : Launch TM TM TErr Nat C' (Option Nat) Unit) (ts : List Tid)
    (sch : List Nat) : List (Option (Option Nat)) :=
  match run (launchProg lc) ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩
      (Cfg.init mem₀ mem₀ .setup) with
  | .ret _ (.ok (), k) => ts.map fun t => (k.get t).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => []

/-- **The threads of a run's events, in order**: the thread of each event of the trace of the run
of `launchOuts`. -/
def launchTags {C' : Type} (lc : Launch TM TM TErr Nat C' (Option Nat) Unit) (sch : List Nat) :
    List Tid :=
  match run (launchProg lc) ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩
      (Cfg.init mem₀ mem₀ .setup) with
  | .ret l _ => l.map (·.1)
  | _ => []

-- the first launch: the host ends with `none`, both threads with `some 21`, under three schedules
#guard launchOuts (toy v₀) [.root, tA, tB] [] == [some none, some (some 21), some (some 21)]
#guard launchOuts (toy v₀) [.root, tA, tB] (.replicate 20 1) ==
  [some none, some (some 21), some (some 21)]
#guard launchOuts (toy v₀) [.root, tA, tB] (.replicate 8 0 ++ .replicate 20 1) ==
  [some none, some (some 21), some (some 21)]
-- three interleavings: `A` acts first under the first schedule, `B` under the third
#guard [launchTags (toy v₀) [], launchTags (toy v₀) (.replicate 20 1),
  launchTags (toy v₀) (.replicate 8 0 ++ .replicate 20 1)].Nodup
#guard (launchTags (toy v₀) []).find? (· != .root) == some tA
#guard (launchTags (toy v₀) (.replicate 8 0 ++ .replicate 20 1)).find? (· != .root) == some tB

-- the second launch, whose host has one more object to create: the same ends
#guard launchOuts (toy₂ v₀) [.root, tA₂, tB₂] [] == [some none, some (some 21), some (some 21)]
#guard launchOuts (toy₂ v₀) [.root, tA₂, tB₂] (.replicate 20 1) ==
  [some none, some (some 21), some (some 21)]
#guard launchOuts (toy₂ v₀) [.root, tA₂, tB₂] (.replicate 10 0 ++ .replicate 20 1) ==
  [some none, some (some 21), some (some 21)]
#guard [launchTags (toy₂ v₀) [], launchTags (toy₂ v₀) (.replicate 20 1),
  launchTags (toy₂ v₀) (.replicate 10 0 ++ .replicate 20 1)].Nodup
#guard (launchTags (toy₂ v₀) []).find? (· != .root) == some tA₂
#guard (launchTags (toy₂ v₀) (.replicate 10 0 ++ .replicate 20 1)).find? (· != .root) == some tB₂

end FVM.Tests.GpuKit.LogicSync
