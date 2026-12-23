import FVM.Libraries.Memory.Binding.DRF.Rule
import FVM.Libraries.Memory.Binding.DRF.FreeRead
import FVM.Tests.Memory.Binding.DRF.LockCheck
import FVM.Tests.Memory.Binding.DRF.Basic
import FVM.Tests.Memory.Binding.RaceVal
import FVM.Tests.Memory.Binding.DRF.Binding

/-!
# Tests of DRF-SC with causal edges: a read before an unordered spawn

Thread `0` writes `z := 1` (SC, location `2`), reads `y` (location `0`), then spawns thread `1`
unordered; thread `1` writes `y := 1`, then reads `z = 0` (SC). Reads with no source follow
`Sourceless.anyValue`.

* **No SC graph has these labels** (`cau_not_sc`), whatever the read of `y` returns or reads from
  and whatever the coherence: SC's order puts `y := 1` before the read of `z`, that read before
  `z := 1` (it reads no write), and `z := 1` before the read of `y`. The read of `y` then reads
  `y := 1`, or reads nothing and comes before it; the first closes a cycle through the causal edge
  from the spawn to `y := 1`, the second a cycle of SC's order. **Nor has a revaluation that keeps
  the read of `z`** (`cau_reval_not_sc`): it keeps every label `cau_not_sc` asks.
* **Under the race rule, `y` plain** (`cauR`, both reads sourceless): the unordered spawn orders
  nothing, so the read of `y` and `y := 1` race (`cauR_racyA`, `cauR_racy`); RC11 accepts the graph
  (`cauR_wf`, `cauR_rc11`), and so does the rule (`cauR_rule`): the racing read has no source and
  the graph is its own revaluation. With no ordered location and no gate read the fragment and the
  order hold (`cauR_lock`, `cauR_ord`); the spawn is a causal edge (`cauR_cau`). The hypothesis of
  `drf_sc_ruleA` asks the causal axiom of the execution, which `cauR` keeps (its racing read takes
  no write), SC but for the axiom of the revaluation, which `cauR` is, and RC11 under the rule,
  which accepts `cauR`: so it sees `cauR`, and fails on these labels (`cauR_not_hyp`), since the
  theorem applies to `cauR`. Asked of the
  revaluation instead, the axiom would make the hypothesis hold vacuously on these labels: the read
  of `z` races with nothing, every access to `z` being SC (`cau_z_not_racy`), so a revaluation
  keeps it and is not SC (`cau_reval_not_sc`).
* **Free reads, `y` relaxed and ordered** (`cauF`, `ordY`; the read of `y` is the free read): the
  graph is race-free (`cauF_free`), RC11 accepts it (`cauF_wf`, `cauF_rc11`), the fragment and the
  order hold (`cauF_lock`, `cauF_ord`), no reads-from edge is an apart race since there is none
  (`cauF_rfApartFree`), and the spawn is a causal edge (`cauF_cau`). No revaluation of the free read
  is SC (`cauF_no_reval`). The free read reaches the spawn along program order (`cauF_reach`), so
  the graph breaks the hypothesis of `drf_sc_lock_free_nogateA` on causal edges; without it the
  theorem would be false: applied to `cauF`, it forces the free read to reach a causal edge's source
  (`cauF_needs_hfc`).
* **A free read after the unordered spawn** (`cauS`): the same events, the spawn before the free
  read. RC11 accepts the graph and SC does not (`cauS_rc11`, `cauS_not_sc`); it is race-free, in the
  fragment and ordered, has a causal edge (`cauS_cau`), and its free read reaches no causal edge's
  source (`cauS_hfc`), so `drf_sc_lock_free_nogateA` gives an SC revaluation (`cauS_reval`): the
  free read takes `y := 1`, which the spawn precedes.
* **SC without the causal axiom** (`noAxThr`, `noAxR`; memories start at `0`): thread `0` reads
  `f = 1` (SC, location `0`), writes `d := 1` (plain, location `1`), then spawns thread `1`
  unordered; thread `1` writes `f := 1` (SC), then reads `d = 0` (plain). Dropping the axiom from
  the hypothesis altogether asks more than needed. Without it the hypothesis fails on these labels
  (`noAx_racy`): `noAxR`, where the read of `f` reads `f := 1` and that of `d` has no source, is
  its own revaluation, SC but for the axiom (`f := 1`, the read of `f`, the read of `d`, `d := 1`,
  the spawn), and the read of `d` races with `d := 1`, the spawn ordering nothing. With it the
  hypothesis holds, vacuously (`ax_hyp`): the read of `f` races with nothing (`noAx_f_not_racy`),
  so it keeps its source, which the initial value `0` makes `f := 1`; that write follows the spawn
  causally, and the read of `f` comes before the spawn.
* **A race-free program that writes plainly after an SC read** (`badThr`; memories start at `0`):
  thread `0` writes `z := 1` (SC), reads `y` (SC), then spawns thread `1` unordered; thread `1`
  writes `y := 1` (SC), reads `z` (SC) into `r`, and, if `r = 0`, writes `y := 2` (plain). The run
  with `r = 1` is race-free (`goodH_free`). The run with `r = 0` (`badH`) races, the read of `y`
  with `y := 2` (`badH_racyA`), but neither RC11 nor SC accepts it or a revaluation of it
  (`rc11_rejects`, `sc_rejects`): `y := 1` comes before the read of `z`, that read before `z := 1`
  (it reads no write), and `z := 1` before the read of `y`, which then reads a write of thread `1`,
  closing a cycle through the causal edge, or reads none and comes before `y := 1`, closing a cycle
  of the partial SC order. So the program is race-free under both. The hypothesis without the
  model premise fails on the labels of `badH` (`bad_not_hyp`): `badH` keeps the causal axiom, and
  its revaluation where the read of `y` reads `y := 1` is SC but for the axiom (`badH_rule`). With
  the premise the hypothesis holds on the program's two label sets (`bad_hyp`): the read of `z`
  races with nothing (`bad_z_not_racy`), so a revaluation keeps it, and no RC11-consistent graph
  has those labels (`bad_not_rc11`, `bad_reval_not_rc11`).
* **Message passing across an unordered spawn** (`posG`; memories start at `0`): thread `0` writes
  `d := 1` (plain), then `f := 1` (SC), then spawns thread `1` unordered; thread `1` reads `f = 1`
  (SC), then `d = 1` (plain). The hypothesis over SC executions but for the causal axiom holds on
  these labels for every execution (`pos_hyp`): the read of `f` races with nothing and, under
  initial values, reads `f := 1`, which synchronises with it, so `d := 1` happens before the read
  of `d`; the causal premise is not used. It is not vacuous (`pos_nonvacuous`: `posG` meets every
  premise and has a causal edge), and DRF-SC under the rule applies (`pos_drf`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_holds_of_check)

open _root_.FVM.Memory.Binding.DRF (raceFree_of_check racy_of_check raceFreeA_of_check racyA_of_check scModes_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Cau

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF
open _root_.FVM.Memory.Binding.RaceVal (racyOk_of_check racyRead_of_check)

/-! ## No SC graph -/

/-- thread `0` writes `z := 1` (SC), reads `y` (mode `m`, value `v`), then spawns thread `1`
unordered; thread `1` writes `y := 1` (mode `m`), then reads `z = 0` (SC) -/
def cauThr (m : Mo) (v : Nat) : Thr :=
  [[.wr .sc 2 1, .rd m 0 v, .spawn 1 .unsync], [.wr m 0 1, .rd .sc 2 0]]

/-- **No SC graph has these labels**, whatever the read of `y` returns or reads from and whatever
the coherence. -/
theorem cau_not_sc {m : Mo} {H : Gr} (hW : H.Wf)
    (h0 : H.lab ⟨0, 0⟩ = some (.wr .sc 2 1)) (h1 : ∃ v, H.lab ⟨0, 1⟩ = some (.rd m 0 v))
    (h2 : H.lab ⟨0, 2⟩ = some (.spawn 1 .unsync))
    (h3 : H.lab ⟨1, 0⟩ = some (.wr m 0 1)) (h4 : H.lab ⟨1, 1⟩ = some (.rd .sc 2 0))
    (hw : ∀ e, H.isW e → e = ⟨0, 0⟩ ∨ e = ⟨1, 0⟩) : ¬ sc.cons .anyValue H := by
  intro hsc
  obtain ⟨v, h1⟩ := h1
  have hac := SC.acyclic_of_cons hsc
  have hpc : Acyclic H.porfc := acyclic_porfc_of
    (Acyclic.mono (RE.porf_sub SC.po_sub_ord fun _ _ h => .inr (.inl h)) (acyclic_plus_iff.mpr hac))
    (hsc.2.2 _ (by simp [SC.cat]))
  have loc1 : H.loc? ⟨0, 1⟩ = some 0 := by simp [Graph.loc?, h1, Lab.loc?]
  have loc3 : H.loc? ⟨1, 0⟩ = some 0 := by simp [Graph.loc?, h3, Lab.loc?]
  have loc0 : H.loc? ⟨0, 0⟩ = some 2 := by simp [Graph.loc?, h0, Lab.loc?]
  have loc4 : H.loc? ⟨1, 1⟩ = some 2 := by simp [Graph.loc?, h4, Lab.loc?]
  have po01 : H.po ⟨0, 0⟩ ⟨0, 1⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h1⟩))
  have po12 : H.po ⟨0, 1⟩ ⟨0, 2⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h2⟩))
  have po34 : H.po ⟨1, 0⟩ ⟨1, 1⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h4⟩))
  have hcau : H.cau ⟨0, 2⟩ ⟨1, 0⟩ := ⟨_, _, h2, h3, by cases m <;> decide⟩
  -- the read of `z` reads no write: `z := 1` writes another value, `y := 1` another location
  have hz : H.rf ⟨1, 1⟩ = none := by
    cases hr : H.rf ⟨1, 1⟩ with
    | none => rfl
    | some w =>
      obtain ⟨-, hwW, x, hx1, hx2⟩ := hW.rf_dom _ _ hr
      rcases hw w hwW with rfl | rfl
      · have := hsc.1 _ _ hr
        simp [h4, h0, Lab.rval?, Lab.wval?] at this
      · rw [loc4] at hx1; rw [loc3] at hx2; cases hx1; cases hx2
  have fr40 : (RE.frAll : RE Mo Nat Nat Empty).den H ⟨1, 1⟩ ⟨0, 0⟩ :=
    .inr ⟨by decide, hz, ⟨_, h4, rfl⟩, ⟨_, h0, rfl⟩, ⟨2, loc4, loc0⟩⟩
  cases hr : H.rf ⟨0, 1⟩ with
  | none =>
    -- the read of `y` comes before `y := 1`: a cycle of SC's order
    have fr13 : (RE.frAll : RE Mo Nat Nat Empty).den H ⟨0, 1⟩ ⟨1, 0⟩ :=
      .inr ⟨by decide, hr, ⟨_, h1, rfl⟩, ⟨_, h3, rfl⟩, ⟨0, loc1, loc3⟩⟩
    exact hac _ (.tail (.tail (.tail (.single (SC.frAll_sub_ord _ _ fr13))
      (SC.po_sub_ord _ _ po34)) (SC.frAll_sub_ord _ _ fr40)) (SC.po_sub_ord _ _ po01))
  | some w =>
    -- the read of `y` reads `y := 1`: a cycle through the causal edge
    obtain ⟨-, hwW, x, hx1, hx2⟩ := hW.rf_dom _ _ hr
    rcases hw w hwW with rfl | rfl
    · rw [loc1] at hx1; rw [loc0] at hx2; cases hx1; cases hx2
    · exact hpc _ (.tail (.tail (.single (.inl (.inl po12))) (.inr hcau)) (.inl (.inr hr)))

/-- A graph with the labels of `cauThr m v` writes only `z := 1` and `y := 1`. -/
theorem cau_writes {m : Mo} {v : Nat} {H : Gr} (hl : H.lab = (mkG (cauThr m v) [] []).lab) :
    ∀ e, H.isW e → e = ⟨0, 0⟩ ∨ e = ⟨1, 0⟩ := by
  rintro ⟨t, i⟩ ⟨l, hle, hlw⟩
  rw [hl] at hle
  match t, i, hle with
  | 0, 0, _ => exact .inl rfl
  | 1, 0, _ => exact .inr rfl
  | 0, 1, hle => cases hle; cases hlw
  | 0, 2, hle => cases hle; cases hlw
  | 0, _ + 3, hle => cases hle
  | 1, 1, hle => cases hle; cases hlw
  | 1, _ + 2, hle => cases hle
  | _ + 2, _, hle => cases hle

/-- **The read of `z` is not a racing read**, under any happens-before: it and the only write to
`z` are SC, so atomic, and no two modes are apart. -/
theorem cau_z_not_racy {m : Mo} {v : Nat} {H : Gr} (hl : H.lab = (mkG (cauThr m v) [] []).lab)
    (hb : Rel) : ¬ H.RacyRead hb ⟨1, 1⟩ := by
  rintro ⟨-, a, b, ha, hb', hr⟩
  obtain ⟨-, -, -, hat, -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) hb a b)
  have hat1 : ∀ c, (c = ⟨1, 1⟩ ∨ H.MaySee hb ⟨1, 1⟩ c) → H.IsAtomic c := by
    rintro c (rfl | ⟨hWc, ⟨x, h1, h2⟩, -⟩)
    · exact ⟨_, by rw [hl]; rfl, rfl⟩
    · rcases cau_writes hl c hWc with rfl | rfl
      · exact ⟨_, by rw [hl]; rfl, rfl⟩
      · have l1 : H.loc? ⟨1, 1⟩ = some 2 := by rw [Graph.loc?, hl]; rfl
        have l0 : H.loc? ⟨1, 0⟩ = some 0 := by rw [Graph.loc?, hl]; rfl
        rw [l1] at h1; rw [l0] at h2; cases h1; cases h2
  exact hat ⟨hat1 a ha, hat1 b hb'⟩

/-- **No revaluation that keeps the read of `z` is SC**: a graph with the labels of `cauThr m v`,
with other values given to reads other than that of `z`, keeps the labels `cau_not_sc` asks. -/
theorem cau_reval_not_sc {m : Mo} {v : Nat} {S : Eid → Prop} {H H' : Gr}
    (hl : H.lab = (mkG (cauThr m v) [] []).lab) (hS : ¬ S ⟨1, 1⟩) (hr : H.RevalAt S H')
    (hW : H'.Wf) : ¬ sc.cons .anyValue H' := by
  have hs := SameButRval.of_revalAt hr
  refine cau_not_sc hW ((hs.lab_iff rfl).mpr (by rw [hl]; rfl)) ?_
    ((hs.lab_iff rfl).mpr (by rw [hl]; rfl)) ((hs.lab_iff rfl).mpr (by rw [hl]; rfl))
    (by rw [(hr.2.2 _).resolve_right fun h => hS h.1, hl]; rfl)
    fun e he => cau_writes hl e ((hs.isW_iff e).mp he)
  rcases hr.2.2 ⟨0, 1⟩ with h | ⟨-, v', h⟩
  · exact ⟨v, by rw [h, hl]; rfl⟩
  · exact ⟨v', by rw [h, hl]; rfl⟩

/-! ## Under the race rule: `y` plain -/

/-- `y` plain, both reads sourceless -/
abbrev cauR : Gr := mkG (cauThr .na 0) [] []

/-- The graph is well formed. -/
theorem cauR_wf : cauR.Wf := wfB_iff.mp (by decide +kernel)

/-- RC11 accepts the graph. -/
theorem cauR_rc11 : rc11.cons .anyValue cauR :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The read of `y` and `y := 1` race**: the unordered spawn orders nothing. -/
theorem cauR_racyA : ¬ cauR.RaceFreeA RC11.rs11 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- The race is a data race. -/
theorem cauR_racy : ¬ cauR.RaceFree RC11.rs11 :=
  racy_of_check (by decide +kernel) (by decide +kernel)

/-- **The rule accepts the graph**: every read has no source, and the graph is its own
revaluation. -/
theorem cauR_rule : cauR.RaceValOk ((RC11.cat11 : Cat Mo Nat Nat Empty).cons .anyValue)
    ((RC11.hb RC11.rs11).den cauR) (fun _ => True) :=
  ⟨fun _ ⟨⟨l, hl, _⟩, _⟩ => ⟨rfl, l, hl, trivial⟩, cauR, cauR_wf, RevalAt.refl _ _,
    cauR_rc11⟩

/-- The fragment holds with no ordered location and no gate read: the synchronising events are
SC. -/
theorem cauR_lock : cauR.LockModes (fun _ => false) (fun _ => False) :=
  ⟨(lockModes_of_check (gs := []) (fun e he => (mem_events e).mpr he) (by decide +kernel)).sync,
    fun _ h => h.elim⟩

/-- The order holds with no ordered location. -/
theorem cauR_ord : cauR.OrdFreeAtomic RC11.rs11 (fun _ => false) (fun _ => False) :=
  fun _ _ _ _ _ ⟨_, _, h⟩ => absurd h Bool.false_ne_true

/-- The unordered spawn is a causal edge to `y := 1`. -/
theorem cauR_cau : cauR.cau ⟨0, 2⟩ ⟨1, 0⟩ :=
  ⟨.spawn 1 .unsync, .wr .na 0 1, rfl, rfl, by decide⟩

/-- **The hypothesis of `drf_sc_ruleA` fails on these labels**: it sees the racy execution `cauR`,
which keeps the causal axiom (its racing read takes no write), is its own revaluation, SC but for
the axiom, and is accepted by RC11 under the rule (`cauR_rule`). Were it to hold, the theorem would
apply to `cauR`, every other hypothesis of which holds, and make it race-free (`cauR_racyA`). -/
theorem cauR_not_hyp : ¬ ScRuleGateFreeA (fun L => L = cauR.lab) (fun _ _ => False)
    (.src .anyValue) RC11.rs11 (fun _ => True) ((InitConv.src .anyValue).rc11 RC11.rs11).cons :=
  fun h =>
  cauR_racyA (drf_sc_ruleA (.src .anyValue) (fun L => L = cauR.lab) (fun _ _ => False) rs11_lock
    rs11_rule h rfl cauR_wf (cauR_rule.mono fun _ h => ⟨h, trivial⟩) cauR_lock cauR_ord
    (.inl rfl)).1

/-! ## Free reads: `y` relaxed and ordered -/

/-- `y = 0` is the only ordered location -/
def ordY (x : Nat) : Bool := x == 0

/-- `y` relaxed, both reads sourceless; the read of `y` is the free read -/
abbrev cauF : Gr := mkG (cauThr .rlx 0) [] []

/-- The graph is well formed. -/
theorem cauF_wf : cauF.Wf := wfB_iff.mp (by decide +kernel)

/-- RC11 accepts the graph. -/
theorem cauF_rc11 : rc11.cons .anyValue cauF :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The graph is race-free: every access is atomic. -/
theorem cauF_free : cauF.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- The fragment holds, the free read a read of the ordered location. -/
theorem cauF_lock : cauF.LockModes ordY (· = ⟨0, 1⟩) :=
  have h := lockModes_of_check (G := cauF) (ord := ordY) (gs := [⟨0, 1⟩])
    (fun e he => (mem_events e).mpr he) (by decide +kernel)
  ⟨h.sync, fun e he => h.gate e (List.mem_singleton.mpr he)⟩

/-- The order holds: besides the free read, `y := 1` is the only access to `y`. -/
theorem cauF_ord : cauF.OrdFree RC11.rs11 ordY (· = ⟨0, 1⟩) := fun a b hne hl hw ho ha hb =>
  ordFree_of_check (gs := [⟨0, 1⟩]) (by decide +kernel) (by decide +kernel) a b hne hl hw ho
    (fun h => ha (List.mem_singleton.mp h)) (fun h => hb (List.mem_singleton.mp h))

/-- No reads-from edge is an apart race: there is none. -/
theorem cauF_rfApartFree : cauF.RfApartFree RC11.rs11 := fun _ _ h => nomatch h

/-- The unordered spawn is a causal edge to `y := 1`. -/
theorem cauF_cau : cauF.cau ⟨0, 2⟩ ⟨1, 0⟩ :=
  ⟨.spawn 1 .unsync, .wr .rlx 0 1, rfl, rfl, by decide⟩

/-- **No revaluation of the free read is SC** (`cau_reval_not_sc`). -/
theorem cauF_no_reval :
    ¬ ∃ G', cauF.RevalAt (· = ⟨0, 1⟩) G' ∧ G'.Wf ∧ sc.cons .anyValue G' :=
  fun ⟨_, hr, hW, hsc⟩ => cau_reval_not_sc rfl (by decide) hr hW hsc

/-- **The free read reaches the unordered spawn**, the source of a causal edge, along program
order: `cauF` breaks the hypothesis of `drf_sc_lock_free_nogateA` on causal edges (`hfc`). -/
theorem cauF_reach : cauF.cau ⟨0, 2⟩ ⟨1, 0⟩ ∧ Relation.TransGen cauF.porf ⟨0, 1⟩ ⟨0, 2⟩ :=
  ⟨cauF_cau, .single (.inl (.single (poStep_iff_union.mpr
    (.inl ⟨rfl, by decide, mem_of_lab (rfl : cauF.lab ⟨0, 2⟩ = some (.spawn 1 .unsync))⟩))))⟩

/-- **Without its hypothesis on causal edges, `drf_sc_lock_free_nogateA` would be false**: every
other hypothesis holds of `cauF`, and no revaluation of its free read is SC (`cauF_no_reval`), so
applied to `cauF` the theorem forces the free read to reach the source of a causal edge. -/
theorem cauF_needs_hfc : ¬ ∀ r a b, r = (⟨0, 1⟩ : Eid) → cauF.cau a b →
    ¬ (r = a ∨ Relation.TransGen cauF.porf r a) := fun hfc =>
  cauF_no_reval (drf_sc_lock_free_nogateA rs11_lock cauF_wf cauF_rc11 cauF_lock cauF_ord cauF_free
    cauF_rfApartFree (.inl rfl) hfc (fun _ v => v))

/-! ## A free read after the unordered spawn -/

/-- thread `0` writes `z := 1` (SC), spawns thread `1` unordered, then reads `y = 0` (relaxed, the
free read); thread `1` writes `y := 1` (relaxed), then reads `z = 0` (SC) -/
def spawnFirstThr : Thr :=
  [[.wr .sc 2 1, .spawn 1 .unsync, .rd .rlx 0 0], [.wr .rlx 0 1, .rd .sc 2 0]]

/-- the graph, both reads sourceless -/
abbrev cauS : Gr := mkG spawnFirstThr [] []

/-- The graph is well formed. -/
theorem cauS_wf : cauS.Wf := wfB_iff.mp (by decide +kernel)

/-- RC11 accepts the graph. -/
theorem cauS_rc11 : rc11.cons .anyValue cauS :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **SC does not**: its order puts `y := 1` before the read of `z`, that read before `z := 1`, and
`z := 1` before the spawn and the free read, which reads `y = 0` from no write. -/
theorem cauS_not_sc : ¬ sc.cons .anyValue cauS := fun h =>
  not_holds_of_check (ax := .acyclic SC.ord) (by decide +kernel) (by decide +kernel)
    (h.2.2 _ (by simp [SC.cat, SC.ord]))

/-- The graph is race-free: every access is atomic. -/
theorem cauS_free : cauS.RaceFree RC11.rs11 :=
  raceFree_of_check (by decide +kernel) (by decide +kernel)

/-- The fragment holds, the free read a read of the ordered location. -/
theorem cauS_lock : cauS.LockModes ordY (· = ⟨0, 2⟩) :=
  have h := lockModes_of_check (G := cauS) (ord := ordY) (gs := [⟨0, 2⟩])
    (fun e he => (mem_events e).mpr he) (by decide +kernel)
  ⟨h.sync, fun e he => h.gate e (List.mem_singleton.mpr he)⟩

/-- The order holds: besides the free read, `y := 1` is the only access to `y`. -/
theorem cauS_ord : cauS.OrdFree RC11.rs11 ordY (· = ⟨0, 2⟩) := fun a b hne hl hw ho ha hb =>
  ordFree_of_check (gs := [⟨0, 2⟩]) (by decide +kernel) (by decide +kernel) a b hne hl hw ho
    (fun h => ha (List.mem_singleton.mp h)) (fun h => hb (List.mem_singleton.mp h))

/-- No reads-from edge is an apart race: there is none. -/
theorem cauS_rfApartFree : cauS.RfApartFree RC11.rs11 := fun _ _ h => nomatch h

/-- The unordered spawn is a causal edge to `y := 1`. -/
theorem cauS_cau : cauS.cau ⟨0, 1⟩ ⟨1, 0⟩ :=
  ⟨.spawn 1 .unsync, .wr .rlx 0 1, rfl, rfl, by decide⟩

/-- **The free read reaches no causal edge's source** along program order and reads-from: it is
its thread's last event, the graph reads from nothing, and a read starts no causal edge. -/
theorem cauS_hfc : ∀ r a b, r = (⟨0, 2⟩ : Eid) → cauS.cau a b →
    ¬ (r = a ∨ Relation.TransGen cauS.porf r a) := by
  have hpo : ∀ c ∈ cauS.events, ¬ cauS.poStep ⟨0, 2⟩ c := by decide +kernel
  have hcau : ∀ b ∈ cauS.events, ¬ cauS.cau ⟨0, 2⟩ b := by decide +kernel
  rintro r a b rfl hab (rfl | hp)
  · exact hcau b ((mem_events b).mpr (mem_of_cau hab).2) hab
  · obtain ⟨c, hpo' | hrf⟩ := transGen_head hp
    · obtain ⟨c', hc'⟩ := transGen_head hpo'
      obtain ⟨_, _, _, hlb, _⟩ := id hc'
      exact hpo c' ((mem_events c').mpr (mem_of_lab hlb)) hc'
    · exact nomatch hrf

/-- **DRF-SC with a free read and a causal edge**: every hypothesis of
`drf_sc_lock_free_nogateA` holds of `cauS`, the one on causal edges included (`cauS_hfc`), so a
revaluation of its free read is SC, though the graph itself is not (`cauS_not_sc`). -/
theorem cauS_reval : ∃ G', cauS.RevalAt (· = ⟨0, 2⟩) G' ∧ G'.Wf ∧ sc.cons .anyValue G' :=
  drf_sc_lock_free_nogateA rs11_lock cauS_wf cauS_rc11 cauS_lock cauS_ord cauS_free
    cauS_rfApartFree (.inl rfl) cauS_hfc (fun _ v => v)

/-! ## SC without the causal axiom

Thread `0` reads `f = 1` (SC, location `0`), writes `d := 1` (plain, location `1`), then spawns
thread `1` unordered; thread `1` writes `f := 1` (SC), then reads `d = 0` (plain). Memories start
at `0`. Without the causal axiom the hypothesis fails on these labels (`noAx_racy`); with it, as
`ScRuleGateFreeA` asks it of the execution, it holds (`ax_hyp`). -/

/-- thread `0` reads `f = 1` (SC), writes `d := 1`, then spawns thread `1` unordered; thread `1`
writes `f := 1` (SC), then reads `d = 0` -/
def noAxThr : Thr := [[.rd .sc 0 1, .wr .na 1 1, .spawn 1 .unsync], [.wr .sc 0 1, .rd .na 1 0]]

/-- the read of `f` reads `f := 1`, the read of `d` has no source -/
abbrev noAxR : Gr := mkG noAxThr [(⟨0, 0⟩, ⟨1, 0⟩)] []

/-- SC without its causal axiom -/
abbrev scNoAx : Cat Mo Nat Nat Empty := { sc with axs := sc.axs.dropLast }

/-- A graph SC accepts but for its causal axiom is SC on every event but for the axiom. -/
theorem scOnO_of_noAx {H : Gr} (h : scNoAx.cons .anyValue H) :
    H.ScOnO .anyValue fun _ => True :=
  ⟨h.1, h.2.1, Acyclic.mono (fun _ _ h => h.2.2)
    (h.2.2 (.acyclic SC.ord) (by simp [SC.cat, SC.ord])), h.2.2 (.irrefl _) (by simp [SC.cat])⟩

/-- The graph is well formed. -/
theorem noAxR_wf : noAxR.Wf := wfB_iff.mp (by decide +kernel)

/-- **The read of `d` and `d := 1` race**: the read of `f` orders `f := 1` before `d := 1`, and the
unordered spawn orders nothing. -/
theorem noAxR_racyA : ¬ noAxR.RaceFreeA RC11.rs11 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- **The graph is its own revaluation, SC but for the causal axiom**, in the order `f := 1`, the
read of `f`, the read of `d` (of the initial value), `d := 1`, the spawn; its racing read, that of
`d`, has no source. -/
theorem noAxR_rule : noAxR.RaceValOk ((InitConv.init fun _ => 0).ScOnO fun _ => True)
    ((RC11.hb RC11.rs11).den noAxR) (fun _ => True) :=
  ⟨racyOk_of_check (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    noAxR, noAxR_wf, RevalAt.refl _ _,
    scOnO_of_noAx (cons_of_check (by decide +kernel) (by decide +kernel)),
    initVal_of_initB (by decide +kernel)⟩

/-- **Without the causal axiom the hypothesis fails on these labels**: `noAxR` is well formed, SC
but for the axiom under the rule, and racy. -/
theorem noAx_racy : ¬ ∀ H : Gr, H.lab = noAxR.lab → H.Wf →
    H.RaceValOk ((InitConv.init fun _ => 0).ScOnO fun _ => True) ((RC11.hb RC11.rs11).den H)
      (fun _ => True) → H.RaceFreeA RC11.rs11 := fun h =>
  noAxR_racyA (h noAxR rfl noAxR_wf noAxR_rule)

/-- A graph with these labels writes only `d := 1` and `f := 1`. -/
theorem noAx_writes {H : Gr} (hl : H.lab = noAxR.lab) :
    ∀ e, H.isW e → e = ⟨0, 1⟩ ∨ e = ⟨1, 0⟩ := by
  rintro ⟨t, i⟩ ⟨l, hle, hlw⟩
  rw [hl] at hle
  match t, i, hle with
  | 0, 1, _ => exact .inl rfl
  | 1, 0, _ => exact .inr rfl
  | 0, 0, hle => cases hle; cases hlw
  | 0, 2, hle => cases hle; cases hlw
  | 0, _ + 3, hle => cases hle
  | 1, 1, hle => cases hle; cases hlw
  | 1, _ + 2, hle => cases hle
  | _ + 2, _, hle => cases hle

/-- **The read of `f` is not a racing read**, under any happens-before: it and the only write to
`f` are SC, so atomic, and no two modes are apart. -/
theorem noAx_f_not_racy {H : Gr} (hl : H.lab = noAxR.lab) (hb : Rel) :
    ¬ H.RacyRead hb ⟨0, 0⟩ := by
  rintro ⟨-, a, b, ha, hb', hr⟩
  obtain ⟨-, -, -, hat, -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) hb a b)
  have hat1 : ∀ c, (c = ⟨0, 0⟩ ∨ H.MaySee hb ⟨0, 0⟩ c) → H.IsAtomic c := by
    rintro c (rfl | ⟨hWc, ⟨x, h1, h2⟩, -⟩)
    · exact ⟨_, by rw [hl]; rfl, rfl⟩
    · rcases noAx_writes hl c hWc with rfl | rfl
      · have l1 : H.loc? ⟨0, 0⟩ = some 0 := by rw [Graph.loc?, hl]; rfl
        have l0 : H.loc? ⟨0, 1⟩ = some 1 := by rw [Graph.loc?, hl]; rfl
        rw [l1] at h1; rw [l0] at h2; cases h1; cases h2
      · exact ⟨_, by rw [hl]; rfl, rfl⟩
  exact hat ⟨hat1 a ha, hat1 b hb'⟩

/-- **With the causal axiom the hypothesis holds, vacuously**: in an execution with these labels
the read of `f` is not a racing read (`noAx_f_not_racy`), so it keeps its source in the
revaluation, where a sourceless read of `f` would read the initial value `0`; so it reads `f := 1`,
the only write to `f`, and `po ∪ rf` leads from `f := 1` back to the spawn, which causally precedes
it. -/
theorem ax_hyp : ScRuleGateFreeA (fun L => L = noAxR.lab) (fun _ _ => False) (.init fun _ => 0)
    RC11.rs11 (fun _ => True) ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons := by
  rintro H hP hW ⟨-, H', -, hr, -, hiv⟩ hca -
  exfalso
  have hnr := noAx_f_not_racy hP ((RC11.hb RC11.rs11).den H)
  have h0 : H.lab ⟨0, 0⟩ = some (.rd .sc 0 1) := by rw [hP]; rfl
  have h1 : H.lab ⟨0, 1⟩ = some (.wr .na 1 1) := by rw [hP]; rfl
  have h2 : H.lab ⟨0, 2⟩ = some (.spawn 1 .unsync) := by rw [hP]; rfl
  have h3 : H.lab ⟨1, 0⟩ = some (.wr .sc 0 1) := by rw [hP]; rfl
  have hl' : H'.lab ⟨0, 0⟩ = some (.rd .sc 0 1) := by
    rw [(hr.2.2 _).resolve_right fun h => hnr h.1, h0]
  cases hs : H.rf ⟨0, 0⟩ with
  | none =>
    -- a sourceless read of `f` reads the initial value `0`, not `1`
    have := hiv ⟨0, 0⟩ 0 1 (by rw [hr.2.1 _ hnr, hs]) (by simp [Graph.loc?, hl', Lab.loc?])
      (by simp [hl', Lab.rval?])
    cases this
  | some w =>
    -- it reads `f := 1`: a cycle through the causal edge from the spawn
    obtain ⟨-, hwW, x, hx1, hx2⟩ := hW.rf_dom _ _ hs
    have l0 : H.loc? ⟨0, 0⟩ = some 0 := by simp [Graph.loc?, h0, Lab.loc?]
    rcases noAx_writes hP w hwW with rfl | rfl
    · have l1 : H.loc? ⟨0, 1⟩ = some 1 := by simp [Graph.loc?, h1, Lab.loc?]
      rw [l0] at hx1; rw [l1] at hx2; cases hx1; cases hx2
    · have po01 : H.po ⟨0, 0⟩ ⟨0, 1⟩ :=
        .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h1⟩))
      have po12 : H.po ⟨0, 1⟩ ⟨0, 2⟩ :=
        .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h2⟩))
      have hcau : H.cau ⟨0, 2⟩ ⟨1, 0⟩ := ⟨_, _, h2, h3, by decide⟩
      exact causalAx_iff.mp hca _ _ hcau
        (.inr (.tail (.tail (.single (.inl (.inr hs))) (.inl (.inl po01))) (.inl (.inl po12))))

/-! ## A race-free program that writes plainly after an SC read

Thread `0` writes `z := 1` (SC, location `2`), reads `y` (SC, location `0`), then spawns thread `1`
unordered; thread `1` writes `y := 1` (SC), reads `z` (SC) into `r`, and, if `r = 0`, writes
`y := 2` (plain). Memories start at `0`. The hypothesis without its model premise fails on the run
with `r = 0` (`bad_not_hyp`), though RC11 and SC reject it; with the premise it holds on the
program's two label sets (`bad_hyp`). -/

/-- thread `0` writes `z := 1` (SC), reads `y = v` (SC), then spawns thread `1` unordered; thread
`1` writes `y := 1` (SC), reads `z = 0` (SC), then writes `y := 2` (plain) -/
def badThr (v : Nat) : Thr :=
  [[.wr .sc 2 1, .rd .sc 0 v, .spawn 1 .unsync], [.wr .sc 0 1, .rd .sc 2 0, .wr .na 0 2]]

/-- the run with `r = 0`: both reads sourceless, `y := 1` before `y := 2` in coherence -/
abbrev badH : Gr := mkG (badThr 0) [] [(⟨1, 0⟩, ⟨1, 2⟩)]

/-- its revaluation SC but for the causal axiom: the read of `y` reads `y := 1` -/
abbrev badR : Gr := mkG (badThr 1) [(⟨0, 1⟩, ⟨1, 0⟩)] [(⟨1, 0⟩, ⟨1, 2⟩)]

/-- the revaluation where the read of `y` reads `y := 2` -/
abbrev badR2 : Gr := mkG (badThr 2) [(⟨0, 1⟩, ⟨1, 2⟩)] [(⟨1, 0⟩, ⟨1, 2⟩)]

/-- `badH` with `y := 2` before `y := 1` in coherence -/
abbrev badHc : Gr := mkG (badThr 0) [] [(⟨1, 2⟩, ⟨1, 0⟩)]

/-- `badR` with `y := 2` before `y := 1` in coherence -/
abbrev badRc : Gr := mkG (badThr 1) [(⟨0, 1⟩, ⟨1, 0⟩)] [(⟨1, 2⟩, ⟨1, 0⟩)]

/-- `badR2` with `y := 2` before `y := 1` in coherence -/
abbrev badR2c : Gr := mkG (badThr 2) [(⟨0, 1⟩, ⟨1, 2⟩)] [(⟨1, 2⟩, ⟨1, 0⟩)]

/-- the run with `r = 1`: the read of `y` sourceless, the read of `z` reads `z := 1`, and thread `1`
writes no more -/
abbrev goodH : Gr :=
  mkG [[.wr .sc 2 1, .rd .sc 0 0, .spawn 1 .unsync], [.wr .sc 0 1, .rd .sc 2 1]]
    [(⟨1, 1⟩, ⟨0, 0⟩)] []

/-- The run with `r = 0` is well formed. -/
theorem badH_wf : badH.Wf := wfB_iff.mp (by decide +kernel)

/-- Its revaluation is well formed. -/
theorem badR_wf : badR.Wf := wfB_iff.mp (by decide +kernel)

/-- The unordered spawn is a causal edge to `y := 1`. -/
theorem badH_cau : badH.cau ⟨0, 2⟩ ⟨1, 0⟩ := ⟨.spawn 1 .unsync, .wr .sc 0 1, rfl, rfl, by decide⟩

/-- **The run with `r = 0` races**: the SC read of `y` and the plain `y := 2`, which the unordered
spawn does not order. -/
theorem badH_racyA : ¬ badH.RaceFreeA RC11.rs11 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- The read of `y` is a racing read. -/
theorem badH_racyRead : badH.RacyRead ((RC11.hb RC11.rs11).den badH) ⟨0, 1⟩ :=
  racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- SC's axioms reduced to the causal axiom -/
abbrev cauOnly : Cat Mo Nat Nat Empty := { sc with axs := [Cat.causalAx] }

/-- The run keeps the causal axiom: it reads from no write. -/
theorem badH_causal : (Cat.causalAx : Ax Mo Nat Nat Empty).holds badH :=
  (cons_of_check (c := cauOnly) (src := .anyValue) (by decide +kernel) (by decide +kernel)).2.2
    Cat.causalAx (by simp)

/-- `badR` revalues `badH` at its racing reads. -/
theorem badR_revalAt : badH.RevalAt (badH.RacyRead ((RC11.hb RC11.rs11).den badH)) badR := by
  refine ⟨rfl, fun e he => ?_, fun e => ?_⟩
  · have hne : e ≠ ⟨0, 1⟩ := fun h => he (h ▸ badH_racyRead)
    simp [mkG, FVM.Concurrency.Graph.rfOf, hne]
  · by_cases he : e = ⟨0, 1⟩
    · subst he
      exact .inr ⟨badH_racyRead, 1, by decide⟩
    · left
      obtain ⟨t, i⟩ := e
      simp only [Graph.lab, mkG, badThr]
      match t, i with
      | 0, 0 => rfl
      | 0, 1 => exact absurd rfl he
      | 0, 2 => rfl
      | 0, _ + 3 => rfl
      | 1, _ => rfl
      | _ + 2, _ => rfl

/-- **The rule accepts the run SC but for the causal axiom**, under initial values `0`: its racing
read has no source, and `badR`, which revalues it, is SC but for the axiom (`y := 1`, the read of
`z`, `z := 1`, the read of `y`, the spawn, `y := 2`). -/
theorem badH_rule : badH.RaceValOk ((InitConv.init fun _ => 0).ScOnO fun _ => True)
    ((RC11.hb RC11.rs11).den badH) (fun _ => True) :=
  ⟨racyOk_of_check (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    badR, badR_wf, badR_revalAt,
    scOnO_of_noAx (cons_of_check (by decide +kernel) (by decide +kernel)),
    initVal_of_initB (by decide +kernel)⟩

/-- **Without the model premise the hypothesis fails on these labels**: the run with `r = 0` is
well formed, SC but for the causal axiom under the rule, keeps the axiom, and races. -/
theorem bad_not_hyp : ¬ ScRuleFreeA (fun L => L = badH.lab)
    ((InitConv.init fun _ => 0).ScOnO fun _ => True) RC11.rs11 (fun _ => True) :=
  fun h => badH_racyA (h badH rfl badH_wf badH_rule badH_causal)

/-- **RC11 rejects the run and its revaluations** (the read of `y` sourceless, reading `y := 1`,
reading `y := 2`; both coherence orders): the first by its partial SC order, the others by the
causal axiom. -/
theorem rc11_rejects :
    ¬ rc11.cons .anyValue badH ∧ ¬ rc11.cons .anyValue badR ∧ ¬ rc11.cons .anyValue badR2 ∧
    ¬ rc11.cons .anyValue badHc ∧ ¬ rc11.cons .anyValue badRc ∧
      ¬ rc11.cons .anyValue badR2c :=
  ⟨not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel)⟩

/-- **SC rejects them too**, its causal axiom included. -/
theorem sc_rejects :
    ¬ sc.cons .anyValue badH ∧ ¬ sc.cons .anyValue badR ∧ ¬ sc.cons .anyValue badR2 :=
  ⟨not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel),
    not_cons_of_checkPair (by decide +kernel) (by decide +kernel)⟩

/-- **The run with `r = 1` is race-free**: every access is atomic. -/
theorem goodH_free : goodH.RaceFreeA RC11.rs11 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- A graph with the labels of the run with `r = 0` writes only `z := 1`, `y := 1` and `y := 2`. -/
theorem bad_writes {H : Gr} (hl : H.lab = badH.lab) :
    ∀ e, H.isW e → e = ⟨0, 0⟩ ∨ e = ⟨1, 0⟩ ∨ e = ⟨1, 2⟩ := by
  rintro ⟨t, i⟩ ⟨l, hle, hlw⟩
  rw [hl] at hle
  match t, i, hle with
  | 0, 0, _ => exact .inl rfl
  | 1, 0, _ => exact .inr (.inl rfl)
  | 1, 2, _ => exact .inr (.inr rfl)
  | 0, 1, hle => cases hle; cases hlw
  | 0, 2, hle => cases hle; cases hlw
  | 0, _ + 3, hle => cases hle
  | 1, 1, hle => cases hle; cases hlw
  | 1, _ + 3, hle => cases hle
  | _ + 2, _, hle => cases hle

/-- **The read of `z` is not a racing read**, under any happens-before: it and the only write to
`z` are SC, so atomic, and no two modes are apart. -/
theorem bad_z_not_racy {H : Gr} (hl : H.lab = badH.lab) (hb : Rel) : ¬ H.RacyRead hb ⟨1, 1⟩ := by
  rintro ⟨-, a, b, ha, hb', hr⟩
  obtain ⟨-, -, -, hat, -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) hb a b)
  have l11 : H.loc? ⟨1, 1⟩ = some 2 := by rw [Graph.loc?, hl]; rfl
  have l10 : H.loc? ⟨1, 0⟩ = some 0 := by rw [Graph.loc?, hl]; rfl
  have l12 : H.loc? ⟨1, 2⟩ = some 0 := by rw [Graph.loc?, hl]; rfl
  have hat1 : ∀ c, (c = ⟨1, 1⟩ ∨ H.MaySee hb ⟨1, 1⟩ c) → H.IsAtomic c := by
    rintro c (rfl | ⟨hWc, ⟨x, h1, h2⟩, -⟩)
    · exact ⟨_, by rw [hl]; rfl, rfl⟩
    · rw [l11] at h1; cases h1
      rcases bad_writes hl c hWc with rfl | rfl | rfl
      · exact ⟨_, by rw [hl]; rfl, rfl⟩
      · rw [l10] at h2; cases h2
      · rw [l12] at h2; cases h2
  exact hat ⟨hat1 a ha, hat1 b hb'⟩

/-- **No RC11-consistent graph has these labels**, whatever the read of `y` returns or reads from
and whatever the coherence. The read of `z` reads no write, `z := 1` writing another value, so it
comes before `z := 1` in from-reads. The read of `y` then reads `y := 1` or `y := 2`, closing a
cycle of `po ∪ rf` through the causal edge from the spawn to `y := 1`, or reads nothing and comes
before `y := 1`, closing a cycle of the partial SC order through the four SC accesses. -/
theorem bad_not_rc11 {H : Gr} (hW : H.Wf)
    (h0 : H.lab ⟨0, 0⟩ = some (.wr .sc 2 1)) (h1 : ∃ v, H.lab ⟨0, 1⟩ = some (.rd .sc 0 v))
    (h2 : H.lab ⟨0, 2⟩ = some (.spawn 1 .unsync))
    (h3 : H.lab ⟨1, 0⟩ = some (.wr .sc 0 1)) (h4 : H.lab ⟨1, 1⟩ = some (.rd .sc 2 0))
    (h5 : H.lab ⟨1, 2⟩ = some (.wr .na 0 2))
    (hw : ∀ e, H.isW e → e = ⟨0, 0⟩ ∨ e = ⟨1, 0⟩ ∨ e = ⟨1, 2⟩) : ¬ rc11.cons .anyValue H := by
  intro hc
  obtain ⟨v, h1⟩ := h1
  have hac : Acyclic ((RC11.psc RC11.rs11).den H) :=
    hc.2.2 (.acyclic _) (by simp [RC11.cat, RC11.cohAxs])
  have hca := causalAx_iff.mp (hc.2.2 Cat.causalAx (by simp [RC11.cat]))
  have loc0 : H.loc? ⟨0, 0⟩ = some 2 := by simp [Graph.loc?, h0, Lab.loc?]
  have loc1 : H.loc? ⟨0, 1⟩ = some 0 := by simp [Graph.loc?, h1, Lab.loc?]
  have loc3 : H.loc? ⟨1, 0⟩ = some 0 := by simp [Graph.loc?, h3, Lab.loc?]
  have loc4 : H.loc? ⟨1, 1⟩ = some 2 := by simp [Graph.loc?, h4, Lab.loc?]
  have loc5 : H.loc? ⟨1, 2⟩ = some 0 := by simp [Graph.loc?, h5, Lab.loc?]
  have po01 : H.po ⟨0, 0⟩ ⟨0, 1⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h1⟩))
  have po12 : H.po ⟨0, 1⟩ ⟨0, 2⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h2⟩))
  have po34 : H.po ⟨1, 0⟩ ⟨1, 1⟩ :=
    .single (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h4⟩))
  have po35 : H.po ⟨1, 0⟩ ⟨1, 2⟩ :=
    .tail po34 (poStep_iff_union.mpr (.inl ⟨rfl, by decide, mem_of_lab h5⟩))
  have hcau : H.cau ⟨0, 2⟩ ⟨1, 0⟩ := ⟨_, _, h2, h3, by decide⟩
  -- the read of `z` reads no write: `z := 1` writes another value, `y := 1`, `y := 2` elsewhere
  have hz : H.rf ⟨1, 1⟩ = none := by
    cases hr : H.rf ⟨1, 1⟩ with
    | none => rfl
    | some w =>
      obtain ⟨-, hwW, x, hx1, hx2⟩ := hW.rf_dom _ _ hr
      rcases hw w hwW with rfl | rfl | rfl
      · have := hc.1 _ _ hr
        simp [h4, h0, Lab.rval?, Lab.wval?] at this
      · rw [loc4] at hx1; rw [loc3] at hx2; cases hx1; cases hx2
      · rw [loc4] at hx1; rw [loc5] at hx2; cases hx1; cases hx2
  have fr40 : (RE.frAll : RE Mo Nat Nat Empty).den H ⟨1, 1⟩ ⟨0, 0⟩ :=
    .inr ⟨by decide, hz, ⟨_, h4, rfl⟩, ⟨_, h0, rfl⟩, ⟨2, loc4, loc0⟩⟩
  cases hr : H.rf ⟨0, 1⟩ with
  | none =>
    -- the read of `y` comes before `y := 1`: a cycle of the partial SC order
    have fr13 : (RE.frAll : RE Mo Nat Nat Empty).den H ⟨0, 1⟩ ⟨1, 0⟩ :=
      .inr ⟨by decide, hr, ⟨_, h1, rfl⟩, ⟨_, h3, rfl⟩, ⟨0, loc1, loc3⟩⟩
    have s0 : H.IsSc ⟨0, 0⟩ := ⟨_, h0, rfl⟩
    have s1 : H.IsSc ⟨0, 1⟩ := ⟨_, h1, rfl⟩
    have s3 : H.IsSc ⟨1, 0⟩ := ⟨_, h3, rfl⟩
    have s4 : H.IsSc ⟨1, 1⟩ := ⟨_, h4, rfl⟩
    exact hac _ (.tail (.tail (.tail (.single (psc_of_scb s1 s3 (.inr (.inr (.inr (.inr fr13))))))
      (psc_of_po s3 s4 po34)) (psc_of_scb s4 s0 (.inr (.inr (.inr (.inr fr40))))))
      (psc_of_po s0 s1 po01))
  | some w =>
    -- the read of `y` reads `y := 1` or `y := 2`: a cycle through the causal edge
    obtain ⟨-, hwW, x, hx1, hx2⟩ := hW.rf_dom _ _ hr
    rcases hw w hwW with rfl | rfl | rfl
    · rw [loc1] at hx1; rw [loc0] at hx2; cases hx1; cases hx2
    · exact hca _ _ hcau (.inr (.tail (.single (.inl (.inr hr))) (.inl (.inl po12))))
    · exact hca _ _ hcau
        (.inr (.tail (.tail (.single (.inl (.inl po35))) (.inl (.inr hr))) (.inl (.inl po12))))

/-- **No revaluation that keeps the read of `z` is RC11-consistent**: a graph with the labels of
the run with `r = 0`, with other values given to reads other than that of `z`, keeps the labels
`bad_not_rc11` asks. -/
theorem bad_reval_not_rc11 {S : Eid → Prop} {H H' : Gr} (hl : H.lab = badH.lab) (hS : ¬ S ⟨1, 1⟩)
    (hr : H.RevalAt S H') (hW : H'.Wf) : ¬ rc11.cons .anyValue H' := by
  have hs := SameButRval.of_revalAt hr
  refine bad_not_rc11 hW ((hs.lab_iff rfl).mpr (by rw [hl]; rfl)) ?_
    ((hs.lab_iff rfl).mpr (by rw [hl]; rfl)) ((hs.lab_iff rfl).mpr (by rw [hl]; rfl))
    (by rw [(hr.2.2 _).resolve_right fun h => hS h.1, hl]; rfl)
    ((hs.lab_iff rfl).mpr (by rw [hl]; rfl)) fun e he => bad_writes hl e ((hs.isW_iff e).mp he)
  rcases hr.2.2 ⟨0, 1⟩ with h | ⟨-, v', h⟩
  · exact ⟨0, by rw [h, hl]; rfl⟩
  · exact ⟨v', by rw [h, hl]; rfl⟩

/-- Every access of a graph with the labels of the run with `r = 1` is SC, so atomic. -/
theorem good_atomic {H : Gr} (hl : H.lab = goodH.lab) {e : Eid} {x : Nat}
    (he : H.loc? e = some x) : H.IsAtomic e := by
  obtain ⟨t, i⟩ := e
  rw [Graph.loc?, hl] at he
  match t, i, he with
  | 0, 0, _ => exact ⟨_, by rw [hl]; rfl, rfl⟩
  | 0, 1, _ => exact ⟨_, by rw [hl]; rfl, rfl⟩
  | 1, 0, _ => exact ⟨_, by rw [hl]; rfl, rfl⟩
  | 1, 1, _ => exact ⟨_, by rw [hl]; rfl, rfl⟩
  | 0, 2, he => cases he
  | 0, _ + 3, he => cases he
  | 1, _ + 2, he => cases he
  | _ + 2, _, he => cases he

/-- **With the model premise the hypothesis holds on the program's two label sets.** A graph with
the labels of the run with `r = 1` has no race of either kind, every access being atomic and no two
modes apart. On those of the run with `r = 0` it holds vacuously: an execution RC11 accepts under
the rule, with some coherence order, keeps the read of `z`, which races with nothing
(`bad_z_not_racy`), and no such graph is RC11-consistent (`bad_reval_not_rc11`). -/
theorem bad_hyp : ScRuleGateFreeA (fun L => L = badH.lab ∨ L = goodH.lab) (fun _ _ => False)
    (.init fun _ => 0) RC11.rs11 (fun _ => True)
    ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons := by
  rintro H (hP | hP) - - - ⟨c, -, -, H', hW', hr, hc⟩
  · exact (bad_reval_not_rc11 (H := H.setCo c) hP (bad_z_not_racy hP _) hr hW'
      (InitConv.rc11_cat hc)).elim
  · exact raceFreeA_iff.mpr ⟨fun ⟨_, _, _, ⟨_, ha, hb⟩, _, hat, _⟩ =>
      hat ⟨good_atomic hP ha, good_atomic hP hb⟩, Graph.apartFree_of (fun _ _ => rfl) _⟩

/-! ## Message passing across an unordered spawn

Thread `0` writes `d := 1` (plain, location `1`), then `f := 1` (SC, location `0`), then spawns
thread `1` unordered; thread `1` reads `f = 1` (SC), then `d = 1` (plain). Memories start at `0`. -/

section Pos
open FVM

def posThr : Thr := [[.wr .na 1 1, .wr .sc 0 1, .spawn 1 .unsync], [.rd .sc 0 1, .rd .na 1 1]]

/-- the read of `f` reads `f := 1`, the read of `d` reads `d := 1` -/
abbrev posG : Gr := mkG posThr [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []

/-- The unordered spawn is a causal edge to the read of `f`. -/
theorem pos_cau : posG.cau ⟨0, 2⟩ ⟨1, 0⟩ :=
  ⟨.spawn 1 .unsync, .rd .sc 0 1, rfl, rfl, by decide⟩

/-- The graph is well formed. -/
theorem posG_wf : posG.Wf := wfB_iff.mp (by decide +kernel)

/-- A graph with these labels writes only `d := 1` and `f := 1`. -/
theorem pos_writes {H : Gr} (hl : H.lab = posG.lab) :
    ∀ e, H.isW e → e = ⟨0, 0⟩ ∨ e = ⟨0, 1⟩ := by
  rintro ⟨t, i⟩ ⟨l, hle, hlw⟩
  rw [hl] at hle
  match t, i, hle with
  | 0, 0, _ => exact .inl rfl
  | 0, 1, _ => exact .inr rfl
  | 0, 2, hle => cases hle; cases hlw
  | 0, _ + 3, hle => cases hle
  | 1, 0, hle => cases hle; cases hlw
  | 1, 1, hle => cases hle; cases hlw
  | 1, _ + 2, hle => cases hle
  | _ + 2, _, hle => cases hle

/-- The accesses of a graph with these labels: `d := 1`, an access to `f` (SC), the read of `d`. -/
theorem pos_loc {H : Gr} (hl : H.lab = posG.lab) :
    ∀ e x, H.loc? e = some x →
      (e = ⟨0, 0⟩ ∧ x = 1) ∨ (x = 0 ∧ H.IsAtomic e) ∨ (e = ⟨1, 1⟩ ∧ x = 1) := by
  rintro ⟨t, i⟩ x hx
  rw [Graph.loc?, hl] at hx
  match t, i, hx with
  | 0, 0, hx => cases hx; exact .inl ⟨rfl, rfl⟩
  | 0, 1, hx => cases hx; exact .inr (.inl ⟨rfl, _, by rw [hl]; rfl, rfl⟩)
  | 0, 2, hx => cases hx
  | 0, _ + 3, hx => cases hx
  | 1, 0, hx => cases hx; exact .inr (.inl ⟨rfl, _, by rw [hl]; rfl, rfl⟩)
  | 1, 1, hx => cases hx; exact .inr (.inr ⟨rfl, rfl⟩)
  | 1, _ + 2, hx => cases hx
  | _ + 2, _, hx => cases hx

/-- **The hypothesis holds on these labels**, for every execution: the read of `f` races with
nothing, keeps its source, which initial value `0` makes `f := 1`; that synchronises, so
`d := 1` happens before the read of `d`. The causal axiom is not used. -/
theorem pos_hyp : ScRuleFreeA (fun L => L = posG.lab)
    ((InitConv.init fun _ => 0).ScOnO fun _ => True) RC11.rs11 (Lab.ReadsVal 7) := by
  intro H hP hW hok _hca
  have h00 : H.lab ⟨0, 0⟩ = some (.wr .na 1 1) := by rw [hP]; rfl
  have h01 : H.lab ⟨0, 1⟩ = some (.wr .sc 0 1) := by rw [hP]; rfl
  have h10 : H.lab ⟨1, 0⟩ = some (.rd .sc 0 1) := by rw [hP]; rfl
  have h11 : H.lab ⟨1, 1⟩ = some (.rd .na 1 1) := by rw [hP]; rfl
  have hy : H.loc? ⟨1, 0⟩ = some 0 := by simp [Graph.loc?, h10, Lab.loc?]
  -- the read of `f` races with nothing: every access to `f` is SC
  have hnr : ¬ H.RacyRead ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ := by
    rintro ⟨-, a, b, ha, hb, hr⟩
    obtain ⟨-, -, -, hat, -⟩ := hr.resolve_right (Graph.apartFree_of (fun _ _ => rfl) _ a b)
    have hloc : ∀ c, (c = ⟨1, 0⟩ ∨ H.MaySee ((RC11.hb RC11.rs11).den H) ⟨1, 0⟩ c) →
        H.loc? c = some 0 := by
      rintro c (rfl | ⟨-, ⟨z, h1, h2⟩, -⟩)
      · exact hy
      · rw [hy] at h1; cases h1; exact h2
    have hat1 : ∀ c, H.loc? c = some 0 → H.IsAtomic c := fun c hc => by
      rcases pos_loc hP c 0 hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · exact h
      · cases h
    exact hat ⟨hat1 a (hloc a ha), hat1 b (hloc b hb)⟩
  -- so it keeps its source, which the initial value `0` makes `f := 1`, and that synchronises
  have hmp : (RC11.hb RC11.rs11).den H ⟨0, 0⟩ ⟨1, 1⟩ := by
    obtain ⟨-, G'', -, ⟨-, hrf, hlab⟩, hc⟩ := hok
    have hl'' : G''.lab ⟨1, 0⟩ = some (.rd .sc 0 1) := by
      rw [(hlab _).resolve_right fun ⟨hs, _⟩ => hnr hs, h10]
    cases hsrc : H.rf ⟨1, 0⟩ with
    | none =>
      have := hc.2 ⟨1, 0⟩ 0 1 (by rw [hrf _ hnr, hsrc]) (by simp [Graph.loc?, hl'', Lab.loc?])
        (by simp [hl'', Lab.rval?])
      cases this
    | some w =>
      obtain ⟨-, hwW, z, hz1, hz2⟩ := hW.rf_dom _ _ hsrc
      rcases pos_writes hP w hwW with rfl | rfl
      · simp [Graph.loc?, h10, h00, Lab.loc?] at hz1 hz2 <;> omega
      · exact RC11.hb_of_mp (w := ⟨0, 1⟩) (r := ⟨1, 0⟩) (sb_po ⟨rfl, by decide, mem_of_lab h01⟩)
          (RC11.sw_of_rf (RC11.rs11_refl h01 rfl) h01 rfl h10 rfl rfl hsrc rfl)
          (sb_po ⟨rfl, by decide, mem_of_lab h11⟩)
  intro a b hab
  rcases hab with ⟨hne, ⟨x, hxa, hxb⟩, -, hat, hab, hba⟩ | hap
  · rcases pos_loc hP a x hxa with ⟨ha1, hx1⟩ | ⟨hx1, ha1⟩ | ⟨ha1, hx1⟩ <;>
      rcases pos_loc hP b x hxb with ⟨hb1, hx2⟩ | ⟨hx2, hb1⟩ | ⟨hb1, hx2⟩
    · exact hne (ha1.trans hb1.symm)
    · omega
    · subst ha1 hb1; exact hab hmp
    · omega
    · exact hat ⟨ha1, hb1⟩
    · omega
    · subst ha1 hb1; exact hba hmp
    · omega
    · exact hne (ha1.trans hb1.symm)
  · exact Graph.apartFree_of (fun _ _ => rfl) _ a b hap

/-! ### Not vacuous: `posG` meets every premise of the hypothesis -/

/-- SC accepts the graph (with the causal axiom). -/
theorem posG_sc : sc.cons .anyValue posG := cons_of_check (by decide +kernel) (by decide +kernel)

/-- `posG` keeps the causal axiom, though it has a causal edge (`pos_cau`). -/
theorem posG_causal : (Cat.causalAx : Ax Mo Nat Nat Empty).holds posG :=
  posG_sc.2.2 _ (by simp [SC.cat])

/-- `posG` is its own revaluation, SC but for the axiom, under initial values `0`. -/
theorem posG_scRule : posG.RaceValOk ((InitConv.init fun _ => 0).ScOnO fun _ => True)
    ((RC11.hb RC11.rs11).den posG) (Lab.ReadsVal 7) :=
  ⟨racyOk_of_check (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    posG, posG_wf, RevalAt.refl _ _,
    scOnO_of_noAx
      (cons_of_check (by decide +kernel) (by decide +kernel)),
    initVal_of_initB (by decide +kernel)⟩

/-- **The hypothesis is not vacuous on these labels**: `posG` meets all its premises. -/
theorem pos_nonvacuous : ∃ H : Gr, H.lab = posG.lab ∧ H.Wf ∧
    H.RaceValOk ((InitConv.init fun _ => 0).ScOnO fun _ => True) ((RC11.hb RC11.rs11).den H)
      (Lab.ReadsVal 7) ∧ (Cat.causalAx : Ax Mo Nat Nat Empty).holds H ∧ H.cau ⟨0, 2⟩ ⟨1, 0⟩ :=
  ⟨posG, rfl, posG_wf, posG_scRule, posG_causal, pos_cau⟩

/-! ### DRF-SC under the rule applied to `posG` -/

/-- RC11 under the rule and initial values `0` accepts `posG`. -/
theorem posG_rc11 : posG.RaceValOk ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons
    ((RC11.hb RC11.rs11).den posG) (Lab.ReadsVal 7) :=
  ⟨racyOk_of_check (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    posG, posG_wf, RevalAt.refl _ _,
    ⟨⟨cons_of_check (by decide +kernel) (by decide +kernel), initVal_of_initB (by decide +kernel)⟩,
      trivial⟩⟩

/-- **DRF-SC under the rule applies to `posG`**, which has a causal edge: race-free, no read gets
the rule's value, RC11 and SC accept it (`drf_sc_ruleSc`). -/
theorem pos_drf : posG.RaceFreeA RC11.rs11 ∧
    (∀ r, ¬ posG.RacyRead ((RC11.hb RC11.rs11).den posG) r) ∧
    ((InitConv.init fun _ => 0).rc11 RC11.rs11).cons posG ∧
    ((InitConv.init fun _ => 0).sc : SplitModel Mo Nat Nat Empty).cons posG :=
  FVM.Tests.Memory.Binding.DRF.Rule.drf_sc_ruleSc (.init fun _ => 0) (fun L => L = posG.lab)
    rs11_lock rs11_rule pos_hyp rfl posG_wf (scModes_of_check (by decide +kernel)) posG_rc11
    (.inl rfl)

end Pos

end FVM.Tests.Memory.Binding.DRF.Cau
