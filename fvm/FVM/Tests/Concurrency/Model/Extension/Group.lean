import FVM.Libraries.Concurrency.Model.Extension.Group
import FVM.Tests.Concurrency.Model.NoTear

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Extension.Group`

Labels over `x` (`0`) and `y` (`1`), modes paired with the group of the access and the event's
position in it (`FVM.Tests.Concurrency.Model.NoTear`, `GM`, `grp`, `gpos`).

* **A write group over two locations** (`wgrp`, group `1`), appended to thread `0` of the empty
  graph: a group at distinct locations (`ExtList.of_distinct`), consistent under SC with no tearing
  (`ExtList.snocs_pre_noTear`).
* **A read group over two locations, reading it** (`rgrp`, group `3`): on `GA`, where thread `0`
  wrote the group `1`, thread `1` reads `x` and `y` from it; consistent under SC with no
  tearing, the sources one write access (`noTear_snocs`, `srcReads_of_next`). Its first event
  alone too (`ExtList.take`).
* **No tearing among joint sources** (`Graph.NoTearJ`): on `GW`, where groups `1` and `2` write `x`
  and `y`, a read access of thread `2` reading both from group `2` extends `GW` under SC
  (`noTearJ_snocs`, `ExtList.snocs_pre_noTearJ`, `accReads_of_next`); one reading `x` from `1`
  and `y` from `2` tears (`tornP_not`); and one thread reading in group `5` twice, from `1` then
  from `2`, is two accesses, their first events apart, so both no tearing among joint sources
  (`reuseP_noTearJ`) and no tearing (`reuseP_noTear`) hold: they compare accesses, not groups.
* **No tearing in coherence** (`Graph.NoTearC`), at the same modes: the torn read tears
  (`tornP_notC`); so does a read taking `x` from a plain (initial) write coherence-before an
  atomic group's byte and `y` from that group (`tornInitP_notC`), which no tearing among joint
  sources keeps (`tornInitP_noTearJ`); a byte that reads no write is not constrained
  (`noSrcP_noTearC`), nor is a byte hidden by a later smaller write (`shadowP_noTearC`), which no
  tearing rejects, the read's one access reading two write accesses (`shadowP_not`); the read
  access of `GW` reading both bytes from group `2` extends it under SC (`noTearC_snocs`).
-/

namespace FVM.Tests.Concurrency.Model.Extension.Group

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Concurrency.Model.NoTear

/-- SC with initial values `0` and no tearing. -/
abbrev scT : SplitModel GM Nat Nat Empty := (SC.splitInit fun _ => 0).withNoTear grp gpos

/-- The `k`-th new event names the access `a`, checked. -/
theorem hes_of {G : GG} {t : Nat} {es : List (GL × Option Eid)} {a : Nat × Nat × Int}
    (h : ∀ k (hk : k < es.length), (es[k]'hk).1.aacc grp gpos ⟨t, G.len t + k⟩ = some a) :
    ∀ k (hk : k < es.length) a', (es[k]'hk).1.aacc grp gpos ⟨t, G.len t + k⟩ = some a' → a' = a :=
  fun k hk _ ha => Option.some.inj (ha.symm.trans (h k hk))

/-- The sources of an access are events of `G` of the untorn access `h`, checked as booleans. -/
theorem hsrc_of {G : GG} {es : List (GL × Option Eid)} {h : Nat × Nat × Int}
    (hall : ∀ e ∈ es, e.2.all (fun w => (G.lab w).isSome && G.aacc grp gpos w == some h) = true) :
    ∀ e ∈ es, ∀ w, e.2 = some w → G.mem w ∧ ∀ h', G.aacc grp gpos w = some h' → h' = h := by
  intro e he w hw
  have := hall e he
  rw [hw] at this
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1, fun h' hh => Option.some.inj (hh.symm.trans this.2)⟩

/-! ## A write group -/

/-- two threads, no event -/
abbrev Gnil : GG := mkG [[], []] [] []

/-- thread `0` writes `x, y := 1` relaxed, as the group `1` -/
def wgrp : List (GL × Option Eid) := [(.wr (.rlx, 1, 0) 0 1, none), (.wr (.rlx, 1, 1) 1 1, none)]

theorem wgrp_ext : ExtList (fun _ => 0) 0 Gnil wgrp :=
  ExtList.of_distinct (by decide) fun e he => by
    simp only [wgrp, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, (ExtOk.write _ _ _)⟩
    · exact ⟨1, (ExtOk.write _ _ _)⟩

theorem Gnil_wf : Gnil.Wf := wfB_iff.mp (by decide +kernel)

theorem Gnil_pre : scT.pre Gnil :=
  ⟨SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)),
    noTear_of_events (by decide)⟩

/-- **The write group extends the empty graph under SC with no tearing.** -/
example : (Gnil.snocs 0 wgrp).Wf ∧ scT.pre (Gnil.snocs 0 wgrp) :=
  wgrp_ext.snocs_pre_noTear (a := (1, 0, 0)) (h := (1, 0, 0)) Gnil_wf Gnil_pre
    (live_of_events (by decide)) (srcReads_of_next (by decide) _) (hes_of (by decide))
    (hsrc_of (by decide))

/-! ## A read group -/

/-- thread `0` wrote `x, y := 1` relaxed, as the group `1`; thread `1` has no event yet -/
abbrev GA : GG := mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], []] [] []

theorem GA_wf : GA.Wf := wfB_iff.mp (by decide +kernel)

theorem GA_noTear : GA.NoTear grp gpos := noTear_of_events (by decide)

theorem GA_pre : scT.pre GA :=
  ⟨SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)), GA_noTear⟩

theorem GA_live : ∀ a, GA.lab a ≠ some (.join 1) := live_of_events (by decide)

/-- The write of group `1` at `x` (`0`) or `y` (`1`) is its location's coherence-maximal write. -/
theorem GA_src (i : Nat) (hi : i < 2) : ReadSrc (fun _ => 0) GA i 1 (some ⟨0, i⟩) := by
  refine .inl ⟨⟨0, i⟩, rfl, ?_, ?_, fun b hb => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact ⟨_, rfl, rfl⟩
    | 1, _ => exact ⟨_, rfl, rfl⟩
  · match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · have hb' : ((⟨0, i⟩ : Eid), b) ∈ ([] : List (Eid × Eid)) := hb
    simp at hb'
  · match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

/-- thread `1` reads `x` and `y` relaxed, as the group `3`, from the group `1` -/
def rgrp : List (GL × Option Eid) :=
  [(.rd (.rlx, 3, 0) 0 1, some ⟨0, 0⟩), (.rd (.rlx, 3, 1) 1 1, some ⟨0, 1⟩)]

theorem rgrp_ext : ExtList (fun _ => 0) 1 GA rgrp :=
  ExtList.of_distinct (by decide) fun e he => by
    simp only [rgrp, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, (ExtOk.read (GA_src 0 (by decide)))⟩
    · exact ⟨1, (ExtOk.read (GA_src 1 (by decide)))⟩

/-- **The read group extends `GA` under SC with no tearing**: its access is new
(`srcReads_of_next`), its sources the access of the write group `1`. -/
example : (GA.snocs 1 rgrp).Wf ∧ scT.pre (GA.snocs 1 rgrp) :=
  rgrp_ext.snocs_pre_noTear (a := (3, 1, 0)) (h := (1, 0, 0)) GA_wf GA_pre GA_live
    (srcReads_of_next (by decide) _) (hes_of (by decide)) (hsrc_of (by decide))

/-- **Its first event alone extends `GA` too**, as a judgement inside the step checks. -/
example :
    (SC.splitInit (fun _ => 0) : SplitModel GM Nat Nat Empty).pre (GA.snocs 1 (rgrp.take 1)) :=
  ((rgrp_ext.take 1).snocs_pre GA_wf GA_pre.1 GA_live).2

/-! ## No tearing among joint sources -/

/-- No tearing among joint sources, checked on a graph's events as a boolean, as
`noTear_of_events` checks no tearing. -/
theorem noTearJ_of_events {G : GG}
    (h : (G.events.all fun r => G.events.all fun r' =>
      (G.aacc grp gpos r).isNone || G.aacc grp gpos r != G.aacc grp gpos r' ||
      (G.jsrc grp gpos r).isNone || (G.jsrc grp gpos r').isNone ||
      G.jsrc grp gpos r == G.jsrc grp gpos r') = true) :
    G.NoTearJ grp gpos := by
  intro r r' a h₁ h₂ hr hr' hs hs'
  have := List.all_eq_true.mp (List.all_eq_true.mp h r (mem_of_aacc hr)) r' (mem_of_aacc hr')
  simpa [hr, hr', hs, hs'] using this

/-- thread `0` writes `x, y := 1` relaxed as the group `1`, thread `1` writes `x, y := 2` as the
group `2`, coherence-after; thread `2` has no event yet -/
abbrev GW : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      []]
    [] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem GW_wf : GW.Wf := wfB_iff.mp (by decide +kernel)

theorem GW_pre : ((SC.splitInit fun _ => 0 : SplitModel GM Nat Nat Empty).withNoTearJ grp
    gpos).pre GW :=
  ⟨SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)),
    noTearJ_of_events (by decide)⟩

theorem GW_live : ∀ a, GW.lab a ≠ some (.join 2) := live_of_events (by decide)

/-- The write of group `2` at `x` (`0`) or `y` (`1`) is its location's coherence-maximal write. -/
theorem GW_src (i : Nat) (hi : i < 2) : ReadSrc (fun _ => 0) GW i 2 (some ⟨1, i⟩) := by
  refine .inl ⟨⟨1, i⟩, rfl, ?_, ?_, fun b hb => ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact ⟨_, rfl, rfl⟩
    | 1, _ => exact ⟨_, rfl, rfl⟩
  · match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · have hb' : ((⟨1, i⟩ : Eid), b) ∈ [((⟨0, 0⟩ : Eid), (⟨1, 0⟩ : Eid)), (⟨0, 1⟩, ⟨1, 1⟩)] := hb
    simp at hb'
  · match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

/-- thread `2` reads `x` and `y` relaxed, as one access of the group `3`, from the group `2` -/
def rw2 : List (GL × Option Eid) :=
  [(.rd (.rlx, 3, 0) 0 2, some ⟨1, 0⟩), (.rd (.rlx, 3, 1) 1 2, some ⟨1, 1⟩)]

theorem rw2_ext : ExtList (fun _ => 0) 2 GW rw2 :=
  ExtList.of_distinct (by decide) fun e he => by
    simp only [rw2, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, (ExtOk.read (GW_src 0 (by decide)))⟩
    · exact ⟨1, (ExtOk.read (GW_src 1 (by decide)))⟩

/-- The joint sources of an access are events of `G` of the untorn access `h`, checked. -/
theorem hsrc_of' {G : GG} {es : List (GL × Option Eid)} {h : Nat × Nat × Int}
    (hall : ∀ e ∈ es, e.2.all (fun w => (G.lab w).isSome &&
      ((G.lab w).bind fun lw => e.1.jacc grp gpos w lw).all (· == h)) = true) :
    ∀ e ∈ es, ∀ w, e.2 = some w → G.mem w ∧
      ∀ h', ((G.lab w).bind fun lw => e.1.jacc grp gpos w lw) = some h' → h' = h := by
  intro e he w hw
  have := hall e he
  rw [hw] at this
  simp only [Option.all_some, Bool.and_eq_true] at this
  refine ⟨this.1, fun h' hh => ?_⟩
  have h2 := this.2
  rw [hh] at h2
  simpa using h2

/-- **The read access extends `GW` under SC without tearing among joint sources**: its access is
new (`accReads_of_next`), its joint sources are the group `2`. -/
example : (GW.snocs 2 rw2).Wf ∧
    ((SC.splitInit fun _ => 0 : SplitModel GM Nat Nat Empty).withNoTearJ grp gpos).pre
      (GW.snocs 2 rw2) :=
  rw2_ext.snocs_pre_noTearJ (a := (3, 2, 0)) (h := (2, 1, 0)) GW_wf GW_pre GW_live
    (accReads_of_next (by decide) _) (hes_of (by decide)) (hsrc_of' (by decide))

/-- Thread `2` reads `x` from group `1` and `y` from group `2`, as one access of group `3`. -/
abbrev tornP : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      [.rd (.rlx, 3, 0) 0 1, .rd (.rlx, 3, 1) 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **It tears among joint sources.** -/
theorem tornP_not : ¬ tornP.NoTearJ grp gpos := fun h =>
  absurd (h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) (1, 0, 0) (2, 1, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- One thread writes `x := 1` (group `1`), reads it (group `5`), writes `x := 2` (group `2`),
reads it (group `5` again). -/
abbrev reuseP : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .rd (.rlx, 5, 0) 0 1, .wr (.rlx, 2, 0) 0 2, .rd (.rlx, 5, 0) 0 2]]
    [(⟨0, 1⟩, ⟨0, 0⟩), (⟨0, 3⟩, ⟨0, 2⟩)] [(⟨0, 0⟩, ⟨0, 2⟩)]

/-- **Two accesses in one group**: no tearing among joint sources holds. -/
theorem reuseP_noTearJ : reuseP.NoTearJ grp gpos := noTearJ_of_events (by decide)

/-- **No tearing holds too**: it compares accesses, and the two reads of group `5` are two accesses,
their first events apart, though their group is one and their sources' groups differ. A comparison
of bare groups would reject it; a torn read needs one access (`tornP_not`). -/
theorem reuseP_noTear : reuseP.NoTear grp gpos := noTear_of_events (by decide)

/-! ## No tearing in coherence -/

/-- No tearing in coherence, checked on the events of a graph built from lists. -/
theorem noTearC_of_events {thr : List (List GL)} {rfL coL : List (Eid × Eid)}
    (h : ∀ r ∈ (mkG thr rfL coL).events, ∀ r' ∈ (mkG thr rfL coL).events,
      ∀ w ∈ (mkG thr rfL coL).events,
      (mkG thr rfL coL).aacc grp gpos r = (mkG thr rfL coL).aacc grp gpos r' →
      (mkG thr rfL coL).aacc grp gpos r ≠ none →
      isWB (mkG thr rfL coL) w = true → sameLocB (mkG thr rfL coL) w r = true →
      ((mkG thr rfL coL).rf r).all (fun s => ((mkG thr rfL coL).rf r').all fun s' =>
        ((mkG thr rfL coL).aacc grp gpos s' (fun _ => true)).isNone ||
        (mkG thr rfL coL).aacc grp gpos w (fun _ => true) !=
          (mkG thr rfL coL).aacc grp gpos s' (fun _ => true) ||
        !coOf coL s w) = true) :
    (mkG thr rfL coL).NoTearC grp gpos := by
  intro r r' a s s' w hr hr' hs hs' hW hl hww hsome hco
  have := h r (mem_of_aacc hr) r' (mem_of_aacc hr') w
    ((mem_events w).mpr (mem_of_isW hW)) (hr.trans hr'.symm) (by simp [hr])
    (isWB_iff.mpr hW) (sameLocB_iff.mpr hl)
  rw [hs, hs'] at this
  simp only [Option.all_some, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at this
  rcases this with (h1 | h1) | h1
  · simp [h1] at hsome
  · exact h1 hww
  · rw [(coOf_iff (thr := thr) (rfL := rfL) s w).mpr hco] at h1; cases h1

/-- **The torn read tears in coherence**: it reads `x` from group `1`, coherence-before group
`2`'s byte at `x`, and `y` from group `2`. -/
theorem tornP_notC : ¬ tornP.NoTearC grp gpos := fun h =>
  h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide) (by decide)
    (isWB_iff.mp (by decide)) (sameLocB_iff.mp (by decide)) (by decide) (by decide)
    ((coOf_iff _ _).mp (by decide))

/-- Thread `0` writes `x, y := 0` plainly as one access (an initial write, group `1`), thread `1`
writes `x, y := 2` relaxed as the group `2`, coherence-after; thread `2` reads `x` from the plain
write and `y` from group `2`, as one relaxed access of group `3`. -/
abbrev tornInitP : GG :=
  mkG [[.wr (.na, 1, 0) 0 0, .wr (.na, 1, 1) 1 0], [.wr (.rlx, 2, 0) 0 2, .wr (.rlx, 2, 1) 1 2],
      [.rd (.rlx, 3, 0) 0 0, .rd (.rlx, 3, 1) 1 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **No tearing among joint sources keeps the tear with a plain source**: the plain write is no
joint source. -/
theorem tornInitP_noTearJ : tornInitP.NoTearJ grp gpos := noTearJ_of_events (by decide)

/-- **No tearing in coherence rejects it**: the plain byte at `x` is coherence-before group
`2`'s. -/
theorem tornInitP_notC : ¬ tornInitP.NoTearC grp gpos := fun h =>
  h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide) (by decide)
    (isWB_iff.mp (by decide)) (sameLocB_iff.mp (by decide)) (by decide) (by decide)
    ((coOf_iff _ _).mp (by decide))

/-- Thread `1` writes `y := 2` alone (group `2`); thread `2` reads `x` from no write and `y` from
group `2`, as one access of group `3`. -/
abbrev noSrcP : GG :=
  mkG [[], [.wr (.rlx, 2, 0) 1 2], [.rd (.rlx, 3, 0) 0 0, .rd (.rlx, 3, 1) 1 2]]
    [(⟨2, 1⟩, ⟨1, 0⟩)] []

/-- **A byte that reads no write is not constrained**: no tearing in coherence holds. -/
theorem noSrcP_noTearC : noSrcP.NoTearC grp gpos := noTearC_of_events (by decide)

/-- One thread writes `x, y := 1` as group `1`, then `x := 2` alone as group `2`, then reads `x`
and `y` as one access of group `3`: `x` from group `2`, `y` from group `1`. -/
abbrev shadowP : GG :=
  mkG [[.wr (.rlx, 1, 0) 0 1, .wr (.rlx, 1, 1) 1 1, .wr (.rlx, 2, 0) 0 2,
      .rd (.rlx, 3, 0) 0 2, .rd (.rlx, 3, 1) 1 1]]
    [(⟨0, 3⟩, ⟨0, 2⟩), (⟨0, 4⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨0, 2⟩)]

theorem shadowP_wf : shadowP.Wf := wfB_iff.mp (by decide +kernel)

/-- **A shadowed byte**: group `1` happens before group `2`, which hides its byte at `x`; reading
`x` from group `2` and `y` from group `1` takes no byte coherence-before group `1`'s. -/
theorem shadowP_noTearC : shadowP.NoTearC grp gpos := noTearC_of_events (by decide)

/-- **No tearing rejects it**: the read's two bytes, one access, read the accesses of groups `2` and
`1`. -/
theorem shadowP_not : ¬ shadowP.NoTear grp gpos := fun h =>
  absurd (h ⟨0, 3⟩ ⟨0, 4⟩ (3, 0, 3) (2, 0, 2) (1, 0, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- **SC with no tearing in coherence accepts it.** -/
example : ((SC.splitInit fun _ => 0 : SplitModel GM Nat Nat Empty).withNoTearC grp gpos).pre
    shadowP :=
  ⟨SC.pre_of_forbidden (cons_of_check (by decide +kernel) (by decide +kernel)), shadowP_noTearC⟩

/-- **No tearing in coherence survives the restriction** to the first three events. -/
example : (shadowP.restrict fun _ => 3).NoTearC grp gpos := shadowP_noTearC.restrict _

/-- **SC with no tearing in coherence is truncation-exact.** -/
example : ((SC.splitInit fun _ => 0 : SplitModel GM Nat Nat Empty).withNoTearC grp
    gpos).TruncExact :=
  (SC.truncExact_init _).withNoTearC

/-- The `k`-th new event names the access `a` among all modes, checked. -/
theorem hesC_of {G : GG} {t : Nat} {es : List (GL × Option Eid)} {a : Nat × Nat × Int}
    (h : ∀ k (hk : k < es.length),
      (es[k]'hk).1.aacc grp gpos ⟨t, G.len t + k⟩ (fun _ => true) = some a) :
    ∀ k (hk : k < es.length) a',
      (es[k]'hk).1.aacc grp gpos ⟨t, G.len t + k⟩ (fun _ => true) = some a' → a' = a :=
  fun k hk _ ha => Option.some.inj (ha.symm.trans (h k hk))

/-- The sources of `rw2` are group `2`'s writes, coherence-maximal in `GW`. -/
theorem rw2_srcC : ∀ e ∈ rw2, ∀ w, e.2 = some w → GW.mem w ∧ ∀ b, ¬ GW.co w b := by
  intro e he w hw
  simp only [rw2, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl <;> cases hw
  · refine ⟨(mem_events _).mp (by decide), fun b hb => ?_⟩
    have hb' : ((⟨1, 0⟩ : Eid), b) ∈ [((⟨0, 0⟩ : Eid), (⟨1, 0⟩ : Eid)), (⟨0, 1⟩, ⟨1, 1⟩)] := hb
    simp at hb'
  · refine ⟨(mem_events _).mp (by decide), fun b hb => ?_⟩
    have hb' : ((⟨1, 1⟩ : Eid), b) ∈ [((⟨0, 0⟩ : Eid), (⟨1, 0⟩ : Eid)), (⟨0, 1⟩, ⟨1, 1⟩)] := hb
    simp at hb'

/-- **The read access extends `GW` under SC with no tearing in coherence**: its access is new and
its sources are coherence-maximal (`noTearC_snocs`). -/
example : ((SC.splitInit fun _ => 0 : SplitModel GM Nat Nat Empty).withNoTearC grp gpos).pre
    (GW.snocs 2 rw2) :=
  ⟨(rw2_ext.snocs_pre GW_wf GW_pre.1 GW_live).2,
    noTearC_snocs (a := (3, 2, 0)) GW_wf (noTearC_of_events (by decide)) (by decide)
      (hesC_of (by decide)) rw2_srcC⟩

end FVM.Tests.Concurrency.Model.Extension.Group
