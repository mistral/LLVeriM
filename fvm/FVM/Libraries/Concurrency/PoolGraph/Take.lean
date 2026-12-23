import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Graph.Prefix

/-!
# The graph of a log prefix

A language judged in order has the graph of each prefix of a log checked (docs: graph of a pool run,
"The graph of a growing log"); a model checks restrictions of a graph to prefixes of its threads
(`Graph.restrict`). This module ties the two: **the graph of a prefix of a log is the restriction of
the log's graph** to the prefix's events, per thread (`poolGraph_take`), when the log's graph is
well formed and the prefix keeps the source of each of its reads (`Graph.RfClosed`). Each read's
source is the first write at its location with the key it names (`srcOf`); in a well-formed graph
that write is unique, so the prefix finds the same one.

**Checking each prefix is acceptance step by step** (`stepwise_iff_take`). The exactness of step
checks is stated on labelled runs: a run is accepted step by step when the graph of each of its
prefixes, with the reads-from and coherence of the whole run's graph restricted to it, passes the
check (`LabRun.Stepwise`). A language judged in order checks instead the graph read off the keys
of each prefix of its log. For a check that asks well-formedness, and a log whose graph is well
formed and whose events belong to its `n` threads, the two agree. Each prefix of the labelled run
is the labelled run of a prefix of the log (`labelRun_take_prefix`, `exists_labelRun_take`), and
its graph is the same restriction as the log prefix's (`prefixGraph_eq_restrict`, with
`mem_of_lt_labCount`). The hypothesis of `poolGraph_take` then holds whenever either graph is well
formed: a well-formed restriction keeps its reads' sources (`Graph.rfClosed_of_wf_restrict`), and
so does a prefix of the log whose graph is well formed, since only a read's source carries, at its
location, the key the read names (`rfClosed_of_take_wf`). A prefix that drops a read's source
fails both checks.
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type}

/-! ## Lists -/

theorem filterMap_take_of_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (c : Nat), (∀ x ∈ l, (f x).isSome = true) →
      (l.take c).filterMap f = (l.filterMap f).take c
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | x :: l, c + 1, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (List.mem_cons_self ..))
    simp [List.take_succ_cons, hy,
      filterMap_take_of_isSome f l c fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem filter_range_lt (a : Nat) : ∀ b : Nat, (List.range b).filter (· < a) = List.range (min a b)
  | 0 => by simp
  | b + 1 => by
    rw [List.range_succ, List.filter_append, filter_range_lt a b]
    by_cases h : b < a
    · rw [show min a (b + 1) = min a b + 1 by omega, show min a b = b by omega, List.range_succ]
      simp [h]
    · rw [show min a (b + 1) = min a b by omega]
      simp [h]

/-- The first element a predicate finds, when it satisfies a second predicate, is the first the
conjunction finds. -/
theorem find?_and_of_find? {α : Type} {p q : α → Bool} :
    ∀ {l : List α} {w : α}, l.find? p = some w → q w = true →
      l.find? (fun a => decide (q a = true ∧ p a = true)) = some w
  | [], _, h, _ => by cases h
  | a :: l, w, h, hq => by
    rw [List.find?_cons] at h ⊢
    by_cases hp : p a = true
    · rw [hp] at h; simp only [Option.some.injEq] at h; subst h
      simp [hp, hq]
    · have hpa : p a = false := by simpa using hp
      rw [hpa] at h
      have hd : decide (q a = true ∧ p a = true) = false := by simp [hpa]
      rw [hd]
      exact find?_and_of_find? h hq

/-! ## Graphs whose threads are prefixes -/

/-- The events of a restriction: those of the graph within the bounds, in the graph's order. -/
theorem events_restrict (G : Graph Md X V O) (c : Nat → Nat) :
    (G.restrict c).events = G.events.filter fun e => decide (e.idx < c e.tid) := by
  unfold Graph.events
  rw [thr_length_restrict, List.filter_flatMap]
  congr 1
  funext t
  rw [len_restrict, List.filter_map]
  congr 1
  rw [← filter_range_lt]
  rfl

section Take

variable {P K : Type} (lab : P → Option (Lab Md X V O))

/-- The labelled events of thread `t` in a log, in log order. -/
def labEvs (L : List (Nat × P)) (t : Nat) : List (Nat × P) :=
  (Concurrency.projThr Prod.fst L t).filter fun p => (lab p.2).isSome

/-- **The number of labelled events of each thread in a log**: the bounds of a prefix's graph. -/
def labCount (L : List (Nat × P)) (t : Nat) : Nat := (labEvs lab L t).length

theorem labEvs_take (L : List (Nat × P)) (m t : Nat) :
    labEvs lab (L.take m) t = (labEvs lab L t).take (labCount lab (L.take m) t) :=
  List.prefix_iff_eq_take.mp (((List.take_prefix m L).filter _).filter _)

theorem evAt_take (L : List (Nat × P)) (m : Nat) (e : Eid) :
    evAt lab (L.take m) e =
      if e.idx < labCount lab (L.take m) e.tid then evAt lab L e else none := by
  change ((labEvs lab (L.take m) e.tid)[e.idx]?).map Prod.snd =
    if e.idx < labCount lab (L.take m) e.tid then ((labEvs lab L e.tid)[e.idx]?).map Prod.snd
    else none
  rw [labEvs_take, List.getElem?_take]
  split <;> rfl

theorem keyAt_take {key : P → Option K} (L : List (Nat × P)) (m : Nat) (e : Eid) :
    keyAt lab key (L.take m) e =
      if e.idx < labCount lab (L.take m) e.tid then keyAt lab key L e else none := by
  unfold keyAt; rw [evAt_take]; split <;> rfl

theorem proj_labelRun_take (L : List (Nat × P)) (m t : Nat) :
    (labelRun lab (L.take m)).proj t = ((labelRun lab L).proj t).take (labCount lab (L.take m)
        t) := by
  have key : ∀ N : List (Nat × P), (labelRun lab N).proj t = (labEvs lab N t).filterMap (lab ·.2) :=
    fun N => by
      rw [labelRun_proj, labEvs, List.filterMap_filter]
      congr 1; funext p; cases lab p.2 <;> rfl
  rw [key, key, labEvs_take, filterMap_take_of_isSome]
  intro x hx
  exact (List.mem_filter.mp hx).2

/-- **The labels of a prefix's graph are the restriction's.** -/
theorem poolLabels_take (L : List (Nat × P)) (m n : Nat) :
    (poolLabels lab (L.take m) n).thr = ((poolLabels lab L n).restrict (labCount lab (L.take
        m))).thr := by
  show (List.range n).map (labelRun lab (L.take m)).proj =
    ((List.range n).map (labelRun lab L).proj).mapIdx fun t l => l.take (labCount lab (L.take m) t)
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx]
    exact proj_labelRun_take lab L m i

/-- The labelled run of a prefix of a log is a prefix of the log's labelled run. -/
theorem labelRun_take_prefix (L : List (Nat × P)) (m : Nat) :
    (labelRun lab L).take (labelRun lab (L.take m)).length = labelRun lab (L.take m) :=
  (List.prefix_iff_eq_take.mp ((List.take_prefix m L).filterMap _)).symm

/-- Every prefix of a log's labelled run is the labelled run of a prefix of the log. -/
theorem exists_labelRun_take : ∀ (L : List (Nat × P)) (k : Nat),
    ∃ m, labelRun lab (L.take m) = (labelRun lab L).take k
  | [], k => ⟨0, by simp [labelRun]⟩
  | a :: L, 0 => ⟨0, by simp [labelRun]⟩
  | a :: L, k + 1 => by
    cases ha : lab a.2 with
    | none =>
      obtain ⟨m, hm⟩ := exists_labelRun_take L (k + 1)
      refine ⟨m + 1, ?_⟩
      simp only [labelRun, List.take_succ_cons, List.filterMap_cons, ha, Option.map_none] at hm ⊢
      exact hm
    | some l =>
      obtain ⟨m, hm⟩ := exists_labelRun_take L k
      refine ⟨m + 1, ?_⟩
      simp only [labelRun, List.take_succ_cons, List.filterMap_cons, ha, Option.map_some,
        List.take_succ_cons] at hm ⊢
      rw [hm]

/-- **A log's labelled events of a thread are its labelled run's entries of that thread.** -/
theorem labCount_eq_countP (M : List (Nat × P)) (t : Nat) :
    labCount lab M t = (labelRun lab M).countP fun q => decide (q.1 = t) := by
  rw [← LabRun.proj_length, labelRun_proj, List.length_filterMap_eq_countP, labCount, labEvs,
    List.countP_eq_length_filter]

/-- An event within a prefix's bounds is an event of the log's graph. -/
theorem mem_of_lt_labCount {L : List (Nat × P)} {n : Nat} (hn : ∀ p ∈ L, p.1 < n) (m : Nat)
    {e : Eid} (he : e.idx < labCount lab (L.take m) e.tid) : (poolLabels lab L n).mem e := by
  have hev := evAt_take lab L m e
  simp only [he, ↓reduceIte] at hev
  have hs : (evAt lab (L.take m) e).isSome := by
    change (((labEvs lab (L.take m) e.tid)[e.idx]?).map Prod.snd).isSome
    rw [List.getElem?_eq_getElem he]
    rfl
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  exact mem_of_evAt lab hn (hev ▸ hq)

variable [LT K] [DecidableEq K] [DecidableEq X]

/-- **The graph of a prefix of a log is the restriction of the log's graph** to the prefix's
events, when the log's graph is well formed and the prefix keeps the source of each of its reads. -/
theorem poolGraph_take {src key : P → Option K} {L : List (Nat × P)} {n : Nat} (m : Nat)
    (hW : (poolGraph lab src key L n).Wf)
    (hrf : (poolGraph lab src key L n).RfClosed (labCount lab (L.take m))) :
    poolGraph lab src key (L.take m) n =
      (poolGraph lab src key L n).restrict (labCount lab (L.take m)) := by
  -- abbreviations through equations
  obtain ⟨c, hc⟩ : ∃ c, c = labCount lab (L.take m) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = poolGraph lab src key L n := ⟨_, rfl⟩
  rw [← hc, ← hG]
  rw [← hc, ← hG] at hrf
  rw [← hG] at hW
  have hthr : (poolLabels lab (L.take m) n).thr = (G.restrict c).thr := by
    rw [hc, hG]; exact poolLabels_take lab L m n
  have hlab : ∀ e, (poolLabels lab (L.take m) n).lab e = (G.restrict c).lab e := fun e => by
    unfold Graph.lab; rw [hthr]
  have hloc : ∀ e, (poolLabels lab (L.take m) n).loc? e = (G.restrict c).loc? e := fun e => by
    unfold Graph.loc?; rw [hlab]
  have hev : (poolLabels lab (L.take m) n).events = (G.restrict c).events := by
    unfold Graph.events Graph.len; rw [hthr]
  have hisW : ∀ e, (poolLabels lab (L.take m) n).isW e ↔ (G.restrict c).isW e := fun e => by
    unfold Graph.isW Graph.has; rw [hlab]
  have hGl : ∀ e, G.lab e = (poolLabels lab L n).lab e := fun e => by rw [hG]; rfl
  have hGloc : ∀ e, G.loc? e = (poolLabels lab L n).loc? e := fun e => by
    unfold Graph.loc?; rw [hGl]
  have hkey : ∀ e, keyAt lab key (L.take
      m) e = if e.idx < c e.tid then keyAt lab key L e else none :=
    fun e => by rw [hc]; exact keyAt_take lab L m e
  -- reads-from
  have hrf' : ∀ r, srcOf lab src key (L.take m) n r = (G.restrict c).rf r := by
    intro r
    rw [rf_restrict]
    unfold srcOf
    rw [evAt_take, ← hc]
    by_cases hr : r.idx < c r.tid
    · simp only [hr, ↓reduceIte]
      have hGr0 : G.rf r = srcOf lab src key L n r := by rw [hG]; rfl
      rw [hGr0]
      unfold srcOf
      cases hk : (evAt lab L r).bind src with
      | none => rfl
      | some k =>
        simp only
        obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = ((poolLabels lab L n).events.find? fun w =>
            ((poolLabels lab L n).lab w).any Lab.isW && (poolLabels lab L n).loc? w ==
              (poolLabels lab L n).loc? r && keyAt lab key L w == some k).getD (missingSrc n) :=
          ⟨_, rfl⟩
        have hGr : G.rf r = some w₀ := by rw [hGr0]; unfold srcOf; rw [hk, hw₀]
        obtain ⟨-, hwW, -⟩ := hW.rf_dom r w₀ hGr
        have hwc : w₀.idx < c w₀.tid := hrf r w₀ hGr hr
        have hfind : ((poolLabels lab L n).events.find? fun w =>
            ((poolLabels lab L n).lab w).any Lab.isW && (poolLabels lab L n).loc? w ==
              (poolLabels lab L n).loc? r && keyAt lab key L w == some k) = some w₀ := by
          cases hf : ((poolLabels lab L n).events.find? fun w =>
              ((poolLabels lab L n).lab w).any Lab.isW && (poolLabels lab L n).loc? w ==
                (poolLabels lab L n).loc? r && keyAt lab key L w == some k) with
          | some w => rw [hw₀, hf]; rfl
          | none =>
            exfalso
            rw [hw₀, hf] at hwW
            have := mem_of_has hwW
            rw [hG] at this
            exact missingSrc_not_mem lab L n (srcOf lab src key L n) _ this
        rw [← hw₀]
        have hevG : (poolLabels lab L n).events = G.events := by
          unfold Graph.events Graph.len; rw [hG]; rfl
        have hfm : ((poolLabels lab (L.take m) n).events.find? fun w =>
            ((poolLabels lab (L.take m) n).lab w).any Lab.isW &&
              (poolLabels lab (L.take m) n).loc? w == (poolLabels lab (L.take m) n).loc? r &&
                keyAt lab key (L.take m) w == some k) = some w₀ := by
          rw [hev, events_restrict, List.find?_filter, ← hevG]
          rw [← find?_and_of_find? (q := fun e => decide (e.idx < c e.tid)) hfind
            (by simpa using hwc)]
          congr 1
          funext w
          by_cases hw : w.idx < c w.tid
          · have h1 : (poolLabels lab (L.take m) n).lab w = (poolLabels lab L n).lab w := by
              rw [hlab, lab_restrict, ← hGl]; simp [hw]
            have h2 : (poolLabels lab (L.take m) n).loc? w = (poolLabels lab L n).loc? w := by
              rw [hloc, loc?_restrict, ← hGloc]; simp [hw]
            have h3 : (poolLabels lab (L.take m) n).loc? r = (poolLabels lab L n).loc? r := by
              rw [hloc, loc?_restrict, ← hGloc]; simp [hr]
            simp only [hw, decide_true, true_and, h1, h2, h3, hkey w, ↓reduceIte]
          · simp [hw]
        rw [hfm]; rfl
    · simp [hr]
  -- coherence
  have hco : ∀ a b, (poolGraph lab src key (L.take m) n).co a b ↔ (G.restrict c).co a b := by
    intro a b
    show ((poolLabels lab (L.take m) n).isW a ∧ (poolLabels lab (L.take m) n).isW b ∧
        (poolLabels lab (L.take m) n).sameLoc a b ∧ ∃ ka kb, keyAt lab key (L.take m) a = some ka ∧
          keyAt lab key (L.take
              m) b = some kb ∧ ka < kb) ↔ G.co a b ∧ a.idx < c a.tid ∧ b.idx < c b.tid
    have hGco : G.co a b ↔ (G.isW a ∧ G.isW b ∧ G.sameLoc a b ∧ ∃ ka kb, keyAt lab key L a = some ka
        ∧
        keyAt lab key L b = some kb ∧ ka < kb) := by rw [hG]; rfl
    rw [hisW, hisW, hGco]
    constructor
    · rintro ⟨ha, hb, ⟨x, h1, h2⟩, ka, kb, hka, hkb, hlt⟩
      have ha' := (has_restrict c _ a).mp ha
      have hb' := (has_restrict c _ b).mp hb
      rw [hloc, loc?_restrict] at h1 h2
      rw [hkey] at hka hkb
      simp only [ha'.2, hb'.2, ↓reduceIte] at h1 h2 hka hkb
      exact ⟨⟨ha'.1, hb'.1, ⟨x, h1, h2⟩, ka, kb, hka, hkb, hlt⟩, ha'.2, hb'.2⟩
    · rintro ⟨⟨ha, hb, ⟨x, h1, h2⟩, ka, kb, hka, hkb, hlt⟩, hac, hbc⟩
      refine ⟨(has_restrict c _ a).mpr ⟨ha, hac⟩, (has_restrict c _ b).mpr ⟨hb, hbc⟩,
        ⟨x, ?_, ?_⟩, ka, kb, ?_, ?_, hlt⟩
      · rw [hloc, loc?_restrict]; simp only [hac, ↓reduceIte]; exact h1
      · rw [hloc, loc?_restrict]; simp only [hbc, ↓reduceIte]; exact h2
      · rw [hkey]; simp only [hac, ↓reduceIte]; exact hka
      · rw [hkey]; simp only [hbc, ↓reduceIte]; exact hkb
  show Graph.mk (poolLabels lab (L.take m) n).thr (srcOf lab src key (L.take m) n) _ =
    Graph.mk (G.restrict c).thr (G.restrict c).rf (G.restrict c).co
  rw [hthr]
  congr 1
  · funext r; exact hrf' r
  · funext a b; exact propext (hco a b)

/-- **The graph of a prefix of a labelled run, with the log's reads-from and coherence, is the
restriction of the log's graph** to the prefix of the log behind it. -/
theorem prefixGraph_eq_restrict {src key : P → Option K} {L : List (Nat × P)} {n : Nat}
    (hn : ∀ p ∈ L, p.1 < n) (m k : Nat) (hk : (labelRun lab L).take k = labelRun lab (L.take m)) :
    (labelRun lab L).prefixGraph n (poolGraph lab src key L n).rf (poolGraph lab src key L n).co
      k = (poolGraph lab src key L n).restrict (labCount lab (L.take m)) := by
  have hthr : (LabRun.graph ((labelRun lab L).take k) n (poolGraph lab src key L n).rf
      (poolGraph lab src key L n).co).thr =
      ((poolGraph lab src key L n).restrict (labCount lab (L.take m))).thr := by
    rw [hk]; exact poolLabels_take lab L m n
  have hlab : ∀ e, (LabRun.graph ((labelRun lab L).take k) n (poolGraph lab src key L n).rf
      (poolGraph lab src key L n).co).lab e =
      ((poolGraph lab src key L n).restrict (labCount lab (L.take m))).lab e := fun e => by
    unfold Graph.lab; rw [hthr]
  have hpres : ∀ e, ((LabRun.graph ((labelRun lab L).take k) n (poolGraph lab src key L n).rf
      (poolGraph lab src key L n).co).lab e).isSome = true ↔
      e.idx < labCount lab (L.take m) e.tid := fun e => by
    rw [hlab]
    change ((poolGraph lab src key L n).restrict _).mem e ↔ _
    rw [mem_restrict]
    exact ⟨fun h => h.2, fun h => ⟨mem_of_lt_labCount lab hn m h, h⟩⟩
  have ext : ∀ {G H : Graph Md X V O}, G.thr = H.thr → G.rf = H.rf → G.co = H.co → G = H := by
    intro G H h1 h2 h3; cases G; cases H; cases h1; cases h2; cases h3; rfl
  refine ext hthr ?_ ?_
  · funext e
    dsimp only [LabRun.prefixGraph, Graph.restrict]
    by_cases h : e.idx < labCount lab (L.take m) e.tid
    · simp only [(hpres e).mpr h, h, ↓reduceIte]
    · simp only [mt (hpres e).mp h, h, ↓reduceIte, Bool.false_eq_true]
  · funext a b
    dsimp only [LabRun.prefixGraph, Graph.restrict]
    simp only [Graph.mem, hpres]

/-- **A prefix whose graph is well formed keeps the source of each of its reads**, in the log's
well-formed graph: the prefix's graph finds, for each of its reads, a write with the key the read
names, and in the log's graph only the read's source carries that key at its location. -/
theorem rfClosed_of_take_wf {src key : P → Option K} {L : List (Nat × P)} {n : Nat} (m : Nat)
    (hW : (poolGraph lab src key L n).Wf) (hm : (poolGraph lab src key (L.take m) n).Wf) :
    (poolGraph lab src key L n).RfClosed (labCount lab (L.take m)) := by
  intro r w hrw hr
  have hev := evAt_take lab L m r
  simp only [hr, ↓reduceIte] at hev
  obtain ⟨hwW, hwl, hwk⟩ :=
    (srcOf_spec lab hrw).resolve_right fun h => not_wf_of_srcOf_missing lab (h ▸ hrw) hW
  cases hk : (evAt lab L r).bind src with
  | none => simp [poolGraph, srcOf, hk] at hrw
  | some k =>
    obtain ⟨w', hw'⟩ : ∃ w', srcOf lab src key (L.take m) n r = some w' := by
      unfold srcOf; rw [hev, hk]; exact ⟨_, rfl⟩
    obtain ⟨hw'W, hw'l, hw'k⟩ :=
      (srcOf_spec lab hw').resolve_right fun h => not_wf_of_srcOf_missing lab (h ▸ hw') hm
    rw [hev, hk, keyAt_take] at hw'k
    split at hw'k
    · rename_i hlt
      -- the prefix's labels are the log's within its bounds
      have hlab : ∀ e, e.idx < labCount lab (L.take m) e.tid →
          (poolLabels lab (L.take m) n).lab e = (poolLabels lab L n).lab e := fun e he => by
        have : (poolLabels lab (L.take m) n).lab e =
            ((poolLabels lab L n).restrict (labCount lab (L.take m))).lab e := by
          unfold Graph.lab; rw [poolLabels_take]
        rw [this, lab_restrict_of_lt he]
      have hW' : (poolGraph lab src key L n).isW w' := by
        obtain ⟨l, hl, hlw⟩ := hw'W
        exact ⟨l, (hlab w' hlt).symm.trans hl, hlw⟩
      have hl' : (poolGraph lab src key L n).loc? w' = (poolGraph lab src key L n).loc? r := by
        have h1 := hw'l
        unfold Graph.loc? at h1 ⊢
        change ((poolLabels lab (L.take m) n).lab w').bind _ =
          ((poolLabels lab (L.take m) n).lab r).bind _ at h1
        rw [hlab w' hlt, hlab r hr] at h1
        exact h1
      obtain ⟨x, hrx, -⟩ := (hW.rf_dom r w hrw).2.2
      have hsame : (poolGraph lab src key L n).sameLoc w w' := ⟨x, hwl.trans hrx, hl'.trans hrx⟩
      have hwk' : keyAt lab key L w = some k := hwk.trans hk
      have hww : w = w' := Classical.byContradiction fun hne => by
        rcases hW.co_total w w' hwW hW' hsame hne with
          ⟨-, -, -, ka, kb, h1, h2, h3⟩ | ⟨-, -, -, ka, kb, h1, h2, h3⟩
        · rw [hwk'] at h1; rw [hw'k] at h2
          cases h1; cases h2
          exact hW.co_irrefl w ⟨hwW, hwW, ⟨x, hwl.trans hrx, hwl.trans hrx⟩, _, _, hwk', hwk', h3⟩
        · rw [hw'k] at h1; rw [hwk'] at h2
          cases h1; cases h2
          exact hW.co_irrefl w ⟨hwW, hwW, ⟨x, hwl.trans hrx, hwl.trans hrx⟩, _, _, hwk', hwk', h3⟩
      exact hww ▸ hlt
    · cases hw'k

/-- **Checking the graph of each prefix of a log is accepting its labelled run step by step**,
with the reads-from and coherence of the log's graph, for a check that implies well-formedness
(`hok`), when the log's graph is well formed and the log's events belong to its `n` threads. -/
theorem stepwise_iff_take {ok : Graph Md X V O → Prop} (hok : ∀ G, ok G → G.Wf)
    {src key : P → Option K} {L : List (Nat × P)} {n : Nat} (hn : ∀ p ∈ L, p.1 < n)
    (hW : (poolGraph lab src key L n).Wf) :
    (labelRun lab L).Stepwise ok n (poolGraph lab src key L n).rf (poolGraph lab src key L n).co ↔
      ∀ m, ok (poolGraph lab src key (L.take m) n) := by
  constructor
  · intro hs m
    have hk := labelRun_take_prefix lab L m
    have hp := hs (labelRun lab (L.take m)).length (by
      have := congrArg List.length hk
      rw [List.length_take] at this
      omega)
    rw [prefixGraph_eq_restrict lab hn m _ hk] at hp
    rw [poolGraph_take lab m hW (Graph.rfClosed_of_wf_restrict (hok _ hp))]
    exact hp
  · intro hm k _
    obtain ⟨m, hm'⟩ := exists_labelRun_take lab L k
    rw [prefixGraph_eq_restrict lab hn m k hm'.symm]
    have h := hm m
    rw [poolGraph_take lab m hW (rfClosed_of_take_wf lab m hW (hok _ h))] at h
    exact h

end Take

end FVM.Concurrency
