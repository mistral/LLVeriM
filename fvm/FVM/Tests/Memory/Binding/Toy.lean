import FVM.Tests.Memory.Binding.ToyLang
import FVM.Libraries.Memory.WeakModels.Infinite

/-!
# A toy language bound to SC, lawful on many threads

A test-support module, with its tests. The toy language of `FVM.Tests.Memory.Binding.ToyLang`
(registers read and written, `ToyLang.Req`), with two access modes (`Mode`: plain or atomic), bound
to SC over registers that start at `0` (`SC.splitInit fun _ => 0`), with no race
(`RaceRule.none`: SC gives every racing read a value).

`toy` reads the pool's threads as the model's, and its decoder answers with the choices that keep
the log `pre`-consistent (`ToyLang.binding`). SC is fit for the toy (`model_ok`): extensible by a
sink (`snoc_pre`), and a one-thread consistent graph makes every read see the latest earlier write
(`seesLatest_of_graph`). Hence `toy_lawful` (`ToyLang.binding_lawful`).

`toy1` reads every pool thread as the model's thread `0`, with a deterministic decoder: a read
returns the coherence-maximal write of its location (`latest`). It is lawful too (`toy1_lawful`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Toy

open FVM.Concurrency Graph FVM.Tests.Memory.Binding.ToyLang

/-! ## The language -/

/-- Access modes: plain and atomic. -/
inductive Mode where
  | plain
  | atomic
  deriving DecidableEq, Repr

/-- The atomic mode. -/
def Mode.isAtomic : Mode → Bool
  | .atomic => true
  | .plain => false

instance : ModeClass Mode where
  atomic := Mode.isAtomic
  rel := Mode.isAtomic
  acq := Mode.isAtomic
  sc := Mode.isAtomic

variable {O : Type}

/-- The model: SC over registers that start at `0`. -/
abbrev model : SplitModel Mode Nat Nat O := SC.splitInit fun _ => 0

/-- SC with initial values: consistency is `pre`. -/
theorem cons_iff_pre (G : Graph Mode Nat Nat O) : (model (O := O)).toModel.cons G ↔ model.pre G :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- **SC with initial values is fit for the toy**: extensible by a sink (`snoc_pre`), and a
one-thread consistent graph makes every read see the latest earlier write
(`seesLatest_of_graph`). -/
theorem model_ok : ModelOk (model (O := O)) where
  fin_of_pre _ _ := trivial
  pre_empty G _ hm := ⟨Cat.cons_empty _ _ ‹_› hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (mem_of_lab hl) (hm r)⟩
  snoc_pre := snoc_pre
  seesLatest := seesLatest_of_graph
  trunc_exact := SC.truncExact_init _

/-! ## The toy on many threads is lawful -/

/-- **The toy bound to SC on many threads**, with no race. -/
abbrev toy : Binding (Req Mode) Empty O Mode Nat Nat O := binding model RaceRule.none

/-- **The toy bound to SC on many threads is lawful.** -/
instance toy_lawful : (toy (O := O)).Lawful := binding_lawful model_ok

/-! ## The toy on one model thread is lawful -/

section One

local notation "b0" => base (O := O) model RaceRule.none fun _ => 0

/-- A log read as one model thread uses at most that thread. -/
theorem tid_zero {H : TLog Mode O} {a : Eid} {l : Lab Mode Nat Nat O}
    (h : ((b0).graph H).lab a = some l) : a.tid = 0 := by
  have hn : numThr ((b0).mlog H) ≤ 1 := by
    have : ∀ L : List (Nat × PoolEv O (Access Nat Nat (AM Mode))), (∀ q ∈ L, q.1 = 0) →
        numThr L ≤ 1 := by
      intro L hL
      induction L with
      | nil => simp [numThr]
      | cons q L ih =>
        simp only [numThr, List.map_cons, List.foldr_cons] at ih ⊢
        have := ih fun q' h => hL q' (List.mem_cons_of_mem _ h)
        have := hL q List.mem_cons_self
        omega
    exact this _ fun q h => by
      simp only [Binding.mlog, List.mem_map] at h; obtain ⟨_, _, rfl⟩ := h; rfl
  refine Classical.byContradiction fun ht => ?_
  have : ((b0).graph H).lab a = none := by
    show (poolLabels (b0).plab ((b0).mlog H) (numThr ((b0).mlog H))).lab a = none
    rw [Graph.lab_getD, thr_poolLabels, ite_eq_right (by omega)]; rfl
  rw [this] at h; cases h

/-- On one model thread, a `join` of thread `0` closes a `po` cycle. -/
theorem no_join_zero {H : TLog Mode O} (hc : model.pre ((b0).graph H)) (a : Eid) :
    ((b0).graph H).lab a ≠ some (.join 0) := by
  intro ha
  obtain ⟨-, hac, -, -, -⟩ := SC.cons_split_iff.mp hc
  have ht := tid_zero ha
  have hpo : ((b0).graph H).po a a :=
    .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨by rw [ht]; exact ha, mem_of_lab ha⟩))))
  exact hac a (.single (SC.ord_den.mpr (.inl hpo)))

/-- **The decoder on one model thread**: a read returns the coherence-maximal write of its
location, naming its key (or the initial value, naming none); a write takes a key above every key
of the log. -/
def latest (H : TLog Mode O) : {β : Type} → (q : Req Mode β) → q.Ch → Prop
  | _, .read _ x, c => ∃ src, ReadSrc (fun _ => (0 : Nat)) ((b0).graph H) x c.1 src ∧
      c.2 = src.bind (keyAt (b0).plab (PoolEv.key Prod.snd) ((b0).mlog H))
  | _, .write .., k => k = kmax ((b0).mlog H) + 1

/-- **The toy bound to SC on one model thread**: every pool thread is the model's thread `0`. -/
abbrev toy1 : Binding (Req Mode) Empty O Mode Nat Nat O :=
  { base model RaceRule.none fun _ => 0 with choose := fun H _ _ q c => latest H q c }

/-- **On one model thread, a read that keeps the log consistent reads the coherence-maximal
write** (or the initial value, when its location has no write): every write is before it. -/
theorem onto_read {H : TLog Mode O} {t : Tid} {m : Mode} {x v : Nat} {s : Option Nat}
    (hP : (b0).Pre (H ++ [(t, .mem (.read x v (m, s)))])) :
    ∃ src, ReadSrc (fun _ => (0 : Nat)) ((b0).graph H) x v src ∧
      s = src.bind (keyAt (b0).plab (PoolEv.key Prod.snd) ((b0).mlog H)) := by
  have hP0 : (b0).Pre H := (b0).pre_prefixClosed _ _ hP
  obtain ⟨hW, -⟩ := hP0 H.length
  rw [List.take_length] at hW
  obtain ⟨hW', hc'⟩ := hP (H.length + 1)
  rw [List.take_of_length_le (by simp)] at hW' hc'
  have hl : (b0).plab (.mem (.read x v (m, s))) = some (.rd m x v) := rfl
  -- the graph of the extended log, and the source of its new read
  let G := (b0).graph H
  let r := G.next 0
  have hG' : (b0).graph (H ++ [(t, .mem (.read x v (m, s)))]) =
      poolGraph (b0).plab (PoolEv.src (b0).rsrc) (PoolEv.key (b0).wkey)
        ((b0).mlog H ++ [(0, .mem (.read x v (m, s)))])
        (numThr ((b0).mlog H ++ [(0, .mem (.read x v (m, s)))])) := by
    unfold Binding.graph; rw [mlog_snoc]
  rw [hG'] at hW'
  let src := (poolGraph (b0).plab (PoolEv.src (b0).rsrc) (PoolEv.key (b0).wkey)
    ((b0).mlog H ++ [(0, .mem (.read x v (m, s)))])
    (numThr ((b0).mlog H ++ [(0, .mem (.read x v (m, s)))]))).rf r
  have hev : (evAt (b0).plab ((b0).mlog H ++ [(0, .mem (.read x v (m, s)))]) r).bind
      (PoolEv.src (b0).rsrc) = s := by
    rw [evAt_snoc _ hl, ite_eq_left (show r = (poolLabels (b0).plab ((b0).mlog H)
      (numThr ((b0).mlog H))).next 0 from rfl)]; rfl
  have hsrc0 : src = none ↔ s = none := by
    show srcOf _ _ _ _ _ r = none ↔ _
    unfold srcOf; rw [hev]
    cases s <;> simp
  have hsrcw : ∀ w, src = some w → G.isW w ∧ G.loc? w = some x ∧
      keyAt (b0).plab (PoolEv.key Prod.snd) ((b0).mlog H) w = s := by
    intro w hw
    obtain ⟨hW1, hl1, hk1⟩ := srcOf_of_wf _ _ _ hW' hw
    have hwn : w ≠ (poolLabels (b0).plab ((b0).mlog H) (numThr ((b0).mlog H))).next 0 := by
      rintro rfl; have := (isW_snoc_next _ hl).mp hW1; cases this
    refine ⟨(isW_snoc_ne _ hl hwn).mp hW1, ?_, ?_⟩
    · have := (loc_snoc_ne' _ hl hwn).symm.trans (hl1.trans (loc_snoc_next' _ hl)); exact this
    · rw [← hev, ← hk1, keyAt_snoc _ _ hl, ite_eq_right hwn]
  have hgs : (b0).graph (H ++ [(t, .mem (.read x v (m, s)))]) = G.snoc 0 (.rd m x v) src := by
    rw [hG']
    refine poolGraph_snoc (b0).plab (PoolEv.src (b0).rsrc) (PoolEv.key (b0).wkey)
      (l := .rd m x v) (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) hl hW src
      (fun h0 => hsrc0.mpr h0) (fun k hk => ⟨rfl, ?_⟩) (fun h => by cases h)
    cases hsw : src with
    | none => rw [hsrc0.mp hsw] at hk; cases hk
    | some w =>
      obtain ⟨h1, h2, h3⟩ := hsrcw w hsw
      exact ⟨w, rfl, h1, h2, h3.trans hk⟩
  have hc'' : model.pre (G.snoc 0 (.rd m x v) src) := by
    have := hc'; rw [hgs] at this; exact this
  obtain ⟨hv, hac, -, -, hi⟩ := SC.cons_split_iff.mp hc''
  -- every write of the log is before the new read
  have hpo : ∀ w, G.isW w → (G.snoc 0 (.rd m x v) src).po w r := fun w hw => by
    have hm := mem_of_has hw
    have ht : w.tid = 0 := by obtain ⟨l, hl', -⟩ := hw; exact tid_zero hl'
    refine .single (Graph.poStep_iff_union.mpr (.inl ⟨by simp [r, Graph.next, ht], ?_, mem_snoc.mpr (.inr rfl)⟩))
    have := (mem_iff w).mp hm
    rw [ht] at this; exact this
  refine ⟨src, ?_, ?_⟩
  · cases hsw : src with
    | some w =>
      obtain ⟨hw, hx, -⟩ := hsrcw w hsw
      refine .inl ⟨w, rfl, hw, hx, fun b hb => ?_, ?_⟩
      · have hbW := (Graph.Wf.co_dom hW _ _ hb).2.1
        have hfr : (G.snoc 0 (.rd m x v) src).fr r b :=
          ⟨ne_next (mem_of_has hbW) |>.symm, w, by rw [rf_snoc_next, hsw], .inl hb⟩
        exact hac r (.tail (.single (SC.ord_den.mpr (.inr (.inr (.inr (.inl hfr))))))
          (SC.ord_den.mpr (.inl (hpo b hbW))))
      · have := hv r w (by rw [rf_snoc_next, hsw])
        rw [lab_snoc_next, lab_snoc_of_mem (mem_of_has hw)] at this
        simpa [Lab.rval?] using this.symm
    | none =>
      refine .inr ⟨rfl, fun w hw hx => ?_, ?_⟩
      · have hfr : (G.snoc 0 (.rd m x v) src).frNone r w :=
          ⟨ne_next (mem_of_has hw) |>.symm, by rw [rf_snoc_next, hsw], has_snoc_next.mpr rfl,
            (has_snoc_ne (ne_next (mem_of_has hw))).mpr hw,
            ⟨x, by rw [loc_snoc_next]; rfl, by rw [loc_snoc_ne (ne_next (mem_of_has hw))]; exact hx⟩⟩
        exact hac r (.tail (.single (SC.ord_den.mpr (.inr (.inr (.inr (.inr hfr))))))
          (SC.ord_den.mpr (.inl (hpo w hw))))
      · exact hi r x v (by rw [rf_snoc_next, hsw]) (by rw [loc_snoc_next]; rfl)
          (by rw [lab_snoc_next]; rfl)
  · cases hsw : src with
    | none => exact hsrc0.mp hsw
    | some w => exact ((hsrcw w hsw).2.2).symm

/-- **The toy bound to SC on one model thread is lawful**: its
decoder is deterministic. -/
instance toy1_lawful : (toy1 (O := O)).Lawful where
  one_thread tr :=
    one_thread_toy (race := RaceRule.none) (thr := fun _ => 0) model_ok.toModelOkW rfl tr
  one_thread_err _ _ _ e := e.elim
  err_indep _ _ _ _ _ _ _ _ e := e.elim
  choose_sound H m hR t β q c v m' hP hc hrun := by
    obtain ⟨rfl, hacc⟩ := grun_eq hrun
    show (b0).Pre (H ++ tagAccs t (gacc (ToyLang.decode.dec q c) m (gans q c) m'))
    rw [hacc]
    have hH := toyAcc_of_reaches (sm := model) (race := RaceRule.none) (thr := fun _ => 0) hR
    obtain ⟨hW, hcp⟩ := hP H.length
    rw [List.take_length] at hW hcp
    have hJ : ∀ a, ((b0).graph H).lab a ≠ some (.join ((b0).thr t)) := no_join_zero hcp
    cases q with
    | read mo x =>
      obtain ⟨a, s⟩ := c
      obtain ⟨src, hs, rfl⟩ := hc
      exact ext_read_of (race := RaceRule.none) (thr := fun _ => 0) (t := t) model_ok.toModelOkW
        hP hH hJ mo x hs
    | write mo x w =>
      have hk : c = kmax ((b0).mlog H) + 1 := hc
      subst hk
      exact ext_write (race := RaceRule.none) (thr := fun _ => 0) (t := t) model_ok.toModelOkW
        hP hH hJ mo x w
  choose_nonempty H m hR t β q hP _ := by
    cases q with
    | read mo x =>
      obtain ⟨hW, -⟩ := hP H.length
      rw [List.take_length] at hW
      obtain ⟨v, src, hs⟩ := exists_readSrc (fun _ => (0 : Nat)) hW x
      exact ⟨(v, _), src, hs, rfl⟩
    | write mo x w => exact ⟨_, rfl⟩
  lab_faithful q c m v m' h := by
    obtain ⟨rfl, hacc⟩ := grun_eq h
    show (gacc (ToyLang.decode.dec q c) m (gans q c) m').map (b0).alab = qlab q (gans q c)
    rw [hacc]; exact alab_accOf _ q c
  choose_onto H m _ t β q v _ := by
    rintro ⟨as, has, hP, -⟩
    cases q with
    | read mo x =>
      match as, has with
      | [.read x' v' (mo', s)], has =>
        simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
        obtain ⟨rfl, rfl, rfl⟩ := has
        obtain ⟨src, hs, hsk⟩ := onto_read hP
        exact ⟨(v', s), v', (), ⟨src, hs, hsk⟩, rfl, rfl⟩
      | [.write ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.update ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.fence _], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [], has => simp [qlab] at has
      | _ :: _ :: _, has => simp [qlab] at has
    | write mo x w => exact ⟨kmax ((b0).mlog H) + 1, (), (), rfl, rfl, rfl⟩
  trunc_exact := SC.truncExact_init _

end One

/-! ## One-thread agreement on a sequence -/

section Tests

abbrev TB : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy
abbrev TB1 : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy1

/-- `x := 1; r := x`, the read answered `v`. -/
def tr (v : Nat) : List (ReqAns (Req Mode)) :=
  [⟨Unit, .write .plain 0 1, ()⟩, ⟨Nat, .read .plain 0, v⟩]

theorem seq1 : ∃ s, TB.SeqRun TB.initSeq (tr 1) s := ⟨_, .cons rfl (.cons rfl (.nil _))⟩

theorem not_seq2 : ¬ ∃ s, TB.SeqRun TB.initSeq (tr 2) s := fun h =>
  absurd ((seqRun_iff (O := Empty) (tr 2) (fun _ => 0)).mp h 1 (by decide) .plain 0 2 rfl)
    (by decide)

/-- **One-thread agreement, many-thread binding**: a consistent guessing run answers `1`. -/
example : ∃ m H, TB.GRun .root TB.init [] (tr 1) m H ∧ TB.Cons H :=
  (toy_lawful.one_thread (tr 1)).mp seq1

/-- **One-thread agreement, one-thread binding.** -/
example : ∃ m H, TB1.GRun .root TB1.init [] (tr 1) m H ∧ TB1.Cons H :=
  (toy1_lawful.one_thread (tr 1)).mp seq1

/-- **No consistent guessing run answers `2`.** -/
example : ¬ ∃ m H, TB.GRun .root TB.init [] (tr 2) m H ∧ TB.Cons H :=
  fun h => not_seq2 ((toy_lawful.one_thread (tr 2)).mpr h)

/-- Both bindings bind SC with truncation after UB. -/
example : TB.postUB = .stop ∧ TB1.postUB = .stop := ⟨rfl, rfl⟩

end Tests

end FVM.Tests.Memory.Binding.Toy
