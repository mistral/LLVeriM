import FVM.Libraries.Memory.Binding.Request.Basic

/-!
# The request binding is lawful on whole runs

For every split model fit on whole runs for the admissible labels (`SplitModel.FitWOn ok init`),
the request binding (`Request.binding`) is lawful under the whole-run judgement
(`Request.binding_lawfulW`). The proof is the toy language's (`FVM.Tests.Memory.Binding.ToyLang`)
with locations, values and modes generic, updates, fences with a bookkeeping write, and errors:

* the logs the guessing memory reaches hold canonical admissible accesses only (`ReqAcc`,
  `reqAcc_of_reaches`): an inadmissible request fails before logging; so their graphs are
  admissible (`admBy_graph`), and every write in them carries a key (`key_of_isW`);
* **extension** (`ext_acc`, from `FitWOn.snoc_pre` alone, `SplitModel.SnocPreOn`): an admissible
  read or update from a coherence-maximal write (or of the initial value), naming its key, a write
  with a key above every key of the log, or a fence, extends a `pre`-consistent reached log by a
  thread not joined; so every admissible request has a choice that keeps the log `pre`-consistent
  (`ext_req`), the bookkeeping write of a fence after its fence;
* **one thread** (`one_thread_req`): the registers answer a sequence of requests iff each is
  admissible and the labels' reads and updates see the latest writes (`seqRun_iff`); a log of the
  main thread consistent as a whole makes them do (`FitWOn.seesLatest`), and conversely the
  extensions above build one, the value a read or an update chooses being the latest one;
* errors: both memories fail exactly the inadmissible requests, with `unsup`, whatever the choice:
  an update is admissible when both of its modes are (`Req.adm`), so the value it reads, which
  picks its mode (`Req.updMode`), cannot make it fail (`ok_updMode`).

Lawful in order for a truncation-exact model (`binding_lawful`, through
`Binding.LawfulW.lawful`). **Under the race rule** (`bindingRule`), lawful on whole runs for a model
fit for the admissible labels that reads only events (`bindingRule_lawfulW`): a main-thread log has
no race, so the rule judges it as the model (`bindingRule_wcons_root`), and extension asks nothing
of the model under the rule (`snocPreOn_raceVal`); a racing read names no source and carries a
label the rule allows (`bindingRule_racy`).
-/

namespace FVM.Memory.Binding.Request

open FVM FVM.Concurrency FVM.Memory FVM.Memory.WeakModels Graph
open FVM.Memory.Binding

variable {X V Md O Err E : Type}

/-! ## The accesses of reached logs -/

/-- An access is admissible under `ok`: its mode and location pass it. -/
def AccAdm (ok : Md → Option X → Bool) : Access X V (AM Md) → Prop
  | .read x _ am | .write x _ am | .update x _ _ am => ok am.mode (some x) = true
  | .fence am => ok am.mode none = true

/-- **The accesses of the binding's logs**: canonical (`Canon`) and admissible. -/
def ReqAcc (ok : Md → Option X → Bool) (a : Access X V (AM Md)) : Prop := Canon a ∧ AccAdm ok a

theorem decode_erase {β : Type} (q : Req X V Md β) (c : q.Ch) : (decode.dec q c).erase = q :=
  decode.erase_dec q c

theorem grun_eq {ok : Md → Option X → Bool} {unsup : Err} {β : Type} {q : Req X V Md β}
    {c : q.Ch} {m m' : Unit} {v : β} (h : grun ok unsup (decode.dec q c) m = .ok (v, m')) :
    v = (decode.dec q c).ans ∧ q.adm ok = true := by
  unfold grun at h
  rw [decode_erase] at h
  split at h
  · rename_i ha; cases h; exact ⟨rfl, ha⟩
  · cases h

theorem grun_ok {ok : Md → Option X → Bool} {unsup : Err} {β : Type} {q : Req X V Md β}
    (c : q.Ch) (h : q.adm ok = true) :
    grun ok unsup (decode.dec q c) () = .ok ((decode.dec q c).ans, ()) := by
  unfold grun; rw [decode_erase, ite_eq_left h]

theorem grun_error {ok : Md → Option X → Bool} {unsup : Err} {β : Type} {q : Req X V Md β}
    {c : q.Ch} {m : Unit} {e : Err} :
    grun ok unsup (decode.dec q c) m = .error e ↔ q.adm ok = false ∧ e = unsup := by
  unfold grun; rw [decode_erase]
  by_cases h : q.adm ok = true
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp only [Except.error.injEq]; simp at h; simp [h, eq_comm]

/-- **An admissible update's mode passes the test whatever it reads.** -/
theorem ok_updMode {ok : Md → Option X → Bool} {p : V → Bool} {mt mf : Md} {x : X}
    {f : V → Option V} (h : (Req.update p mt mf x f).adm ok = true) (a : V) :
    ok (Req.updMode p mt mf a) (some x) = true := by
  simp only [Req.adm, Bool.and_eq_true] at h
  cases hp : p a <;> simp [Req.updMode, hp, h.1, h.2]

/-- Some choice of every request. -/
def Req.someCh (init : X → V) : {β : Type} → (q : Req X V Md β) → q.Ch
  | _, .read _ x => (init x, none)
  | _, .write .. => (0 : Nat)
  | _, .update _ _ _ x _ => (init x, none, 0)
  | _, .fence .. => (0 : Nat)

theorem reqAcc_accOf {ok : Md → Option X → Bool} {β : Type} (q : Req X V Md β) (c : q.Ch)
    (h : q.adm ok = true) : ∀ a ∈ accOf q c, ReqAcc ok a := by
  cases q with
  | read m x =>
    intro a ha
    simp only [accOf, decode, Req.dec, gacc, List.mem_singleton] at ha
    subst ha; exact ⟨rfl, h⟩
  | write m x v =>
    intro a ha
    simp only [accOf, decode, Req.dec, gacc, List.mem_singleton] at ha
    subst ha; exact ⟨⟨rfl, rfl⟩, h⟩
  | update p mt mf x f =>
    intro a ha
    simp only [accOf, decode, Req.dec, gacc, GOp.ans] at ha
    split at ha <;> (simp only [List.mem_singleton] at ha; subst ha)
    · exact ⟨rfl, ok_updMode h _⟩
    · exact ⟨rfl, ok_updMode h _⟩
  | fence m bk =>
    intro a ha
    cases bk with
    | none =>
      simp only [accOf, decode, Req.dec, gacc, List.mem_singleton] at ha
      subst ha; exact ⟨⟨rfl, rfl⟩, h⟩
    | some b =>
      obtain ⟨mb, xb, vb⟩ := b
      simp only [Req.adm, Bool.and_eq_true] at h
      simp only [accOf, decode, Req.dec, gacc, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨⟨rfl, rfl⟩, h.1⟩
      · exact ⟨⟨rfl, rfl⟩, h.2⟩

section Bind

variable [DecidableEq X] {sm : SplitModel Md X V O} {ok : Md → Option X → Bool} {init : X → V}
  {unsup : Err} {st : Settings Err E Md X V O} {thr : Tid → Nat}

local notation "bt" => base sm ok init unsup st thr

/-- The log entries of the binding. -/
abbrev RLog (X V Md E : Type) := List (Ev E (Access X V (AM Md)))

theorem alab_accOf {β : Type} (q : Req X V Md β) (c : q.Ch) :
    (accOf q c).map (bt).alab = qlab q (decode.dec q c).ans := by
  cases q with
  | read m x => rfl
  | write m x v => rfl
  | update p mt mf x f =>
    simp only [accOf, decode, Req.dec, gacc, GOp.ans, qlab]
    split <;> rfl
  | fence m bk =>
    cases bk with
    | none => rfl
    | some b => obtain ⟨mb, xb, vb⟩ := b; rfl

theorem admBy_alab {a : Access X V (AM Md)} (h : AccAdm ok a) : ((bt).alab a).AdmBy ok := by
  intro m hm
  cases a <;> simp only [Binding.alab, Access.lab, Lab.mapMd, Lab.mode?, Option.some.injEq] at hm <;>
    subst hm <;> exact h

omit [DecidableEq X] in
/-- A pool event that is no memory event has a label with no mode. -/
theorem mode_labVia {obs : E → Option O} {th : Tid → Nat} {alab : Access X V (AM Md) → Lab Md X V O}
    {q : PoolEv E (Access X V (AM Md))} {l : Lab Md X V O} (h : PoolEv.labVia obs th alab q = some l)
    (hq : ∀ a, q ≠ .mem a) : l.mode? = none := by
  cases q with
  | ev e =>
    simp only [PoolEv.labVia, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h; rfl
  | mem a => exact absurd rfl (hq a)
  | badJoin u why =>
    cases why <;> simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  | rdv r e =>
    cases e with
    | meet n kd => simp only [PoolEv.labVia, Option.some.injEq] at h; subst h; rfl
    | gathered n => simp only [PoolEv.labVia, Option.some.injEq] at h; subst h; rfl
    | _ => simp [PoolEv.labVia] at h
  | test _ _ m =>
    cases m <;> simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h
    subst h; rfl
  | _ => simp only [PoolEv.labVia, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- Every memory event of a log the guessing memory reaches is canonical and admissible. -/
theorem reqAcc_of_reaches {H : RLog X V Md E} {m : Unit} (h : (bt).GReaches H m) :
    ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a := by
  induction h with
  | nil => intro e he; cases he
  | @req H m t β q c v m' _ hr ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · obtain ⟨rfl, hadm⟩ := grun_eq (m := m) hr
      have he' : e ∈ tagAccs t (accOf q c) := he
      simp only [tagAccs, List.mem_map] at he'
      obtain ⟨a', ha', rfl⟩ := he'
      have := PoolEv.mem.inj hea
      subst this
      exact reqAcc_accOf q c hadm _ ha'
  | pool t e' _ hne ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · simp only [List.mem_singleton] at he; subst he; exact absurd hea (hne a)

theorem mem_mlog {H : RLog X V Md E} {j : Nat} {q : PoolEv E (Access X V (AM Md))}
    (h : (j, q) ∈ (bt).mlog H) : ∃ i, (i, q) ∈ H := by
  unfold Binding.mlog at h
  obtain ⟨⟨i, q'⟩, hq, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  exact ⟨i, he.2 ▸ hq⟩

/-- **The graph of a log of admissible accesses is admissible.** -/
theorem admBy_graph {H : RLog X V Md E} (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) :
    ((bt).graph H).AdmBy ok := by
  intro e l hl
  obtain ⟨⟨j, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ hl
  obtain ⟨i, hi⟩ := mem_mlog hq
  by_cases hm : ∃ a, q = .mem a
  · obtain ⟨a, rfl⟩ := hm
    have hl' : (bt).alab a = l := Option.some.inj hql
    subst hl'
    exact admBy_alab (hH _ hi a rfl).2
  · have := mode_labVia hql (fun a h => hm ⟨a, h⟩)
    intro m hm'; rw [this] at hm'; cases hm'

/-- No event of a log that does not join `t` joins it after appending accesses. -/
theorem notJoined_append {H : RLog X V Md E} {t u : Tid} (hJ : (bt).NotJoined H t)
    (as : List (Access X V (AM Md))) : (bt).NotJoined (H ++ tagAccs u as) t := by
  intro e he hl
  rcases List.mem_append.mp he with he | he
  · exact hJ e he hl
  · simp only [tagAccs, List.mem_map] at he
    obtain ⟨a, -, rfl⟩ := he
    cases a <;> simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at hl

/-- No event of the graph joins the model's thread of `t`, when no event of the log does. -/
theorem notJoined_graph {H : RLog X V Md E} {t : Tid} (hJ : (bt).NotJoined H t) :
    ∀ a, ((bt).graph H).lab a ≠ some (.join ((bt).thr t)) := fun a ha => by
  obtain ⟨⟨j, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ ha
  obtain ⟨i, hi⟩ := mem_mlog hq
  exact hJ _ hi hql

/-! ## Keys -/

omit [DecidableEq X] in
/-- The largest key the log's entries carry. -/
def kmax {T : Type} (L : List (T × PoolEv E (Access X V (AM Md)))) : Nat :=
  (L.map fun e => (PoolEv.key AM.key e.2).getD 0).foldr max 0

omit [DecidableEq X] in
theorem le_kmax {T : Type} {L : List (T × PoolEv E (Access X V (AM Md)))}
    {e : T × PoolEv E (Access X V (AM Md))} (he : e ∈ L) {k : Nat}
    (hk : PoolEv.key AM.key e.2 = some k) : k ≤ kmax L := by
  induction L with
  | nil => cases he
  | cons a L ih =>
    simp only [kmax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp he with rfl | he
    · rw [hk]; simp only [Option.getD_some]; omega
    · have := ih he; omega

omit [DecidableEq X] in
theorem kmax_snoc_none {T : Type} (L : List (T × PoolEv E (Access X V (AM Md)))) (j : T)
    {q : PoolEv E (Access X V (AM Md))} (hq : PoolEv.key AM.key q = none) :
    kmax (L ++ [(j, q)]) = kmax L := by
  simp [kmax, List.foldr_append, hq]

theorem evAt_mem {L : List (Nat × PoolEv E (Access X V (AM Md)))} {r : Eid}
    {q : PoolEv E (Access X V (AM Md))}
    (h : evAt (bt).plab L r = some q) : ∃ j, (j, q) ∈ L := by
  unfold evAt at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x.1, (List.mem_filter.mp (List.mem_filter.mp (List.mem_of_getElem? hx)).1).1⟩

/-- **A write of the graph of a reached log carries a key**, at most the largest. -/
theorem key_of_isW {H : RLog X V Md E} (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {w : Eid}
    (hw : ((bt).graph H).isW w) :
    ∃ k, keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H) w = some k ∧
      k ≤ kmax ((bt).mlog H) := by
  obtain ⟨l, hl, hW⟩ := hw
  have hlt : w.tid < numThr ((bt).mlog H) := by
    refine Classical.byContradiction fun hn => ?_
    have : ((bt).graph H).lab w = none := by
      show (poolLabels (bt).plab ((bt).mlog H) (numThr ((bt).mlog H))).lab w = none
      rw [Graph.lab_getD, thr_poolLabels]; simp [hn]
    rw [this] at hl; cases hl
  have hl' : (evAt (bt).plab ((bt).mlog H) w).bind (bt).plab = some l := by
    rw [← lab_evAt (bt).plab ((bt).mlog H) (numThr ((bt).mlog H)) (fun _ => none) (fun _ _ => False)
      w hlt]
    exact hl
  obtain ⟨q, hq, hql⟩ := Option.bind_eq_some_iff.mp hl'
  obtain ⟨j, hj⟩ := evAt_mem hq
  obtain ⟨i, hi⟩ := mem_mlog hj
  by_cases hm : ∃ a, q = .mem a
  · obtain ⟨a, rfl⟩ := hm
    have hl2 : (bt).alab a = l := Option.some.inj hql
    subst hl2
    have hc := (hH _ hi a rfl).1
    cases a with
    | read x v am => simp [Binding.alab, Access.lab, Lab.mapMd, Lab.isW] at hW
    | fence am => simp [Binding.alab, Access.lab, Lab.mapMd, Lab.isW] at hW
    | write x v am =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc.2
      exact ⟨k, by simp [keyAt, hq, PoolEv.key, hk], le_kmax hj (by simp [PoolEv.key, hk])⟩
    | update x vr vw am =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨k, by simp [keyAt, hq, PoolEv.key, hk], le_kmax hj (by simp [PoolEv.key, hk])⟩
  · have := mode_labVia hql (fun a h => hm ⟨a, h⟩)
    cases l <;> simp_all [Lab.isW, Lab.mode?]

theorem mlog_snoc (H : RLog X V Md E) (t : Tid) (q : PoolEv E (Access X V (AM Md))) :
    (bt).mlog (H ++ [(t, q)]) = (bt).mlog H ++ [(thr t, q)] := by
  simp [Binding.mlog, base]

/-- The source of a read from a source in the graph, named by its key. -/
theorem readSrc_keys {H : RLog X V Md E} (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {x : X}
    {v : V} {src : Option Eid} (hs : ReadSrc init ((bt).graph H) x v src) :
    (src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H)) = none → src = none) ∧
    ∀ k, src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H)) = some k →
      ∃ w, src = some w ∧ ((bt).graph H).isW w ∧ ((bt).graph H).loc? w = some x ∧
        keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H) w = some k := by
  refine ⟨fun h0 => ?_, fun k hk => ?_⟩
  · rcases hs with ⟨w, rfl, hw, -⟩ | ⟨rfl, -⟩
    · obtain ⟨k, hk, -⟩ := key_of_isW hH hw
      simp [hk] at h0
    · rfl
  · rcases hs with ⟨w, rfl, hw, hx, -⟩ | ⟨rfl, -⟩
    · exact ⟨w, rfl, hw, hx, by simpa using hk⟩
    · simp at hk

omit [DecidableEq X] in
theorem reqAcc_snoc {H : RLog X V Md E} (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a)
    {t : Tid} {a : Access X V (AM Md)} (ha : ReqAcc ok a) :
    ∀ e ∈ H ++ [(t, .mem a)], ∀ b, e.2 = .mem b → ReqAcc ok b := by
  intro e he b hb
  rcases List.mem_append.mp he with he | he
  · exact hH e he b hb
  · simp only [List.mem_singleton] at he; subst he
    cases PoolEv.mem.inj hb; exact ha

/-! ## Extension -/

variable (hM : sm.SnocPreOn ok init)
include hM

/-- **An admissible access whose label and source extend the graph, naming its source's key and
with a key above every key of the log if it writes, extends a `pre`-consistent reached log by a
thread not joined.** -/
theorem ext_acc {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {a : Access X V (AM Md)} (ha : AccAdm ok a) {x : X} {src : Option Eid}
    (hx : ExtOk init ((bt).graph H) ((bt).alab a) x src)
    (hs0 : PoolEv.src (E := E) AM.src (.mem a) = none → src = none)
    (hs : ∀ k, PoolEv.src (E := E) AM.src (.mem a) = some k → ∃ w, src = some w ∧
      ((bt).graph H).isW w ∧ ((bt).graph H).loc? w = ((bt).alab a).loc? ∧
      keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H) w = some k)
    (hk : ((bt).alab a).isW = true → ∃ kn, PoolEv.key (E := E) AM.key (.mem a) = some kn ∧
      kmax ((bt).mlog H) < kn) :
    (bt).Pre (H ++ [(t, .mem a)]) := by
  obtain ⟨hW, hc⟩ := hP H.length
  rw [List.take_length] at hW hc
  refine ((bt).pre_snoc_iff _ _).mpr ⟨hP, ?_⟩
  have hg : (bt).graph (H ++ [(t, .mem a)]) = ((bt).graph H).snoc (thr t) ((bt).alab a) src := by
    unfold Binding.graph
    rw [mlog_snoc]
    refine poolGraph_snoc' (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
      (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) rfl hW src hs0 hs
      (fun hw => .inl ?_)
    obtain ⟨kn, hkn, hlt⟩ := hk hw
    refine ⟨kn, hkn, fun w hw' _ => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := key_of_isW hH hw'
    exact ⟨k, hk1, Nat.lt_of_le_of_lt hk2 hlt⟩
  unfold Binding.CG
  rw [hg]
  exact hM hW hc (admBy_graph hH) (admBy_alab ha) (notJoined_graph hJ) hx

/-- **A read from a source extends a `pre`-consistent reached log.** -/
theorem ext_read {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {m : Md} {x : X} (hok : ok m (some x) = true) {v : V} {src : Option Eid}
    (hs : ReadSrc init ((bt).graph H) x v src) :
    (bt).Pre (H ++ [(t, .mem (.read x v
      ⟨m, src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H)), none⟩))]) := by
  obtain ⟨h0, h1⟩ := readSrc_keys hH hs
  exact ext_acc hM hP hH hJ hok (ExtOk.read hs) h0 h1 (fun h => by cases h)

/-- **An update from a source, with a key above every key of the log, extends a `pre`-consistent
reached log.** -/
theorem ext_update {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {m : Md} {x : X} (hok : ok m (some x) = true) {v w : V} {src : Option Eid}
    (hs : ReadSrc init ((bt).graph H) x v src) {k : Nat} (hk : kmax ((bt).mlog H) < k) :
    (bt).Pre (H ++ [(t, .mem (.update x v w
      ⟨m, src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H)), some k⟩))]) := by
  obtain ⟨h0, h1⟩ := readSrc_keys hH hs
  exact ext_acc hM hP hH hJ hok (ExtOk.update hs) h0 h1 (fun _ => ⟨k, rfl, hk⟩)

/-- **A write with a key above every key of the log extends a `pre`-consistent reached log.** -/
theorem ext_write {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {m : Md} {x : X} (hok : ok m (some x) = true) (v : V) {k : Nat}
    (hk : kmax ((bt).mlog H) < k) :
    (bt).Pre (H ++ [(t, .mem (.write x v ⟨m, none, some k⟩))]) :=
  ext_acc hM hP hH hJ hok (ExtOk.write m x v) (fun _ => rfl) (fun _ h => by cases h)
    (fun _ => ⟨k, rfl, hk⟩)

/-- **A fence extends a `pre`-consistent reached log.** -/
theorem ext_fence {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {m : Md} (hok : ok m none = true) (x : X) :
    (bt).Pre (H ++ [(t, .mem (.fence ⟨m, none, none⟩))]) :=
  ext_acc hM hP hH hJ hok (ExtOk.fence m x) (fun _ => rfl) (fun _ h => by cases h)
    (fun h => by cases h)

/-- **Every admissible request has a choice that keeps a `pre`-consistent reached log
`pre`-consistent**, by a thread not joined: a read or an update from a coherence-maximal write
(`exists_readSrc`), writes with a key above every key of the log, a fence then its bookkeeping
write. -/
theorem ext_req [Nonempty X] {H : RLog X V Md E} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ReqAcc ok a) {t : Tid} (hJ : (bt).NotJoined H t)
    {β : Type} (q : Req X V Md β) (hq : q.adm ok = true) :
    ∃ c, (bt).Pre (H ++ tagAccs t (accOf q c)) := by
  obtain ⟨hW, -⟩ := hP H.length
  rw [List.take_length] at hW
  cases q with
  | read m x =>
    obtain ⟨v, src, hs⟩ := exists_readSrc init hW x
    refine ⟨(v, src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H))), ?_⟩
    simpa [tagAccs, accOf, decode, Req.dec, gacc, GOp.ans] using ext_read hM hP hH hJ hq hs
  | write m x v =>
    refine ⟨(kmax ((bt).mlog H) + 1 : Nat), ?_⟩
    simpa [tagAccs, accOf, decode, Req.dec, gacc, GOp.ans] using
      ext_write hM hP hH hJ hq v (Nat.lt_succ_self _)
  | update p mt mf x f =>
    obtain ⟨v, src, hs⟩ := exists_readSrc init hW x
    refine ⟨(v, src.bind (keyAt (bt).plab (PoolEv.key AM.key) ((bt).mlog H)),
      kmax ((bt).mlog H) + 1), ?_⟩
    simp only [accOf, decode, Req.dec, gacc, GOp.ans]
    split
    · simpa [tagAccs] using ext_update hM hP hH hJ (ok_updMode hq v) hs (Nat.lt_succ_self _)
    · simpa [tagAccs] using ext_read hM hP hH hJ (ok_updMode hq v) hs
  | fence m bk =>
    obtain ⟨x⟩ := ‹Nonempty X›
    cases bk with
    | none =>
      refine ⟨(0 : Nat), ?_⟩
      simpa [tagAccs, accOf, decode, Req.dec, gacc] using ext_fence hM hP hH hJ hq x
    | some b =>
      obtain ⟨mb, xb, vb⟩ := b
      simp only [Req.adm, Bool.and_eq_true] at hq
      refine ⟨(kmax ((bt).mlog H) + 1 : Nat), ?_⟩
      have h1 := ext_fence hM hP hH hJ hq.1 xb
      have hH1 := reqAcc_snoc (t := t) hH (a := .fence ⟨m, none, none⟩) ⟨⟨rfl, rfl⟩, hq.1⟩
      have hJ1 : (bt).NotJoined (H ++ [(t, .mem (.fence ⟨m, none, none⟩))]) t := by
        simpa [tagAccs] using notJoined_append hJ (u := t) [.fence ⟨m, none, none⟩]
      have hk : kmax ((bt).mlog (H ++ [(t, .mem (.fence ⟨m, none, none⟩))])) <
          kmax ((bt).mlog H) + 1 := by
        rw [mlog_snoc, kmax_snoc_none _ _ rfl]; exact Nat.lt_succ_self _
      have h2 := ext_write hM h1 hH1 hJ1 hq.2 vb hk
      simpa [tagAccs, accOf, decode, Req.dec, gacc, List.append_assoc] using h2

end Bind

/-! ## Decoder completeness -/

/-- **Every canonical list of accesses with a request's labels is the accesses of a choice**,
answering with the labels' value. -/
theorem accOf_onto {β : Type} (q : Req X V Md β) {v : β} {as : List (Access X V (AM Md))}
    (has : as.map (fun a => (Access.lab a : Lab (AM Md) X V O).mapMd AM.mode) = qlab q v)
    (hc : ∀ a ∈ as, Canon a) : ∃ c, accOf q c = as ∧ (decode.dec q c).ans = v := by
  cases q with
  | read m x =>
    match as, has, hc with
    | [.read x' v' ⟨m', s, k⟩], has, hc =>
      simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, qlab, List.cons.injEq,
        Lab.rd.injEq, and_true] at has
      obtain ⟨rfl, rfl, rfl⟩ := has
      have hk : k = none := hc _ (List.mem_singleton_self _)
      subst hk
      exact ⟨(v', s), rfl, rfl⟩
    | [.write ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [.update ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [.fence _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [], has, _ => simp [qlab] at has
    | _ :: _ :: _, has, _ => simp [qlab] at has
  | write m x w =>
    match as, has, hc with
    | [.write x' w' ⟨m', s, k⟩], has, hc =>
      simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, qlab, List.cons.injEq,
        Lab.wr.injEq, and_true] at has
      obtain ⟨rfl, rfl, rfl⟩ := has
      obtain ⟨hs, hk⟩ := hc _ (List.mem_singleton_self _)
      obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hk
      subst hs
      exact ⟨k, rfl, rfl⟩
    | [.read ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [.update ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [.fence _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
    | [], has, _ => simp [qlab] at has
    | _ :: _ :: _, has, _ => simp [qlab] at has
  | update p mt mf x f =>
    cases hf : f v with
    | some w =>
      have has' : as.map (fun a => (Access.lab a : Lab (AM Md) X V O).mapMd AM.mode) =
          [.upd (Req.updMode p mt mf v) x v w] := by rw [has]; simp only [qlab, hf]
      match as, has', hc with
      | [.update x' v' w' ⟨m', s, k⟩], has', hc =>
        simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, List.cons.injEq,
          Lab.upd.injEq, and_true] at has'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := has'
        obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp (hc _ (List.mem_singleton_self _))
        exact ⟨(v', s, k), by simp [accOf, decode, Req.dec, gacc, GOp.ans, hf], rfl⟩
      | [.read ..], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [.write ..], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [.fence _], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [], has', _ => simp at has'
      | _ :: _ :: _, has', _ => simp at has'
    | none =>
      have has' : as.map (fun a => (Access.lab a : Lab (AM Md) X V O).mapMd AM.mode) =
          [.rd (Req.updMode p mt mf v) x v] := by rw [has]; simp only [qlab, hf]
      match as, has', hc with
      | [.read x' v' ⟨m', s, k⟩], has', hc =>
        simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, List.cons.injEq,
          Lab.rd.injEq, and_true] at has'
        obtain ⟨rfl, rfl, rfl⟩ := has'
        have hk : k = none := hc _ (List.mem_singleton_self _)
        subst hk
        exact ⟨(v', s, 0), by simp [accOf, decode, Req.dec, gacc, GOp.ans, hf], rfl⟩
      | [.update ..], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [.write ..], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [.fence _], has', _ => simp [Access.lab, Lab.mapMd] at has'
      | [], has', _ => simp at has'
      | _ :: _ :: _, has', _ => simp at has'
  | fence m bk =>
    cases bk with
    | none =>
      match as, has, hc with
      | [.fence ⟨m', s, k⟩], has, hc =>
        simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, qlab, List.cons.injEq,
          Lab.fence.injEq, and_true] at has
        subst has
        obtain ⟨rfl, rfl⟩ := hc _ (List.mem_singleton_self _)
        exact ⟨(0 : Nat), rfl, rfl⟩
      | [.read ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.write ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.update ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [], has, _ => simp [qlab] at has
      | _ :: _ :: _, has, _ => simp [qlab] at has
    | some b =>
      obtain ⟨mb, xb, vb⟩ := b
      match as, has, hc with
      | [.fence ⟨m', s, k⟩, .write x' w' ⟨m'', s', k'⟩], has, hc =>
        simp only [List.map_cons, List.map_nil, Access.lab, Lab.mapMd, qlab, List.cons.injEq,
          Lab.fence.injEq, Lab.wr.injEq, and_true] at has
        obtain ⟨rfl, rfl, rfl, rfl⟩ := has
        obtain ⟨rfl, rfl⟩ := hc _ (List.mem_cons_self ..)
        obtain ⟨rfl, hk⟩ := hc _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hk
        exact ⟨k, rfl, rfl⟩
      | [], has, _ => simp [qlab] at has
      | [_], has, _ => simp [qlab] at has
      | _ :: _ :: _ :: _, has, _ => simp [qlab] at has
      | [.read .., _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.write .., _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.update .., _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.fence _, .read ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.fence _, .update ..], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has
      | [.fence _, .fence _], has, _ => simp [Access.lab, Lab.mapMd, qlab] at has

/-! ## The sequential memory -/

section Seq

variable [DecidableEq X] {ok : Md → Option X → Bool} {unsup : Err}

/-- The labels of a sequence of answered requests. -/
def trLabs (tr : List (ReqAns (Req X V Md))) : List (Lab Md X V O) :=
  tr.flatMap fun ra => qlab ra.q ra.v

theorem seesLatestR_nil (s : X → V) : SeesLatestR s ([] : List (Lab Md X V O)) :=
  fun i hi => by simp at hi

theorem seesLatestR_cons (s : X → V) (l : Lab Md X V O) (ls : List (Lab Md X V O)) :
    SeesLatestR s (l :: ls) ↔
      (∀ x a, l.loc? = some x → l.rval? = some a → a = s x) ∧ SeesLatestR (stepR s l) ls := by
  constructor
  · intro h
    refine ⟨fun x a hx ha => ?_, fun i hi x a hx ha => ?_⟩
    · have := h 0 (by simp) x a (by simpa using hx) (by simpa using ha)
      simpa [regs] using this
    · have := h (i + 1) (by simp; omega) x a (by simpa using hx) (by simpa using ha)
      simpa [regs, List.take_succ_cons] using this
  · rintro ⟨h0, h⟩ i hi x a hx ha
    cases i with
    | zero => simpa [regs] using h0 x a (by simpa using hx) (by simpa using ha)
    | succ i =>
      have := h i (by simp at hi; omega) x a (by simpa using hx) (by simpa using ha)
      simpa [regs, List.take_succ_cons] using this

theorem seesLatestR_append (s : X → V) : ∀ (ls₁ ls₂ : List (Lab Md X V O)),
    SeesLatestR s (ls₁ ++ ls₂) ↔ SeesLatestR s ls₁ ∧ SeesLatestR (regs s ls₁) ls₂
  | [], ls₂ => by simp [seesLatestR_nil, regs]
  | l :: ls₁, ls₂ => by
    rw [List.cons_append, seesLatestR_cons, seesLatestR_cons, seesLatestR_append _ ls₁ ls₂]
    simp only [regs, List.foldl_cons, and_assoc]

theorem seesLatestR_at {s : X → V} {ls rest : List (Lab Md X V O)} {l : Lab Md X V O} {x : X}
    {a : V} (h : SeesLatestR s (ls ++ l :: rest)) (hx : l.loc? = some x) (ha : l.rval? = some a) :
    a = regs s ls x :=
  ((seesLatestR_cons _ _ _).mp ((seesLatestR_append s ls _).mp h).2).1 x a hx ha

theorem stepR_rd (s : X → V) (m : Md) (x : X) (a : V) :
    stepR s (Lab.rd m x a : Lab Md X V O) = s := by
  funext y; simp [stepR, Lab.loc?, Lab.wval?]

theorem stepR_wr (s : X → V) (m : Md) (x : X) (v : V) :
    stepR s (Lab.wr m x v : Lab Md X V O) = upd s x v := by
  funext y
  by_cases h : y = x
  · subst h; simp [stepR, Lab.loc?, Lab.wval?, upd]
  · simp [stepR, Lab.loc?, upd, h, Ne.symm h]

theorem stepR_upd (s : X → V) (m : Md) (x : X) (a w : V) :
    stepR s (Lab.upd m x a w : Lab Md X V O) = upd s x w := by
  funext y
  by_cases h : y = x
  · subst h; simp [stepR, Lab.loc?, Lab.wval?, upd]
  · simp [stepR, Lab.loc?, upd, h, Ne.symm h]

theorem stepR_fence (s : X → V) (m : Md) : stepR s (Lab.fence m : Lab Md X V O) = s := by
  funext y; simp [stepR, Lab.loc?]

theorem srun_error {β : Type} (q : Req X V Md β) (s : X → V) (e : Err) :
    srun ok unsup q s = .error e ↔ q.adm ok = false ∧ e = unsup := by
  unfold srun
  by_cases h : q.adm ok = true
  · rw [ite_eq_left h]
    cases q with
    | read => simp [h]
    | write => simp [h]
    | update => simp [h]
    | fence m bk => cases bk with
      | none => simp [h]
      | some b => obtain ⟨_, _, _⟩ := b; simp [h]
  · rw [ite_eq_right h]; simp at h; simp [h, eq_comm]

theorem seesLatestR_one (s : X → V) (l : Lab Md X V O) :
    SeesLatestR s [l] ↔ ∀ x a, l.loc? = some x → l.rval? = some a → a = s x := by
  rw [seesLatestR_cons]; simp [seesLatestR_nil]

theorem seesLatestR_noRead {s : X → V} {ls : List (Lab Md X V O)}
    (h : ∀ l ∈ ls, l.rval? = none) : SeesLatestR s ls := by
  intro i hi x a _ ha
  rw [h _ (List.getElem_mem hi)] at ha; cases ha

/-- An admissible request: the registers answer it with the value its labels' reads see. -/
theorem srun_adm {β : Type} (q : Req X V Md β) (s : X → V) (h : q.adm ok = true) :
    ∃ a, srun ok unsup q s = .ok (a, regs s (qlab (O := O) q a)) ∧
      ∀ v, SeesLatestR s (qlab (O := O) q v) ↔ v = a := by
  unfold srun; rw [ite_eq_left h]
  cases q with
  | read m x =>
    refine ⟨s x, by simp only [qlab, regs, List.foldl_cons, List.foldl_nil, stepR_rd], fun v => ?_⟩
    simp only [qlab, seesLatestR_one, Lab.loc?, Lab.rval?, Option.some.injEq]
    constructor
    · intro h1; exact h1 x v rfl rfl
    · rintro rfl x' a h1 h2; subst h1; subst h2; rfl
  | write m x w =>
    refine ⟨(), by simp only [qlab, regs, List.foldl_cons, List.foldl_nil, stepR_wr],
      fun v => ⟨fun _ => rfl, fun _ => seesLatestR_noRead (by simp [qlab, Lab.rval?])⟩⟩
  | update p mt mf x f =>
    refine ⟨s x, ?_, fun v => ?_⟩
    · cases hf : f (s x) <;> simp [qlab, hf, regs, stepR_upd, stepR_rd]
    · cases hf : f v <;>
        simp only [qlab, hf, seesLatestR_one, Lab.loc?, Lab.rval?, Option.some.injEq] <;>
        constructor
      · intro h1; exact h1 x v rfl rfl
      · rintro rfl x' a h1 h2; subst h1; subst h2; rfl
      · intro h1; exact h1 x v rfl rfl
      · rintro rfl x' a h1 h2; subst h1; subst h2; rfl
  | fence m bk =>
    cases bk with
    | none =>
      refine ⟨(), by simp only [qlab, regs, List.foldl_cons, List.foldl_nil, stepR_fence],
        fun v => ⟨fun _ => rfl, fun _ => seesLatestR_noRead (by simp [qlab, Lab.rval?])⟩⟩
    | some b =>
      obtain ⟨mb, xb, vb⟩ := b
      refine ⟨(), by simp only [qlab, regs, List.foldl_cons, List.foldl_nil, stepR_fence, stepR_wr],
        fun v => ⟨fun _ => rfl, fun _ => seesLatestR_noRead (by simp [qlab, Lab.rval?])⟩⟩

/-- **The registers answer a request iff it is admissible and its reads see them**, leaving the
registers its labels leave. -/
theorem srun_ok_iff {β : Type} (q : Req X V Md β) (s : X → V) (v : β) (s' : X → V) :
    srun ok unsup q s = .ok (v, s') ↔
      q.adm ok = true ∧ SeesLatestR s (qlab (O := O) q v) ∧ s' = regs s (qlab (O := O) q v) := by
  by_cases h : q.adm ok = true
  · obtain ⟨a, ha, hv⟩ := srun_adm (O := O) (unsup := unsup) q s h
    rw [ha]
    constructor
    · intro he
      simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h, (hv _).mpr rfl, rfl⟩
    · rintro ⟨-, hS, rfl⟩
      obtain rfl := (hv v).mp hS
      rfl
  · unfold srun; rw [ite_eq_right h]; simp at h; simp [h]

/-- **The registers answer a sequence of requests iff each is admissible and the reads and updates
of their labels see the latest writes.** -/
theorem seqRun_iff : ∀ (tr : List (ReqAns (Req X V Md))) (s : X → V),
    (∃ s', SeqRunOf (srun ok unsup) s tr s') ↔
      (∀ ra ∈ tr, ra.q.adm ok = true) ∧ SeesLatestR s (trLabs (O := O) tr)
  | [], s => ⟨fun _ => ⟨by simp, seesLatestR_nil s⟩, fun _ => ⟨s, .nil s⟩⟩
  | ⟨β, q, v⟩ :: tr, s => by
    have e : trLabs (O := O) (⟨β, q, v⟩ :: tr) = qlab q v ++ trLabs tr := by simp [trLabs]
    rw [e, seesLatestR_append]
    constructor
    · rintro ⟨s'', h⟩
      cases h with
      | @cons _ s' _ _ _ _ _ h1 h2 =>
        obtain ⟨hq, hS, rfl⟩ := (srun_ok_iff (O := O) q s v s').mp h1
        obtain ⟨hall, hS'⟩ := (seqRun_iff tr _).mp ⟨s'', h2⟩
        refine ⟨fun ra hra => ?_, hS, hS'⟩
        rcases List.mem_cons.mp hra with rfl | h
        · exact hq
        · exact hall ra h
    · rintro ⟨hall, hS, hS'⟩
      obtain ⟨s'', h⟩ := (seqRun_iff tr _).mpr ⟨fun ra h => hall ra (List.mem_cons_of_mem _ h), hS'⟩
      exact ⟨s'', .cons ((srun_ok_iff (O := O) q s v _).mpr ⟨hall _ (List.mem_cons_self ..), hS, rfl⟩) h⟩

end Seq

/-! ## Runs on the main thread -/

section OneThread

variable [DecidableEq X] {sm : SplitModel Md X V O} {ok : Md → Option X → Bool} {init : X → V}
  {unsup : Err} {st : Settings Err E Md X V O} {thr : Tid → Nat}

local notation "bt" => base sm ok init unsup st thr

/-- **What the guessing memory answers on one thread**: admissible requests, whose canonical
admissible accesses have the instance's labels. -/
theorem grun_shape {t : Tid} :
    ∀ {tr : List (ReqAns (Req X V Md))} {m m' : Unit} {H H' : RLog X V Md E},
    (bt).GRun t m H tr m' H' → ∃ as, H' = H ++ tagAccs t as ∧ as.map (bt).alab = trLabs tr ∧
      (∀ a ∈ as, ReqAcc ok a) ∧ ∀ ra ∈ tr, ra.q.adm ok = true
  | [], _, _, _, _, h => by cases h; exact ⟨[], by simp [tagAccs], rfl, by simp, by simp⟩
  | ⟨β, q, v⟩ :: tr, _, _, H, _, h => by
    cases h with
    | cons c hrun h2 =>
      obtain ⟨as, rfl, hl, ha, hall⟩ := grun_shape h2
      obtain ⟨rfl, hq⟩ := grun_eq (m := ()) (m' := ()) hrun
      refine ⟨accOf q c ++ as, ?_, ?_, ?_, ?_⟩
      · show H ++ tagAccs t (accOf q c) ++ tagAccs t as = _
        simp [tagAccs]
      · rw [List.map_append, hl, alab_accOf (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st) (thr := thr) q c]; simp [trLabs]
      · intro a h; rcases List.mem_append.mp h with h | h
        · exact reqAcc_accOf q c hq a h
        · exact ha a h
      · intro ra hra; rcases List.mem_cons.mp hra with rfl | h
        · exact hq
        · exact hall ra h

/-- A log of the main thread's accesses, at the model's thread `0`. -/
def zlog (as : List (Access X V (AM Md))) : List (Nat × PoolEv E (Access X V (AM Md))) :=
  as.map fun a => (0, .mem a)

theorem mlog_zero (h0 : thr .root = 0) (as : List (Access X V (AM Md))) :
    (bt).mlog (tagAccs .root as : RLog X V Md E) = zlog as := by
  simp [Binding.mlog, base, tagAccs, h0, zlog]

theorem filterMap_plab_zlog (as : List (Access X V (AM Md))) :
    (zlog (E := E) as).filterMap (fun x => (bt).plab x.2) = as.map (bt).alab := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [zlog, List.map_cons, List.filterMap_cons, Binding.plab, PoolEv.labVia] at ih ⊢
    rw [ih]

/-- The graph of a main-thread log of accesses has them as its only thread. -/
theorem thr_graph_zero (h0 : thr .root = 0) (as : List (Access X V (AM Md))) (u : Nat) :
    ((bt).graph (tagAccs .root as : RLog X V Md E)).thr[u]?.getD [] =
      if u = 0 then as.map (bt).alab else [] := by
  show (poolLabels _ _ _).thr[u]?.getD [] = _
  rw [mlog_zero h0, thr_poolLabels_nthr]
  by_cases hu : u = 0
  · subst hu
    rw [show Concurrency.projThr Prod.fst (zlog (E := E) as) 0 = zlog as from
      List.filter_eq_self.mpr fun _ h => by simp [zlog] at h; obtain ⟨_, _, rfl⟩ := h; rfl]
    rw [filterMap_plab_zlog]; simp
  · rw [show Concurrency.projThr Prod.fst (zlog (E := E) as) u = [] from
      List.filter_eq_nil_iff.mpr fun _ h => by
        simp [zlog] at h; obtain ⟨_, _, rfl⟩ := h; simp [Ne.symm hu]]
    simp [hu]

theorem lab_graph_zero (h0 : thr .root = 0) (as : List (Access X V (AM Md))) (e : Eid) :
    ((bt).graph (tagAccs .root as : RLog X V Md E)).lab e =
      if e.tid = 0 then (as.map (bt).alab)[e.idx]? else none := by
  rw [Graph.lab_getD, thr_graph_zero h0]; split <;> simp

omit [DecidableEq X] in
theorem reqAcc_tagAccs {as : List (Access X V (AM Md))} (hA : ∀ a ∈ as, ReqAcc ok a) (t : Tid) :
    ∀ e ∈ (tagAccs t as : RLog X V Md E), ∀ a, e.2 = .mem a → ReqAcc ok a := by
  intro e he a hea
  simp only [tagAccs, List.mem_map] at he
  obtain ⟨a', ha', rfl⟩ := he
  cases PoolEv.mem.inj hea
  exact hA _ ha'

theorem notJoined_zero (as : List (Access X V (AM Md))) :
    (bt).NotJoined (tagAccs .root as : RLog X V Md E) .root := by
  have h0 : (bt).NotJoined ([] : RLog X V Md E) .root := fun _ h => by cases h
  simpa using notJoined_append h0 (u := .root) as

omit [DecidableEq X] in
theorem qlab_update (p : V → Bool) (mt mf : Md) (x : X) (f : V → Option V) (a : V) :
    ∃ l rest, qlab (O := O) (Req.update p mt mf x f) a = l :: rest ∧ l.loc? = some x ∧
      l.rval? = some a := by
  cases h : f a with
  | some w => exact ⟨.upd (Req.updMode p mt mf a) x a w, [], by simp only [qlab, h], rfl, rfl⟩
  | none => exact ⟨.rd (Req.updMode p mt mf a) x a, [], by simp only [qlab, h], rfl, rfl⟩

variable (hM : sm.FitWOn ok init)
include hM

theorem pre_nil : (bt).Pre ([] : RLog X V Md E) := fun n => by
  rw [List.take_nil]
  exact ⟨(bt).graph_nil_wf, hM.pre_empty _ (bt).graph_nil_wf (bt).graph_nil_mem⟩

/-- **On the main thread, an access appended to a `pre`-consistent log reads the latest write**
(`FitWOn.seesLatest`). -/
theorem val_of_ext (h0 : thr .root = 0) {as₀ as₁ : List (Access X V (AM Md))}
    (hP : (bt).Pre (tagAccs .root (as₀ ++ as₁) : RLog X V Md E))
    (hA : ∀ b ∈ as₀ ++ as₁, ReqAcc ok b) {l : Lab Md X V O} {rest : List (Lab Md X V O)}
    (hl : as₁.map (bt).alab = l :: rest) {x : X} {a : V} (hx : l.loc? = some x)
    (ha : l.rval? = some a) : a = regs init (as₀.map (bt).alab) x := by
  obtain ⟨hW, hc⟩ := hP (as₀ ++ as₁).length
  rw [List.take_of_length_le (by simp [tagAccs])] at hW hc
  have hS := hM.seesLatest (ls := (as₀ ++ as₁).map (bt).alab)
    (fun l hl => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
      exact admBy_alab (hA b hb).2)
    (lab_graph_zero h0 _) hW hc
  rw [List.map_append, hl] at hS
  exact seesLatestR_at hS hx ha

/-- **An admissible request whose labels' reads see the latest writes has a choice answering it
that keeps a main-thread log `pre`-consistent.** -/
theorem step_choice [Nonempty X] (h0 : thr .root = 0) {as₀ : List (Access X V (AM Md))}
    (hP : (bt).Pre (tagAccs .root as₀ : RLog X V Md E)) (hA : ∀ a ∈ as₀, ReqAcc ok a)
    {β : Type} (q : Req X V Md β) (v : β) (hq : q.adm ok = true)
    (hS : SeesLatestR init (as₀.map (bt).alab ++ qlab q v)) :
    ∃ c, (decode.dec q c).ans = v ∧
      (bt).Pre (tagAccs .root (as₀ ++ accOf q c) : RLog X V Md E) := by
  obtain ⟨c, hc⟩ := ext_req hM.snocPreOn hP (reqAcc_tagAccs hA .root) (notJoined_zero as₀) q hq
  have hP' : (bt).Pre (tagAccs .root (as₀ ++ accOf q c) : RLog X V Md E) := by
    simpa [tagAccs] using hc
  have hA' : ∀ b ∈ as₀ ++ accOf q c, ReqAcc ok b := fun b hb => by
    rcases List.mem_append.mp hb with hb | hb
    · exact hA b hb
    · exact reqAcc_accOf q c hq b hb
  refine ⟨c, ?_, hP'⟩
  have hl := alab_accOf (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st)
    (thr := thr) q c
  cases q with
  | read m x =>
    have e1 := val_of_ext hM h0 hP' hA' hl (x := x) rfl rfl
    have e2 := seesLatestR_at (rest := []) (x := x) hS rfl rfl
    exact e1.trans e2.symm
  | update p mt mf x f =>
    obtain ⟨l, rest, hq1, hx1, ha1⟩ :=
      qlab_update (O := O) p mt mf x f (decode.dec (Req.update p mt mf x f) c).ans
    obtain ⟨l', rest', hq2, hx2, ha2⟩ := qlab_update (O := O) p mt mf x f v
    have e1 := val_of_ext hM h0 hP' hA' (hl.trans hq1) hx1 ha1
    rw [hq2] at hS
    have e2 := seesLatestR_at hS hx2 ha2
    exact e1.trans e2.symm
  | write => rfl
  | fence => rfl

/-- A main-thread log built by consistent extensions answers the remaining requests as the
registers do. -/
theorem grun_of_seesLatest [Nonempty X] (h0 : thr .root = 0) :
    ∀ (tr : List (ReqAns (Req X V Md))) (as₀ : List (Access X V (AM Md))),
    (bt).Pre (tagAccs .root as₀ : RLog X V Md E) → (∀ a ∈ as₀, ReqAcc ok a) →
    (∀ ra ∈ tr, ra.q.adm ok = true) → SeesLatestR init (as₀.map (bt).alab ++ trLabs tr) →
    ∃ H', (bt).GRun .root () (tagAccs .root as₀) tr () H' ∧ (bt).Pre H'
  | [], _, hP, _, _, _ => ⟨_, .nil _ _, hP⟩
  | ⟨β, q, v⟩ :: tr, as₀, hP, hA, hall, hS => by
    have hq := hall _ (List.mem_cons_self ..)
    have hS' : SeesLatestR init (as₀.map (bt).alab ++ qlab q v ++ trLabs tr) := by
      simpa [trLabs, List.append_assoc] using hS
    obtain ⟨c, hv, hP'⟩ :=
      step_choice hM h0 hP hA q v hq ((seesLatestR_append _ _ _).mp hS').1
    subst hv
    have hA' : ∀ b ∈ as₀ ++ accOf q c, ReqAcc ok b := fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact hA b hb
      · exact reqAcc_accOf q c hq b hb
    obtain ⟨H', hg, hP''⟩ := grun_of_seesLatest h0 tr _ hP' hA'
      (fun ra h => hall ra (List.mem_cons_of_mem _ h))
      (by rw [List.map_append, alab_accOf (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st) (thr := thr) q c]; exact hS')
    refine ⟨H', .cons c (grun_ok c hq) ?_, hP''⟩
    show (bt).GRun .root () (tagAccs .root as₀ ++ tagAccs .root (accOf q c)) tr () H'
    have e : (tagAccs .root as₀ : RLog X V Md E) ++ tagAccs .root (accOf q c) =
        tagAccs .root (as₀ ++ accOf q c) := by simp [tagAccs]
    rw [e]; exact hg

/-- **One-thread agreement on whole runs**: the registers answer a sequence of requests iff the
guessing memory answers it on the main thread with a log consistent as a whole. -/
theorem one_thread_req [Nonempty X] (h0 : thr .root = 0) (tr : List (ReqAns (Req X V Md))) :
    (∃ s, (bt).SeqRun (bt).initSeq tr s) ↔
      ∃ m H, (bt).GRun .root (bt).init [] tr m H ∧ (bt).WCons H := by
  show (∃ s, SeqRunOf (srun ok unsup) init tr s) ↔ _
  rw [seqRun_iff (O := O)]
  constructor
  · rintro ⟨hall, hS⟩
    obtain ⟨H', hg, hP⟩ :=
      grun_of_seesLatest hM h0 tr [] (pre_nil hM) (by simp) hall (by simpa using hS)
    refine ⟨(), H', hg, ?_⟩
    obtain ⟨as, rfl, -, hA, -⟩ := grun_shape hg
    have e : (tagAccs .root [] : RLog X V Md E) ++ tagAccs .root as = tagAccs .root as := by
      simp [tagAccs]
    rw [e] at hP ⊢
    obtain ⟨hW, hc⟩ := hP (tagAccs .root as : RLog X V Md E).length
    rw [List.take_length] at hW hc
    exact ⟨hW, hc, hM.fin_of_pre _ (admBy_graph (reqAcc_tagAccs hA .root)) hc⟩
  · rintro ⟨m, H, hg, hW, hcons⟩
    obtain ⟨as, rfl, hl, hA, hall⟩ := grun_shape hg
    refine ⟨hall, ?_⟩
    simp only [List.nil_append] at hW hcons
    rw [← hl]
    exact hM.seesLatest
      (fun l hl' => by obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl'; exact admBy_alab (hA b hb).2)
      (lab_graph_zero h0 as) hW hcons.1

end OneThread

/-! ## The request binding is lawful -/

/-- **The request binding is lawful under the whole-run judgement**, for every split model fit on
whole runs for the admissible labels (`SplitModel.FitWOn`). -/
theorem binding_lawfulW [DecidableEq X] [Nonempty X] {sm : SplitModel Md X V O}
    {ok : Md → Option X → Bool} {init : X → V} {unsup : Err} {st : Settings Err E Md X V O}
    (hM : sm.FitWOn ok init) : (binding sm ok init unsup st).LawfulW where
  one_thread tr := one_thread_req (st := st) (unsup := unsup) (thr := Tid.enc) hM rfl tr
  one_thread_err tr β q e := by
    have h1 := one_thread_req (st := st) (unsup := unsup) (thr := Tid.enc) hM rfl tr
    constructor
    · rintro ⟨s, hs, he⟩
      obtain ⟨m, H, hg, hw⟩ := h1.mp ⟨s, hs⟩
      exact ⟨m, H, Req.someCh init q, hg, hw, (grun_error (m := m)).mpr ((srun_error q s e).mp he)⟩
    · rintro ⟨m, H, c, hg, hw, he⟩
      obtain ⟨s, hs⟩ := h1.mpr ⟨m, H, hg, hw⟩
      exact ⟨s, hs, (srun_error q s e).mpr ((grun_error (m := m)).mp he)⟩
  err_indep _ m _ _ _ _ _ _ _ h := (grun_error (m := m)).mpr ((grun_error (m := m)).mp h)
  choose_sound H m _ t β q c v m' _ hc hrun := by
    obtain ⟨rfl, hq⟩ := grun_eq (m := ()) (m' := ()) hrun
    exact hc hq
  choose_nonempty H m hR t β q hP hJ := by
    by_cases hq : q.adm ok = true
    · obtain ⟨c, hc⟩ := ext_req (st := st) (unsup := unsup) (thr := Tid.enc) hM.snocPreOn hP
        (reqAcc_of_reaches (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st)
          (thr := Tid.enc) hR) hJ q hq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Req.someCh init q, fun h => absurd h hq⟩
  lab_faithful q c m v m' h := by
    obtain ⟨rfl, -⟩ := grun_eq (m := ()) (m' := ()) h
    exact alab_accOf (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st)
      (thr := Tid.enc) q c
  choose_onto H m _ t β q v hex := by
    rintro ⟨as, has, hP, hcan⟩
    obtain ⟨c0, v0, m0, h0⟩ := hex
    have hq := (grun_eq (m := ()) (m' := ()) h0).2
    obtain ⟨c, hc, hv⟩ := accOf_onto (O := O) q has hcan
    refine ⟨c, (decode.dec q c).ans, (), fun _ => ?_, grun_ok c hq, by rw [hv]⟩
    rw [hc]; exact hP

/-- **The statement holds** (`LawfulWStatement`, `binding_lawfulW`). -/
theorem lawfulWStatement : LawfulWStatement := fun _ _ _ _ _ hM => binding_lawfulW hM

/-- **The request binding is lawful in order** for a truncation-exact model fit on whole runs for
the admissible labels: on one thread the two judgements agree (`Binding.LawfulW.lawful`). -/
theorem binding_lawful [DecidableEq X] [Nonempty X] {sm : SplitModel Md X V O}
    {ok : Md → Option X → Bool} {init : X → V} {unsup : Err} {st : Settings Err E Md X V O}
    (hM : sm.FitWOn ok init) (hte : sm.TruncExact) : (binding sm ok init unsup st).Lawful :=
  haveI := binding_lawfulW (unsup := unsup) (st := st) hM
  Binding.LawfulW.lawful hte

/-! ## Under the race rule -/

section Rule

variable [DecidableEq X] [ModeClass Md] {sm : SplitModel Md X V O} {ok : Md → Option X → Bool}
  {init : X → V} {unsup : Err} {st : Settings Err E Md X V O} {rs : RE Md X V O}
  {okv : Lab Md X V O → Prop}

/-- **Every model under the race rule is extensible by a sink**, for every test: its `pre`
accepts every graph. -/
theorem snocPreOn_raceVal (rs : RE Md X V O) (okv : Lab Md X V O → Prop) :
    (sm.raceVal rs okv).SnocPreOn ok init :=
  fun hW _ _ _ _ hx => ⟨wf_snoc hW hx, trivial⟩

/-- **The whole-run judgement under the race rule is `Binding.raceVal`'s** of the binding to the
model. -/
theorem bindingRule_wcons {L : RLog X V Md E} :
    (bindingRule sm ok init unsup st rs okv).WCons L ↔
      ((binding sm ok init unsup st).raceVal rs okv).WCons L :=
  Iff.rfl

/-- **A racing read of a log consistent as a whole under the rule names no source and carries a
label `okv` allows** (with `okv` = `Lab.ReadsVal p`, it reads `p`). -/
theorem bindingRule_racy {L : RLog X V Md E} (h : (bindingRule sm ok init unsup st rs okv).WCons L)
    {r : Eid} (hr : ((bindingRule sm ok init unsup st rs okv).graph L).RacyRead
      ((RC11.hb rs).den ((bindingRule sm ok init unsup st rs okv).graph L)) r) :
    ((bindingRule sm ok init unsup st rs okv).graph L).rf r = none ∧
      ∃ l, ((bindingRule sm ok init unsup st rs okv).graph L).lab r = some l ∧ okv l :=
  Binding.WCons.racy_ok (b := binding sm ok init unsup st) h hr

/-- **On a main-thread log the rule's whole-run judgement is the model's**, for a model that reads
only events: the log's events are all in one thread, so nothing races. -/
theorem bindingRule_wcons_root (hext : ReadsEvents sm.cons) (as : List (Access X V (AM Md))) :
    (bindingRule sm ok init unsup st rs okv).WCons (tagAccs .root as : RLog X V Md E) ↔
      (binding sm ok init unsup st).WCons (tagAccs .root as : RLog X V Md E) := by
  have ht : ∀ e, ((base sm ok init unsup st Tid.enc).graph
      (tagAccs .root as : RLog X V Md E)).mem e → e.tid = 0 := by
    intro e he
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp he
    rw [lab_graph_zero (sm := sm) (ok := ok) (init := init) (unsup := unsup) (st := st)
      (thr := Tid.enc) rfl as e] at hl
    split at hl
    · assumption
    · cases hl
  exact Binding.raceVal_wcons_iff (b := binding sm ok init unsup st) hext
    (Graph.RaceFree.of_oneThread rs ht) (Graph.ApartFree.of_oneThread rs ht)

/-- **The request binding under the race rule is lawful on whole runs**, for a model fit for the
admissible labels that reads only events: on one thread it judges as the binding to the model
(`bindingRule_wcons_root`, `binding_lawfulW`), and its decoder needs nothing of the model under the
rule (`snocPreOn_raceVal`). -/
theorem bindingRule_lawfulW [Nonempty X] (hM : sm.FitWOn ok init) (hext : ReadsEvents sm.cons) :
    (bindingRule sm ok init unsup st rs okv).LawfulW where
  one_thread tr :=
    ((binding_lawfulW (unsup := unsup) (st := st) hM).one_thread tr).trans <|
      exists_congr fun _ => exists_congr fun H => and_congr_right fun hg => by
        obtain ⟨as, rfl, -⟩ := grun_shape (sm := sm) (ok := ok) (init := init) (unsup := unsup)
          (st := st) (thr := Tid.enc) hg
        simp only [List.nil_append]
        exact (bindingRule_wcons_root hext as).symm
  one_thread_err tr β q e :=
    ((binding_lawfulW (unsup := unsup) (st := st) hM).one_thread_err tr q e).trans <|
      exists_congr fun _ => exists_congr fun H => exists_congr fun _ => and_congr_right fun hg => by
        obtain ⟨as, rfl, -⟩ := grun_shape (sm := sm) (ok := ok) (init := init) (unsup := unsup)
          (st := st) (thr := Tid.enc) hg
        simp only [List.nil_append]
        exact and_congr_left' (bindingRule_wcons_root hext as).symm
  err_indep _ m _ _ _ _ _ _ _ h := (grun_error (m := m)).mpr ((grun_error (m := m)).mp h)
  choose_sound H m _ t β q c v m' _ hc hrun := by
    obtain ⟨rfl, hq⟩ := grun_eq (m := ()) (m' := ()) hrun
    exact hc hq
  choose_nonempty H m hR t β q hP hJ := by
    by_cases hq : q.adm ok = true
    · obtain ⟨c, hc⟩ := ext_req (sm := sm.raceVal rs okv)
        (st := { st with rule := RaceRule.raceVal rs okv }) (unsup := unsup) (thr := Tid.enc)
        (snocPreOn_raceVal rs okv) hP
        (reqAcc_of_reaches (sm := sm.raceVal rs okv) (ok := ok) (init := init) (unsup := unsup)
          (st := { st with rule := RaceRule.raceVal rs okv }) (thr := Tid.enc) hR) hJ q hq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨Req.someCh init q, fun h => absurd h hq⟩
  lab_faithful q c m v m' h := by
    obtain ⟨rfl, -⟩ := grun_eq (m := ()) (m' := ()) h
    exact alab_accOf (sm := sm.raceVal rs okv) (ok := ok) (init := init) (unsup := unsup)
      (st := { st with rule := RaceRule.raceVal rs okv }) (thr := Tid.enc) q c
  choose_onto H m _ t β q v hex := by
    rintro ⟨as, has, hP, hcan⟩
    obtain ⟨c0, v0, m0, h0⟩ := hex
    have hq := (grun_eq (m := ()) (m' := ()) h0).2
    obtain ⟨c, hc, hv⟩ := accOf_onto (O := O) q has hcan
    refine ⟨c, (decode.dec q c).ans, (), fun _ => ?_, grun_ok c hq, by rw [hv]⟩
    rw [hc]; exact hP

end Rule

end FVM.Memory.Binding.Request
