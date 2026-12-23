import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Memory.Binding.Whole

/-!
# A toy language with access modes, bound to a model, lawful on many threads

A test-support module: the machinery the toy bindings share (`FVM.Tests.Memory.Binding.Toy`, bound
to SC; `FVM.Tests.Memory.Binding.RC11`, bound to RC11). The toy's requests read a register and write
a value to a register (`Req Md`), each with an access mode of the mode type `Md`. Bound to a split
model `sm` over registers that start at `0`, what a race does being `race` (a `RaceRule`):

* labels: a read answered `v` is `rd m x v`, a write `wr m x v` (`qlab`); the pool's own events are
  observable;
* guessing memory (`GOp`, `grun`, `gacc`): no state; a read returns the value it chooses and names
  the coherence key of the write it reads from (or none, for the initial value); a write chooses
  its coherence key; every operation logs its access, its mode carrying the key (`AM`);
* sequential memory (`srun`): registers, all `0` at first;
* post-UB rule: truncation (`stop`).

`binding sm race` reads the pool's threads as the model's, and its decoder answers with the choices
that keep the log `pre`-consistent (`keeps`): sound by definition and onto; nonempty by the model's
extensibility (`ModelOkW.snoc_pre`, `exists_readSrc`): a read from a coherence-maximal write, or a
write with a key above every key in the log, keeps the graph consistent (`ext_read`, `ext_write`,
through `poolGraph_snoc`). On the main thread, a sequence of requests is answered by the registers
iff the guessing memory answers it with a consistent log (`one_thread_toy`), from the model's
one-thread lemma (`ModelOkW.seesLatest`) and the same extensions, and with a log consistent as a
whole (`one_thread_toyW`). Hence `binding_lawfulW`, lawful under the whole-run judgement, for every
model fit for the toy without truncation-exactness (`ModelOkW`): coherence-only
(`FVM.Tests.Memory.Binding.Coh`); and `binding_lawful` for the truncation-exact ones (`ModelOk`): SC
(`FVM.Tests.Memory.Binding.Toy`) and RC11 with either release sequence
(`FVM.Tests.Memory.Binding.RC11`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.ToyLang

open FVM.Concurrency Graph

/-! ## The language -/

variable {Md : Type}

/-- The toy's requests: read a register, write a value to a register, with an access mode. -/
inductive Req (Md : Type) : Type → Type where
  /-- read register `x` with mode `m` -/
  | read (m : Md) (x : Nat) : Req Md Nat
  /-- write `v` to register `x` with mode `m` -/
  | write (m : Md) (x : Nat) (v : Nat) : Req Md Unit

/-- The guessing memory's access modes: the mode and a key (a read's source, a write's coherence
key). -/
abbrev AM (Md : Type) := Md × Option Nat

/-- The guessing memory's operations: a read carries the value it returns and the key of its
source; a write its coherence key. -/
inductive GOp (Md : Type) : Type → Type where
  /-- read register `x` with mode `m`, returning `a` from the write of key `s` (none: the initial
  value) -/
  | read (m : Md) (x : Nat) (a : Nat) (s : Option Nat) : GOp Md Nat
  /-- write `v` to register `x` with mode `m`, at coherence key `k` -/
  | write (m : Md) (x : Nat) (v : Nat) (k : Nat) : GOp Md Unit

/-- The oracle choices of a request: a read's value and source key, a write's key. -/
def Req.Ch : {β : Type} → Req Md β → Type
  | _, .read .. => Nat × Option Nat
  | _, .write .. => Nat

/-- A request with its choices. -/
def Req.dec : {β : Type} → (q : Req Md β) → q.Ch → GOp Md β
  | _, .read m x, c => .read m x c.1 c.2
  | _, .write m x v, k => .write m x v k

/-- The request of an operation. -/
def GOp.erase : {β : Type} → GOp Md β → Req Md β
  | _, .read m x _ _ => .read m x
  | _, .write m x v _ => .write m x v

/-- How the guessing memory carries the toy's choices. -/
def decode : Decode (Req Md) (GOp Md) where
  Ch := Req.Ch
  dec := Req.dec
  erase := GOp.erase
  erase_dec q _ := by cases q <;> rfl

/-- The guessing memory: no state of its own; a read returns its choice. -/
def grun : {β : Type} → GOp Md β → Unit → Except Empty (β × Unit)
  | _, .read _ _ a _, _ => .ok (a, ())
  | _, .write .., _ => .ok ((), ())

/-- The accesses of an operation, their modes carrying the keys. -/
def gacc : {β : Type} → GOp Md β → Unit → β → Unit → List (Access Nat Nat (AM Md))
  | _, .read m x a s, _, _, _ => [.read x a (m, s)]
  | _, .write m x v k, _, _, _ => [.write x v (m, some k)]

/-- The registers after a write. -/
def upd (s : Nat → Nat) (x v : Nat) : Nat → Nat := fun y => if y = x then v else s y

/-- The sequential memory: registers. -/
def srun : {β : Type} → Req Md β → (Nat → Nat) → Except Empty (β × (Nat → Nat))
  | _, .read _ x, s => .ok (s x, s)
  | _, .write _ x v, s => .ok ((), upd s x v)

variable {O : Type}

/-- The instance's labels of a request answered with a value. -/
def qlab : {β : Type} → Req Md β → β → List (Lab Md Nat Nat O)
  | _, .read m x, v => [.rd m x v]
  | _, .write m x v, _ => [.wr m x v]

/-- The answer a choice gives. -/
def gans : {β : Type} → (q : Req Md β) → q.Ch → β
  | _, .read .., c => c.1
  | _, .write .., _ => ()

/-- The accesses of a request with a choice. -/
def accOf {β : Type} (q : Req Md β) (c : q.Ch) : List (Access Nat Nat (AM Md)) :=
  gacc (decode.dec q c) () (gans q c) ()

/-! ## The bindings -/

/-- What a race does in the toy: a race rule at its labels. -/
abbrev TRule (Md O : Type) := RaceRule Md Nat Nat O

/-- **The toy bound to the model `sm`** over registers that start at `0`, what a race does being
`race`, reading pool thread `t` as the model's `thr t`, with no decoder. -/
abbrev base (sm : SplitModel Md Nat Nat O) (race : TRule Md O) (thr : Tid → Nat) :
    Binding (Req Md) Empty O Md Nat Nat O where
  model := sm
  obs := some
  thr := thr
  Op := GOp Md
  μ := Unit
  D := decode
  run := grun
  init := ()
  AMd := AM Md
  mode := Prod.fst
  K := Nat
  rsrc := Prod.snd
  wkey := Prod.snd
  acc := gacc
  σ := Nat → Nat
  runSeq := srun
  initSeq := fun _ => 0
  qlab := qlab
  choose _ _ _ _ _ := True
  rule := race
  postUB := .stop

/-- The log entries of the toy. -/
abbrev TLog (Md O : Type) := List (Ev O (Access Nat Nat (AM Md)))

/-- **The decoder on many threads**: the choices that keep the log `pre`-consistent. -/
def keeps (sm : SplitModel Md Nat Nat O) (race : TRule Md O) (H : TLog Md O) (t : Tid)
    {β : Type} (q : Req Md β) (c : q.Ch) : Prop :=
  (base sm race Tid.enc).Pre (H ++ tagAccs t (accOf q c))

/-- **The toy bound to the model `sm` on many threads.** -/
abbrev binding (sm : SplitModel Md Nat Nat O) (race : TRule Md O) :
    Binding (Req Md) Empty O Md Nat Nat O :=
  { base sm race Tid.enc with choose := fun H t _ q c => keeps sm race H t q c }

/-! ## What the toy needs of a model -/

/-- **A model fit for the toy under the whole-run judgement**, on registers that start at `0`:
what the toy's binding's lawfulness under that judgement (`binding_lawfulW`) uses of it. -/
structure ModelOkW (sm : SplitModel Md Nat Nat O) : Prop where
  /-- the whole-run part adds nothing to `pre`: a graph `pre` accepts is consistent -/
  fin_of_pre : ∀ G : Graph Md Nat Nat O, sm.pre G → sm.fin G
  /-- `pre` accepts the well-formed graph with no event -/
  pre_empty : ∀ G : Graph Md Nat Nat O, G.Wf → (∀ e, ¬ G.mem e) → sm.pre G
  /-- **extensibility**: a read from a coherence-maximal write (or of the initial value), or a
  write coherence-last at its location, by a thread not joined, keeps a well-formed `pre`-consistent
  graph so -/
  snoc_pre : ∀ {G : Graph Md Nat Nat O} {t : Nat} {l : Lab Md Nat Nat O} {x : Nat}
    {src : Option Eid}, G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
    ExtOk (fun _ => 0) G l x src → (G.snoc t l src).Wf ∧ sm.pre (G.snoc t l src)
  /-- **one thread**: a well-formed one-thread graph `pre` accepts makes every read see the
  latest earlier write -/
  seesLatest : ∀ {G : Graph Md Nat Nat O} {ls : List (Lab Md Nat Nat O)},
    (∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) → G.Wf → sm.pre G →
    SeesLatest (fun _ => 0) ls

/-- **A model fit for the toy**: fit under the whole-run judgement and truncation-exact, what the
lawfulness of the toy's binding (`binding_lawful`) uses of it. -/
structure ModelOk (sm : SplitModel Md Nat Nat O) : Prop extends ModelOkW sm where
  /-- the model is truncation-exact -/
  trunc_exact : sm.TruncExact

/-! ## Facts about the guessing memory -/

theorem grun_eq {β : Type} {q : Req Md β} {c : q.Ch} {m m' : Unit} {v : β}
    (h : grun (decode.dec q c) m = .ok (v, m')) :
    v = gans q c ∧ gacc (decode.dec q c) m v m' = accOf q c := by
  cases q with
  | read mo x =>
    obtain ⟨a, s⟩ := c
    simp only [decode, Req.dec, grun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl⟩
  | write mo x w => exact ⟨rfl, rfl⟩

theorem grun_gans {β : Type} (q : Req Md β) (c : q.Ch) :
    grun (decode.dec q c) () = .ok (gans q c, ()) := by
  cases q <;> rfl

theorem alab_accOf {sm : SplitModel Md Nat Nat O} {race : TRule Md O} (thr : Tid → Nat)
    {β : Type} (q : Req Md β) (c : q.Ch) :
    (accOf q c).map (base sm race thr).alab = qlab q (gans q c) := by
  cases q <;> rfl

/-- The toy's accesses: reads with their source keys, writes with a key. -/
def ToyAcc (a : Access Nat Nat (AM Md)) : Prop :=
  (∃ x v m s, a = .read x v (m, s)) ∨ ∃ x v m k, a = .write x v (m, some k)

theorem toyAcc_accOf {β : Type} (q : Req Md β) (c : q.Ch) : ∀ a ∈ accOf q c, ToyAcc a := by
  cases q with
  | read m x =>
    intro a ha
    simp only [accOf, decode, Req.dec, gacc, List.mem_singleton] at ha
    subst ha; exact .inl ⟨_, _, _, _, rfl⟩
  | write m x v =>
    intro a ha
    simp only [accOf, decode, Req.dec, gacc, List.mem_singleton] at ha
    subst ha; exact .inr ⟨_, _, _, _, rfl⟩

/-- Every memory event of a log the toy's guessing memory reaches is one of its accesses. -/
theorem toyAcc_of_reaches {sm : SplitModel Md Nat Nat O} {race : TRule Md O}
    {thr : Tid → Nat} {H : TLog Md O} {m : Unit} (h : (base sm race thr).GReaches H m) :
    ∀ e ∈ H, ∀ a, e.2 = .mem a → ToyAcc a := by
  induction h with
  | nil => intro e he; cases he
  | @req H m t β q c v m' _ hr ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · obtain ⟨-, hacc⟩ := grun_eq hr
      have he' : e ∈ tagAccs t (accOf q c) := by rw [← hacc]; exact he
      simp only [tagAccs, List.mem_map] at he'
      obtain ⟨a', ha', rfl⟩ := he'
      have := PoolEv.mem.inj hea
      subst this
      exact toyAcc_accOf q c _ ha'
  | pool t e' _ hne ih =>
    intro e he a hea
    rcases List.mem_append.mp he with he | he
    · exact ih e he a hea
    · simp only [List.mem_singleton] at he; subst he; exact absurd hea (hne a)

/-! ## The graph of a toy log extended by one access -/

section Ext

variable {sm : SplitModel Md Nat Nat O} {race : TRule Md O} {thr : Tid → Nat}

local notation "bt" => base (O := O) sm race thr

/-- The largest key the log's entries carry. -/
def kmax {T : Type} (L : List (T × PoolEv O (Access Nat Nat (AM Md)))) : Nat :=
  (L.map fun e => (PoolEv.key Prod.snd e.2).getD 0).foldr max 0

theorem le_kmax {T : Type} {L : List (T × PoolEv O (Access Nat Nat (AM Md)))}
    {e : T × PoolEv O (Access Nat Nat (AM Md))} (he : e ∈ L) {k : Nat}
    (hk : PoolEv.key Prod.snd e.2 = some k) : k ≤ kmax L := by
  induction L with
  | nil => cases he
  | cons a L ih =>
    simp only [kmax, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp he with rfl | he
    · rw [hk]; simp only [Option.getD_some]; omega
    · have := ih he; omega

theorem evAt_mem {L : List (Nat × PoolEv O (Access Nat Nat (AM Md)))} {r : Eid}
    {q : PoolEv O (Access Nat Nat (AM Md))}
    (h : evAt (bt).plab L r = some q) : ∃ j, (j, q) ∈ L := by
  unfold evAt at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨x.1, (List.mem_filter.mp (List.mem_filter.mp (List.mem_of_getElem? hx)).1).1⟩

theorem mem_mlog {H : TLog Md O} {j : Nat} {q : PoolEv O (Access Nat Nat (AM Md))}
    (h : (j, q) ∈ (bt).mlog H) : ∃ i, (i, q) ∈ H := by
  unfold Binding.mlog at h
  obtain ⟨⟨i, q'⟩, hq, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  exact ⟨i, he.2 ▸ hq⟩

/-- **A write of the graph of a reached log carries a key**, at most the largest. -/
theorem key_of_isW {H : TLog Md O} (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ToyAcc a) {w : Eid}
    (hw : ((bt).graph H).isW w) :
    ∃ k, keyAt (bt).plab (PoolEv.key Prod.snd) ((bt).mlog H) w = some k ∧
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
  cases q with
  | ev e => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
  | spawn u kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hW
  | join u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
  | badJoin u why =>
    cases why <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hW
  | newBar u => simp [Binding.plab, PoolEv.labVia] at hql
  | detach u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
  | arrive u n kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hW
  | leave u n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
  | drop u n kd => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
  | badBar u why => simp [Binding.plab, PoolEv.labVia] at hql
  | test u n m =>
    cases m <;> simp [Binding.plab, PoolEv.labVia] at hql
    subst hql; simp [Lab.isW] at hW
  | free u => simp [Binding.plab, PoolEv.labVia] at hql
  | rdv u e =>
    cases e with
    | meet n kd =>
      cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hW
    | gathered n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hW
    | _ => simp [Binding.plab, PoolEv.labVia] at hql
  | mem a =>
    rcases hH _ hi a rfl with ⟨x, v, m, s, rfl⟩ | ⟨x, v, m, k, rfl⟩
    · simp [Binding.plab, PoolEv.labVia, Binding.alab, Access.lab, Lab.mapMd] at hql; subst hql
      simp [Lab.isW] at hW
    · refine ⟨k, by simp [keyAt, hq, PoolEv.key], le_kmax hj rfl⟩

/-- No event of the graph is a join of the model's thread of `t`, when no event of the log joins
it. -/
theorem notJoined_graph {H : TLog Md O} {t : Tid} (hJ : (bt).NotJoined H t) :
    ∀ a, ((bt).graph H).lab a ≠ some (.join ((bt).thr t)) := fun a ha => by
  obtain ⟨⟨j, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ ha
  obtain ⟨i, hi⟩ := mem_mlog hq
  exact hJ _ hi hql

theorem mlog_snoc (H : TLog Md O) (t : Tid) (q : PoolEv O (Access Nat Nat (AM Md))) :
    (bt).mlog (H ++ [(t, q)]) = (bt).mlog H ++ [(thr t, q)] := by
  simp [Binding.mlog, base]

variable (hM : ModelOkW sm)
include hM

/-- **A read from a coherence-maximal write (or of the initial value), naming its key, extends a
`pre`-consistent reached log by a thread not joined.** -/
theorem ext_read_of {H : TLog Md O} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ToyAcc a) {t : Tid}
    (hJ : ∀ a, ((bt).graph H).lab a ≠ some (.join ((bt).thr t))) (m : Md) (x : Nat)
    {v : Nat} {src : Option Eid} (hs : ReadSrc (fun _ => (0 : Nat)) ((bt).graph H) x v src) :
    (bt).Pre (H ++ [(t, .mem (.read x v
      (m, src.bind (keyAt (bt).plab (PoolEv.key Prod.snd) ((bt).mlog H)))))]) := by
  obtain ⟨hW, hc⟩ := hP H.length
  rw [List.take_length] at hW hc
  let s := src.bind (keyAt (bt).plab (PoolEv.key Prod.snd) ((bt).mlog H))
  refine ((bt).pre_snoc_iff _ _).mpr ⟨hP, ?_⟩
  have hg : (bt).graph (H ++ [(t, .mem (.read x v (m, s)))]) =
      ((bt).graph H).snoc (thr t) (.rd m x v) src := by
    unfold Binding.graph
    rw [mlog_snoc]
    refine poolGraph_snoc (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
      (l := .rd m x v) (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) rfl hW src
      (fun h0 => ?_) (fun k hk => ⟨rfl, ?_⟩) (fun h => by cases h)
    · rcases hs with ⟨w, rfl, hw, -⟩ | ⟨rfl, -⟩
      · obtain ⟨k, hk, -⟩ := key_of_isW hH hw
        simp [PoolEv.src, base, s, hk] at h0
      · rfl
    · rcases hs with ⟨w, rfl, hw, hx, -⟩ | ⟨rfl, -⟩
      · exact ⟨w, rfl, hw, hx, by simpa [PoolEv.src, base, s] using hk⟩
      · simp [PoolEv.src, base, s] at hk
  unfold Binding.CG
  rw [hg]
  exact hM.snoc_pre hW hc hJ (ExtOk.read hs)

/-- **Some read extends a `pre`-consistent reached log by a thread not joined.** -/
theorem ext_read {H : TLog Md O} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ToyAcc a) {t : Tid}
    (hJ : ∀ a, ((bt).graph H).lab a ≠ some (.join ((bt).thr t))) (m : Md) (x : Nat) :
    ∃ v s, (bt).Pre (H ++ [(t, .mem (.read x v (m, s)))]) := by
  obtain ⟨hW, -⟩ := hP H.length
  rw [List.take_length] at hW
  obtain ⟨v, src, hs⟩ := exists_readSrc (fun _ => (0 : Nat)) hW x
  exact ⟨v, _, ext_read_of hM hP hH hJ m x hs⟩

/-- **A write with a key above every key of the log extends a `pre`-consistent reached log by a
thread not joined.** -/
theorem ext_write {H : TLog Md O} (hP : (bt).Pre H)
    (hH : ∀ e ∈ H, ∀ a, e.2 = .mem a → ToyAcc a) {t : Tid}
    (hJ : ∀ a, ((bt).graph H).lab a ≠ some (.join ((bt).thr t))) (m : Md)
    (x v : Nat) : (bt).Pre (H ++ [(t, .mem (.write x v (m, some (kmax ((bt).mlog H) + 1))))]) := by
  obtain ⟨hW, hc⟩ := hP H.length
  rw [List.take_length] at hW hc
  refine ((bt).pre_snoc_iff _ _).mpr ⟨hP, ?_⟩
  have hg : (bt).graph (H ++ [(t, .mem (.write x v (m, some (kmax ((bt).mlog H) + 1))))]) =
      ((bt).graph H).snoc (thr t) (.wr m x v) none := by
    unfold Binding.graph
    rw [mlog_snoc]
    refine poolGraph_snoc (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
      (l := .wr m x v) (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) rfl hW none
      (fun _ => rfl) (fun k hk => by simp [PoolEv.src] at hk)
      (fun _ => .inl ⟨kmax ((bt).mlog H) + 1, rfl, fun w hw _ => ?_⟩)
    obtain ⟨k, hk, hle⟩ := key_of_isW hH hw
    exact ⟨k, hk, Nat.lt_succ_of_le hle⟩
  unfold Binding.CG
  rw [hg]
  exact hM.snoc_pre hW hc hJ (ExtOk.write (init := fun _ => 0) m x v)

end Ext

/-! ## A keyless write extends as a keyed one -/

section Keyless

variable {sm : SplitModel Md Nat Nat O} {race : TRule Md O} {thr : Tid → Nat}

local notation "bt" => base (O := O) sm race thr

/-- **A write with no key that keeps a graph well formed is the only write at its location**, so
any key gives it the same graph: a decoder that only makes keyed writes still reaches the labels a
keyless write gives. -/
theorem pre_keyed_of_keyless {H : TLog Md O} {t : Tid} {m : Md} {x v : Nat}
    (hP : (bt).Pre (H ++ [(t, .mem (.write x v (m, none)))])) (k : Nat) :
    (bt).Pre (H ++ [(t, .mem (.write x v (m, some k)))]) := by
  have hP0 : (bt).Pre H := (bt).pre_prefixClosed _ _ hP
  obtain ⟨hW, hc⟩ := hP0 H.length
  rw [List.take_length] at hW hc
  have hW' := (hP (H.length + 1)).1
  rw [List.take_of_length_le (by simp)] at hW'
  -- no write of the log is at `x`
  have hno : ∀ w, ((bt).graph H).isW w →
      ((bt).graph H).loc? w ≠ (Lab.wr m x v : Lab Md Nat Nat O).loc? := by
    intro w hw hx
    have hwn : w ≠ (poolLabels (bt).plab ((bt).mlog H) (numThr ((bt).mlog H))).next (thr t) :=
      ne_next (mem_of_has hw)
    unfold Binding.graph at hW'
    rw [mlog_snoc] at hW'
    have hl : (bt).plab (.mem (.write x v (m, none))) = some (.wr m x v) := rfl
    have hWn : (poolGraph (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
        ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))])
        (numThr ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))]))).isW
          ((poolLabels (bt).plab ((bt).mlog H) (numThr ((bt).mlog H))).next (thr t)) :=
      (isW_snoc_next _ hl).mpr rfl
    have hWw : (poolGraph (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
        ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))])
        (numThr ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))]))).isW w :=
      (isW_snoc_ne _ hl hwn).mpr hw
    have hkn : keyAt (bt).plab (PoolEv.key (bt).wkey)
        ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))])
        ((poolLabels (bt).plab ((bt).mlog H) (numThr ((bt).mlog H))).next (thr t)) = none := by
      rw [keyAt_snoc _ _ hl, ite_eq_left rfl]; rfl
    have hs : (poolGraph (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
        ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))])
        (numThr ((bt).mlog H ++ [(thr t, .mem (.write x v (m, none)))]))).sameLoc
          ((poolLabels (bt).plab ((bt).mlog H) (numThr ((bt).mlog H))).next (thr t)) w := by
      refine ⟨x, ?_, ?_⟩
      · exact loc_snoc_next' (bt).plab hl
      · exact (loc_snoc_ne' (bt).plab hl hwn).trans hx
    exact hwn (eq_of_keyless _ _ _ hW' hWn hkn hWw hs)
  have hg : ∀ ko : Option Nat, (bt).graph (H ++ [(t, .mem (.write x v (m, ko)))]) =
      ((bt).graph H).snoc (thr t) (.wr m x v) none := by
    intro ko
    unfold Binding.graph
    rw [mlog_snoc]
    exact poolGraph_snoc (bt).plab (PoolEv.src (bt).rsrc) (PoolEv.key (bt).wkey)
      (l := .wr m x v) (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans) rfl hW none
      (fun _ => rfl) (fun k hk => by simp [PoolEv.src] at hk) (fun _ => .inr hno)
  refine ((bt).pre_snoc_iff _ _).mpr ⟨hP0, ?_⟩
  have h1 := (((bt).pre_snoc_iff _ _).mp hP).2
  unfold Binding.CG at h1 ⊢
  rw [hg (some k)]
  rwa [hg none] at h1

end Keyless

/-! ## Runs on thread `0` -/

/-- The labels of a sequence of answered requests. -/
def trLabs (tr : List (ReqAns (Req Md))) : List (Lab Md Nat Nat O) :=
  tr.flatMap fun ra => qlab ra.q ra.v

section OneThread

variable {sm : SplitModel Md Nat Nat O} {race : TRule Md O} {thr : Tid → Nat}

local notation "bt" => base (O := O) sm race thr

/-- **What the guessing memory answers on one thread**: it appends accesses of the toy whose
labels are the instance's. -/
theorem grun_shape {t : Tid} : ∀ {tr : List (ReqAns (Req Md))} {m m' : Unit} {H H' : TLog Md O},
    (bt).GRun t m H tr m' H' → ∃ as, H' = H ++ tagAccs t as ∧ as.map (bt).alab = trLabs tr ∧
      ∀ a ∈ as, ToyAcc a
  | [], _, _, _, _, h => by cases h; exact ⟨[], by simp [tagAccs], rfl, by simp⟩
  | ⟨β, q, v⟩ :: tr, _, _, H, _, h => by
    cases h with
    | cons c hrun h2 =>
      obtain ⟨as, rfl, hl, ha⟩ := grun_shape h2
      obtain ⟨rfl, hacc⟩ := grun_eq hrun
      refine ⟨accOf q c ++ as, ?_, ?_, ?_⟩
      · show _ ++ tagAccs t (gacc (decode.dec q c) _ _ _) ++ _ = _
        rw [hacc]; simp [tagAccs]
      · rw [List.map_append, hl]; exact congrArg (· ++ trLabs tr) (alab_accOf thr q c)
      · intro a h; rcases List.mem_append.mp h with h | h
        · exact toyAcc_accOf q c a h
        · exact ha a h

/-- A log of the main thread's accesses, at the model's thread `0`. -/
def zlog (as : List (Access Nat Nat (AM Md))) : List (Nat × PoolEv O (Access Nat Nat (AM Md))) :=
  as.map fun a => (0, .mem a)

theorem mlog_zero (h0 : thr .root = 0) (as : List (Access Nat Nat (AM Md))) :
    (bt).mlog (tagAccs .root as : TLog Md O) = zlog as := by
  simp [Binding.mlog, base, tagAccs, h0, zlog]

theorem filterMap_plab_zlog (as : List (Access Nat Nat (AM Md))) :
    (zlog (O := O) as).filterMap (fun x => (bt).plab x.2) = as.map (bt).alab := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [zlog, List.map_cons, List.filterMap_cons, Binding.plab, PoolEv.labVia] at ih ⊢
    rw [ih]

theorem filterMap_plab_tagAccs (as : List (Access Nat Nat (AM Md))) (t : Tid) :
    (tagAccs t as : TLog Md O).filterMap (fun x => (bt).plab x.2) = as.map (bt).alab := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [tagAccs, List.map_cons, List.filterMap_cons, Binding.plab, PoolEv.labVia] at ih ⊢
    rw [ih]

/-- The graph of a thread-`0` log of accesses has them as its only thread. -/
theorem thr_graph_zero (h0 : thr .root = 0) (as : List (Access Nat Nat (AM Md))) (u : Nat) :
    ((bt).graph (tagAccs .root as : TLog Md O)).thr[u]?.getD [] =
      if u = 0 then as.map (bt).alab else [] := by
  show (poolLabels _ _ _).thr[u]?.getD [] = _
  rw [mlog_zero h0, thr_poolLabels_nthr]
  by_cases hu : u = 0
  · subst hu
    rw [show Concurrency.projThr Prod.fst (zlog (O := O) as) 0 = zlog as from
      List.filter_eq_self.mpr fun _ h => by simp [zlog] at h; obtain ⟨_, _, rfl⟩ := h; rfl]
    rw [filterMap_plab_zlog]; simp
  · rw [show Concurrency.projThr Prod.fst (zlog (O := O) as) u = [] from
      List.filter_eq_nil_iff.mpr fun _ h => by
        simp [zlog] at h; obtain ⟨_, _, rfl⟩ := h; simp [Ne.symm hu]]
    simp [hu]

theorem lab_graph_zero (h0 : thr .root = 0) (as : List (Access Nat Nat (AM Md))) (e : Eid) :
    ((bt).graph (tagAccs .root as : TLog Md O)).lab e =
      if e.tid = 0 then (as.map (bt).alab)[e.idx]? else none := by
  rw [Graph.lab_getD, thr_graph_zero h0]; split <;> simp

theorem notJoined_zero (as : List (Access Nat Nat (AM Md))) :
    (bt).NotJoined (tagAccs .root as : TLog Md O) .root := by
  intro e he hl
  simp only [tagAccs, List.mem_map] at he
  obtain ⟨a, _, rfl⟩ := he
  cases a <;>
    simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab, Lab.mapMd] at hl

theorem pre_nil (hM : ModelOkW sm) : (bt).Pre ([] : TLog Md O) := fun n => by
  rw [List.take_nil]
  exact ⟨(bt).graph_nil_wf, hM.pre_empty _ (bt).graph_nil_wf (bt).graph_nil_mem⟩

theorem cons_iff_pre' (hM : ModelOkW sm) {H : TLog Md O} : (bt).Cons H ↔ (bt).Pre H :=
  ⟨Binding.Cons.pre _, fun h n => ⟨(h n).1, (h n).2, hM.fin_of_pre _ (h n).2⟩⟩

theorem seesLatest_cons (s : Nat → Nat) (l : Lab Md Nat Nat O)
    (ls : List (Lab Md Nat Nat O)) :
    SeesLatest s (l :: ls) ↔
      (∀ m x v, l = .rd m x v → v = s x) ∧ SeesLatest (stepR s l) ls := by
  constructor
  · intro h
    refine ⟨fun m x v hl => by simpa [regs] using h 0 (by simp) m x v (by simpa using hl),
      fun i hi m x v hl => ?_⟩
    have := h (i + 1) (by simp; omega) m x v (by simpa using hl)
    simpa [regs, List.take_succ_cons] using this
  · rintro ⟨h0, h⟩ i hi m x v hl
    cases i with
    | zero => simpa [regs] using h0 m x v (by simpa using hl)
    | succ i =>
      have := h i (by simp at hi; omega) m x v (by simpa using hl)
      simpa [regs, List.take_succ_cons] using this

/-- **The registers answer a sequence of requests iff its reads see the latest writes.** -/
theorem seqRun_iff : ∀ (tr : List (ReqAns (Req Md))) (s : Nat → Nat),
    (∃ s', SeqRunOf srun s tr s') ↔ SeesLatest s (trLabs (O := O) tr)
  | [], s => ⟨fun _ => fun i hi => by simp [trLabs] at hi, fun _ => ⟨s, .nil s⟩⟩
  | ⟨β, q, v⟩ :: tr, s => by
    cases q with
    | read m x =>
      show _ ↔ SeesLatest s (Lab.rd m x v :: trLabs tr)
      rw [seesLatest_cons]
      have hstep : stepR s (Lab.rd m x v : Lab Md Nat Nat O) = s := by
        funext y; simp [stepR, Lab.loc?, Lab.wval?]
      rw [hstep, ← seqRun_iff tr s]
      constructor
      · rintro ⟨s', h⟩
        cases h with
        | cons h1 h2 =>
          simp only [srun, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨(fun m' x' v' he => by cases he; rfl), _, h2⟩
      · rintro ⟨h0, s', h⟩
        have hv := h0 m x v rfl
        subst hv
        exact ⟨s', .cons rfl h⟩
    | write m x w =>
      show _ ↔ SeesLatest s (Lab.wr m x w :: trLabs tr)
      rw [seesLatest_cons]
      have hstep : stepR s (Lab.wr m x w : Lab Md Nat Nat O) = upd s x w := by
        funext y
        by_cases h : y = x
        · subst h; simp [stepR, Lab.loc?, Lab.wval?, upd]
        · simp [stepR, Lab.loc?, upd, h, Ne.symm h]
      rw [hstep, ← seqRun_iff tr (upd s x w)]
      constructor
      · rintro ⟨s', h⟩
        cases h with
        | cons h1 h2 =>
          simp only [srun, Except.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨-, rfl⟩ := h1
          exact ⟨(fun _ _ _ he => by cases he), _, h2⟩
      · rintro ⟨-, s', h⟩
        exact ⟨s', .cons rfl h⟩

variable (hM : ModelOkW sm)
include hM

/-- A thread-`0` log built by consistent extensions answers the remaining requests as the
registers do. -/
theorem grun_of_seesLatest (h0 : thr .root = 0) :
    ∀ (tr : List (ReqAns (Req Md))) (as₀ : List (Access Nat Nat (AM Md))),
    (bt).Pre (tagAccs .root as₀ : TLog Md O) → (∀ a ∈ as₀, ToyAcc a) →
    SeesLatest (fun _ => 0) (as₀.map (bt).alab ++ trLabs tr) →
    ∃ H', (bt).GRun .root () (tagAccs .root as₀) tr () H' ∧ (bt).Pre H'
  | [], as₀, hP, _, _ => ⟨_, .nil _ _, hP⟩
  | ⟨β, q, v⟩ :: tr, as₀, hP, hA, hS => by
    have hH : ∀ e ∈ (tagAccs .root as₀ : TLog Md O), ∀ a, e.2 = .mem a → ToyAcc a := by
      intro e he a hea
      simp only [tagAccs, List.mem_map] at he
      obtain ⟨a', ha', rfl⟩ := he
      have := PoolEv.mem.inj hea
      subst this
      exact hA _ ha'
    have hJ := notJoined_graph (O := O) (sm := sm) (race := race) (thr := thr)
      (notJoined_zero (O := O) (sm := sm) (race := race) (thr := thr) as₀)
    cases q with
    | read m x =>
      obtain ⟨v', s, hP'⟩ := ext_read (thr := thr) (t := .root) hM hP hH hJ m x
      have hv : v' = v := by
        have e1 : (tagAccs .root as₀ : TLog Md O) ++ [(.root, .mem (.read x v' (m, s)))] =
            tagAccs .root (as₀ ++ [.read x v' (m, s)]) := by simp [tagAccs]
        rw [e1] at hP'
        obtain ⟨hW, hc⟩ := hP' (as₀.length + 1)
        rw [List.take_of_length_le (by simp [tagAccs])] at hW hc
        have hs := hM.seesLatest (lab_graph_zero h0 _) hW hc as₀.length (by simp) m x v'
          (by simp [Binding.alab, Access.lab, Lab.mapMd])
        have hs' := hS as₀.length (by simp [trLabs, qlab]) m x v (by simp [trLabs, qlab])
        rw [hs, hs']; simp [List.take_left']
      subst hv
      have e2 : (tagAccs .root as₀ : TLog Md O) ++ [(.root, .mem (.read x v' (m, s)))] =
          tagAccs .root (as₀ ++ [.read x v' (m, s)]) := by simp [tagAccs]
      rw [e2] at hP'
      obtain ⟨H', hg, hP''⟩ := grun_of_seesLatest h0 tr _ hP'
        (by intro a h; rcases List.mem_append.mp h with h | h
            · exact hA a h
            · simp at h; subst h; exact .inl ⟨_, _, _, _, rfl⟩)
        (by simpa [trLabs, qlab, Binding.alab, Access.lab, Lab.mapMd] using hS)
      refine ⟨H', .cons (v', s) rfl ?_, hP''⟩
      have e3 : tagAccs .root (as₀ ++ [.read x v' (m, s)]) =
          (tagAccs .root as₀ : TLog Md O) ++ tagAccs .root [.read x v' (m, s)] := by simp [tagAccs]
      rw [e3] at hg
      exact hg
    | write m x w =>
      have hP' := ext_write (thr := thr) (t := .root) hM hP hH hJ m x w
      have e2 : (tagAccs .root as₀ : TLog Md O) ++
          [(.root, .mem (.write x w (m, some (kmax ((bt).mlog (tagAccs .root as₀)) + 1))))] =
          tagAccs .root (as₀ ++ [.write x w (m, some (kmax ((bt).mlog (tagAccs .root as₀)) + 1))]) := by
        simp [tagAccs]
      rw [e2] at hP'
      obtain ⟨H', hg, hP''⟩ := grun_of_seesLatest h0 tr _ hP'
        (by intro a h; rcases List.mem_append.mp h with h | h
            · exact hA a h
            · simp at h; subst h; exact .inr ⟨_, _, _, _, rfl⟩)
        (by simpa [trLabs, qlab, Binding.alab, Access.lab, Lab.mapMd] using hS)
      refine ⟨H', .cons (kmax ((bt).mlog (tagAccs .root as₀)) + 1) rfl ?_, hP''⟩
      have e3 :
          tagAccs .root (as₀ ++ [.write x w (m, some (kmax ((bt).mlog (tagAccs .root as₀)) + 1))]) =
          (tagAccs .root as₀ : TLog Md O) ++
            tagAccs .root [.write x w (m, some (kmax ((bt).mlog (tagAccs .root as₀)) + 1))] := by
        simp [tagAccs]
      rw [e3] at hg
      exact hg

/-- **One-thread agreement**: the registers answer a sequence of requests iff the guessing memory
answers it on the main thread with a consistent log. -/
theorem one_thread_toy (h0 : thr .root = 0) (tr : List (ReqAns (Req Md))) :
    (∃ s, (bt).SeqRun (bt).initSeq tr s) ↔
      ∃ m H, (bt).GRun .root (bt).init [] tr m H ∧ (bt).Cons H := by
  show (∃ s, SeqRunOf srun (fun _ => 0) tr s) ↔ _
  rw [seqRun_iff (O := O)]
  constructor
  · intro hS
    obtain ⟨H', hg, hP⟩ :=
      grun_of_seesLatest hM h0 tr [] (pre_nil hM) (by simp) (by simpa using hS)
    exact ⟨(), H', hg, (cons_iff_pre' hM).mpr hP⟩
  · rintro ⟨m, H, hg, hc⟩
    obtain ⟨as, rfl, hl, -⟩ := grun_shape hg
    obtain ⟨hW, hcons⟩ := hc (as.length)
    simp only [List.nil_append] at hW hcons
    rw [List.take_of_length_le (by simp [tagAccs])] at hW hcons
    rw [← hl]
    exact hM.seesLatest (lab_graph_zero h0 as) hW hcons.1

/-- **One-thread agreement under the whole-run judgement**: the registers answer a sequence of
requests iff the guessing memory answers it on the main thread with a log consistent as a whole. -/
theorem one_thread_toyW (h0 : thr .root = 0) (tr : List (ReqAns (Req Md))) :
    (∃ s, (bt).SeqRun (bt).initSeq tr s) ↔
      ∃ m H, (bt).GRun .root (bt).init [] tr m H ∧ (bt).WCons H := by
  constructor
  · intro hS
    obtain ⟨m, H, hg, hc⟩ := (one_thread_toy hM h0 tr).mp hS
    exact ⟨m, H, hg, Binding.Cons.whole hc⟩
  · rintro ⟨m, H, hg, hW, hcons⟩
    show ∃ s, SeqRunOf srun (fun _ => 0) tr s
    rw [seqRun_iff (O := O)]
    obtain ⟨as, rfl, hl, -⟩ := grun_shape hg
    simp only [List.nil_append] at hW hcons
    rw [← hl]
    exact hM.seesLatest (lab_graph_zero h0 as) hW hcons.1

end OneThread

/-! ## The toy on many threads is lawful -/

/-- **The toy bound to a model on many threads is lawful under the whole-run judgement**, when the
model is fit for it (`ModelOkW`): no truncation-exactness. -/
theorem binding_lawfulW {sm : SplitModel Md Nat Nat O} {race : TRule Md O}
    (hM : ModelOkW sm) : (binding sm race).LawfulW where
  one_thread tr := one_thread_toyW (race := race) (thr := Tid.enc) hM rfl tr
  one_thread_err _ _ _ e := e.elim
  err_indep _ _ _ _ _ _ _ _ e := e.elim
  choose_sound H m _ t β q c v m' _ hc hrun := by
    obtain ⟨rfl, hacc⟩ := grun_eq hrun
    show (base sm race Tid.enc).Pre (H ++ tagAccs t (gacc (decode.dec q c) m (gans q c) m'))
    rw [hacc]; exact hc
  choose_nonempty H m hR t β q hP hJ := by
    have hH := toyAcc_of_reaches (sm := sm) (race := race) (thr := Tid.enc) hR
    have hJ' := notJoined_graph (sm := sm) (race := race) (thr := Tid.enc) hJ
    cases q with
    | read mo x =>
      obtain ⟨v, s, h⟩ := ext_read (thr := Tid.enc) (t := t) hM hP hH hJ' mo x
      exact ⟨(v, s), h⟩
    | write mo x w =>
      refine ⟨(kmax ((base (O := O) sm race Tid.enc).mlog H) + 1 : Nat), ?_⟩
      show (base (O := O) sm race Tid.enc).Pre (H ++ tagAccs t
        (accOf (Req.write mo x w) (kmax ((base (O := O) sm race Tid.enc).mlog H) + 1)))
      exact ext_write (thr := Tid.enc) (t := t) hM hP hH hJ' mo x w
  lab_faithful q c m v m' h := by
    obtain ⟨rfl, hacc⟩ := grun_eq h
    show (gacc (decode.dec q c) m (gans q c) m').map (base (O := O) sm race Tid.enc).alab =
      qlab q (gans q c)
    rw [hacc]; exact alab_accOf Tid.enc q c
  choose_onto H m _ t β q v _ := by
    rintro ⟨as, has, hP, -⟩
    cases q with
    | read mo x =>
      match as, has with
      | [.read x' v' (mo', s)], has =>
        simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
        obtain ⟨rfl, rfl, rfl⟩ := has
        exact ⟨(v', s), v', (), hP, rfl, rfl⟩
      | [.write ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.update ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.fence _], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [], has => simp [qlab] at has
      | _ :: _ :: _, has => simp [qlab] at has
    | write mo x w =>
      match as, has with
      | [.write x' w' (mo', ko)], has =>
        simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
        obtain ⟨rfl, rfl, rfl⟩ := has
        cases ko with
        | some k => exact ⟨k, (), (), hP, rfl, rfl⟩
        | none => exact ⟨(0 : Nat), (), (), pre_keyed_of_keyless (thr := Tid.enc) hP 0, rfl, rfl⟩
      | [.read ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.update ..], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [.fence _], has => simp [Binding.alab, Access.lab, Lab.mapMd, qlab] at has
      | [], has => simp [qlab] at has
      | _ :: _ :: _, has => simp [qlab] at has

/-- **The toy bound to a model on many threads is lawful**, when the model is fit for it
(`ModelOk`): lawful under the whole-run judgement, and the model truncation-exact
(`Binding.LawfulW.lawful`). -/
theorem binding_lawful {sm : SplitModel Md Nat Nat O} {race : TRule Md O} (hM : ModelOk sm) :
    (binding sm race).Lawful :=
  have := binding_lawfulW (race := race) hM.toModelOkW
  Binding.LawfulW.lawful hM.trunc_exact

end FVM.Tests.Memory.Binding.ToyLang
