import FVM.Libraries.Memory.Binding.Bytes.Extend
import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Memory.WeakModels.Extension.RC11.OneThread
import FVM.Libraries.Memory.WeakModels.Infinite

/-!
# One-thread agreement of the byte bindings

On the main thread alone, the sequential memory (`srun`, bytes that start at the initial value)
answers a sequence of requests iff the guessing memory answers it with a consistent log
(`Binding.Lawful.one_thread`), for every model fit for bytes (`ByteOk`): SC, RC11 and
coherence-only, with update atomicity at every byte or among joint sources (`ByteOk.sc`,
`ByteOk.rc11`, `ByteOk.coh`, `ByteOk.scJ`, `ByteOk.rc11J`, `ByteOk.cohJ`).

* **Generic, on one-thread graphs** (`FVM.Libraries.Concurrency.Model.Extension.OneThread`:
  `seesLatestR_of_noPoCom`, `readSrc_last_of_noPoCom`, `readSrc_value_unique`): every reading
  event sees the latest earlier write, and the latest write of a location is a source for a new
  read, under every model with no `po ; com` two-cycle (SC, RC11 and coherence-only).
* **The bytes a group of byte labels leaves** (`regs_bytes`, `regs_qlab`): a request's labels
  change the bytes as `srun` does.
* **From the sequential memory to a consistent log** (`grun_of_seqRun`): each request takes, at
  each byte, the coherence-maximal write, whose value is the latest byte (`readSrc_last_of_noPoCom`,
  `readSrc_value_unique`), so the guessing memory gives `srun`'s answer (`exists_keeps`).
* **From a consistent log to the sequential memory** (`seqRun_of_grun`): the log's graph has one
  thread whose reads and updates see the latest bytes (`seesLatestR_of_noPoCom`), which is what
  `srun` answers (`srun_of_sees`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open ByteInit (v₀)
open ByteInitAt (initAt)

variable {Md Blk V E O : Type}

/-! ## The bytes a request's labels leave -/

theorem regs_snoc {Md X V : Type} [DecidableEq X] (s : X → V) (ls : List (Lab Md X V O))
    (l : Lab Md X V O) : regs s (ls ++ [l]) = stepR (regs s ls) l := by
  simp [regs, List.foldl_append]

theorem regs_append {Md X V : Type} [DecidableEq X] (s : X → V) (ls ls' : List (Lab Md X V O)) :
    regs s (ls ++ ls') = regs (regs s ls) ls' := by
  simp [regs, List.foldl_append]

variable [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V]

omit [ModeClass Md] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- **The bytes after byte labels at the first `k` bytes of `x`**: byte `i` takes the value its
label writes, if any. -/
theorem regs_bytes (s : SMem Blk V) (x : AccLoc Blk) (F : Nat → BLab Md Blk V O)
    (w : Nat → Option V)
    (hF : ∀ i, (F i).loc? = some (x.byte i)) (hw : ∀ i, (F i).wval? = w i) :
    ∀ k, regs s ((List.range k).map F) = fun y =>
      if y.1 = x.blk ∧ x.off ≤ y.2 ∧ y.2 < x.off + k then (w (y.2 - x.off)).getD (s y) else s y
  | 0 => by
    funext y
    simp only [List.range_zero, List.map_nil]
    split
    · rename_i h; exfalso; omega
    · rfl
  | k + 1 => by
    funext y
    rw [List.range_succ, List.map_append, List.map_singleton, regs_snoc,
      regs_bytes s x F w hF hw k]
    simp only [stepR, hF k, hw k]
    by_cases hy : x.byte k = y
    · subst hy
      simp [AccLoc.byte]
    · have hy' : ¬ (y.1 = x.blk ∧ y.2 = x.off + k) := fun ⟨h1, h2⟩ =>
        hy (by obtain ⟨y1, y2⟩ := y; simp only [AccLoc.byte] at h1 h2 ⊢; rw [h1, h2])
      have hy2 : ¬ (some (x.byte k) = some y) := by simpa using hy
      simp only [hy2, ↓reduceIte]
      by_cases hc : y.1 = x.blk ∧ x.off ≤ y.2 ∧ y.2 < x.off + k
      · have hc' : y.1 = x.blk ∧ x.off ≤ y.2 ∧ y.2 < x.off + (k + 1) :=
          ⟨hc.1, hc.2.1, by omega⟩
        simp only [hc, hc']
      · have hc' : ¬ (y.1 = x.blk ∧ x.off ≤ y.2 ∧ y.2 < x.off + (k + 1)) :=
          fun ⟨h1, h2, h3⟩ => if h : y.2 < x.off + k then hc ⟨h1, h2, h⟩ else hy' ⟨h1, by omega⟩
        simp only [hc, hc', ↓reduceIte]

omit [ModeClass Md] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- A byte past the first `k` keeps its value. -/
theorem regs_bytes_self (s : SMem Blk V) (x : AccLoc Blk) (F : Nat → BLab Md Blk V O)
    (w : Nat → Option V)
    (hF : ∀ i, (F i).loc? = some (x.byte i)) (hw : ∀ i, (F i).wval? = w i) (k : Nat) :
    regs s ((List.range k).map F) (x.byte k) = s (x.byte k) := by
  rw [regs_bytes s x F w hF hw k]
  simp [AccLoc.byte]

theorem take_range_map {γ : Type} (F : Nat → γ) {i n : Nat} (hi : i ≤ n) :
    ((List.range n).map F).take i = (List.range i).map F := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left hi]

omit [ModeClass Md] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- Bytes all read and none written stay. -/
theorem regs_reads (s : SMem Blk V) (x : AccLoc Blk) (F : Nat → BLab Md Blk V O)
    (hF : ∀ i, (F i).loc? = some (x.byte i)) (hw : ∀ i, (F i).wval? = none) (k : Nat) :
    regs s ((List.range k).map F) = s := by
  rw [regs_bytes s x F (fun _ => none) hF hw k]
  funext y; split <;> rfl

omit [ModeClass Md] [Inhabited Blk] [ByteInitAt Blk V] in
/-- Bytes written with `bs` are `SMem.write`'s. -/
theorem regs_writes (s : SMem Blk V) (x : AccLoc Blk) (F : Nat → BLab Md Blk V O) (bs : List V)
    (hF : ∀ i, (F i).loc? = some (x.byte i)) (hw : ∀ i, (F i).wval? = some (bs.getD i v₀)) :
    regs s ((List.range x.size).map F) = s.write x bs := by
  rw [regs_bytes s x F _ hF hw x.size]
  funext y
  simp only [SMem.write, AccLoc.Has]
  split <;> simp_all

omit [DecidableEq Blk] [Inhabited Blk] [ByteInitAt Blk V] in
theorem padB_read (s : SMem Blk V) (x : AccLoc Blk) : padB (s.read x) x.size = s.read x := by
  unfold padB
  conv => rhs; unfold SMem.read
  refine List.map_congr_left fun i hi => ?_
  unfold SMem.read
  rw [getD_range_map _ (List.mem_range.mp hi)]

omit [ModeClass Md] [ByteInitAt Blk V] in
/-- **A request's labels change the bytes as the sequential memory does.** -/
theorem regs_qlab {β : Type} (q : BReq Md Blk V β) (s : SMem Blk V) {v : β} {s' : SMem Blk V}
    (h : srun q s = .ok (v, s')) : regs s (q.qlab (O := O) v) = s' := by
  cases q with
  | read m g x =>
    simp only [srun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact regs_reads s x _ (fun _ => rfl) (fun _ => rfl) _
  | write m g x bs =>
    simp only [srun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact regs_writes s x _ bs (fun _ => rfl) (fun _ => rfl)
  | upd m mf g x fn =>
    simp only [srun] at h
    simp only [BReq.qlab, BReq.ilab, BReq.grp]
    cases hf : fn (s.read x) with
    | some wb =>
      rw [hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [padB_read, hf]
      exact regs_writes s x _ wb (fun _ => rfl) (fun _ => rfl)
    | none =>
      rw [hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [padB_read, hf]
      exact regs_reads s x _ (fun _ => rfl) (fun _ => rfl) _
  | fence m g x =>
    simp only [srun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    funext y
    simp [BReq.qlab, regs, stepR, Lab.loc?]

omit [DecidableEq Blk] [Inhabited Blk] [ByteInitAt Blk V] in
/-- The values of byte choices are a location's bytes when each is. -/
theorem vals_eq_read (c : List (BCh V)) (x : AccLoc Blk) (s : SMem Blk V)
    (h : ∀ i < x.size, (vals c x.size).getD i v₀ = s (x.byte i)) :
    vals c x.size = s.read x := by
  refine List.ext_getElem (by simp [vals, SMem.read]) fun i h1 h2 => ?_
  have hi : i < x.size := by simpa [vals] using h1
  have := h i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this]
  simp [SMem.read]

omit [ModeClass Md] [ByteInitAt Blk V] in
/-- **When the reads and updates of a request's labels see the latest bytes from `s₀`, the
sequential memory answers the request as the guessing memory did**, and leaves the bytes the
labels leave. -/
theorem srun_of_sees {β : Type} (q : BReq Md Blk V β) (c : q.Ch) (s₀ : SMem Blk V)
    (h : ∀ i (hi : i < (q.qlab (O := O) (q.gans c)).length) y a,
      (q.qlab (O := O) (q.gans c))[i].loc? = some y →
        (q.qlab (O := O) (q.gans c))[i].rval? = some a →
          a = regs s₀ ((q.qlab (O := O) (q.gans c)).take i) y) :
    srun q s₀ = .ok (q.gans c, regs s₀ (q.qlab (O := O) (q.gans c))) := by
  suffices hr : ∃ s', srun q s₀ = .ok (q.gans c, s') by
    obtain ⟨s', hr⟩ := hr
    rw [regs_qlab q s₀ hr]; exact hr
  cases q with
  | read m g x =>
    change List (BCh V) at c
    simp only [BReq.qlab, BReq.ilab, BReq.grp, BReq.gans, ILab.expand] at h
    have hv : vals c x.size = s₀.read x := vals_eq_read c x s₀ fun i hi => by
      have := h i (by simp [hi]) (x.byte i) ((vals c x.size).getD i v₀)
        (by simp [Lab.loc?]) (by simp [Lab.rval?])
      rw [this, take_range_map _ (Nat.le_of_lt hi)]
      exact regs_bytes_self s₀ x _ (fun _ => none) (fun _ => rfl) (fun _ => rfl) i
    exact ⟨s₀, by simp only [srun, BReq.gans, hv]⟩
  | write m g x bs => exact ⟨_, rfl⟩
  | upd m mf g x fn =>
    obtain ⟨c, k⟩ := c
    have hp : padB (vals c x.size) x.size = vals c x.size := padB_vals c x.size
    simp only [BReq.qlab, BReq.ilab, BReq.grp, BReq.gans, hp] at h
    cases hf : fn (vals c x.size) with
    | some wb =>
      simp only [hf, ILab.expand] at h
      have hv : vals c x.size = s₀.read x := vals_eq_read c x s₀ fun i hi => by
        have := h i (by simp [hi]) (x.byte i) ((vals c x.size).getD i v₀)
          (by simp [Lab.loc?]) (by simp [Lab.rval?])
        rw [this, take_range_map _ (Nat.le_of_lt hi)]
        exact regs_bytes_self s₀ x _ (fun i => some (wb.getD i v₀)) (fun _ => rfl)
          (fun _ => rfl) i
      exact ⟨s₀.write x wb, by simp only [srun, BReq.gans, ← hv, hf]⟩
    | none =>
      simp only [hf, ILab.expand] at h
      have hv : vals c x.size = s₀.read x := vals_eq_read c x s₀ fun i hi => by
        have := h i (by simp [hi]) (x.byte i) ((vals c x.size).getD i v₀)
          (by simp [Lab.loc?]) (by simp [Lab.rval?])
        rw [this, take_range_map _ (Nat.le_of_lt hi)]
        exact regs_bytes_self s₀ x _ (fun _ => none) (fun _ => rfl) (fun _ => rfl) i
      exact ⟨s₀, by simp only [srun, BReq.gans, ← hv, hf]⟩
  | fence m g x => exact ⟨_, rfl⟩

/-! ## What a model fit for bytes gives -/

/-- **A model fit for the byte bindings' bytes**: what one-thread agreement and the decoder's
nonemptiness use of it. -/
structure ByteOk (sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O) : Prop where
  /-- `pre` accepts the well-formed graph with no event -/
  pre_empty : ∀ G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O, G.Wf → (∀ e, ¬ G.mem e) → sm.pre G
  /-- the whole-run part adds nothing to `pre` -/
  fin_of_pre : ∀ G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O, sm.pre G → sm.fin G
  /-- extensibility by a group of events at the initial value -/
  ext : ∀ (t : Nat) (G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O)
      (es : List (BLab Md Blk V O × Option Eid)),
    ExtList initAt t G es → G.Wf → sm.pre G → (∀ a, G.lab a ≠ some (.join t)) →
      (G.snocs t es).Wf ∧ sm.pre (G.snocs t es)
  /-- a `pre`-consistent graph: values follow reads-from, sourceless reads read the initial value,
  no `po ; com` two-cycle, no event reads from itself -/
  props : ∀ G : Graph (ByteMode Md Blk) (ByteLoc Blk) V O, G.Wf → sm.pre G →
    G.ValOk ∧ G.InitVal initAt ∧ G.NoPoCom ∧ ∀ e, G.rf e ≠ some e

/-! ## One thread -/

section
variable {sm : SplitModel (ByteMode Md Blk) (ByteLoc Blk) V O} {race : BRule Md Blk V O}
  {π : PoolKinds} {obs : E → Option O}

local notation "bL" => byteBinding sm race π obs

theorem mlog_root (as : List (BAcc Md Blk V)) :
    (bL).mlog (tagAccs .root as : BLog Md Blk V E) = as.map fun a => (0, .mem a) := by
  simp [Binding.mlog, tagAccs]

/-- The graph of a main-thread log of accesses has them as its only thread. -/
theorem thr_graph_root (as : List (BAcc Md Blk V)) (u : Nat) :
    ((bL).graph (tagAccs .root as : BLog Md Blk V E)).thr[u]?.getD [] =
      if u = 0 then as.map (bL).alab else [] := by
  show (poolLabels _ _ _).thr[u]?.getD [] = _
  rw [mlog_root, thr_poolLabels_nthr]
  by_cases hu : u = 0
  · subst hu
    rw [show Concurrency.projThr Prod.fst
          (as.map fun a => ((0 : Nat), (.mem a : PoolEv E (BAcc Md Blk V)))) 0 =
        as.map fun a => (0, .mem a) from
      List.filter_eq_self.mpr fun _ h => by simp at h; obtain ⟨_, _, rfl⟩ := h; rfl]
    simp only [List.filterMap_map, ↓reduceIte]
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filterMap_cons, Function.comp, Binding.plab, PoolEv.labVia, List.map_cons]
      rw [← ih]; rfl
  · rw [show Concurrency.projThr Prod.fst
          (as.map fun a => ((0 : Nat), (.mem a : PoolEv E (BAcc Md Blk V)))) u =
        [] from List.filter_eq_nil_iff.mpr fun _ h => by
          simp at h; obtain ⟨_, _, rfl⟩ := h; simp [Ne.symm hu]]
    simp [hu]

theorem lab_graph_root (as : List (BAcc Md Blk V)) (e : Eid) :
    ((bL).graph (tagAccs .root as : BLog Md Blk V E)).lab e =
      if e.tid = 0 then (as.map (bL).alab)[e.idx]? else none := by
  rw [Graph.lab_getD, thr_graph_root]; split <;> simp

theorem notJoined_root (as : List (BAcc Md Blk V)) : (bL).NotJoined
    (tagAccs .root as : BLog Md Blk V E) .root := by
  intro e he hl
  simp only [tagAccs, List.mem_map] at he
  obtain ⟨a, _, rfl⟩ := he
  cases a <;>
    simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Access.lab,
      Lab.mapMd] at hl

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
theorem tagAccs_append (t : Tid) (as as' : List (BAcc Md Blk V)) :
    (tagAccs t (as ++ as') : BLog Md Blk V E) = tagAccs t as ++ tagAccs t as' := List.map_append ..

theorem pre_nil (hM : ByteOk sm) : (bL).Pre ([] : BLog Md Blk V E) := fun n => by
  rw [List.take_nil]
  exact ⟨(bL).graph_nil_wf, hM.pre_empty _ (bL).graph_nil_wf (bL).graph_nil_mem⟩

/-- **From the sequential memory to the guessing memory**: a sequence of requests the bytes
answer, after a main-thread log whose bytes they are, is answered by the guessing memory with a
`pre`-consistent log. -/
theorem grun_of_seqRun (hM : ByteOk sm) :
    ∀ (tr : List (ReqAns (BReq Md Blk V))) (as₀ : List (BAcc Md Blk V)) (s₀ s : SMem Blk V),
      (bL).GReaches (tagAccs .root as₀ : BLog Md Blk V E) () → (bL).Pre
      (tagAccs .root as₀ : BLog Md Blk V E) →
      regs initAt (as₀.map (bL).alab) = s₀ → SeqRunOf srun s₀ tr s →
      ∃ H', (bL).GRun .root () (tagAccs .root as₀) tr () H' ∧ (bL).Pre H'
  | [], _, _, _, _, hP, _, _ => ⟨_, .nil _ _, hP⟩
  | ⟨β, q, v⟩ :: tr, as₀, s₀, s, hG, hP, hreg, hS => by
    cases hS with
    | @cons _ s₁ _ _ _ _ _ h1 h2 =>
      obtain ⟨hW0, hc0⟩ := hP (tagAccs .root as₀ : BLog Md Blk V E).length
      rw [List.take_length] at hW0 hc0
      obtain ⟨-, hiv, hpc, -⟩ := hM.props _ hW0 hc0
      obtain ⟨f, hf⟩ := exists_readSrc_fun hW0
      have hfs : ∀ y, (f y).1 = s₀ y := fun y => by
        obtain ⟨src, hsrc⟩ := readSrc_last_of_noPoCom (init := initAt)
          (lab_graph_root as₀) hW0 hpc y
        rw [← hreg]; exact readSrc_value_unique hW0 (hf y) hsrc
      obtain ⟨c, hc, hans⟩ := exists_keeps hM.ext hG hP (notJoined_root as₀) f hf q
      have hv : q.gans c = v := hans s₀ hfs v _ h1
      subst hv
      have hP' : (bL).Pre (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) := by
        rw [tagAccs_append]; exact hc
      have hG' : (bL).GReaches (tagAccs .root (as₀ ++ q.accs c) : BLog Md Blk V E) () := by
        rw [tagAccs_append]; exact .req .root q c hG rfl
      have hreg' : regs initAt ((as₀ ++ q.accs c).map (bL).alab) = s₁ := by
        rw [List.map_append, regs_append, hreg, ← regs_qlab q s₀ h1]
        congr 1
        exact accs_lab q c
      obtain ⟨H', hg, hP''⟩ := grun_of_seqRun hM tr _ _ _ hG' hP' hreg' h2
      refine ⟨H', .cons c rfl ?_, hP''⟩
      rw [tagAccs_append] at hg
      exact hg

/-- The log the guessing memory leaves on a thread extends the one it started from. -/
theorem grun_shape {t : Tid} : ∀ {tr : List (ReqAns (BReq Md Blk V))} {m m' : Unit}
    {H H' : BLog Md Blk V E},
    (bL).GRun t m H tr m' H' → ∃ as, H' = H ++ tagAccs t as
  | [], _, _, _, _, h => by cases h; exact ⟨[], by simp [tagAccs]⟩
  | ⟨_, q, _⟩ :: _, _, _, _, _, h => by
    cases h with
    | cons c _ h2 =>
      obtain ⟨as, rfl⟩ := grun_shape h2
      exact ⟨q.accs c ++ as, by simp only [tagAccs, List.map_append, List.append_assoc]; rfl⟩

omit [ModeClass Md] [DecidableEq Blk] [Inhabited Blk] [ByteInit V] [ByteInitAt Blk V] in
/-- The accesses of a thread's log of accesses. -/
theorem accs_of_tagAccs (t : Tid) (as : List (BAcc Md Blk V)) :
    (tagAccs t as : BLog Md Blk V E).filterMap (fun e => e.2.mem?) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [tagAccs, List.map_cons, List.filterMap_cons] at ih ⊢; rw [ih]; rfl

/-- **From the guessing memory to the sequential memory**: on the main thread, when the reads and
updates of the whole log see the latest bytes, the bytes answer the requests. -/
theorem seqRun_of_grun : ∀ (tr : List (ReqAns (BReq Md Blk V))) (as₀ rest : List (BAcc Md Blk V)),
    (bL).GRun .root () (tagAccs .root as₀ : BLog Md Blk V E) tr () (tagAccs .root (as₀ ++ rest)) →
    (∀ i (hi : i < ((as₀ ++ rest).map (bL).alab).length) y a,
      ((as₀ ++ rest).map (bL).alab)[i].loc? = some y →
        ((as₀ ++ rest).map (bL).alab)[i].rval? = some a →
          a = regs initAt (((as₀ ++ rest).map (bL).alab).take i) y) →
    ∃ s, SeqRunOf srun (regs initAt (as₀.map (bL).alab)) tr s
  | [], _, _, _, _ => ⟨_, .nil _⟩
  | ⟨β, q, v⟩ :: tr, as₀, rest, hg, hS => by
    cases hg with
    | cons c hrun htail =>
      simp only [byteBinding, byteBase, gdecode, grun, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, -⟩ := hrun
      change (bL).GRun .root () (tagAccs .root as₀ ++ tagAccs .root (q.accs c)) tr ()
        (tagAccs .root (as₀ ++ rest)) at htail
      obtain ⟨as', has'⟩ := grun_shape htail
      have hrest : rest = q.accs c ++ as' := by
        have := congrArg (List.filterMap fun e : Ev E (BAcc Md Blk V) => e.2.mem?) has'
        simp only [← tagAccs_append, accs_of_tagAccs] at this
        simpa using this
      subst hrest
      have hlab : (q.accs c).map (bL).alab = q.qlab (q.gans c) := accs_lab q c
      have hloc := srun_of_sees (O := O) q c (regs initAt (as₀.map (bL).alab))
        fun i hi y a hy ha => by
          have hin : i < (q.accs c).length := by
            rw [← List.length_map (f := (bL).alab), hlab]; exact hi
          have hi' : as₀.length + i < ((as₀ ++ (q.accs c ++ as')).map (bL).alab).length := by
            simp only [List.length_map, List.length_append]; omega
          have hget : ((as₀ ++ (q.accs c ++ as')).map (bL).alab)[as₀.length + i] =
              (q.qlab (O := O) (q.gans c))[i] := by
            rw [List.getElem_eq_iff, ← List.getElem?_eq_getElem hi, ← hlab]
            simp only [List.getElem?_map, List.map_append]
            rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
              List.getElem?_append_left (by simpa using hin), List.getElem?_map]
          have htake : ((as₀ ++ (q.accs c ++ as')).map (bL).alab).take (as₀.length + i) =
              as₀.map (bL).alab ++ (q.qlab (O := O) (q.gans c)).take i := by
            rw [← hlab, List.map_append, List.take_append, List.take_of_length_le (by simp),
              List.length_map, Nat.add_sub_cancel_left, List.map_append, List.take_append,
              List.length_map, Nat.sub_eq_zero_of_le (Nat.le_of_lt hin), List.take_zero,
              List.append_nil]
          have := hS _ hi' y a (by rw [hget]; exact hy) (by rw [hget]; exact ha)
          rw [this, htake, regs_append]
      obtain ⟨s, hs⟩ := seqRun_of_grun tr (as₀ ++ q.accs c) as'
        (by rw [tagAccs_append]; simpa [List.append_assoc] using htail)
        (by simpa [List.append_assoc] using hS)
      refine ⟨s, .cons hloc ?_⟩
      rw [List.map_append, regs_append, hlab] at hs
      exact hs

/-- **One-thread agreement** (`Binding.Lawful.one_thread`), for every model fit for bytes. -/
theorem byte_one_thread (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bL).SeqRun SMem.init tr s) ↔
      ∃ m H, (bL).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bL).Cons H := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨H', hg, hP⟩ := grun_of_seqRun hM tr [] SMem.init s .nil (pre_nil hM) rfl hs
    exact ⟨(), H', hg, fun n => ⟨(hP n).1, (hP n).2, hM.fin_of_pre _ (hP n).2⟩⟩
  · rintro ⟨⟨⟩, H, hg, hc⟩
    obtain ⟨as, rfl⟩ := grun_shape hg
    have hc' := hc (([] : BLog Md Blk V E) ++ tagAccs .root as).length
    rw [List.take_length] at hc'
    obtain ⟨hW, hpre, -⟩ := hc'
    simp only [List.nil_append] at hW hpre
    obtain ⟨hvok, hiv, hpc, hself⟩ := hM.props _ hW hpre
    have hS := seesLatestR_of_noPoCom (lab_graph_root as) hW hvok hiv hpc hself
    exact seqRun_of_grun tr [] as hg hS

/-- **One-thread agreement under the whole-run judgement** (`Binding.LawfulW.one_thread`), for
every model fit for bytes, truncation-exact or not: a log consistent in order is consistent as a
whole, and `byte_one_thread`'s converse reads the whole log only. -/
theorem byte_one_threadW (hM : ByteOk sm) (tr : List (ReqAns (BReq Md Blk V))) :
    (∃ s, (bL).SeqRun SMem.init tr s) ↔
      ∃ m H, (bL).GRun .root () ([] : BLog Md Blk V E) tr m H ∧ (bL).WCons H := by
  constructor
  · intro h
    obtain ⟨m, H, hg, hc⟩ := (byte_one_thread hM tr).mp h
    have hc' := hc H.length
    rw [List.take_length] at hc'
    exact ⟨m, H, hg, hc'⟩
  · rintro ⟨⟨⟩, H, hg, hc⟩
    obtain ⟨as, rfl⟩ := grun_shape hg
    obtain ⟨hW, hpre, -⟩ := hc
    simp only [List.nil_append] at hW hpre
    obtain ⟨hvok, hiv, hpc, hself⟩ := hM.props _ hW hpre
    have hS := seesLatestR_of_noPoCom (lab_graph_root as) hW hvok hiv hpc hself
    exact seqRun_of_grun tr [] as hg hS

end

/-! ## SC and RC11 -/

omit [Inhabited Blk] [ByteInit V] in
/-- **SC with the initial value is fit for bytes.** -/
theorem ByteOk.sc : ByteOk (byteModel (BIx.sc : BIx Md Blk V O)) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_pre hw hc hl
  props G _ hc :=
    let ⟨hv, hac, _, _, hi⟩ := SC.cons_split_iff.mp hc
    ⟨hv, hi, SC.noPoCom hac, fun e he => hac e (.single (SC.ord_den.mpr (.inr (.inl he))))⟩

omit [Inhabited Blk] [ByteInit V] in
/-- **RC11 with the initial value is fit for bytes**, for a release sequence that only loops at a
sink of program order. -/
theorem ByteOk.rc11 {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (hrs : RC11.RsLoops rs) :
    ByteOk (byteModel (BIx.rc11 rs)) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_pre_rc11 hrs hw hc hl
  props G _ hc :=
    ⟨hc.1.1, hc.2, RC11.noPoCom (RC11.irrefl_hb_eco hc.1), fun e he =>
      (hc.1.2.2 (.acyclic (RE.po.union RE.rf)) (by simp [RC11.cat])) e (.single (.inr he))⟩

omit [Inhabited Blk] [ByteInit V] in
/-- **SC with update atomicity among joint sources is fit for bytes**, for a reading bounded at a
sink (the per-event one by default): its order forbids `po ; com` two-cycles (`SC.noPoComJ`), and
it is extensible by groups (`ExtList.snocs_preJ`). -/
theorem ByteOk.scJ {J : JointRel (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hJ : J.Bounded := by exact JointRel.event_bounded) :
    ByteOk (byteModel ⟨.sc, .joint J, .torn⟩) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_preJ hw hc hl hJ
  props G hW hc :=
    have hac := hc.1.2.2 (.acyclic (RE.ordJ ByteMode.group ByteMode.idx J)) (by simp [SC.catJ])
    ⟨hc.1.1, hc.2, SC.noPoComJ hW hac, fun e he => hac e (.single (.inr (.inl he)))⟩

omit [Inhabited Blk] [ByteInit V] in
/-- **So is RC11 with update atomicity among joint sources**, for a release sequence that only
loops at a sink of program order and a reading bounded at a sink: its coherence axiom forbids
`po ; com` two-cycles (`RC11.noPoComJ`). -/
theorem ByteOk.rc11J {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (hrs : RC11.RsLoops rs)
    {J : JointRel (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hJ : J.Bounded := by exact JointRel.event_bounded) :
    ByteOk (byteModel ⟨.rc11 rs, .joint J, .torn⟩) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_preJ_rc11 hrs hw hc hl hJ
  props G hW hc :=
    ⟨hc.1.1, hc.2, RC11.noPoComJ hW (RC11.irrefl_hb_ecoJ hc.1), fun e he =>
      (hc.1.2.2 (.acyclic (RE.po.union RE.rf)) (by simp [RC11.catJ])) e (.single (.inr he))⟩

/-! ## Coherence-only -/

omit [Inhabited Blk] [ByteInit V] in
/-- **Coherence-only with the initial value is fit for bytes**, for a release sequence that only
loops at a sink of program order: extensible by groups as RC11 is (`ExtList.snocs_pre_coh`); its
coherence axiom forbids `po ; com` two-cycles, and update atomicity forbids an event reading from
itself (`Coh.rf_irrefl`), which RC11 gets from no-thin-air. Not truncation-exact, so fit for
bytes on whole runs only (`BOkW`). -/
theorem ByteOk.coh {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (hrs : RC11.RsLoops rs) :
    ByteOk (byteModel (BIx.coh rs)) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_pre_coh hrs hw hc hl
  props G hW hc :=
    ⟨hc.1.1, hc.2, RC11.noPoCom (Coh.irrefl_hb_eco hc.1), fun e he => Coh.rf_irrefl hW hc.1 e he⟩

omit [Inhabited Blk] [ByteInit V] in
/-- **So is coherence-only with update atomicity among joint sources** (`Coh.catJ`), for a release
sequence that only loops at a sink of program order and a reading bounded at a sink: extensible
by groups (`ExtList.snocs_preJ_coh`); its coherence axiom forbids `po ; com` two-cycles
(`Coh.noPoComJ`), and its self-read clause an event reading from itself (`Coh.rf_irreflJ`). -/
theorem ByteOk.cohJ {rs : RE (ByteMode Md Blk) (ByteLoc Blk) V O} (hrs : RC11.RsLoops rs)
    {J : JointRel (ByteMode Md Blk) (ByteLoc Blk) V O}
    (hJ : J.Bounded := by exact JointRel.event_bounded) :
    ByteOk (byteModel ⟨.coh rs, .joint J, .torn⟩) where
  pre_empty G hW hm := ⟨Cat.cons_empty _ _ hW hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (Graph.mem_of_lab hl) (hm r)⟩
  fin_of_pre _ _ := trivial
  ext _ _ _ hE hw hc hl := hE.snocs_preJ_coh hrs hw hc hl hJ
  props G hW hc :=
    ⟨hc.1.1, hc.2, Coh.noPoComJ hW hc.1, fun e he => Coh.rf_irreflJ hc.1 e he⟩

end FVM.Memory.Binding
