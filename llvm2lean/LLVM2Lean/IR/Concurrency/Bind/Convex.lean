import LLVM2Lean.IR.Concurrency.Bind.WholeJ

/-!
# Accesses convex in program order in the graphs of the LLVM binding's logs

**In the graph of every log the LLVM binding's guessing memory reaches, accesses are convex in
program order when program order has no cycle** (`accConvex_of_greaches`): an event that program
order puts between two bytes of one access (`RE.accB`, by the byte modes' groups and indices) is
a byte of that access (`Graph.AccConvex ByteMode.group ByteMode.idx`). DRF-SC through updates read
in two parts (`sc_of_cohJA`, `FVM/Libraries/Memory/Binding/DRF/GraphJ.lean`) takes convexity; LLVM's
default makes every source joint, and its DRF-SC (`llvmDrfScNoTear`, `Bind/WholeJ.lean`) needs
none. A log consistent as a whole under the default binding has acyclic program order
(`llvmDefault_po_irrefl`): its revaluation's happens-before is irreflexive (`hb_irrefl_cohJ`). The
graph of a log does not depend on the model, so the theorem holds for every LLVM binding.

**The proof** has two halves.
* **Each access is a run of its thread** (`accRuns_of_greaches`, `Graph.AccRuns`): the guessing
  memory logs a request's accesses together, byte `i` at position `i`, all in the request's group
  (`accs_idx_grp`), so in a thread's labelled events two accesses whose positions less their byte
  indices agree are one request's, and so is every event between them (`ARuns`,
  `aruns_of_greaches`). Groups need not differ across requests: two requests of one thread start
  at different events. An event with no mode is an access of its own.
* **Program order between two events of one thread does not leave it**, when it has no cycle and
  the thread's events between them have modes (`Graph.po_within`): an edge of program order other
  than the thread's own order ends at a join, a spawn, a failed join or a leave, which have no
  mode (`Graph.poStep_cases`), or is a spawn of the thread, which precedes the first event too and
  closes a cycle. So an event between two bytes of one access in program order is between them in
  their thread, hence a byte of the access (`Graph.accConvex_of_accRuns`).

**Why acyclicity is a hypothesis.** The guessing memory logs any pool event of a thread, a spawn
of the thread itself included. A thread that logs a one-byte write, then its own spawn, has the
spawn after the write in its thread and before it by the spawn edge, so between the write and
itself in program order; it is no byte of the write. A pool run's graph has acyclic program order
(`Graph.SyncWf`), and so has every graph whose happens-before is irreflexive.

The general half (`Graph.poStep_cases`, `Graph.po_within`, `Graph.AccRuns`,
`Graph.accConvex_of_accRuns`) is in the Core, beside `Graph.AccConvex`
(`FVM/Libraries/Memory/Binding/DRF/GraphJ.lean`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## A request's bytes are a run of its thread -/

section Runs
variable {E : Type}

/-- **The accesses of a thread's labelled events come in runs**: in the list `S` of a thread's
labelled events, an access at position `p` is byte `i ≤ p` of its access (`BAcc.bmode`), and every
event between two accesses whose positions less their byte indices agree is an access of the
first's group, with the same position less its byte index. It is `WRuns` for every access, reads
and fences included, by group rather than by location. -/
def ARuns (S : List (Nat × PoolEv E BAcc)) : Prop :=
  (∀ p (a : BAcc), (S[p]?).map Prod.snd = some (.mem a) → a.bmode.idx ≤ p) ∧
  ∀ p q r (a c : BAcc), (S[p]?).map Prod.snd = some (.mem a) →
    (S[r]?).map Prod.snd = some (.mem c) → p - a.bmode.idx = r - c.bmode.idx → p ≤ q → q ≤ r →
      ∃ b : BAcc, (S[q]?).map Prod.snd = some (.mem b) ∧ b.bmode.grp = a.bmode.grp ∧
        q - b.bmode.idx = p - a.bmode.idx

/-- **A request's accesses are its bytes in order, in its group**: the access at position `i` is
byte `i`, of the request's group (a fence is one access, byte `0`). -/
theorem accs_idx_grp {β : Type} (q : BReq β) (c : q.Ch) {i : Nat} {a : BAcc}
    (ha : (q.accs c)[i]? = some a) : a.bmode.idx = i ∧ a.bmode.grp = q.grp := by
  cases q with
  | read m g x => obtain ⟨-, rfl⟩ := getElem?_map_range _ ha; exact ⟨rfl, rfl⟩
  | write m g x bs => obtain ⟨-, rfl⟩ := getElem?_map_range _ ha; exact ⟨rfl, rfl⟩
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    simp only [BReq.accs] at ha
    split at ha
    · obtain ⟨-, rfl⟩ := getElem?_map_range _ ha; exact ⟨rfl, rfl⟩
    · obtain ⟨-, rfl⟩ := getElem?_map_range _ ha; exact ⟨rfl, rfl⟩
  | fence m g x =>
    simp only [BReq.accs] at ha
    cases i with
    | zero => cases ha; exact ⟨rfl, rfl⟩
    | succ i => simp at ha

/-- **Runs in two lists are runs in the list of both**: an access's position less its byte index
falls in its own list, so two accesses of different lists never agree on it. -/
theorem ARuns.append {S T : List (Nat × PoolEv E BAcc)} (hS : ARuns S) (hT : ARuns T) :
    ARuns (S ++ T) := by
  have hL : ∀ {p}, p < S.length → (S ++ T)[p]? = S[p]? := fun h => List.getElem?_append_left h
  have hR : ∀ {p}, S.length ≤ p → (S ++ T)[p]? = T[p - S.length]? := fun h =>
    List.getElem?_append_right h
  refine ⟨fun p a hp => ?_, fun p j r a c hp hr he hpj hjr => ?_⟩
  · by_cases hlt : p < S.length
    · rw [hL hlt] at hp; exact hS.1 p a hp
    · rw [hR (by omega)] at hp; have := hT.1 _ a hp; omega
  · by_cases hrS : r < S.length
    · rw [hL hrS] at hr; rw [hL (by omega)] at hp
      obtain ⟨b, hb, h1, h2⟩ := hS.2 p j r a c hp hr he hpj hjr
      exact ⟨b, by rw [hL (by omega)]; exact hb, h1, h2⟩
    · rw [hR (by omega)] at hr
      have hc := hT.1 _ c hr
      by_cases hpS : p < S.length
      · rw [hL hpS] at hp; have := hS.1 p a hp; omega
      · rw [hR (by omega)] at hp
        have ha := hT.1 _ a hp
        obtain ⟨b, hb, h1, h2⟩ := hT.2 (p - S.length) (j - S.length) (r - S.length) a c hp hr
          (by omega) (by omega) (by omega)
        have hb' := hT.1 _ b hb
        exact ⟨b, by rw [hR (by omega)]; exact hb, h1, by omega⟩

/-- A list without an access has runs trivially. -/
theorem ARuns.of_noMem {S : List (Nat × PoolEv E BAcc)}
    (h : ∀ x ∈ S, ∀ a : BAcc, x.2 ≠ PoolEv.mem a) : ARuns S := by
  have hS : ∀ (p : Nat) (a : BAcc), (S[p]?).map Prod.snd ≠ some (PoolEv.mem a) :=
    fun p a hp => by
      obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.mp hp
      exact h x (List.mem_of_getElem? hx) a hxa
  exact ⟨fun p a hp => absurd hp (hS p a), fun p _ _ a _ hp => absurd hp (hS p a)⟩

/-- A request's accesses, as a thread's events, come in runs. -/
theorem aruns_accs (u : Nat) {β : Type} (q : BReq β) (c : q.Ch) :
    ARuns ((q.accs c).map fun a => (u, (PoolEv.mem a : PoolEv E BAcc))) := by
  have hpos : ∀ (p : Nat) (a : BAcc),
      (((q.accs c).map fun a => (u, (PoolEv.mem a : PoolEv E BAcc)))[p]?).map Prod.snd =
        some (PoolEv.mem a) → (q.accs c)[p]? = some a := by
    intro p a hp
    rw [List.getElem?_map, Option.map_map] at hp
    obtain ⟨a0, ha0, h0⟩ := Option.map_eq_some_iff.mp hp
    cases h0
    exact ha0
  refine ⟨fun p a hp => Nat.le_of_eq (accs_idx_grp q c (hpos p a hp)).1,
    fun p j r a c' hp hr _ hpj hjr => ?_⟩
  have hr' := hpos r c' hr
  have hrl : r < (q.accs c).length := by
    refine Nat.lt_of_not_le fun h => ?_
    rw [List.getElem?_eq_none h] at hr'; cases hr'
  obtain ⟨b, hb⟩ : ∃ b, (q.accs c)[j]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨hb1, hb2⟩ := accs_idx_grp q c hb
  obtain ⟨ha1, ha2⟩ := accs_idx_grp q c (hpos p a hp)
  refine ⟨b, ?_, hb2.trans ha2.symm, by omega⟩
  rw [List.getElem?_map, hb]; rfl

end Runs

/-! ## Convexity in the graphs of reached logs -/

section Graph
variable {E O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **In every log the guessing memory reaches, each thread's accesses come in runs**: a request
logs its accesses together, byte by byte (`wruns_of_greaches` for its writing accesses). -/
theorem aruns_of_greaches {H : BLog E} {m : Unit} (h : (bL).GReaches H m) (u : Nat) :
    ARuns (labEvs (bL).plab ((bL).mlog H) u) := by
  induction h with
  | nil => exact ARuns.of_noMem (by simp [labEvs, Binding.mlog, Concurrency.projThr])
  | @req H m t β q c v m' _ _ ih =>
    rw [Binding.labEvs_mlog_append]
    refine ih.append ?_
    change ARuns (labEvs (bL).plab ((bL).mlog (tagAccs t (q.accs c))) u)
    rw [labEvs_tagAccs]
    split
    · exact aruns_accs u q c
    · exact ARuns.of_noMem (by simp)
  | pool t e _ hne ih =>
    rw [Binding.labEvs_mlog_append]
    refine ih.append (ARuns.of_noMem fun x hx a hxa => ?_)
    have hx' : x ∈ (bL).mlog [(t, e)] := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    simp only [Binding.mlog, List.map_cons, List.map_nil, List.mem_singleton] at hx'
    subst hx'
    exact hne a hxa

/-- A labelled pool event with a mode is an access, its label the access's, its mode the access's
byte mode. -/
theorem plab_mode {pe : PoolEv E BAcc} {l : BLab O} {mb : ByteMode} (h : (bL).plab pe = some l)
    (hm : l.mode? = some mb) : ∃ a, pe = .mem a ∧ l = BAcc.lab a ∧ a.bmode = mb := by
  have hw : ((bL).plab pe).bind Lab.mode? = some mb := by rw [h]; exact hm
  cases pe with
  | mem a =>
    have hl : l = BAcc.lab a := (Option.some.inj h).symm
    refine ⟨a, rfl, hl, ?_⟩
    have := BAcc.lab_mode (O := O) a; rw [← hl, hm] at this; exact (Option.some.inj this).symm
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.mode?] at hw
  | badJoin u why => cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.mode?] at hw
  | rdv r e => cases e <;> simp [Binding.plab, PoolEv.labVia, Lab.mode?] at hw
  | test b n m d => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.mode?] at hw
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.mode?] at hw

/-- An event whose entry is an access has the access's label in the graph. -/
theorem lab_graph_mem {H : BLog E} {e : Eid} {x : BAcc}
    (hx : ((labEvs (bL).plab ((bL).mlog H) e.tid)[e.idx]?).map Prod.snd = some (.mem x)) :
    ((bL).graph H).lab e = some (BAcc.lab x) := by
  rw [lab_graph]
  have : evAt (bL).plab ((bL).mlog H) e = some (.mem x) := hx
  rw [this]; rfl

/-- **An event of the graph with a mode is an access of the log**: its entry is an access, whose
label it has, of that byte mode. -/
theorem mem_of_lab_mode {H : BLog E} {e : Eid} {l : BLab O} {mb : ByteMode}
    (hl : ((bL).graph H).lab e = some l) (hm : l.mode? = some mb) :
    ∃ x : BAcc, ((labEvs (bL).plab ((bL).mlog H) e.tid)[e.idx]?).map Prod.snd = some (.mem x) ∧
      l = BAcc.lab x ∧ x.bmode = mb := by
  rw [lab_graph] at hl
  obtain ⟨pe, hpe, hpl⟩ := Option.bind_eq_some_iff.mp hl
  obtain ⟨x, rfl, h1, h2⟩ := plab_mode hpl hm
  exact ⟨x, hpe, h1, h2⟩

/-- **In the graph of every log the guessing memory reaches, accesses are runs of their thread**
(`Graph.AccRuns`, by the byte modes' groups and indices): an event with no mode is an access of its
own, and two bytes of one access are entries of one run of their thread's labelled events, which
holds every event between them (`aruns_of_greaches`). -/
theorem accRuns_of_greaches {H : BLog E} {m : Unit} (h : (bL).GReaches H m) :
    ((bL).graph H).AccRuns ByteMode.group ByteMode.idx := by
  intro a b e la lb le ha hb he hab het h1 h2
  cases hma : la.mode? with
  | none =>
    have hba : a = b := by
      cases hmb : lb.mode? <;> simp [RE.accB, hma, hmb, ByteMode.group] at hab
      exact hab
    subst hba
    have hea : e = a := by
      obtain ⟨et, ei⟩ := e; obtain ⟨t, i⟩ := a
      simp only at het h1 h2; subst het
      simp only [Eid.mk.injEq, true_and]; omega
    subst hea
    rw [ha] at he; cases he
    simp [RE.accB, hma]
  | some ma =>
    cases hmb : lb.mode? with
    | none => simp [RE.accB, hma, hmb, ByteMode.group] at hab
    | some mb =>
      have hab' : ma.grp = mb.grp ∧ a.tid = b.tid ∧ (a.idx : Int) - ma.idx = b.idx - mb.idx := by
        simpa [RE.accB, hma, hmb, ByteMode.group] using hab
      obtain ⟨xa, hxa, rfl, rfl⟩ := mem_of_lab_mode ha hma
      obtain ⟨xb, hxb, rfl, rfl⟩ := mem_of_lab_mode hb hmb
      obtain ⟨hg, ht, hi⟩ := hab'
      have hS := aruns_of_greaches h a.tid
      rw [← ht] at hxb
      have ha1 := hS.1 _ _ hxa
      have hb1 := hS.1 _ _ hxb
      obtain ⟨xe, hxe, hge, hie⟩ := hS.2 a.idx e.idx b.idx xa xb hxa hxb (by omega) h1 h2
      have he1 := hS.1 _ _ hxe
      rw [← het] at hxe
      rw [lab_graph_mem hxe] at he; cases he
      simp only [RE.accB, BAcc.lab_mode, Option.bind_some, ByteMode.group, Option.map_some,
        Option.getD_some, decide_eq_true_eq]
      exact ⟨hge.symm, het.symm, by omega⟩

/-- **In the graph of every log the guessing memory reaches, accesses are convex in program
order** (`Graph.AccConvex`, the hypothesis `sc_of_cohJA` takes) when program order has no
cycle: an event that program order puts between two bytes of one access is a byte of that access.
The binding logs each request's bytes consecutively in its thread (`accRuns_of_greaches`), and
program order between two events of one thread does not leave it (`Graph.accConvex_of_accRuns`).
The graph does not depend on the model.

The guessing memory logs any pool event, so acyclicity is needed: a thread's spawn of itself after
a one-byte write is between the write and itself in program order. A pool run's graph has it
(`Graph.SyncWf`); so has a graph `pre`-consistent under the default's model, whose happens-before,
which contains program order, is irreflexive, and the graph of a log consistent as a whole under
the default binding (`llvmDefault_po_irrefl`). -/
theorem accConvex_of_greaches {H : BLog E} {m : Unit} (h : (bL).GReaches H m)
    (hpo : ∀ e, ¬ ((bL).graph H).po e e) :
    ((bL).graph H).AccConvex ByteMode.group ByteMode.idx :=
  Graph.accConvex_of_accRuns hpo (accRuns_of_greaches h)

end Graph

/-! ## Program order of the default's logs -/

section Default
variable {E O : Type} {obs : E → Option O} {H : BLog E}

/-- **A log consistent as a whole under LLVM's default binding has acyclic program order**: the
race rule's revaluation of its graph has its program order (`Graph.SameButRval.po_eq`), which is
within happens-before, irreflexive under the default's model (`hb_irrefl_cohJ`). -/
theorem llvmDefault_po_irrefl (hw : (llvmDefault obs).WCons H) :
    ∀ e, ¬ ((llvmDefault obs).graph H).po e e := by
  obtain ⟨-, -, ⟨-, G', hG', hrv, hc⟩, -⟩ := hw
  intro e he
  rw [← (Graph.SameButRval.of_revalAt hrv).po_eq] at he
  exact hb_irrefl_cohJ rs20_ok.back hG' hc.1.1.1 e (RC11.po_sub_hb _ _ _ he)

end Default

end LLVM2Lean.IR
