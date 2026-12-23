import LLVM2Lean.IR.Concurrency.Bind.Live

/-!
# `nofree` judged on the graph

(docs: threads and GPU launches, "Activations bounded by happens-before")

LangRef's `nofree` (`c46feed:2436-2441`): the function "does not free any memory allocation which
existed before the call, either through direct calls … or through synchronization. Freeing through
synchronization here means that a deallocation happens-before the function exit but does not
happens-before the function entry". A thread's step sees its own frees only, so the frees of other
threads that reach the activation through synchronisation are judged on the graph of the run, as
address reuse is (`Bind/Live.lean`).

* **The events.** The entry and the exit of a `nofree` activation are no-op fences at mode `.na`,
  as the allocation marker is (they order nothing, never race, and fit anywhere in a move's
  shape). The entry names the activation's code at offset `1` (`entryLoc`), the exit names
  the code and its verdict at offset `2` (kept) or `3` (violated) (`exitLoc`). The code tells the
  thread's activations apart; the entry of an exit is the entry with its code before it in its
  thread. A free is a write of a block's end byte, gone, whatever the block's kind (`freedOf`):
  `free`, and the end of a thread's stack at `pthread_exit`, which POSIX makes the end of its
  blocks' storage. A frame's pop, `llvm.stackrestore` and a `byval` copy's end leave their blocks
  dead, not freed: they write the lifetime byte, as `llvm.lifetime.end` does, which `freedOf` does
  not read. Hiding a frame in a `tail` call writes the end byte off too but deallocates nothing,
  so it writes another code (`recHidden`), which `freedOf` does not count. The allocation of the
  block a free frees is the block's marker.
* **The verdict** (`NofreeViol`): the activation from the entry `n` to the exit `x` is violated when
  a free `f` of a block whose marker `m` happens before `n` happens before `x` and not before `n`.
  "Existed before the call" is read as "allocated before the entry in happens-before"; reading it as
  "not allocated after the entry" would add UB. A free by the activation's own thread during the call
  is such a free, since program order is in happens-before. It is read on two graphs, the run's and
  the one whose allocator reads during the call are cut (`allocCut`, below), and the verdict says
  violated when either reading does (`NofreeViolU`).
* **The judgement** (`NofreeOk`): every exit's verdict is right, on the graph of every prefix of the
  run with the model's happens-before on it (`llvmNofreeOk`). The thread draws the verdict at the exit
  and answers `unsupported` when it is violated (`gExit`); the judgement keeps only the runs whose
  verdict is right.
* **Prefixes with a dangling read** (a read logged before its source, `Graph.Dangles`) are not
  judged: the source, once logged, may add happens-before edges between events already there (a
  release sequence continued later), so a verdict right on the whole graph could look wrong on
  that prefix. A prefix with no dangling read holds the program-order and reads-from predecessors of
  its events, and with them every happens-before path between them. A log the whole-run
  judgement accepts has no dangling read (`Graph.not_dangles_of_wf`), so its own graph is judged.
  Skipping a prefix only keeps runs, so it never misses UB.

**What the step logs** (`Bind/Guess.lean`). Every deallocation writes the end byte gone, whatever
the block's kind (`free`; at `pthread_exit`, after its pops, the blocks of the thread's stack and
the `byval` copies of its pending calls, `freeStack`); the other stack ends write the lifetime byte
dead (a frame's pop, `llvm.stackrestore`, a `byval` copy's end); hiding writes `recHidden`, never
gone; every allocation logs its marker. A `nofree` activation logs its entry at its mark
(`CReq.actMark`, from `pushAct` and `withLimits`) with a code unique in its thread (the thread's
count, `gEnter`), and its exit (`CReq.actExit`, from `popFrame`, `withLimits` and, for each live
activation of a thread `pthread_exit` ends, `freeThreadStack`) with a verdict drawn from the oracle,
`unsupported` when it says violated (`gExit`: no sentence of LangRef gives a consequence to
breaking a function's `nofree`). The exit comes before the frame's pop and before the caller ends
the call's `byval` copies, neither a free; at `pthread_exit` it comes after every end write of the
thread's stack, so the verdict judges those frees.

**The activation's own allocations: two readings, their union** (`allocCut`, `NofreeViolU`). A heap
allocation reads, with acquire, the end bytes of the blocks it reuses (`gHeapMark`), which address
reuse needs (C17 7.22.3p2). Under the letter of LangRef's definition with that synchronisation, a free
that happens before the exit only through an allocation the activation makes during the call counts:
the activation is violated. LLVM marks `malloc` `nofree`, which reads the allocator's
synchronisation as internal to the allocation; under that reading the verdict of the activation from
entry `n` to exit `x` reads happens-before on the graph whose allocator reads of `n`'s thread after
`n` and before `x` in program order read from no write (`allocCut`), so no edge enters them. Every
other allocator read keeps its edge under both readings: those of the activation's thread before its
entry (through them a block's allocation, or a free, happens before the entry) and those of every
other thread. The verdict says violated when either reading does: a violated verdict is
`unsupported` (`gExit`), so where the readings differ the run gets no claim, and where both say kept
it keeps its claim (docs: threads and GPU launches, "nofree when a block's age is undecided"). A cut
read comes after the entry in program order, so it carries no happens-before into the entry, unless
a `po ∪ rf` cycle runs through it, which only a model that admits load buffering allows. The frees
the step sees are also judged at the free as before: a free that only the function's `nofree`
forbids is `unsupported` after the free request's own checks (`StG.fnNofreeOnly`, `fnNofreeAfter`);
an activation that never exits is judged by that check only, as LangRef judges no exit it does not
reach. The exit's verdict drawn here is `unsupported` too, and the judgement over the graph
(`llvmNofreeOk`) keeps a violated verdict, so the safety judgement makes no claim for such a run
(docs: threads and GPU launches, "nofree when a block's age is undecided"). A parameter's `nofree`
is not judged here: the verdict judges the frees of every block allocated before the entry, not
those of the argument's object; the graph judges it, with `noalias`, `nofreeobj` and `captures`, as
UB of the graph (`Bind/XThread.lean`). LLVM's safety judgement excludes a thread-library function's
`nofree`, whose steps log an activation around each access but not around `pthread_join`'s
synchronisation (`Module.hasThreadNofree`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! ## The entry and the exit -/

/-- **The location the entry fence of activation `a` names**: its code at offset `1`. -/
def entryLoc (a : Nat) : AccLoc := { blk := a, off := 1, size := 0 }

/-- **The location the exit fence of activation `a` with verdict `v` names** (`true`: violated): its
code at offset `2 + v`. -/
def exitLoc (a : Nat) (v : Bool) : AccLoc := { blk := a, off := 2 + v.toNat, size := 0 }

/-- **The activation whose entry a fence marks**, if any. -/
def entryOfLoc (m : AccMode) (x : AccLoc) : Option Nat :=
  if m = .na ∧ x.off = 1 ∧ x.size = 0 then some x.blk else none

/-- **The activation whose exit a fence marks, with its verdict**, if any. -/
def exitOfLoc (m : AccMode) (x : AccLoc) : Option (Nat × Bool) :=
  if m = .na ∧ x.size = 0 ∧ (x.off = 2 ∨ x.off = 3) then some (x.blk, x.off == 3) else none

@[simp] theorem entryOfLoc_entryLoc (a : Nat) : entryOfLoc .na (entryLoc a) = some a := by
  simp [entryOfLoc, entryLoc]

@[simp] theorem exitOfLoc_exitLoc (a : Nat) (v : Bool) :
    exitOfLoc .na (exitLoc a v) = some (a, v) := by
  cases v <;> simp [exitOfLoc, exitLoc]

/-- **An entry or an exit marks no allocation.** -/
@[simp] theorem markOfLoc_entryLoc (a : Nat) : markOfLoc .na (entryLoc a) = none := by
  simp [markOfLoc, entryLoc]

@[simp] theorem markOfLoc_exitLoc (a : Nat) (v : Bool) : markOfLoc .na (exitLoc a v) = none := by
  cases v <;> simp [markOfLoc, exitLoc]

variable {O : Type} (G : Graph ByteMode ByteLoc Byte O)

/-- **The activation whose entry event `e` is.** -/
def entryOf (e : Eid) : Option Nat :=
  match G.lab e with
  | some (.fence md) => entryOfLoc md.md md.acc
  | _ => none

/-- **The activation whose exit event `e` is, with its verdict.** -/
def exitOf (e : Eid) : Option (Nat × Bool) :=
  match G.lab e with
  | some (.fence md) => exitOfLoc md.md md.acc
  | _ => none

/-- **Whether a value written at an end byte deallocates its block**: gone, neither live
(`recLive`) nor hidden (`recHidden`, `recHiddenNMR`, a `tail` call's hiding, which is no
deallocation). -/
def endFrees (v : Byte) : Bool := !(v == recLive || v == recHidden || v == recHiddenNMR)

/-- **The block event `f` frees**, of any kind: a write of its end byte, gone (`endFrees`): a
`free`, or the end of a thread's stack at `pthread_exit` (`freeStack`). A write that hides a frame
(`recHidden`) frees nothing, nor does a stack end that leaves its blocks dead (a frame's pop,
`llvm.stackrestore`, a `freeCopy`), which writes the lifetime byte. -/
def freedOf (f : Eid) : Option BlockId :=
  match G.lab f with
  | some (.wr _ x v) | some (.upd _ x _ v) =>
    match liveByteAt x with
    | some (b, .ending) => if endFrees v then some b else none
    | _ => none
  | _ => none

/-- **Whether event `e` is an allocation's read of a reused block's end** (`gHeapMark`): an atomic
read of an end byte. The step's other reads of liveness bytes are plain (`free`'s double-free read,
the record reads, a lifetime marker's), and no instruction reaches a liveness byte. -/
def allocReadOf (e : Eid) : Bool :=
  match G.lab e with
  | some (.rd md x _) =>
    match md.md, liveByteAt x with
    | .atom .., some (_, .ending) => true
    | _, _ => false
  | _ => false

/-- **Whether the verdict of the activation from entry `n` to exit `x` cuts read `r`**: an
allocator read (`allocReadOf`) of `n`'s thread after `n` and before `x` in program order, the
read of an allocation the activation makes during the call. -/
def allocCutAt (n x r : Eid) : Bool :=
  allocReadOf G r && r.tid == n.tid && decide (n.idx < r.idx) && decide (r.idx < x.idx)

/-- **The graph the verdict of the activation from entry `n` to exit `x` reads**, its allocator
reads during the call cut from their writes (`allocCutAt`): each reads from no write, so whatever
the model, no happens-before edge enters it. The allocator's synchronisation with a `free` (C11
7.22.3p2), which address reuse needs (`FVM.SyncObjects.AllocatorSync` through LLVM's reuse rule
`llvmReuse`, on the graph itself), is internal to an
allocation the activation makes, which LLVM marks `nofree`; counted, it would make a `nofree`
activation that allocates violated whenever its allocation reuses a block another thread freed.
Every other allocator read keeps its edge: those of the thread before the entry, and every other
thread's. -/
def allocCut (n x : Eid) : Graph ByteMode ByteLoc Byte O :=
  { G with rf := fun r => if allocCutAt G n x r then none else G.rf r }

section Cut
variable {G} {n x : Eid}

/-- A `po ∪ rf` step of the cut graph is one of the graph. -/
theorem allocCut_porfStep {a c : Eid} (h : (allocCut G n x).porfStep a c) : G.porfStep a c := by
  rcases h with h | h
  · exact Or.inl h
  · right
    have h' : (if allocCutAt G n x c then none else G.rf c) = some a := h
    split at h'
    · cases h'
    · exact h'

theorem allocCut_transGen {a c : Eid} (h : Relation.TransGen (allocCut G n x).porfStep a c) :
    Relation.TransGen G.porfStep a c := by
  induction h with
  | single h => exact .single (allocCut_porfStep h)
  | tail _ h ih => exact .tail ih (allocCut_porfStep h)

/-- The cut graph is well formed when the graph is: it reads from fewer writes. -/
theorem allocCut_wf (hW : G.Wf) : (allocCut G n x).Wf where
  rf_dom r w h := by
    have h' : (if allocCutAt G n x r then none else G.rf r) = some w := h
    split at h'
    · cases h'
    · exact hW.rf_dom r w h'
  co_dom := hW.co_dom
  co_irrefl := hW.co_irrefl
  co_trans := hW.co_trans
  co_total := hW.co_total

/-- A closed part's cut is a closed part of the cut: the cut reads labels and the positions of
`n`, `x` and the read, which a closed part keeps. -/
theorem allocCut_closedPart {G' : Graph ByteMode ByteLoc Byte O} (hp : G'.ClosedPart G) :
    (allocCut G' n x).ClosedPart (allocCut G n x) := by
  obtain ⟨k, hpc, hlab, hrf, hco⟩ := hp
  refine ⟨k, fun a b hab hb => hpc a b (allocCut_porfStep hab) hb, hlab, ?_, hco⟩
  funext r
  show (if allocCutAt G' n x r then none else G'.rf r) =
    (if r.idx < k r.tid then (if allocCutAt G n x r then none else G.rf r) else none)
  rw [hrf]
  show (if allocCutAt G' n x r then none else (if r.idx < k r.tid then G.rf r else none)) = _
  by_cases hr : r.idx < k r.tid
  · have hl : G'.lab r = G.lab r := by rw [hlab]; exact Graph.lab_restrict_of_lt hr
    have ha : allocCutAt G' n x r = allocCutAt G n x r := by
      unfold allocCutAt allocReadOf; rw [hl]
    simp [hr, ha]
  · simp [hr]

end Cut

/-- **Happens-before on the cut graph is local when the model's is** (`Graph.HbLocal`), for each
activation `n`, `x`: its paths are `po ∪ rf` paths of the graph, and a closed part's cut is a closed
part of the cut. -/
theorem hbLocal_allocCut {hb : Graph ByteMode ByteLoc Byte O → Rel} (h : Graph.HbLocal hb)
    (n x : Eid) : Graph.HbLocal fun G => hb (allocCut G n x) :=
  ⟨fun _ a c hac => allocCut_transGen (h.1 _ a c hac),
    fun _ _ hW hp a c ha hc => h.2 _ _ (allocCut_wf hW) (allocCut_closedPart hp) a c ha hc⟩

/-! ## The verdict and the judgement -/

/-- **The activation from entry `n` to exit `x` frees a block that existed before it**, with
happens-before `hb`: a free `f` of a block whose marker happens before `n` happens before `x` and
not before `n`. -/
def NofreeViol (hb : Rel) (n x : Eid) : Prop :=
  ∃ f ∈ G.events, ∃ m ∈ G.events, (freedOf G f).isSome ∧ G.markOf llvmLive m = freedOf G f ∧
    hb m n ∧ hb f x ∧ ¬ hb f n

/-- **The activation from entry `n` to exit `x` is violated under either reading** (module doc):
`NofreeViol` with the graph's happens-before `hb`, or with `hbc`, the happens-before of the graph
whose allocator reads during the call are cut (`allocCut`). -/
def NofreeViolU (hb hbc : Rel) (n x : Eid) : Prop :=
  NofreeViol G hb n x ∨ NofreeViol G hbc n x

/-- **The verdict of exit `x` is right for entry `n`**: when `x` is an exit of the activation `n`
enters, before it in its thread, its verdict says violated exactly when either reading does
(`NofreeViolU`). -/
def VerdictOk (hb hbc : Rel) (n x : Eid) : Prop :=
  match entryOf G n, exitOf G x with
  | some a, some (a', v) => a = a' → G.sb n x → (v = true ↔ NofreeViolU G hb hbc n x)
  | _, _ => True

/-- **Every verdict is right**, on a graph with no dangling read (module doc): for each exit and
the entry of its activation, with the graph's happens-before `hb` and the happens-before `hbc n x`
of the graph cut for the activation from `n` to `x`. -/
def NofreeOk (hb : Rel) (hbc : Eid → Eid → Rel) : Prop :=
  (∀ r ∈ G.events, ¬ G.Dangles r) → ∀ x ∈ G.events, ∀ n ∈ G.events, VerdictOk G hb (hbc n x) n x

section Dec

/-- The verdict is decidable when happens-before is. -/
def decNofreeViol {hb : Rel} (hhb : ∀ a c, Decidable (hb a c)) (n x : Eid) :
    Decidable (NofreeViol G hb n x) := by
  unfold NofreeViol; infer_instance

/-- Each exit's verdict check is decidable when both happens-befores are. -/
def decVerdictOk {hb hbc : Rel} (hhb : ∀ a c, Decidable (hb a c))
    (hhbc : ∀ a c, Decidable (hbc a c)) (n x : Eid) : Decidable (VerdictOk G hb hbc n x) := by
  have := decNofreeViol G hhb n x
  have := decNofreeViol G hhbc n x
  have : Decidable (G.sb n x) := by unfold Graph.sb; infer_instance
  unfold VerdictOk NofreeViolU
  split <;> infer_instance

/-- **The judgement is decidable on a graph** when both happens-befores are. -/
def decNofreeOk {hb : Rel} {hbc : Eid → Eid → Rel} (hhb : ∀ a c, Decidable (hb a c))
    (hhbc : ∀ n x a c, Decidable (hbc n x a c)) : Decidable (NofreeOk G hb hbc) := by
  have := fun n x => decVerdictOk G hhb (hhbc n x) n x
  unfold NofreeOk; infer_instance

end Dec

/-! ## On closed parts -/

section Closed
variable {H H' : Graph ByteMode ByteLoc Byte O}

theorem entryOf_congr {e : Eid} (h : H'.lab e = H.lab e) : entryOf H' e = entryOf H e := by
  unfold entryOf; rw [h]

theorem exitOf_congr {e : Eid} (h : H'.lab e = H.lab e) : exitOf H' e = exitOf H e := by
  unfold exitOf; rw [h]

theorem freedOf_congr {e : Eid} (h : H'.lab e = H.lab e) : freedOf H' e = freedOf H e := by
  unfold freedOf; rw [h]

theorem markOf_congr {e : Eid} (h : H'.lab e = H.lab e) :
    H'.markOf llvmLive e = H.markOf llvmLive e := by
  unfold Graph.markOf; rw [h]

/-- **A violation reads the same on a closed part** (`Graph.ClosedPart`) for an entry and an exit
the part keeps, when happens-before is local (`Graph.HbLocal`): the part keeps its events' labels, a
free or a marker that happens before a kept event is kept (happens-before is a `po ∪ rf` path, and
the part is closed along it), and happens-before between kept events is the graph's. -/
theorem nofreeViol_closedPart {hb : Graph ByteMode ByteLoc Byte O → Rel} (hhb : Graph.HbLocal hb)
    (hW : H.Wf) (hp : H'.ClosedPart H) {m x : Eid} (hm : H'.mem m) (hx : H'.mem x) :
    NofreeViol H' (hb H') m x ↔ NofreeViol H (hb H) m x := by
  have hloc : ∀ a c, H'.mem a → H'.mem c → (hb H' a c ↔ hb H a c) := hhb.2 H H' hW hp
  obtain ⟨n, hpc, hlab, -, -⟩ := hp
  have hl : ∀ e, H'.mem e → H'.lab e = H.lab e ∧ e.idx < n e.tid := by
    intro e he
    have h1 : H'.lab e = (H.restrict n).lab e := by rw [hlab]
    have hm : (H.restrict n).mem e := by unfold Graph.mem; rw [← h1]; exact he
    have hr := (Graph.mem_restrict n e).mp hm
    exact ⟨by rw [h1, Graph.lab_restrict_of_lt hr.2], hr.2⟩
  have hmem : ∀ e, H'.mem e → H.mem e := by
    intro e he
    have h1 := (hl e he).1
    unfold Graph.mem at he ⊢
    rwa [← h1]
  have hmem' : ∀ e, H.mem e → e.idx < n e.tid → H'.mem e := by
    intro e he hi
    unfold Graph.mem
    rw [hlab, Graph.lab_restrict_of_lt hi]
    exact he
  constructor
  · rintro ⟨f, hf, k, hk, hfs, hmk, h1, h2, h3⟩
    rw [Graph.mem_events] at hf hk
    refine ⟨f, (Graph.mem_events f).mpr (hmem f hf), k, (Graph.mem_events k).mpr (hmem k hk),
      ?_, ?_, (hloc k m hk hm).mp h1, (hloc f x hf hx).mp h2,
      fun h' => h3 ((hloc f m hf hm).mpr h')⟩
    · rwa [← freedOf_congr (hl f hf).1]
    · rw [← freedOf_congr (hl f hf).1, ← markOf_congr (hl k hk).1]; exact hmk
  · rintro ⟨f, hf, k, hk, hfs, hmk, h1, h2, h3⟩
    rw [Graph.mem_events] at hf hk
    have hf' := hmem' f hf (hpc.transGen (hhb.1 _ _ _ h2) (hl x hx).2)
    have hk' := hmem' k hk (hpc.transGen (hhb.1 _ _ _ h1) (hl m hm).2)
    refine ⟨f, (Graph.mem_events f).mpr hf', k, (Graph.mem_events k).mpr hk',
      ?_, ?_, (hloc k m hk' hm).mpr h1, (hloc f x hf' hx).mpr h2,
      fun h' => h3 ((hloc f m hf' hm).mp h')⟩
    · rwa [freedOf_congr (hl f hf').1]
    · rw [freedOf_congr (hl f hf').1, markOf_congr (hl k hk').1]; exact hmk

/-- **Each `nofree` verdict stays right on a closed part** (`Graph.ClosedPart`) when the graph's
happens-before and each activation's cut one are local (`Graph.HbLocal`): both readings of a
violation read the same on the part (`nofreeViol_closedPart`). -/
theorem nofreeOk_closedPart {hb : Graph ByteMode ByteLoc Byte O → Rel}
    {hbc : Graph ByteMode ByteLoc Byte O → Eid → Eid → Rel}
    (hhb : Graph.HbLocal hb) (hhbc : ∀ n x, Graph.HbLocal fun G => hbc G n x)
    (hW : H.Wf) (hp : H'.ClosedPart H) (h : NofreeOk H (hb H) (hbc H)) :
    NofreeOk H' (hb H') (hbc H') := by
  have hl : ∀ e, H'.mem e → H'.lab e = H.lab e ∧ H.mem e := by
    obtain ⟨n, -, hlab, -, -⟩ := hp
    intro e he
    have h1 : H'.lab e = (H.restrict n).lab e := by rw [hlab]
    have hm : (H.restrict n).mem e := by unfold Graph.mem; rw [← h1]; exact he
    have hr := (Graph.mem_restrict n e).mp hm
    have h2 : H'.lab e = H.lab e := by rw [h1, Graph.lab_restrict_of_lt hr.2]
    refine ⟨h2, ?_⟩
    unfold Graph.mem at he ⊢
    rwa [← h2]
  intro _ x hx m hm
  rw [Graph.mem_events] at hx hm
  have hv := h (fun r _ => Graph.not_dangles_of_wf hW r) x
    ((Graph.mem_events x).mpr (hl x hx).2) m ((Graph.mem_events m).mpr (hl m hm).2)
  have hviol : NofreeViolU H' (hb H') (hbc H' m x) m x ↔ NofreeViolU H (hb H) (hbc H m x) m x :=
    or_congr (nofreeViol_closedPart hhb hW hp hm hx)
      (nofreeViol_closedPart (hb := fun G => hbc G m x) (hhbc m x) hW hp hm hx)
  unfold VerdictOk at hv ⊢
  rw [entryOf_congr (hl m hm).1, exitOf_congr (hl x hx).1]
  cases hen : entryOf H m with
  | none => trivial
  | some a =>
    cases hex : exitOf H x with
    | none => trivial
    | some p =>
      obtain ⟨a', v⟩ := p
      rw [hen, hex] at hv
      intro haa hsb
      rw [hviol]
      exact hv haa ⟨hsb.1, hsb.2.1, (hl x hsb.2.2).2⟩

end Closed

/-! ## On every prefix of a run -/

variable {E : Type}

/-- **`nofree` judged on every prefix of a run of an LLVM binding**: each exit's verdict right on the
graph of each prefix of the log (`NofreeOk`), violated when the binding's model's happens-before
finds a violation on that graph or on the graph whose allocator reads during that activation are
cut (`allocCut`, module doc). -/
def llvmNofreeOk (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : RunModel (Ev E BAcc) :=
  (llvmBinding sm race obs).everyPrefix fun G =>
    NofreeOk G ((llvmBinding sm race obs).model.hb G)
      fun n x => (llvmBinding sm race obs).model.hb (allocCut G n x)

/-- **It is prefix-closed** (`Binding.everyPrefix_prefixClosed`). -/
theorem llvmNofreeOk_prefixClosed (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : E → Option O) :
    PrefixClosed fun L => llvmNofreeOk sm race obs (.fin L) :=
  (llvmBinding sm race obs).everyPrefix_prefixClosed _

/-- **It is decidable on a finite log** when the model's happens-before is. -/
def decLlvmNofreeOk (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (hhb : ∀ G a c, Decidable (sm.hb G a c)) (L : List (Ev E BAcc)) :
    Decidable (llvmNofreeOk sm race obs (.fin L)) :=
  (llvmBinding sm race obs).decEveryPrefix _ (fun _ => decNofreeOk _ (hhb _) (fun _ _ => hhb _)) L

end LLVM2Lean.IR
