import FVM.Libraries.Memory.Binding.Liveness
import FVM.Tests.Memory.Binding.Toy
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.Binding.Liveness`: address reuse judged on the graph

Blocks `0`, `1` and `2` are plain blocks, `1` reusing `0`'s range and `2` apart; blocks `3` and `4`
share one range, and block `5` overlaps it. Block `b`'s lifetime byte is at location `2 b`, its end
byte at `2 b + 1`; a value `0` turns a byte off (dead, gone), any other on.

**The reuse rules.** The order exempts two blocks the reuse rule manages, and no other pair.
`ReuseRule.accept` manages no block, so under it the order judges every pair. The managed-block
cases state a rule of their own, `localRule`, a test rule and not C's: a thread-local cache that
manages blocks `3` and `4` (a runtime's heap) and reuses storage only in the thread that freed it
(`LocalReuse`: of two overlapping managed blocks, one's end is written gone before the other's
marker in the marker's thread). C's and C++'s allocator synchronisation is a
runtime library's rule, not tested here.

* **On hand-made graphs**, a fence carrying a block in its mode marks its allocation (`tv`), and
  program order within a thread is happens-before. The order alone, under `localRule`'s managed
  blocks (`ok`, `okR`): a reuse after the end is accepted (`gReuse`), two overlapping live blocks
  are rejected (`gOverlap`), a live plain block over a live managed block too, in both
  interleavings (`gStackHeap₁`, `gStackHeap₂`: only two managed blocks are exempt), and a reuse
  between managed blocks is accepted with or without a read of the end (`gHeap`, `gHeapNoRead`).
  `localRule`'s judgement (`localOk`) accepts the reuse in the freeing thread (`gHeapLocal`) and
  rejects it in another thread (`gHeap`). **A double allocation** (`gDouble`: blocks `3` and `4`
  marked by two threads and never freed, so both alive over one range) is exempt from the order
  under `localRule` and rejected by its judgement, and rejected by the order under
  `ReuseRule.accept` (`okAcc`), which exempts nothing. Load buffering through a call frame (`gLB`)
  puts the frame's marker and end on a cycle of `po ∪ rf`: the order of `R⁺` (`AddrOkR`) drops it,
  `AddrOk` keeps it, and still rejects an overlap inside the cycle (`gLBOverlap`).
* **On every prefix of the toy binding's logs** (`FVM.Tests.Memory.Binding.Toy`), a
  write at location `1000 + b` marks block `b` (`tvT`). Under `ReuseRule.accept` (`okT`): a reuse
  on one thread is accepted in every interleaving with another thread's allocation (`logA₁`,
  `logA₂`, `logA₃`); an overlap is rejected in both interleavings (`logO₁`, `logO₂`); a reuse
  ordered by a read of the end is accepted in order (`logR`) and rejected with the end logged after
  the reusing allocation (`logR'`), which the whole graph alone would allow; blocks `3` and `4` are
  plain blocks there, whose reuse after the end the order accepts with or without a read of it
  (`logH`, `logH'`), and the double allocation is rejected (`logD`). Under `localRule` (`okL`):
  the reuse in the freeing thread is accepted (`logHL`), the reuse in another thread rejected with
  or without its read (`logH`, `logH'`), and the double allocation rejected (`logD`).
* **Dangling reads** (a read logged before its source): `C2min`, a stack slot reused inside a
  load-buffering cycle, passes as a whole graph; of its cuts, the order without the dangling-read
  clause leaves no monotone path from the empty cut to the whole graph, and `AddrOk` leaves one,
  also through the toy binding's log (`logC2`); an overlap behind a message passed by a read logged
  first stays rejected (`logMP₁`, `logMP₂`). A reduced `gHbLock`, under RC11's happens-before
  (`LivenessHb`): the graph is consistent under coherence-only with the C++20 release sequence and
  race free, passes as a whole graph, and a cut that the order without the clause rejects passes
  with it.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Liveness

open FVM FVM.Concurrency Graph
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang

/-- The ranges: blocks `0` and `1` share `[0, 8)`, block `2` is at `[100, 108)`, managed blocks
`3` and `4` share `[200, 208)`, plain block `5` is at `[204, 212)`. -/
def span : Nat → Span
  | 0 | 1 => { base := 0, size := 8 }
  | 2 => { base := 100, size := 8 }
  | 5 => { base := 204, size := 8 }
  | _ => { base := 200, size := 8 }

/-- Blocks `3` and `4` are the managed blocks of the test rule (`localRule`), the others not. -/
def managed (b : Nat) : Bool := b == 3 || b == 4

/-- The liveness bytes of block `b`: `2 b` and `2 b + 1`, below `1000`. -/
def byteAt (x : Nat) : Option (Nat × LiveByte) :=
  if x < 1000 then some (x / 2, if x % 2 = 0 then .lifetime else .ending) else none

/-! ## A stated reuse rule: a thread-local cache (a test rule, not C's) -/

section Rule

variable {Md : Type} (lv : LiveView Md Nat Nat Empty Nat) (G : Graph Md Nat Nat Empty)

/-- **Block `b`'s end is written gone before the event `m`, in `m`'s thread.** -/
def FreedBefore (b : Nat) (m : Eid) : Prop :=
  ∃ w, G.sb w m ∧ G.liveWrite lv w = some (b, .ending, false)

/-- **The thread-local cache's rule**: of two managed blocks (`managed`) whose ranges overlap, one's
end is written gone before the other's marker, in the marker's thread, so a thread reuses only
storage it freed itself. -/
def LocalReuse : Prop :=
  ∀ m₁ m₂ b₁ b₂, G.markOf lv m₁ = some b₁ → G.markOf lv m₂ = some b₂ → b₁ ≠ b₂ →
    managed b₁ = true → managed b₂ = true → (lv.span b₁).Overlap (lv.span b₂) →
    FreedBefore lv G b₁ m₂ ∨ FreedBefore lv G b₂ m₁

variable {lv G}

/-- The rule survives a prefix: the end it asks for precedes the kept marker in its thread. -/
theorem LocalReuse.restrict (h : LocalReuse lv G) {c : Nat → Nat} :
    LocalReuse lv (G.restrict c) := by
  have hl : ∀ e, e.idx < c e.tid → (G.restrict c).lab e = G.lab e := fun e he =>
    Graph.lab_restrict_of_lt he
  have keep : ∀ {bb : Nat} {m : Eid}, m.idx < c m.tid → (G.restrict c).mem m →
      FreedBefore lv G bb m → FreedBefore lv (G.restrict c) bb m := by
    rintro bb m hm hmm ⟨w, ⟨ht, hi, -⟩, hw⟩
    have hw' : w.idx < c w.tid := by rw [ht]; omega
    exact ⟨w, ⟨ht, hi, hmm⟩, by rw [Graph.liveWrite_congr (hl _ hw')]; exact hw⟩
  intro m₁ m₂ b₁ b₂ h₁ h₂ hne hc₁ hc₂ hov
  have hm₁ := Graph.mem_of_markOf h₁
  have hm₂ := Graph.mem_of_markOf h₂
  have k₁ := ((Graph.mem_restrict c m₁).mp hm₁).2
  have k₂ := ((Graph.mem_restrict c m₂).mp hm₂).2
  rw [Graph.markOf_congr (hl _ k₁)] at h₁
  rw [Graph.markOf_congr (hl _ k₂)] at h₂
  rcases h m₁ m₂ b₁ b₂ h₁ h₂ hne hc₁ hc₂ hov with h' | h'
  · exact .inl (keep k₂ hm₂ h')
  · exact .inr (keep k₁ hm₁ h')

/-- The rule reads the labels only. -/
theorem localReuse_congr {G' : Graph Md Nat Nat Empty} (hlab : G'.lab = G.lab) :
    LocalReuse lv G' ↔ LocalReuse lv G := by
  simp only [LocalReuse, FreedBefore, Graph.markOf, Graph.liveWrite, Graph.sb, Graph.mem, hlab]

variable (lv G)

/-- The rule's end, through positions of the marker's thread. -/
theorem freedBefore_iff (b : Nat) (m : Eid) :
    FreedBefore lv G b m ↔
      G.mem m ∧ ∃ i, i < m.idx ∧ G.liveWrite lv ⟨m.tid, i⟩ = some (b, .ending, false) := by
  constructor
  · rintro ⟨⟨wt, wi⟩, ⟨ht, hi, hm⟩, hw⟩
    obtain rfl : wt = m.tid := ht
    exact ⟨hm, wi, hi, hw⟩
  · rintro ⟨hm, i, hi, hw⟩
    exact ⟨⟨m.tid, i⟩, ⟨rfl, hi, hm⟩, hw⟩

/-- The rule, over the events of the graph. -/
theorem localReuse_iff :
    LocalReuse lv G ↔ ∀ m₁ ∈ G.events, ∀ m₂ ∈ G.events, ∀ b₁ ∈ (G.markOf lv m₁).toList,
      ∀ b₂ ∈ (G.markOf lv m₂).toList, b₁ ≠ b₂ → managed b₁ = true → managed b₂ = true →
        (lv.span b₁).Overlap (lv.span b₂) → FreedBefore lv G b₁ m₂ ∨ FreedBefore lv G b₂ m₁ := by
  constructor
  · intro h m₁ _ m₂ _ b₁ hb₁ b₂ hb₂
    exact h m₁ m₂ b₁ b₂ (by simpa using hb₁) (by simpa using hb₂)
  · intro h m₁ m₂ b₁ b₂ hb₁ hb₂
    exact h m₁ ((Graph.mem_events _).mpr (Graph.mem_of_markOf hb₁)) m₂
      ((Graph.mem_events _).mpr (Graph.mem_of_markOf hb₂)) b₁ (by simp [hb₁]) b₂ (by simp [hb₂])

/-- The rule, decided on a finite graph. -/
def decLocalReuse : Decidable (LocalReuse lv G) :=
  have : ∀ b m, Decidable (FreedBefore lv G b m) := fun b m =>
    decidable_of_iff _ (freedBefore_iff lv G b m).symm
  decidable_of_iff _ (localReuse_iff lv G).symm

/-- **The thread-local cache as a reuse rule**: it manages blocks `3` and `4`, which the order then
exempts, and judges their reuse by `LocalReuse`. -/
def localRule : ReuseRule Md Nat Nat Empty Nat where
  managed b := managed b
  holds := LocalReuse lv
  restrict h _ := LocalReuse.restrict h
  congr hlab _ _ := localReuse_congr hlab

end Rule

/-! ## Hand-made graphs -/

/-- Labels whose fences carry a block in their mode. -/
abbrev L := Lab (Option Nat) Nat Nat Empty

/-- The view of hand-made graphs: a fence `some b` marks block `b`. -/
def tv : LiveView (Option Nat) Nat Nat Empty Nat where
  marker
    | .fence (some b) => some b
    | _ => none
  byteAt := byteAt
  on _ v := v != 0
  init _ _ := true
  span := span

/-- A graph with no reads-from and no coherence. -/
def mk (thr : List (List L)) (rf : Eid → Option Eid := fun _ => none) :
    Graph (Option Nat) Nat Nat Empty :=
  { thr := thr, rf := rf, co := fun _ _ => False }

/-- Program order within a thread, decidable: the happens-before of the hand-made graphs. -/
def decSb (G : Graph (Option Nat) Nat Nat Empty) (a c : Eid) : Decidable (G.sb a c) := by
  unfold Graph.sb; infer_instance

/-- `AddrOk` under `localRule` (blocks `3` and `4` exempt), decided, with program order within a
thread as happens-before. -/
def ok (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.AddrOk tv (localRule tv) G.sb) (G.decAddrOk tv (localRule tv) hco (decSb G))

/-- `AddrOk` under `ReuseRule.accept`, which manages no block and so exempts none, decided. -/
def okAcc (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.AddrOk tv .accept G.sb) (G.decAddrOk tv .accept hco (decSb G))

/-- `localRule`'s judgement on a hand-made graph, decided. -/
def localOk (G : Graph (Option Nat) Nat Nat Empty) : Bool :=
  @decide (LocalReuse tv G) (decLocalReuse tv G)

/-- The order of `R⁺` (`AddrOkR`) under `localRule`, decided: the form `AddrOk` takes on graphs
with no cycle of `R` through a liveness event. -/
def okR (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.AddrOkR tv (localRule tv)) (G.decAddrOkR tv (localRule tv) hco)

/-- No cycle of `R` through a liveness event, decided. -/
def noCyc (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.NoLiveCycle tv) (G.decNoLiveCycle tv hco)

/-- Thread `0` allocates block `0`, ends it and allocates block `1` over its range; thread `1`
allocates block `2` apart. -/
def gReuse : Graph (Option Nat) Nat Nat Empty :=
  mk [[.fence (some 0), .wr none 1 0, .fence (some 1)], [.fence (some 2)]]

#guard ok gReuse fun _ _ => instDecidableFalse
#guard okR gReuse fun _ _ => instDecidableFalse
#guard noCyc gReuse fun _ _ => instDecidableFalse

/-- Blocks `0` and `1` allocated over one range by two threads, neither ended. -/
def gOverlap : Graph (Option Nat) Nat Nat Empty := mk [[.fence (some 0)], [.fence (some 1)]]

#guard !ok gOverlap fun _ _ => instDecidableFalse
#guard !okR gOverlap fun _ _ => instDecidableFalse

/-- Managed block `3` and plain block `5`, overlapping, allocated by two threads, neither ended, in
both interleavings: only two managed blocks are exempt from the order. -/
def gStackHeap₁ : Graph (Option Nat) Nat Nat Empty := mk [[.fence (some 3)], [.fence (some 5)]]
def gStackHeap₂ : Graph (Option Nat) Nat Nat Empty := mk [[.fence (some 5)], [.fence (some 3)]]

#guard decide ((span 3).Overlap (span 5)) && managed 3 && !managed 5
-- Ranges at the same addresses in two address spaces share none; one space is the default.
#guard !decide (({ base := 0, size := 8, space := 1 } : Span).Overlap { base := 0, size := 8 }) &&
  decide (({ base := 0, size := 8, space := 1 } : Span).Overlap { base := 4, size := 8, space := 1 })
#guard !ok gStackHeap₁ fun _ _ => instDecidableFalse
#guard !ok gStackHeap₂ fun _ _ => instDecidableFalse

/-- Thread `0` allocates managed block `3` and frees it; thread `1` reads its end and allocates
managed block `4` over its range. -/
def gHeap : Graph (Option Nat) Nat Nat Empty :=
  mk [[.fence (some 3), .wr none 7 0], [.rd none 7 0, .fence (some 4)]]
    fun e => if e = ⟨1, 0⟩ then some ⟨0, 1⟩ else none

#guard ok gHeap fun _ _ => instDecidableFalse
-- `localRule` reuses storage only in the thread that freed it (C's rule accepts `gHeap`).
#guard !localOk gHeap

/-- `gHeap` without the reusing allocation's read of the end. -/
def gHeapNoRead : Graph (Option Nat) Nat Nat Empty :=
  mk [[.fence (some 3), .wr none 7 0], [.fence (some 4)]]

-- The order exempts two managed blocks; the reuse rule judges them.
#guard ok gHeapNoRead fun _ _ => instDecidableFalse
#guard !localOk gHeapNoRead

/-- Thread `0` allocates managed block `3`, frees it and allocates managed block `4` over its
range: `localRule` accepts the reuse in the freeing thread. -/
def gHeapLocal : Graph (Option Nat) Nat Nat Empty :=
  mk [[.fence (some 3), .wr none 7 0, .fence (some 4)]]

#guard ok gHeapLocal fun _ _ => instDecidableFalse
#guard localOk gHeapLocal

/-- **A double allocation**: managed blocks `3` and `4` allocated over one range by two threads,
neither freed, so both alive at once. Under `localRule` the order exempts the pair and the rule
rejects it; `ReuseRule.accept` manages no block, so the order judges the pair and rejects it. -/
def gDouble : Graph (Option Nat) Nat Nat Empty := mk [[.fence (some 3)], [.fence (some 4)]]

#guard ok gDouble fun _ _ => instDecidableFalse
#guard !localOk gDouble
#guard !okAcc gDouble fun _ _ => instDecidableFalse
-- Under `ReuseRule.accept` blocks `3` and `4` are plain blocks: the order still accepts a reuse
-- after the end.
#guard okAcc gHeapNoRead fun _ _ => instDecidableFalse

/-- **A cycle of `R` through a liveness event refutes the order of `R⁺`**: an update of an end byte
that reads from itself. -/
example : ¬ (mk [[.fence (some 0), .upd none 1 1 0]] fun e =>
    if e = ⟨0, 1⟩ then some ⟨0, 1⟩ else none).AddrOkR tv .accept := by
  intro h
  refine h.not_cycle (e := ⟨0, 1⟩) ⟨by decide, .inr (by decide)⟩ (.single ⟨by decide, by decide, ?_⟩)
  exact .inr (.inl (by decide))

/-- **Load buffering through a call frame**: thread `0` reads `x`, allocates block `0` and ends it
(a call with a stack slot), then writes `y`; thread `1` reads `y`, then writes `x`; each read reads
the other thread's write. The cycle of `R` passes through the marker and the end. The order of `R⁺`
drops the run; `AddrOk` keeps it, ordering the marker before the end by happens-before inside the
cycle, and no two blocks overlap. -/
def gLB : Graph (Option Nat) Nat Nat Empty :=
  mk [[.rd none 2000 1, .fence (some 0), .wr none 1 0, .wr none 2001 1],
      [.rd none 2001 1, .wr none 2000 1]]
    fun e => if e = ⟨0, 0⟩ then some ⟨1, 1⟩ else if e = ⟨1, 0⟩ then some ⟨0, 3⟩ else none

#guard !noCyc gLB fun _ _ => instDecidableFalse
#guard !okR gLB fun _ _ => instDecidableFalse
#guard ok gLB fun _ _ => instDecidableFalse

/-- `gLB` with a second block, allocated by thread `1` over block `0`'s range inside the cycle and
never ended: the blocks overlap while both are alive, and `AddrOk` rejects it. -/
def gLBOverlap : Graph (Option Nat) Nat Nat Empty :=
  mk [[.rd none 2000 1, .fence (some 0), .wr none 2001 1],
      [.rd none 2001 1, .fence (some 1), .wr none 2000 1]]
    fun e => if e = ⟨0, 0⟩ then some ⟨1, 2⟩ else if e = ⟨1, 0⟩ then some ⟨0, 2⟩ else none

#guard !ok gLBOverlap fun _ _ => instDecidableFalse

/-! ## Every prefix of the toy binding's logs -/

/-- The toy's view: a write at location `1000 + b` marks block `b`. -/
def tvT : LiveView Mode Nat Nat Empty Nat where
  marker
    | .wr _ x _ => if 1000 ≤ x then some (x - 1000) else none
    | _ => none
  byteAt := byteAt
  on _ v := v != 0
  init _ _ := true
  span := span

/-- Thread `t` marks block `b`. -/
def mark (t : Tid) (b : Nat) : Ev Empty (Access Nat Nat (AM Mode)) :=
  (t, .mem (.write (1000 + b) 1 (.plain, some 1)))

/-- Thread `t` writes `v` at location `x` with coherence key `k`. -/
def wr (t : Tid) (x v k : Nat) : Ev Empty (Access Nat Nat (AM Mode)) :=
  (t, .mem (.write x v (.plain, some k)))

/-- Thread `t` reads `v` at location `x` from the write of key `k`. -/
def rd (t : Tid) (x v k : Nat) : Ev Empty (Access Nat Nat (AM Mode)) :=
  (t, .mem (.read x v (.plain, some k)))

/-- The toy binding with program order within a thread as its model's happens-before, decidable. -/
abbrev TBs : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  { TB with model := { TB.model with hb := fun G => G.sb } }

/-- Address reuse on every prefix of the toy's log `L`, decided. -/
def okT (L : List (Ev Empty (Access Nat Nat (AM Mode)))) : Bool :=
  @decide (TBs.addrOk tvT .accept (.fin L))
    (TBs.decAddrOk (fun x y => Nat.decLt x y)
      (fun G a c => show Decidable (G.sb a c) by unfold Graph.sb; infer_instance) tvT .accept
      (fun _ => instDecidableTrue) L)

/-- Address reuse on every prefix of the toy's log `L` under `localRule`, decided. -/
def okL (L : List (Ev Empty (Access Nat Nat (AM Mode)))) : Bool :=
  @decide (TBs.addrOk tvT (localRule tvT) (.fin L))
    (TBs.decAddrOk (fun x y => Nat.decLt x y)
      (fun G a c => show Decidable (G.sb a c) by unfold Graph.sb; infer_instance) tvT
      (localRule tvT) (fun L' => decLocalReuse tvT (TBs.graph L')) L)

/-- Thread `[0]` allocates block `0`, ends it, allocates block `1` over its range; thread `[1]`
allocates block `2` before, between or after. -/
def logA₁ : TLog Mode Empty := [mark [0] 0, wr [0] 1 0 1, mark [0] 1, mark [1] 2]
def logA₂ : TLog Mode Empty := [mark [1] 2, mark [0] 0, wr [0] 1 0 1, mark [0] 1]
def logA₃ : TLog Mode Empty := [mark [0] 0, mark [1] 2, wr [0] 1 0 1, mark [0] 1]

#guard okT logA₁
#guard okT logA₂
#guard okT logA₃

/-- Blocks `0` and `1` allocated over one range by two threads, in both orders. -/
def logO₁ : TLog Mode Empty := [mark [0] 0, mark [1] 1]
def logO₂ : TLog Mode Empty := [mark [1] 1, mark [0] 0]

#guard !okT logO₁
#guard !okT logO₂

/-- Thread `[0]` allocates block `0` and ends it; thread `[1]` reads the end, then allocates block
`1` over its range: in order, and with the end logged after the reusing allocation. -/
def logR : TLog Mode Empty := [mark [0] 0, wr [0] 1 0 1, rd [1] 1 0 1, mark [1] 1]
def logR' : TLog Mode Empty := [rd [1] 1 0 1, mark [1] 1, mark [0] 0, wr [0] 1 0 1]

#guard okT logR
#guard !okT logR'

/-- Thread `[0]` allocates block `3` and frees it; thread `[1]` reads its end and allocates block
`4` over its range; and without the read. -/
def logH : TLog Mode Empty := [mark [0] 3, wr [0] 7 0 1, rd [1] 7 0 1, mark [1] 4]
def logH' : TLog Mode Empty := [mark [0] 3, wr [0] 7 0 1, mark [1] 4]

-- Under `ReuseRule.accept`, which exempts nothing, the order judges blocks `3` and `4` as plain
-- blocks and accepts the reuse after the end, with or without its read.
#guard okT logH
#guard okT logH'
-- `localRule` reuses storage only in the thread that freed it.
#guard !okL logH
#guard !okL logH'

/-- Thread `[0]` allocates block `3`, frees it and allocates block `4` over its range. -/
def logHL : TLog Mode Empty := [mark [0] 3, wr [0] 7 0 1, mark [0] 4]

#guard okL logHL
#guard okT logHL

/-- **A double allocation**: blocks `3` and `4` allocated over one range by two threads, neither
freed, both alive at once. -/
def logD : TLog Mode Empty := [mark [0] 3, mark [1] 4]

-- `ReuseRule.accept` exempts nothing: the order rejects the overlap.
#guard !okT logD
-- `localRule` exempts the pair from the order, and its judgement rejects it.
#guard !okL logD

/-! ## Dangling reads: a stack slot reused inside a load-buffering cycle

The graph of a prefix may hold a read logged before its source. A hand-made prefix graph gives
such a read a source that is no event, `⟨9, 0⟩`, as `poolGraph` does (`missingSrc`): it dangles
(`Graph.Dangles`), and `R⁺` orders nothing from the events it reaches (`Graph.Open`). A read whose
`rf` is `none` names no source and does not dangle. The two graphs have the same `R`,
`hb ∪ co_L ∪ fr_L`, labels and liveness events, so `AddrOk` of the graph with `none` is the
order without the dangling-read clause on the graph with `⟨9, 0⟩`.

`C2min`, blocks `0` (`a`), `1` (`b`), `2` (`c`) on one range, `z` at `2000`, `y` at `2001`, every
access relaxed: `T0: alloca a; store z,1; load y (1); pop a; alloca c; store z,2`
`T1: load z (1); load z (2); alloca b; pop b; store y,1` With no access releasing or acquiring,
RC11's `hb rs20 = (po ∪ sw rs20)⁺` has no `sw` edge and is program order
(`FVM.Libraries.Memory.WeakModels.RC11`, `hb`), so `G.sb` is its happens-before. The whole graph has
a cycle of `R` through `pop a`, `alloca c`, `alloca b` and `pop b`, and passes in the order
`a, pop a, b, pop b, c`. A cut keeps the first events of each thread, and a read its source when the
source is in the cut. -/

/-- The view of `C2min`: `tv` with every block a stack block on `[0, 8)`. -/
def tvC : LiveView (Option Nat) Nat Nat Empty Nat :=
  { tv with span := fun _ => { base := 0, size := 8 } }

/-- `AddrOk` on `tvC` under `ReuseRule.accept`, decided, with program order within a thread as
happens-before. -/
def okC (G : Graph (Option Nat) Nat Nat Empty) (hco : ∀ a c, Decidable (G.co a c)) : Bool :=
  @decide (G.AddrOk tvC .accept G.sb) (G.decAddrOk tvC .accept hco (decSb G))

/-- The threads of `C2min`. -/
def c2T : List (List L) :=
  [[.fence (some 0), .wr none 2000 1, .rd none 2001 1, .wr none 1 0, .fence (some 2),
      .wr none 2000 2],
    [.rd none 2000 1, .rd none 2000 2, .fence (some 1), .wr none 3 0, .wr none 2001 1]]

/-- The reads-from of `C2min`: `load y` from `store y,1`, each `load z` from its `store z`. -/
def c2rf (e : Eid) : Option Eid :=
  if e = ⟨0, 2⟩ then some ⟨1, 4⟩ else if e = ⟨1, 0⟩ then some ⟨0, 1⟩
  else if e = ⟨1, 1⟩ then some ⟨0, 5⟩ else none

/-- The graph of the cut `κ` (events per thread) of threads `thr` with reads-from `rf`: a read
keeps its source when the source is in the cut, and otherwise names `⟨9, 0⟩`, no event, when
`dangle` holds, and no source when it does not. -/
def cutG (thr : List (List L)) (rf : Eid → Option Eid) (dangle : Bool) (κ : List Nat) :
    Graph (Option Nat) Nat Nat Empty :=
  mk ((List.range thr.length).map fun t => (thr.getD t []).take (κ.getD t 0)) fun r =>
    match rf r with
    | some w => if w.idx < κ.getD w.tid 0 then some w else if dangle then some ⟨9, 0⟩ else none
    | none => none

/-- The cuts of threads of lengths `lens`. -/
def cutsOf : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range (n + 1)).flatMap fun k => (cutsOf ns).map (k :: ·)

/-- The cuts one event smaller than `κ`. -/
def cutPreds (κ : List Nat) : List (List Nat) :=
  (List.range κ.length).filterMap fun i =>
    if 0 < κ.getD i 0 then some (κ.set i (κ.getD i 0 - 1)) else none

/-- The passing cuts reached from the empty cut through passing cuts, one event at a time. -/
def passingReach (lens : List Nat) (pass : List Nat → Bool) : List (List Nat) :=
  let cuts := cutsOf lens
  (List.range (lens.sum + 1)).foldl (fun acc s =>
    acc ++ cuts.filter fun κ => κ.sum == s &&
      (s == 0 || (cutPreds κ).any fun p => acc.contains p) && pass κ) []

/-- **Some monotone path of passing cuts leads from the empty cut to the whole graph**: some log
of single events passes on every prefix. -/
def hasPath (lens : List Nat) (pass : List Nat → Bool) : Bool :=
  (passingReach lens pass).contains lens

/-- A cut of `C2min`, judged by `AddrOk`: with its dangling reads (`dangle`), or with no source
for them, which is the order without the dangling-read clause. -/
def passC2 (dangle : Bool) (κ : List Nat) : Bool :=
  okC (cutG c2T c2rf dangle κ) fun _ _ => instDecidableFalse

#guard okC (cutG c2T c2rf true [6, 5]) fun _ _ => instDecidableFalse
#guard !noCyc (cutG c2T c2rf true [6, 5]) fun _ _ => instDecidableFalse
-- the encoding: `load y` dangles in the cut with `T1` through `pop b`, and not with `none`
#guard decide ((cutG c2T c2rf true [6, 4]).Dangles ⟨0, 2⟩)
#guard !decide ((cutG c2T c2rf false [6, 4]).Dangles ⟨0, 2⟩)
-- That cut: `alloca c` reaches `alloca b` along `R` (`store z,2`, `load z`) and not back, so
-- without the clause `c`, never ended, is alive when `b` is allocated; `load y` reaches
-- `alloca c`, so with it `b` may come first.
#guard !passC2 false [6, 4]
#guard passC2 true [6, 4]
-- Over the cut lattice: no path without the clause, a path with it.
#guard !hasPath [6, 5] (passC2 false)
#guard hasPath [6, 5] (passC2 true)
#guard [[0, 0], [1, 0], [2, 0], [2, 1], [3, 1], [4, 1], [4, 2], [4, 3], [4, 4], [5, 4], [6, 4],
  [6, 5]].all (passC2 true)

/-- The toy's liveness bytes for `C2min`: locations below `100`, so that the globals `z` (`500`)
and `y` (`501`) are neither bytes nor markers. -/
def byteC (x : Nat) : Option (Nat × LiveByte) :=
  if x < 100 then some (x / 2, if x % 2 = 0 then .lifetime else .ending) else none

/-- The toy's view for `C2min`: a write at `1000 + b` marks block `b`; every block a stack block
on `[0, 8)`. -/
def tvT3 : LiveView Mode Nat Nat Empty Nat :=
  { tvT with byteAt := byteC, span := fun _ => { base := 0, size := 8 } }

/-- Address reuse on every prefix of the toy's log `L` through `tvT3`, decided. -/
def okT3 (L : List (Ev Empty (Access Nat Nat (AM Mode)))) : Bool :=
  @decide (TBs.addrOk tvT3 .accept (.fin L))
    (TBs.decAddrOk (fun x y => Nat.decLt x y)
      (fun G a c => show Decidable (G.sb a c) by unfold Graph.sb; infer_instance) tvT3 .accept
      (fun _ => instDecidableTrue) L)

/-- `C2min` logged along the path above: `T0` through `store z,1`, `T1`'s first load, `T0`
through `pop a`, `T1` through `pop b`, the rest of `T0`, then `store y,1`. Each load names its
store by its key; `load y` and the second `load z` are logged before their stores. -/
def logC2 : TLog Mode Empty :=
  [mark [0] 0, wr [0] 500 1 1, rd [1] 500 1 1, rd [0] 501 1 1, wr [0] 1 0 1, rd [1] 500 2 2,
    mark [1] 1, wr [1] 3 0 1, mark [0] 2, wr [0] 500 2 2, wr [1] 501 1 1]

#guard okT3 logC2

/-- Message passing into an overlap: thread `[0]` allocates block `0`, reads `x` from thread
`[1]`'s store and ends block `0`; thread `[1]` allocates block `1` over its range, then stores `x`.
`alloca 1` precedes the store, the store the read, the read `pop 0`: the blocks overlap in every
order of the whole graph, whether the read is logged before its store or after. -/
def logMP₁ : TLog Mode Empty :=
  [mark [0] 0, rd [0] 500 1 1, wr [0] 1 0 1, mark [1] 1, wr [1] 500 1 1]
def logMP₂ : TLog Mode Empty :=
  [mark [1] 1, wr [1] 500 1 1, mark [0] 0, rd [0] 500 1 1, wr [0] 1 0 1]

#guard !okT3 logMP₁
#guard !okT3 logMP₂

end FVM.Tests.Memory.Binding.Liveness

/-! ## Dangling reads under RC11's happens-before: a reduced `gHbLock`

Four threads on `p` (`2000`) and `q` (`2001`); `E = 0` and `B = 1` share `[0, 8)`, `E' = 2` and
`B' = 3` share `[16, 8)`; `B` and `B'` never end:
`TA: load q acq (3); store p,1; alloca B'; rmw p (2 → 3)`
`TB: load p acq (3); store q,1; alloca B; rmw q (2 → 3)`
`TC: alloca E; load p (1); pop E; store p,2 rel`
`TD: alloca E'; load q (1); pop E'; store q,2 rel`
`pop E` happens before `alloca B` through `store p,2 rel`, whose release sequence continues with
`TA`'s `rmw p`, read by `TB`'s acquiring load; likewise `pop E'` before `alloca B'`. The model's
happens-before is passed as an explicit relation and checked against the rows of `RC11.hb rs20`
computed by the model tests' evaluator (`ev`, closed by `evOk`, the denotation by `ev_spec` on a
well-formed graph). In the cut with `TA` through `store p,1`, `TB` whole and `TC` through `pop E`,
`rmw p` is not logged, so `load p acq` dangles and `pop E` no longer happens before `alloca B`;
`alloca B` reaches `pop E` along `R` (`rmw q`, `load q acq`, `store p,1`, `load p`), and without
the clause the blocks overlap. -/

namespace FVM.Tests.Memory.Binding.LivenessHb

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

/-- C11's modes, and a block marker's mode, neither atomic, nor releasing, nor acquiring. -/
inductive Md where
  | o (m : Mo)
  | blk (b : Nat)
  deriving DecidableEq, Repr

instance : ModeClass Md where
  atomic | .o m => ModeClass.atomic m | .blk _ => false
  rel | .o m => ModeClass.rel m | .blk _ => false
  acq | .o m => ModeClass.acq m | .blk _ => false
  sc | .o m => ModeClass.sc m | .blk _ => false

abbrev Lb := Lab Md Nat Nat Empty

/-- the allocation marker of block `b` -/
def mrk (b : Nat) : Lb := .fence (.blk b)
/-- block `b`'s end: its end byte written gone, plain -/
def pop (b : Nat) : Lb := .wr (.o .na) (2 * b + 1) 0
/-- an atomic load, relaxed unless given -/
def ld (x v : Nat) (m : Mo := .rlx) : Lb := .rd (.o m) x v
/-- an atomic store, relaxed unless given -/
def st (x v : Nat) (m : Mo := .rlx) : Lb := .wr (.o m) x v
/-- a read-modify-write, relaxed unless given -/
def rmw (x v v' : Nat) (m : Mo := .rlx) : Lb := .upd (.o m) x v v'

/-- The view: a marker fence carries its block; liveness bytes below `1000`; the ranges above. -/
def lvH : LiveView Md Nat Nat Empty Nat where
  marker
    | .fence (.blk b) => some b
    | _ => none
  byteAt x := if x < 1000 then some (x / 2, if x % 2 = 0 then .lifetime else .ending) else none
  on _ v := v != 0
  init _ _ := true
  span b := if b ≤ 1 then { base := 0, size := 8 } else { base := 16, size := 8 }

/-- Threads, reads-from pairs (read, write) and coherence pairs, of a graph built by `mkG`. -/
abbrev Lists := List (List Lb) × List (Eid × Eid) × List (Eid × Eid)

/-- The reduced `gHbLock`: `TA`, `TB`, `TC`, `TD` are threads `0` to `3`. -/
def hbLock : Lists :=
  ([[ld 2001 3 .acq, st 2000 1, mrk 3, rmw 2000 2 3],
    [ld 2000 3 .acq, st 2001 1, mrk 1, rmw 2001 2 3],
    [mrk 0, ld 2000 1, pop 0, st 2000 2 .rel],
    [mrk 2, ld 2001 1, pop 2, st 2001 2 .rel]],
   [(⟨0, 0⟩, ⟨1, 3⟩), (⟨0, 3⟩, ⟨2, 3⟩), (⟨1, 0⟩, ⟨0, 3⟩), (⟨1, 3⟩, ⟨3, 3⟩),
    (⟨2, 1⟩, ⟨0, 1⟩), (⟨3, 1⟩, ⟨1, 1⟩)],
   [(⟨0, 1⟩, ⟨2, 3⟩), (⟨2, 3⟩, ⟨0, 3⟩), (⟨0, 1⟩, ⟨0, 3⟩),
    (⟨1, 1⟩, ⟨3, 3⟩), (⟨3, 3⟩, ⟨1, 3⟩), (⟨1, 1⟩, ⟨1, 3⟩)])

/-- The cut `κ` of `hbLock`: threads cut, coherence restricted, a read keeping its source when the
source is in the cut, and otherwise naming `⟨9, 0⟩`, no event, when `dangle` holds, and no source
when it does not. -/
def cutL (dangle : Bool) (κ : List Nat) : Lists :=
  let inC (e : Eid) : Bool := decide (e.idx < κ.getD e.tid 0)
  ((List.range hbLock.1.length).map fun t => (hbLock.1.getD t []).take (κ.getD t 0),
   hbLock.2.1.filterMap fun p =>
     if inC p.1 then (if inC p.2 then some p else if dangle then some (p.1, ⟨9, 0⟩) else none)
     else none,
   hbLock.2.2.filter fun p => inC p.1 && inC p.2)

/-- The graph of lists `c`. -/
def gOf (c : Lists) : Graph Md Nat Nat Empty := mkG c.1 c.2.1 c.2.2

/-- RC11's happens-before with the C++20 release sequence. -/
def hbRE : RE Md Nat Nat Empty := RC11.hb RC11.rs20

/-- `hb rs20` of the graph of `c`, as rows over its events. -/
def hbRows (c : Lists) : List Nat := ev (gOf c) (gOf c) (coOf c.2.2) (gOf c).events hbRE

/-- The rows' closures are closed: with a well-formed graph, they are `(RC11.hb rs20).den`. -/
def hbClosed (c : Lists) : Bool := evOk (gOf c) (gOf c) (coOf c.2.2) (gOf c).events hbRE

/-- A relation read off rows `m` over the events `evs`. -/
def rowAt (evs : List Eid) (m : List Nat) (a d : Eid) : Bool :=
  match evs.findIdx? (· == a), evs.findIdx? (· == d) with
  | some i, some j => bget m i j
  | _, _ => false

/-- The relation `h` is the rows of `hb rs20` on every pair of events of the graph of `c`. -/
def hbIs (c : Lists) (h : Eid → Eid → Bool) : Bool :=
  let evs := (gOf c).events
  let m := hbRows c
  evs.all fun a => evs.all fun d => h a d == rowAt evs m a d

/-- `AddrOk` of the graph of `c` under `ReuseRule.accept` with happens-before `h`, decided. -/
def okH (c : Lists) (h : Eid → Eid → Bool) : Bool :=
  @decide ((gOf c).AddrOk lvH .accept fun a d => h a d = true)
    ((gOf c).decAddrOk lvH .accept
      (fun a d => decidable_of_iff _ (coOf_iff (thr := c.1) (rfL := c.2.1) (coL := c.2.2) a d))
      fun a d => instDecidableEqBool (h a d) true)

/-- No cycle of `R` through a liveness event of the graph of `c`, decided. -/
def noCycH (c : Lists) : Bool :=
  @decide ((gOf c).NoLiveCycle lvH) ((gOf c).decNoLiveCycle lvH
    fun a d => decidable_of_iff _ (coOf_iff (thr := c.1) (rfL := c.2.1) (coL := c.2.2) a d))

/-- Consistency under coherence-only with the C++20 release sequence (`Coh.cat20`: every axiom of
`RC11.cohAxs rs20`, each closure checked, values along `rf`, no read without a source). -/
def cohOk (c : Lists) : Bool :=
  okB (gOf c) (gOf c) (coOf c.2.2) (gOf c).events (Coh.cat20 : Cat Md Nat Nat Empty) &&
    consB (gOf c) (gOf c) (coOf c.2.2) (gOf c).events .forbidden (Coh.cat20 : Cat Md Nat Nat Empty)

/-- RC11's no-thin-air axiom, `acyclic (po ∪ rf)`. -/
def porfAcyclic (c : Lists) : Bool :=
  holdsB (gOf c) (gOf c) (coOf c.2.2) (gOf c).events (.acyclic (RE.union RE.po RE.rf))

/-- No two accesses of one location, one a write and not both atomic, unordered by `h`. -/
def raceFree (c : Lists) (h : Eid → Eid → Bool) : Bool :=
  let G := gOf c
  G.events.all fun a => G.events.all fun d =>
    a == d || !(sameLocB G a d) || !(isWB G a || isWB G d) ||
      ((G.lab a).any (·.md ModeClass.atomic) && (G.lab d).any (·.md ModeClass.atomic)) ||
      h a d || h d a

/-- `hb rs20` of `hbLock`: program order; every event of `TC` before every event of `TB`, through
`store p,2 rel`, `rmw p` and `load p acq`; and every event of `TD` before every event of `TA`. -/
def hbW (a d : Eid) : Bool :=
  (a.tid == d.tid && a.idx < d.idx) || (a.tid == 2 && d.tid == 1) || (a.tid == 3 && d.tid == 0)

/-- Program order: `hb rs20` of a cut with neither release sequence read. -/
def hbS (a d : Eid) : Bool := a.tid == d.tid && a.idx < d.idx

#guard wfB hbLock.1 hbLock.2.1 hbLock.2.2 && cohOk hbLock && !porfAcyclic hbLock
#guard hbClosed hbLock && hbIs hbLock hbW && raceFree hbLock hbW
#guard !noCycH hbLock
#guard okH hbLock hbW

/-- The cut: `TA` through `store p,1`, `TB` whole, `TC` through `pop E`, nothing of `TD`. -/
def κd : List Nat := [2, 4, 3, 0]

#guard wfB (cutL false κd).1 (cutL false κd).2.1 (cutL false κd).2.2 && hbClosed (cutL false κd)
#guard hbIs (cutL false κd) hbS && hbIs (cutL true κd) hbS
#guard !okH (cutL false κd) hbS
#guard okH (cutL true κd) hbS

/-- `C2min` (`Liveness.c2T`) with C11's modes: every access relaxed, the pops plain. It is
consistent, not acyclic in `po ∪ rf`, race free, and its `hb rs20` is program order, the
happens-before its tests above use. -/
def c2 : Lists :=
  ([[mrk 0, st 2000 1, ld 2001 1, pop 0, mrk 2, st 2000 2],
    [ld 2000 1, ld 2000 2, mrk 1, pop 1, st 2001 1]],
   [(⟨0, 2⟩, ⟨1, 4⟩), (⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 5⟩)],
   [(⟨0, 1⟩, ⟨0, 5⟩)])

#guard wfB c2.1 c2.2.1 c2.2.2 && cohOk c2 && !porfAcyclic c2
#guard hbClosed c2 && hbIs c2 hbS && raceFree c2 hbS

end FVM.Tests.Memory.Binding.LivenessHb
