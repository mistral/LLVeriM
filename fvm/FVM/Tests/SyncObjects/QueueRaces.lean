import FVM.Libraries.SyncObjects.QueueRaces
import FVM.Libraries.Memory.WeakModels.C11Ord
import FVM.Libraries.Memory.Binding.Bytes.Lab

/-!
# Tests of `FVM.Libraries.SyncObjects.QueueRaces`

Runs of the clock pass (`Memory.Races`) around the wait queue's events, over C11's orderings (plain
at `none`) and one-cell locations, written out as the events that a queue makes: with
`QueueParams.sync`, each queue event a sequentially consistent update of its key's ghost word;
without, none. Each with what the pass orders or the races it finds:

* **the chain** (`ghost_chain`): three threads' updates of a ghost word are ordered in run order, a
  run that is a ghost word's (`chain3_ghost`); a relaxed update in the middle, or a plain write of
  the word, breaks the chain, which is why `GhostAcc` asks for updates that acquire and release;
  an update that only acquires, or only releases, breaks it on one side; and what happens before
  a queue event happens before every later one (`hb_ghost_chain`);
* **message passing through the queue**: a write before a notify and a read after the woken
  thread's resumption do not race when the queue synchronises, and race when it does not;
* **a wait that finds another value**: with `QueueParams.syncOnMismatch` (WebAssembly), its read
  sits between two ghost updates, which order its thread's later read after a write made before an
  earlier notify; without, it makes none, and the two race;
* **the queue's own order** (`hbPairs_chainAccs`): the races of these runs are those of the
  reference (`chainAccs`), in which the queue events of a key are chained through a clock of the
  key, an instance of the theorem on the message-passing run (`mp_ghost`), whose records are the
  reference's, clocks included (`hbAccs_filter_offGhost`); a plain write of the ghost word makes
  the two differ, which is why `GhostWord` asks that only the queue events touch it;
* **each hypothesis needed**: an overlap with the ghost word read one way only (`GhostWords`'s
  `ov_comm`), a read of the ghost word marked as reading nothing (`GhostWord`'s `src`), and a
  ghost word that does not synchronise with itself (`GhostWord`'s `same`) each make the pass and
  the reference differ;
* **byte extents**: over the bindings' byte locations (`FVM.Memory.Binding.AccLoc`), overlap is
  symmetric (`AccLoc.overlaps_comm`), as `GhostWords` asks, and the message-passing run written at
  byte extents is an instance of the theorem (`mpBytes_ghost`).
-/

open FVM.Memory.Races FVM.Concurrency FVM.SyncObjects.QueueRaces
open FVM.Memory.WeakModels (C11Ord)

namespace FVM.Tests.SyncObjects.QueueRaces

/-- A label over C11's orderings, plain at `none`, at cell locations, with cell values. -/
abbrev L := Lab (Option C11Ord) Nat Nat Unit

/-- An event of the run. -/
abbrev E := Ev Unit L

/-- Cells: the payload `data`, the waited-on `word`, and the word's ghost word `ghost`. -/
def data : Nat := 0
def word : Nat := 1
def ghost : Nat := 1001

/-- The threads: `main` and three children. -/
def t0 : Tid := Tid.root
def t1 : Tid := t0.child 0
def t2 : Tid := t0.child 1
def t3 : Tid := t0.child 2

/-- One cell per location. -/
def cfg : HbCfg Nat := { ov := (· == ·), same := (· == ·) }

/-- No read is marked as reading nothing. -/
def noSrc : Nat → Nat → Bool := fun _ _ => false

/-- The accesses of a run with their clocks. -/
def accs (evs : List E) : List (HbRec (Option C11Ord) Nat Nat Unit) := hbAccs cfg noSrc evs

/-- The racing pairs of a run, as (thread, cell) of each access. -/
def races (evs : List E) : List ((Tid × Nat) × (Tid × Nat)) :=
  (hbPairs cfg (accs evs)).map fun (a, b) =>
    ((a.tid, (a.lab.loc?).getD 0), (b.tid, (b.lab.loc?).getD 0))

/-- The access at position `i` happens before the one at position `j`. -/
def hbAt (evs : List E) (i j : Nat) : Bool :=
  match (accs evs).find? (·.pos == i), (accs evs).find? (·.pos == j) with
  | some a, some b => a.hb b
  | _, _ => false

/-- A queue event of thread `t`: an update of the ghost word adding `0`, at ordering `m`. -/
def gu (t : Tid) (m : Option C11Ord := some .seqCst) : E := (t, .mem (.upd m ghost 0 0))

/-- `main` spawns the three children. -/
def spawns : List E := [(t0, .spawn t1), (t0, .spawn t2), (t0, .spawn t3)]

/-! ## The chain -/

/-- Three queue events of one key, by `t1`, `t2` and `t3`, the middle one at ordering `m`; the
spawns make no access, so the updates are at positions `0`, `1`, `2`. -/
def chain3 (m : Option C11Ord) : List E := spawns ++ [gu t1, gu t2 m, gu t3]

-- Sequentially consistent updates are ordered in run order, each pair.
#guard hbAt (chain3 (some .seqCst)) 0 1 && hbAt (chain3 (some .seqCst)) 1 2 &&
  hbAt (chain3 (some .seqCst)) 0 2
-- Never against run order.
#guard !hbAt (chain3 (some .seqCst)) 1 0 && !hbAt (chain3 (some .seqCst)) 2 1

/-- With sequentially consistent updates, the run is the ghost word's. -/
theorem chain3_ghost : GhostWord cfg noSrc ghost (chain3 (some .seqCst)) where
  ov := rfl
  same := rfl
  src := fun _ => rfl
  acc := by
    intro t l h x _ _
    simp only [chain3, spawns, gu, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, Prod.mk.injEq, reduceCtorEq, and_false, false_or, or_false,
      PoolEv.mem.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-- The theorem on that run: every two updates of the ghost word are ordered in run order. -/
example : ∀ a ∈ accs (chain3 (some .seqCst)), ∀ b ∈ accs (chain3 (some .seqCst)),
    a.lab.loc? = some ghost → b.lab.loc? = some ghost → a.pos < b.pos → a.hb b = true :=
  fun _ ha _ hb hla hlb hlt => (ghost_chain chain3_ghost ha hb hla hlb hlt).2

-- A relaxed update in the middle neither acquires nor releases: the first update does not happen
-- before it, nor it before the third (which still sees the first, through the release sequence).
#guard !hbAt (chain3 (some .relaxed)) 0 1 && !hbAt (chain3 (some .relaxed)) 1 2 &&
  hbAt (chain3 (some .relaxed)) 0 2

/-- A plain write of the ghost word between two queue events: a program access that touches it. -/
def chainW : List E := spawns ++ [gu t1, (t2, .mem (.wr none ghost 0)), gu t3]

-- The third update reads the plain write, which releases nothing: the chain is broken.
#guard !hbAt chainW 0 2

/-! ## Message passing through the queue -/

/-- `t2` waits on `word` expecting `0` and enters the queue (its read between two queue events when
`sync`); `t1` writes `data`, then notifies (a queue event); `t2`, woken, resumes (a queue event)
and reads `data`. -/
def mpQueue (sync : Bool) : List E :=
  let q (t : Tid) : List E := if sync then [gu t] else []
  spawns ++ q t2 ++ [(t2, .mem (.rd (some .seqCst) word 0))] ++ q t2 ++
    [(t1, .mem (.wr none data 7))] ++ q t1 ++ q t2 ++ [(t2, .mem (.rd none data 7))]

-- With `sync` (WebAssembly), the notify orders the write before the woken thread's read.
#guard races (mpQueue true) == []
-- Without (the futex, C++20), the queue orders nothing: the payload races.
#guard races (mpQueue false) == [((t1, data), (t2, data))]

/-! ## A wait that finds another value -/

/-- `t1` writes `data` and notifies (a queue event); `t2`'s wait, expecting `0`, reads `5` and
returns, then `t2` reads `data`. With `mis` (`QueueParams.syncOnMismatch`), the wait's read sits
between two ghost updates, as an enqueueing wait's does. -/
def neWait (mis : Bool) : List E :=
  let q : List E := if mis then [gu t2] else []
  spawns ++ [(t1, .mem (.wr none data 7)), gu t1] ++ q ++
    [(t2, .mem (.rd (some .seqCst) word 5))] ++ q ++ [(t2, .mem (.rd none data 7))]

-- WebAssembly (`syncOnMismatch`): the wait's ghost updates order the notify, and with it the write,
-- before the read: no race, as `Atomics.wait` orders it (ECMA-262, §25.4.3.14 DoWait).
#guard races (neWait true) == []
-- Without `syncOnMismatch`: no queue event, no edge, the race is found.
#guard races (neWait false) == [((t1, data), (t2, data))]

/-! ## The queue's own order -/

/-- The ghost words of these runs: `ghost` alone. -/
def gw : Nat → Bool := (· == ghost)

/-- The racing pairs under the queue's own order (`chainAccs`), as (thread, cell) of each access. -/
def chainRaces (evs : List E) : List ((Tid × Nat) × (Tid × Nat)) :=
  (hbPairs cfg (chainAccs gw cfg noSrc evs)).map fun (a, b) =>
    ((a.tid, (a.lab.loc?).getD 0), (b.tid, (b.lab.loc?).getD 0))

-- The runs above: the same races as under the queue's own order.
#guard races (mpQueue true) == chainRaces (mpQueue true)
#guard races (neWait false) == chainRaces (neWait false)
#guard races (neWait true) == chainRaces (neWait true)
#guard chainRaces (mpQueue true) == [] && chainRaces (neWait false) == [((t1, data), (t2, data))]

/-- With `sync`, the message-passing run's ghost word is `ghost` alone. -/
theorem mp_ghost : GhostWords cfg noSrc gw (mpQueue true) where
  word g hg := by
    have hg' : g = ghost := by simpa [gw] using hg
    subst hg'
    refine ⟨rfl, rfl, fun _ => rfl, ?_⟩
    intro t l h x hx hov
    simp only [mpQueue, spawns, gu, ite_true, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, Prod.mk.injEq, reduceCtorEq, and_false, false_or, or_false,
      PoolEv.mem.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      first
        | exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        | (simp only [Lab.loc?, Option.some.injEq] at hx
           subst hx
           exact absurd hov (by decide))
  ov_comm g _ x := by
    show (x == g) = (g == x)
    by_cases h : x = g
    · subst h
      rfl
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- The theorem on that run: its races are those of the queue's own order. -/
example : races (mpQueue true) = chainRaces (mpQueue true) := by
  simp only [races, chainRaces, accs, hbPairs_chainAccs mp_ghost]

/-- Message passing in which a thread writes the ghost word between two queue events: `t1` writes
`data` and makes a queue event, `t2` writes the ghost word with a plain write, `t3` makes a queue
event and reads `data`. -/
def ghostTouched : List E :=
  spawns ++ [(t1, .mem (.wr none data 7)), gu t1, (t2, .mem (.wr none ghost 0)), gu t3,
    (t3, .mem (.rd none data 7))]

-- The pass sees `t3`'s update read the plain write, which releases nothing: the payload races (and
-- the plain write races with both updates). The reference takes the plain write for a queue event,
-- which chains `t1` before `t3`: no race.
#guard (races ghostTouched).contains ((t1, data), (t3, data)) && chainRaces ghostTouched == []

/-! ## Byte extents -/

open FVM.Memory.Binding (AccLoc)

/-- The pass over byte extents, as the bindings place accesses (`AccLoc`): two locations overlap
when they share a byte (`AccLoc.overlaps`), and synchronise when they are the same bytes. -/
def bytesCfg : HbCfg (AccLoc Nat) := { ov := AccLoc.overlaps, same := (· == ·) }

/-- **Overlap of byte extents is symmetric** (`AccLoc.overlaps_comm`), as `GhostWords` asks. -/
theorem bytesCfg_ov_comm (x y : AccLoc Nat) : bytesCfg.ov x y = bytesCfg.ov y x :=
  AccLoc.overlaps_comm x y

-- Half of a word overlaps the word, and the word overlaps it.
#guard bytesCfg.ov { blk := 0, off := 2, size := 2 } { blk := 0, off := 0, size := 4 } &&
  bytesCfg.ov { blk := 0, off := 0, size := 4 } { blk := 0, off := 2, size := 2 }
-- Two adjacent words overlap in neither order.
#guard !bytesCfg.ov { blk := 0, off := 0, size := 4 } { blk := 0, off := 4, size := 4 } &&
  !bytesCfg.ov { blk := 0, off := 4, size := 4 } { blk := 0, off := 0, size := 4 }

/-- No read at byte extents is marked as reading nothing. -/
def noSrcB : Nat → AccLoc Nat → Bool := fun _ _ => false

/-- A label at byte extents. -/
abbrev LB := Lab (Option C11Ord) (AccLoc Nat) Nat Unit

/-- An event of a run at byte extents. -/
abbrev EB := Ev Unit LB

/-- The payload, a word of block `0`. -/
def bData : AccLoc Nat := { blk := 0, off := 0, size := 4 }

/-- The waited-on word, next to it. -/
def bWord : AccLoc Nat := { blk := 0, off := 4, size := 4 }

/-- The waited-on word's ghost word, in block `1`, which no access of the program reaches. -/
def bGhost : AccLoc Nat := { blk := 1, off := 0, size := 4 }

/-- A queue event of thread `t`: an update of the ghost word adding `0`. -/
def gub (t : Tid) : EB := (t, .mem (.upd (some .seqCst) bGhost 0 0))

/-- Message passing through a queue that synchronises, at byte extents (`mpQueue true`). -/
def mpBytes : List EB :=
  [(t0, .spawn t1), (t0, .spawn t2), gub t2, (t2, .mem (.rd (some .seqCst) bWord 0)), gub t2,
    (t1, .mem (.wr none bData 7)), gub t1, gub t2, (t2, .mem (.rd none bData 7))]

/-- The run's ghost word is `bGhost` alone, its overlap symmetric by `bytesCfg_ov_comm`. -/
theorem mpBytes_ghost : GhostWords bytesCfg noSrcB (· == bGhost) mpBytes where
  word g hg := by
    have hg' : g = bGhost := by simpa using hg
    subst hg'
    refine ⟨by decide, by decide, fun _ => rfl, ?_⟩
    intro t l h x hx hov
    simp only [mpBytes, gub, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, reduceCtorEq,
      and_false, false_or, or_false, PoolEv.mem.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      first
        | exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
        | (simp only [Lab.loc?, Option.some.injEq] at hx
           subst hx
           exact absurd hov (by decide))
  ov_comm g _ x := bytesCfg_ov_comm x g

/-- The theorem at byte extents: the run's races are those of the queue's own order. -/
example : hbPairs bytesCfg (hbAccs bytesCfg noSrcB mpBytes) =
    hbPairs bytesCfg (chainAccs (· == bGhost) bytesCfg noSrcB mpBytes) :=
  hbPairs_chainAccs mpBytes_ghost

-- Both find no race: the notify orders the payload's write before the woken thread's read.
#guard (hbPairs bytesCfg (hbAccs bytesCfg noSrcB mpBytes)).isEmpty &&
  (hbPairs bytesCfg (chainAccs (· == bGhost) bytesCfg noSrcB mpBytes)).isEmpty

/-! ## The chain, one side at a time, and the order carried forward -/

-- An update that only acquires takes the earlier update's clock, but releases nothing to the
-- later one; one that only releases passes its clock on, but takes nothing from the earlier one.
#guard hbAt (chain3 (some .acquire)) 0 1 && !hbAt (chain3 (some .acquire)) 1 2
#guard !hbAt (chain3 (some .release)) 0 1 && hbAt (chain3 (some .release)) 1 2

/-- `hb_ghost_chain` on the message-passing run: what happens before a queue event happens before
every later one of its key. -/
example : ∀ x ∈ accs (mpQueue true), ∀ a ∈ accs (mpQueue true), ∀ b ∈ accs (mpQueue true),
    a.lab.loc? = some ghost → b.lab.loc? = some ghost → a.pos < b.pos → x.hb a = true →
    x.pos ≠ b.pos → x.hb b = true :=
  fun _ _ _ ha _ hb hla hlb hlt hx hxb =>
    hb_ghost_chain (mp_ghost.word ghost rfl) ha hb hla hlb hlt hx hxb

-- There: the write of `data` (position `3`) happens before the notify's update (`4`), so before
-- the woken thread's resumption (`5`).
#guard hbAt (mpQueue true) 3 4 && hbAt (mpQueue true) 3 5

/-- `hbAccs_filter_offGhost` on the message-passing run: the pass's records other than the ghost
updates are the reference's, clocks included. -/
example : (accs (mpQueue true)).filter (offGhost gw) = chainAccs gw cfg noSrc (mpQueue true) :=
  hbAccs_filter_offGhost mp_ghost

/-- A record as numbers and lists: position, thread, clock, release clock and source. -/
def key (r : HbRec (Option C11Ord) Nat Nat Unit) :
    Nat × Tid × VClock Tid × VClock Tid × Option Nat :=
  (r.pos, r.tid, r.clock, r.rel, r.src)

-- There: seven records, three of them not ghost updates, those three the reference's.
#guard (accs (mpQueue true)).length == 7 &&
  ((accs (mpQueue true)).filter (offGhost gw)).map key ==
    (chainAccs gw cfg noSrc (mpQueue true)).map key

/-! ## Each hypothesis needed -/

/-- An overlap read one way only: the ghost word overlaps `data`, but `data` not the ghost word. -/
def cfgA : HbCfg Nat := { ov := fun x y => x == y || (x == ghost && y == data), same := (· == ·) }

/-- A queue event, then a read of `data` by another thread. -/
def asym : List E := spawns ++ [gu t1, (t2, .mem (.rd none data 0))]

/-- Under `cfgA`, `ghost` is a ghost word of `asym` (`GhostWord`); only `ov_comm` fails. -/
theorem asym_ghost : GhostWord cfgA noSrc ghost asym where
  ov := rfl
  same := rfl
  src := fun _ => rfl
  acc := by
    intro t l h x hx hov
    simp only [asym, spawns, gu, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, Prod.mk.injEq, reduceCtorEq, and_false, false_or, or_false,
      PoolEv.mem.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    · simp only [Lab.loc?, Option.some.injEq] at hx
      subst hx
      exact absurd hov (by decide)

-- The overlap is not symmetric at the ghost word; the pass has the read of `data` read the ghost
-- update, which races with it, while the reference has it read nothing and finds no race.
#guard !(cfgA.ov ghost data == cfgA.ov data ghost)
#guard (hbPairs cfgA (hbAccs cfgA noSrc asym)).length == 1 &&
  (hbPairs cfgA (chainAccs gw cfgA noSrc asym)).isEmpty
#guard ((hbAccs cfgA noSrc asym).filter (offGhost gw)).map (·.src) == [some 0] &&
  (chainAccs gw cfgA noSrc asym).map (·.src) == [none]

/-- Reads of the ghost word marked as reading nothing. -/
def noSrcG : Nat → Nat → Bool := fun _ x => x == ghost

-- The ghost updates then acquire nothing: the pass finds the payload's race, the reference none.
#guard (hbPairs cfg (hbAccs cfg noSrcG (mpQueue true))).length == 1 &&
  (hbPairs cfg (chainAccs gw cfg noSrcG (mpQueue true))).isEmpty

/-- A ghost word that is not its own exact location, so that its updates do not synchronise. -/
def cfgS : HbCfg Nat := { ov := (· == ·), same := fun x y => x == y && x != ghost }

-- The pass finds the payload's race (write at `3`, read at `6`), the reference none.
#guard ((hbPairs cfgS (hbAccs cfgS noSrc (mpQueue true))).map fun (a, b) => (a.pos, b.pos)).contains
    (3, 6) &&
  (hbPairs cfgS (chainAccs gw cfgS noSrc (mpQueue true))).isEmpty

end FVM.Tests.SyncObjects.QueueRaces
