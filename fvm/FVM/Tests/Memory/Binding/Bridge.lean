import FVM.Libraries.Memory.Binding.Bridge
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Tests.Memory.Binding.Whole

/-!
# Tests of `FVM.Libraries.Memory.Binding.Bridge`: the bridge on the toy bound to SC

* **The bridge applies** to `logW` (`FVM.Tests.Memory.Binding.Whole`'s `logR`: consistent as a
  whole, not in order): its labelled entries about a common thread are in program order
  (`commonPo_logW`), it has no unlabelled entry, so it has a common-thread re-ordering consistent in
  order (`logW_reordered`).
* **The gap** (`logF`): its two failed joins of `[2]` for the same reason are about `[2]` and
  unordered by the graph, so `CommonPo` fails (`not_commonPo_logF`), which is where the bridge
  stops for logs with two failed joins of one thread for one reason.
* **Whole steps** (`msP_reordered`): a step of two accesses re-ordered whole by the bridge over
  whole steps; a run whose two steps each read the other's write (`msSB`) is consistent as a whole,
  its blocks form a `po ∪ rf` cycle, and none of its whole-step re-orderings is consistent in order
  (`no_block_reordering_SB`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.BridgeTests

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang

/-- `FVM.Tests.Memory.Binding.Whole`'s `logR`: `[0]` reads `2` from the main thread's later write.
-/
abbrev logW : Lg := Whole.logR

/-- The toy's model threads are the pool's. -/
theorem thr_inj : Function.Injective B.thr := fun _ _ h => Tid.enc_inj h

theorem wcons_logW : B.WCons logW := cg_of_cgB (by decide +kernel)

/-- `logW`'s entries are all labelled. -/
theorem unlabOwn_logW : B.UnlabOwn logW := by
  intro x hx hl
  simp only [logW, Whole.logR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact absurd hl (by decide)

/-- **`logW`'s labelled entries about a common thread are in program order**: the spawn of `[0]`
before `[0]`'s read (thread creation) and before the main thread's write (its thread). -/
theorem commonPo_logW : B.CommonPo logW := by
  refine Binding.commonPoN_of_index fun i j d e hij hd he hdep _ _ => ?_
  rcases j with _ | _ | _ | j
  · omega
  · rcases i with _ | i
    · simp only [logW, Whole.logR, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hd he
      subst hd he
      exact .single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨by decide +kernel, by decide +kernel⟩)))
    · omega
  · rcases i with _ | _ | i
    · simp only [logW, Whole.logR, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hd he
      subst hd he
      exact .single (Graph.poStep_iff_union.mpr (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩))
    · simp only [logW, Whole.logR, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hd he
      subst hd he
      exact absurd hdep (by decide)
    · omega
  · simp [logW, Whole.logR] at he

/-- **The bridge on `logW`**: a common-thread re-ordering of it is consistent in order (it is not,
in its own order). -/
theorem logW_reordered : ∃ L', SameCommon logW L' ∧ B.Cons L' :=
  Binding.prefixReachable_whole (SC.truncExact_init _) (Cat.readsEvents_init _ _ _) thr_inj
    unlabOwn_logW commonPo_logW wcons_logW

/-! ## The gap -/

/-- `[0]` reads `x = 1` from `[1]`'s write, then joins `[2]`, never created; `[1]` joins `[2]`,
then writes (`FVM.Tests.Memory.Binding.Whole`). -/
def logF : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([0], .mem (.read 0 1 (.plain, some 1))),
    ([0], .badJoin [2] .absent), ([1], .badJoin [2] .absent),
    ([1], .mem (.write 0 1 (.plain, some 1)))]

/-- **The two failed joins of `[2]` are not ordered by the graph**: `[0]`'s, its thread's last
event, has no program-order successor. -/
theorem not_commonPo_logF : ¬ B.CommonPo logF := by
  intro h
  have hpo := h [([], .spawn [0]), ([], .spawn [1]), ([0], .mem (.read 0 1 (.plain, some 1)))]
    ([0], .badJoin [2] .absent) [] ([1], .badJoin [2] .absent)
    [([1], .mem (.write 0 1 (.plain, some 1)))] rfl (by decide) (by decide) (by decide)
  -- the events: `[0]`'s failed join is `⟨1, 1⟩`, the last of thread `1`
  have he : B.evAfter [([], .spawn [0]), ([], .spawn [1]),
      ([0], .mem (.read 0 1 (.plain, some 1)))] ([0], .badJoin [2] .absent) = ⟨1, 1⟩ := by
    decide +kernel
  rw [he] at hpo
  obtain ⟨c, hc⟩ := transGen_head hpo
  change (B.graph logF).poStep ⟨1, 1⟩ c at hc
  have hl : (B.graph logF).lab ⟨1, 1⟩ = some (.early (Tid.enc [2])) := by decide +kernel
  have hlen : (B.graph logF).len 1 = 2 := by decide +kernel
  have hnoJ : ∀ c ∈ (B.graph logF).events, (B.graph logF).lab c ≠ some (.join 1) := by
    decide +kernel
  have hnoS : ∀ c ∈ (B.graph logF).events, (B.graph logF).lab c ≠ some (.spawn (Tid.enc [2])) := by
    decide +kernel
  have hev : ∀ c l, (B.graph logF).lab c = some l → c ∈ (B.graph logF).events := fun c l hcl =>
    (Graph.mem_events c).mpr (Graph.mem_of_lab hcl)
  rcases Graph.poStep_iff_union.mp hc with ⟨ht, hi, hm⟩ | ⟨hs, -⟩ | ⟨hj, -⟩ | ⟨u, hs, -⟩ |
    (⟨u, he', hs⟩ | ⟨u, hj, -⟩) |
    ⟨β, n, ⟨ha, -⟩ | ⟨ha, -⟩⟩
  · have := (Graph.mem_iff c).mp hm
    change 1 < c.idx at hi
    rw [← ht] at this
    change c.idx < (B.graph logF).len 1 at this
    omega
  · rw [hl] at hs; cases hs
  · exact hnoJ c (hev _ _ hj) hj
  · rw [hl] at hs; cases hs
  · rw [hl] at he'
    cases he'
    exact hnoS c (hev _ _ hs) hs
  · rw [hl] at hj; cases hj
  · rw [hl] at ha; cases ha
  · rw [hl] at ha; cases ha

/-! ## Whole steps

Toy logs read as blocks, a step's accesses together. `msP`: thread `[0]`'s step reads `x = 2` from
the main thread's later write and writes `y`, two accesses in one block; the bridge over whole
steps (`prefixReachable_wholeB`) re-orders it consistent in order, the block kept whole. Its steps
read before they write (`readsFirst_msP`), so its blocks are acyclic by the shape of its steps
(`blockAcyclic_msP_readsFirst`). `msSB`: two steps `[write x; read y]` and `[write y; read x]`,
each reading the other's write: consistent as a whole, but its blocks have a `po ∪ rf` cycle
(`not_blockAcyclic_SB`), its steps write before they read (`not_readsFirst_SB`), and none of its
whole-block re-orderings is consistent in order (`no_block_reordering_SB`); only one that splits
the steps is.

**The shape on labels** (`Lab.ReadsFirst`): reads, then writes, at most one read-modify-write
between them; a creation, which a join attempted before it enters, and a join, which leaves to a
join attempted after it, count as both. -/

/-- A copy: read, then write. -/
example : Lab.ReadsFirst [(.rd .plain 0 1 : Lab Mode Nat Nat Empty), .wr .plain 1 1] := by decide

/-- Reads, a read-modify-write, writes. -/
example : Lab.ReadsFirst [(.rd .plain 0 1 : Lab Mode Nat Nat Empty), .upd .atomic 1 0 1,
    .wr .plain 2 1] := by decide

/-- The store-buffering step: write, then read. -/
example : ¬ Lab.ReadsFirst [(.wr .plain 0 1 : Lab Mode Nat Nat Empty), .rd .plain 1 0] := by decide

/-- Two read-modify-writes in one step. -/
example : ¬ Lab.ReadsFirst [(.upd .atomic 0 0 1 : Lab Mode Nat Nat Empty), .upd .atomic 1 0 1] := by
  decide

/-- A write, then a creation: a join of the created thread attempted before the creation, which
read the write, would close a cycle of steps. -/
example : ¬ Lab.ReadsFirst [(.wr .plain 0 1 : Lab Mode Nat Nat Empty), .spawn 2] := by decide

/-- The graph's immediate program order between two events, decided on their labels. -/
def poB (G : Graph Mode Nat Nat Empty) (a c : Eid) : Bool :=
  match G.lab a, G.lab c with
  | some la, some lc => RE.poStepB a la c lc
  | _, _ => false

/-- The graph's immediate `po ∪ rf` edges, decided. -/
def porfB (G : Graph Mode Nat Nat Empty) (a c : Eid) : Bool :=
  match G.lab a, G.lab c with
  | some la, some lc => RE.poStepB a la c lc || decide (G.rf c = some a)
  | _, _ => false

theorem po_of_poB {G : Graph Mode Nat Nat Empty} {a c : Eid} (h : poB G a c = true) :
    G.po a c := by
  unfold poB at h
  split at h
  · rename_i la lc ha hc
    have : RE.den G RE.poStep a c := ⟨la, lc, ha, hc, h⟩
    rw [RE.den_poStep] at this
    exact .single this
  · cases h

theorem porfB_of {G : Graph Mode Nat Nat Empty} (hW : G.Wf) {a c : Eid} (h : G.porfStep a c) :
    porfB G a c = true := by
  rcases h with h | h
  · rw [← RE.den_poStep] at h
    obtain ⟨la, lc, ha, hc, h⟩ := h
    simp [porfB, ha, hc, h]
  · have hm := Graph.mem_of_rf hW h
    unfold porfB
    cases hla : G.lab a with
    | none => simp [Graph.mem, hla] at hm
    | some la =>
      cases hlc : G.lab c with
      | none => simp [Graph.mem, hlc] at hm
      | some lc =>
        change G.rf c = some a at h
        simp [h]

/-- `CommonPo` with one program-order step per pair, decided. -/
def commonPoB (L : Lg) : Bool :=
  (List.range L.length).all fun j => (List.range j).all fun i =>
    match L[i]?, L[j]? with
    | some d, some e => !(dep d e) || !(B.lab d).isSome || !(B.lab e).isSome ||
        poB (B.graph L) (B.evAfter (L.take i) d) (B.evAfter (L.take j) e)
    | _, _ => true

theorem commonPo_of_commonPoB {L : Lg} (h : commonPoB L = true) : B.CommonPo L := by
  refine Binding.commonPoN_of_index fun i j d e hij hd he hdep hld hle => ?_
  have hj : j < L.length := Nat.lt_of_not_le fun hc => by
    rw [List.getElem?_eq_none hc] at he; cases he
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hij)
  simp only [hd, he, hdep, hld, hle, Bool.not_true, Bool.false_or] at h2
  exact po_of_poB h2

/-- The event of entry `j` of block `k`, and whether it is labelled. -/
def entEv (ms : List (Tid × Lg)) (k j : Nat) : Option (Eid × Bool) :=
  match ms[k]? with
  | some β => (β.2[j]?).map fun d => (B.evAfter (logOf (ms.take k) ++ β.2.take j) d, (B.lab d).isSome)
  | none => none

/-- `BlockStep` for blocks of at most three entries, decided. -/
def blockStepB (ms : List (Tid × Lg)) (k₁ k₂ : Nat) : Bool :=
  k₁ != k₂ && (List.range 3).any fun j₁ => (List.range 3).any fun j₂ =>
    match entEv ms k₁ j₁, entEv ms k₂ j₂ with
    | some (a, true), some (c, true) => porfB (B.graph (logOf ms)) a c
    | _, _ => false

theorem entEv_of {ms P Q : List (Tid × Lg)} {β : Tid × Lg} {A Bs : Lg} {x : Ev Empty (Access Nat Nat B.AMd)}
    (hms : ms = P ++ β :: Q) (hβ : β.2 = A ++ x :: Bs) :
    entEv ms P.length A.length = some (B.evAfter (logOf P ++ A) x, (B.lab x).isSome) := by
  subst hms
  simp [entEv, hβ]

theorem blockStep_lt {ms : List (Tid × Lg)} {n k₁ k₂ : Nat} (h : B.BlockStep ms n k₁ k₂) :
    k₁ < ms.length ∧ k₂ < ms.length := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, -, -, -, -, -, -, h₁, h₂, hk₁, hk₂, -⟩ := h
  have e₁ := congrArg List.length h₁
  have e₂ := congrArg List.length h₂
  simp only [List.length_append, List.length_cons] at e₁ e₂
  omega

theorem blockStepB_of {ms : List (Tid × Lg)} (hW : (B.graph (logOf ms)).Wf)
    (hlen : ∀ β ∈ ms, β.2.length ≤ 3) {k₁ k₂ : Nat}
    (h : B.BlockStep ms (numThr (B.mlog (logOf ms))) k₁ k₂) : blockStepB ms k₁ k₂ = true := by
  obtain ⟨P₁, β₁, Q₁, P₂, β₂, Q₂, A₁, d, B₁, A₂, e, B₂, h₁, h₂, hk₁, hk₂, hne, hd₁, he₂, hd, he,
    hp⟩ := h
  have hA₁ : A₁.length < 3 := by
    have := hlen β₁ (by rw [h₁]; simp)
    rw [hd₁] at this; simp at this; omega
  have hA₂ : A₂.length < 3 := by
    have := hlen β₂ (by rw [h₂]; simp)
    rw [he₂] at this; simp at this; omega
  simp only [blockStepB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.mem_range]
  refine ⟨hne, A₁.length, hA₁, A₂.length, hA₂, ?_⟩
  rw [← hk₁, ← hk₂, entEv_of h₁ hd₁, entEv_of h₂ he₂]
  simp only [hd, he]
  exact porfB_of hW hp

/-! ### A step of two accesses, re-ordered whole -/

/-- `[0]`'s step: read `x = 2` from key `1`, write `y = 1`. -/
def stepP : Lg := [([0], .mem (.read 0 2 (.plain, some 1))), ([0], .mem (.write 1 1 (.plain, some 1)))]

/-- The main thread spawns `[0]`; `[0]` takes its step; the main thread writes `x = 2`. -/
def msP : List (Tid × Lg) := [(.root, [([], .spawn [0])]), ([0], stepP), (.root, [([], .mem (.write 0 2 (.plain, some 1)))])]

/-- Its log. -/
abbrev logP : Lg := logOf msP

theorem wcons_logP : B.WCons logP := cg_of_cgB (by decide +kernel)

/-- Not consistent in its own order: the read names a later write. -/
theorem not_cons_logP : ¬ B.Cons logP := fun h =>
  not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc) (key := PoolEv.key B.wkey)
    (r := ⟨1, 0⟩) (by decide +kernel) (h 2).1

theorem unlabOwn_logP : B.UnlabOwn logP := by
  intro x hx hl
  simp only [logP, msP, stepP, logOf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact absurd hl (by decide)

theorem commonPo_logP : B.CommonPo logP := commonPo_of_commonPoB (by decide +kernel)

/-- **The blocks of `msP` are acyclic**: ranked spawn, write, step. -/
theorem blockAcyclic_msP : B.BlockAcyclic msP (numThr (B.mlog logP)) := by
  refine Binding.blockAcyclic_of_rank (fun k => [0, 2, 1].getD k 0) fun k₁ k₂ h => ?_
  have hb := blockStepB_of wcons_logP.1 (by decide) h
  have hk := blockStep_lt h
  have key : ∀ k₁ < 3, ∀ k₂ < 3, blockStepB msP k₁ k₂ = true →
      [0, 2, 1].getD k₁ 0 < [0, 2, 1].getD k₂ 0 := by decide +kernel
  exact key k₁ hk.1 k₂ hk.2 hb

/-- **`msP`'s steps read before they write** (`Binding.ReadsFirst`): `[0]`'s step reads `x`, then
writes `y`; the other two steps have one event each. -/
theorem readsFirst_msP : B.ReadsFirst msP := by unfold Binding.ReadsFirst; decide

/-- **The blocks of `msP` are acyclic from the shape of its steps**, with no ranking
(`Binding.blockAcyclic_of_readsFirst`). -/
theorem blockAcyclic_msP_readsFirst : B.BlockAcyclic msP (numThr (B.mlog logP)) :=
  Binding.blockAcyclic_of_readsFirst (SC.truncExact_init _) (by unfold Tagged; decide)
    readsFirst_msP (fun _ hq => lt_nthr hq) wcons_logP.1 wcons_logP.2

/-- **The bridge over whole steps on `msP`**: a re-ordering of its blocks, `[0]`'s two accesses
kept together, is consistent in order. -/
theorem msP_reordered : ∃ ms', SameBlocks msP ms' ∧ B.Cons (logOf ms') :=
  Binding.prefixReachable_wholeB (SC.truncExact_init _) (Cat.readsEvents_init _ _ _) thr_inj
    (by unfold Tagged; decide) unlabOwn_logP commonPo_logP blockAcyclic_msP wcons_logP

/-! ### Two steps that each read the other's write -/

/-- The spawn of `[0]`. -/
def S0 : Tid × Lg := (.root, [([], .spawn [0])])
/-- The spawn of `[1]`. -/
def S1 : Tid × Lg := (.root, [([], .spawn [1])])
/-- `[0]`'s step: write `x`, then read `y`. -/
def B0 : Tid × Lg := ([0], [([0], .mem (.write 0 1 (.plain, some 1))), ([0], .mem (.read 1 1 (.plain, some 1)))])
/-- `[1]`'s step: write `y`, then read `x`. -/
def B1 : Tid × Lg := ([1], [([1], .mem (.write 1 1 (.plain, some 1))), ([1], .mem (.read 0 1 (.plain, some 1)))])

/-- The run: both spawns, `[0]`'s step, `[1]`'s step. -/
def msSB : List (Tid × Lg) := [S0, S1, B0, B1]

/-- **Consistent as a whole** under SC: the four accesses interleave. -/
theorem wcons_SB : B.WCons (logOf msSB) := cg_of_cgB (by decide +kernel)

/-- **The two steps form a `po ∪ rf` cycle of blocks**: each has a write the other reads. -/
theorem not_blockAcyclic_SB : ¬ B.BlockAcyclic msSB (numThr (B.mlog (logOf msSB))) := by
  intro h
  have e1 : B.BlockStep msSB (numThr (B.mlog (logOf msSB))) 2 3 :=
    ⟨[S0, S1], B0, [B1], [S0, S1, B0], B1, [], [], _, _, [_], _, [], rfl, rfl, rfl, rfl, by decide,
      rfl, rfl, by decide, by decide, .inr (by decide +kernel)⟩
  have e2 : B.BlockStep msSB (numThr (B.mlog (logOf msSB))) 3 2 :=
    ⟨[S0, S1, B0], B1, [], [S0, S1], B0, [B1], [], _, _, [_], _, [], rfl, rfl, rfl, rfl, by decide,
      rfl, rfl, by decide, by decide, .inr (by decide +kernel)⟩
  exact h 2 (.tail (.single e1) e2)

/-- **The steps of `msSB` write before they read**: `Binding.ReadsFirst` fails of them, as it must,
since their blocks have a `po ∪ rf` cycle (`not_blockAcyclic_SB`). -/
theorem not_readsFirst_SB : ¬ B.ReadsFirst msSB := by unfold Binding.ReadsFirst; decide

/-- The orders of the four blocks that keep each thread's order: the run's own. -/
def o1 : List (Tid × Lg) := [S0, S1, B0, B1]
/-- `[1]`'s step first. -/
def o2 : List (Tid × Lg) := [S0, S1, B1, B0]
/-- `[0]`'s step before the spawn of `[1]`. -/
def o3 : List (Tid × Lg) := [S0, B0, S1, B1]

/-- **They are all the whole-block re-orderings** of the run. -/
theorem sameBlocks_SB {ms' : List (Tid × Lg)} (h : SameBlocks msSB ms') :
    ms' = o1 ∨ ms' = o2 ∨ ms' = o3 := by
  have hp := SameProj.perm Prod.fst blockAbout_self h
  have hmem : ∀ x ∈ ms', x ∈ msSB := fun x hx => hp.mem_iff.mpr hx
  have key : (msSB.flatMap fun a => msSB.flatMap fun b => msSB.flatMap fun c =>
      msSB.map fun d => [a, b, c, d]).all (fun l => !([Tid.root, [0], [1]].all fun t =>
        msSB.filter (blockAbout t) == l.filter (blockAbout t)) || l == o1 || l == o2 || l == o3) =
      true := by decide +kernel
  match ms', hp.length_eq, hmem, h with
  | [a, b, c, d], _, hmem, h =>
    have hl := List.all_eq_true.mp key [a, b, c, d] (List.mem_flatMap.mpr ⟨a, hmem a (by simp),
      List.mem_flatMap.mpr ⟨b, hmem b (by simp), List.mem_flatMap.mpr ⟨c, hmem c (by simp),
        List.mem_map.mpr ⟨d, hmem d (by simp), rfl⟩⟩⟩⟩)
    have h3 : ([Tid.root, [0], [1]].all fun t =>
        msSB.filter (blockAbout t) == [a, b, c, d].filter (blockAbout t)) = true := by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h .root, h [0], h [1]⟩
    simp only [h3, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hl
    rcases hl with (hl | hl) | hl
    · exact .inl hl
    · exact .inr (.inl hl)
    · exact .inr (.inr hl)

/-- **No whole-block re-ordering of the run is consistent in order**: whichever step comes first
reads a write that comes after it. -/
theorem no_block_reordering_SB : ¬ ∃ ms', SameBlocks msSB ms' ∧ B.Cons (logOf ms') := by
  rintro ⟨ms', hs, hc⟩
  rcases sameBlocks_SB hs with rfl | rfl | rfl
  · exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
      (key := PoolEv.key B.wkey) (r := ⟨1, 1⟩) (by decide +kernel) (hc 4).1
  · exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
      (key := PoolEv.key B.wkey) (r := ⟨2, 1⟩) (by decide +kernel) (hc 4).1
  · exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
      (key := PoolEv.key B.wkey) (r := ⟨1, 1⟩) (by decide +kernel) (hc 3).1

/-- **A re-ordering that splits the steps is consistent in order**: both writes, then both reads.
It keeps the common-thread order, so the entry bridge's relation (`SameCommon`) reaches it, which
no run of steps emits. -/
example : ∃ L', SameCommon (logOf msSB) L' ∧ B.Cons L' :=
  ⟨[([], .spawn [0]), ([], .spawn [1]), ([0], .mem (.write 0 1 (.plain, some 1))),
    ([1], .mem (.write 1 1 (.plain, some 1))), ([0], .mem (.read 1 1 (.plain, some 1))),
    ([1], .mem (.read 0 1 (.plain, some 1)))], SameCommon.of_threads (by decide),
    cons_of_consB (by decide +kernel)⟩

end FVM.Tests.Memory.Binding.BridgeTests
