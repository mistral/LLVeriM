import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.Tests.IR.Concurrency.Bind.Key

/-!
# No tearing among joint sources (`IR/Concurrency/Bind/{Req,Extend,Lawful,Poison}`)

The models without tearing among joint sources (`llvmSCModelNT'`: `Graph.NoTearJ` on byte
labels) forbid an atomic read whose bytes read from two atomic write accesses of its extent, and
nothing else: bytes read from an atomic write of another extent (apart) are not constrained, and an
access, reading or writing, is told by its group, its thread and its first event (`Lab.aacc`), so a
group a thread names twice is two accesses. All logs are of `i16` `seq_cst` accesses of `x2`
(`LLVM2Lean/Tests/IR/Concurrency/Bind/Key.lean`), judged in order.

* **A torn read** (`tornR`): `W`, `A`, `B` write `0`, `1`, `2` (keys `0`, `1`, `2`); `R` reads byte
  0 from `A` and byte 1 from `B`. SC on bytes accepts it (`tornR_cons`); without tearing among
  joint sources it is rejected (`tornR_tears`, `tornR_not`). Reading `B` at both bytes, the
  decoder's answer, is consistent (`wholeR_cons`).
* **A mixed-size read** (`mixedR`): `W` writes `x2`, `V` (another thread) writes byte 1 of it as
  an `i8`; `R` (a third thread) reads byte 0 from `W` and byte 1 from `V`. `V` and `R` race
  (LangRef `c46feed:4138-4146`, `undef`); the model without tearing among joint sources still
  accepts it (`mixedR_cons`), while no tearing among untorn sources (`Graph.NoTear`) does not
  (`mixedR_noTear_not`).
* **A group named twice** (`reuse`): one thread writes `1` (group `1`), reads it (group `5`),
  writes `2` (group `2`), reads it (group `5` again), as the sequential memory answers. The two
  reads are two accesses (their first events differ), so it is consistent without tearing among
  joint sources (`reuse_cons`) and keeps no tearing among untorn sources (`reuse_noTear`).
* **The decoder's nonemptiness, instantiated** (`llvmSCNT'_choose_nonempty`): after `W`, `A`, `B`,
  the read of `x2` by a new thread has an answer keeping the log `pre`-consistent; the bindings
  are lawful (`llvmSCNT'_lawful`, `llvmRC11NT'_lawful`, `llvmSCPoisonNT'_lawfulW`).
* **The index** (`llvmModel`, `llvmBind`): the named models and bindings are the index's, and their
  no-tearing models take the atomic modes as untorn (`ModeClass.atomic`, the default of `untorn`),
  so they judge exactly as before the choice was an argument; a fit index's binding is lawful on
  whole runs under the rule (`llvmBind_lawfulW`).
* **No tearing in coherence, decided** (`noTearCB`, `noTearCL` on a log's graph): sound and
  complete (`noTearC_of_noTearCB`, `not_noTearC_of_noTearCB`), used by the default's tests.
* **LLVM's default** (`llvmDefault`): the rule over coherence-only with `rs20`, every source joint
  and no tearing in coherence, with `LlvmUpdNoneOk` beside it, lawful on whole runs and its decoder
  nonempty; its RC11 variant (`llvmDefaultRC11`) the same over RC11, whose model is
  truncation-exact.
* **LLVM's instance of the byte binding** (`FVM/Libraries/Memory/Binding/Bytes/`, at `AccMode`,
  `BlockId`, `Byte` and poison): its initial values are `llvmInit` (content bytes poison, the
  liveness bytes live), its byte modes are apart exactly at mixed extents, its byte labels and
  memories pad with poison, and its models and bindings are, by `rfl`, the splits over `llvmInit`
  and the race rule reading `Byte.poison`.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (bSC graphL cons_of_consB scM x2 b8 wr ev wQ)
open FVM.Concurrency.Check (isWB isWB_iff sameLocB sameLocB_iff)
open FVM.Memory.Binding (coList)

/-- The SC binding without tearing among joint sources, with no observation. -/
abbrev bNT := llvmSCNT' (O := Empty) (fun _ : Event => none)

/-! ## Deciding no tearing among joint sources -/

theorem mem_events_of_aacc {G : Graph ByteMode ByteLoc Byte Empty} {r : Eid}
    {a : Nat × Nat × Int} (h : G.aacc ByteMode.group ByteMode.idx r = some a) : r ∈ G.events := by
  simp only [Graph.aacc, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, -⟩ := h
  exact (Graph.mem_events r).mpr (Graph.mem_of_lab hl)

/-- No tearing among joint sources, decided on a graph's events. -/
def noTearB (G : Graph ByteMode ByteLoc Byte Empty) : Bool :=
  G.events.all fun r => G.events.all fun r' =>
    match G.aacc ByteMode.group ByteMode.idx r, G.aacc ByteMode.group ByteMode.idx r',
      G.jsrc ByteMode.group ByteMode.idx r, G.jsrc ByteMode.group ByteMode.idx r' with
    | some a, some a', some h, some h' => !(a == a') || h == h'
    | _, _, _, _ => true

theorem noTearJ_of_noTearB {G : Graph ByteMode ByteLoc Byte Empty} (h : noTearB G = true) :
    G.NoTearJ ByteMode.group ByteMode.idx := by
  intro r r' a h₁ h₂ hr hr' hs hs'
  have := List.all_eq_true.mp (List.all_eq_true.mp h r (mem_events_of_aacc hr)) r'
    (mem_events_of_aacc hr')
  rw [hr, hr', hs, hs'] at this
  simpa using this

/-- No tearing among untorn sources (`Graph.NoTear`: every source of an untorn access, joint or
not), decided on a graph's events. -/
def noTearPB (G : Graph ByteMode ByteLoc Byte Empty) : Bool :=
  G.events.all fun r => G.events.all fun r' =>
    match G.aacc ByteMode.group ByteMode.idx r, G.aacc ByteMode.group ByteMode.idx r',
      G.srcAcc ByteMode.group ByteMode.idx r, G.srcAcc ByteMode.group ByteMode.idx r' with
    | some a, some a', some h, some h' => !(a == a') || h == h'
    | _, _, _, _ => true

/-- **The check of no tearing among untorn sources is sound.** -/
theorem noTear_of_noTearPB {G : Graph ByteMode ByteLoc Byte Empty} (h : noTearPB G = true) :
    G.NoTear ByteMode.group ByteMode.idx := by
  intro r r' a h₁ h₂ hr hr' hs hs'
  have := List.all_eq_true.mp (List.all_eq_true.mp h r (mem_events_of_aacc hr)) r'
    (mem_events_of_aacc hr')
  rw [hr, hr', hs, hs'] at this
  simpa using this

/-- **No tearing in coherence** (`Graph.NoTearC`), decided on a graph's events, its coherence read
off `co`: no two bytes `r`, `r'` of one atomic access read from `s` and `s'` where `s` is
coherence-before the write `w`, at `r`'s location, of the access `s'` belongs to. -/
def noTearCB (G : Graph ByteMode ByteLoc Byte Empty) (co : Eid → Eid → Bool) : Bool :=
  G.events.all fun r => G.events.all fun r' => G.events.all fun w =>
    match G.aacc ByteMode.group ByteMode.idx r, G.aacc ByteMode.group ByteMode.idx r', G.rf r,
      G.rf r' with
    | some a, some a', some s, some s' =>
      !(a == a' && isWB G w && sameLocB G w r &&
        G.aacc ByteMode.group ByteMode.idx w (fun _ => true) ==
          G.aacc ByteMode.group ByteMode.idx s' (fun _ => true) &&
        (G.aacc ByteMode.group ByteMode.idx s' (fun _ => true)).isSome && co s w)
    | _, _, _, _ => true

/-- **The check is sound** when `co` holds of every coherence edge. -/
theorem noTearC_of_noTearCB {G : Graph ByteMode ByteLoc Byte Empty} {co : Eid → Eid → Bool}
    (hco : ∀ a b, G.co a b → co a b = true) (h : noTearCB G co = true) :
    G.NoTearC ByteMode.group ByteMode.idx := by
  intro r r' a s s' w hr hr' hs hs' hW hl hww hsome hc
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h r
    (mem_events_of_aacc hr)) r' (mem_events_of_aacc hr')) w
    ((Graph.mem_events w).mpr (Graph.mem_of_isW hW))
  rw [hr, hr', hs, hs'] at this
  simp [isWB_iff.mpr hW, sameLocB_iff.mpr hl, hww, hsome, hco _ _ hc] at this

/-- **And complete** when `co` holds only of coherence edges: a failed check is a torn read. -/
theorem not_noTearC_of_noTearCB {G : Graph ByteMode ByteLoc Byte Empty} {co : Eid → Eid → Bool}
    (hco : ∀ a b, co a b = true → G.co a b) (h : noTearCB G co = false) :
    ¬ G.NoTearC ByteMode.group ByteMode.idx := by
  intro hn
  simp only [noTearCB, List.all_eq_false, Bool.not_eq_true] at h
  obtain ⟨r, -, r', -, w, -, h⟩ := h
  split at h
  · rename_i a a' s s' hr hr' hs hs'
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, hW⟩, hl⟩, hww⟩, hsome⟩, hc⟩ := h
    exact hn r r' a s s' w hr hr' hs hs' (isWB_iff.mp hW) (sameLocB_iff.mp hl) hww hsome
      (hco _ _ hc)
  · cases h

/-- A log's coherence pairs, as its graph has them (`graphL`). -/
abbrev coLog (L : BLog Event) : List (Eid × Eid) :=
  coList bSC.plab (PoolEv.key bSC.wkey) (bSC.mlog L) (numThr (bSC.mlog L))

/-- No tearing in coherence on a log's graph, decided, its coherence read off the log's keys. -/
def noTearCL (L : BLog Event) : Bool :=
  noTearCB (graphL L) fun a b => decide ((a, b) ∈ coLog L)

theorem noTearC_of_noTearCL {L : BLog Event} (h : noTearCL L = true) :
    (graphL L).NoTearC ByteMode.group ByteMode.idx :=
  noTearC_of_noTearCB (fun a b hc => decide_eq_true (p := (a, b) ∈ coLog L) hc) h

theorem not_noTearC_of_noTearCL {L : BLog Event} (h : noTearCL L = false) :
    ¬ (graphL L).NoTearC ByteMode.group ByteMode.idx :=
  not_noTearC_of_noTearCB (fun a b hc => show (a, b) ∈ coLog L from of_decide_eq_true hc) h

/-- No tearing among joint sources on each prefix of a log, decided. -/
def ntB (L : BLog Event) : Bool :=
  (List.range (L.length + 1)).all fun n => noTearB (graphL (L.take n))

/-- **A log SC accepts in order, with no tearing among joint sources on each prefix, is consistent
without tearing.** -/
theorem consNT_of {L : BLog Event} (hc : bSC.Cons L) (hn : ntB L = true) : bNT.Cons L := by
  intro n
  have ht : (bSC.graph (L.take n)).NoTearJ ByteMode.group ByteMode.idx := by
    rw [Key.graph_eq]
    by_cases hn' : n ≤ L.length
    · exact noTearJ_of_noTearB (List.all_eq_true.mp hn n (List.mem_range.mpr (by omega)))
    · rw [List.take_of_length_le (by omega)]
      have := noTearJ_of_noTearB (List.all_eq_true.mp hn L.length (List.mem_range.mpr (by omega)))
      rwa [List.take_length] at this
  exact ⟨(hc n).1, ⟨(hc n).2.1, ht⟩, (hc n).2.2⟩

/-- A log whose graph tears is not consistent without tearing. -/
theorem not_cons_of {L : BLog Event} (h : ¬ (bSC.graph L).NoTearJ ByteMode.group ByteMode.idx) :
    ¬ bNT.Cons L := fun hc => by
  have := (hc L.length).2.1.2
  rw [List.take_length] at this
  exact h this

/-! ## A torn read -/

/-- Byte `i` of an `i16` `seq_cst` read of `x2` in group `g`: reads `v` from the write of key
`s`. -/
def rd (g i : Nat) (v : Byte) (s : Nat) : BAcc :=
  .read (x2.byte i) v ({ md := scM, grp := g, acc := x2, idx := i }, some s, none)

/-- The `i16` `seq_cst` store of `v, v` to `x2` in group `g`. -/
def stQ (g : Nat) (v : BitVec 8) : BReq Unit := .write scM g x2 [b8 v, b8 v]

/-- `W` writes `0` (thread `[]`, group `0`, key `0`), `A` writes `1` (thread `[0]`, group `1`, key
`1`), `B` writes `2` (thread `[1]`, group `2`, key `2`). -/
def logWAB : BLog Event :=
  [] ++ tagAccs [] (wQ.accs [0]) ++ tagAccs [0] ((stQ 1 1).accs [1]) ++
    tagAccs [1] ((stQ 2 2).accs [2])

/-- `R` (thread `[0, 0]`, group `3`) reads byte 0 from `A` and byte 1 from `B`. -/
def tornR : BLog Event := logWAB ++ [ev [0, 0] (rd 3 0 (b8 1) 1), ev [0, 0] (rd 3 1 (b8 2) 2)]

/-- **SC on bytes accepts the torn read in order.** -/
theorem tornR_cons : bSC.Cons tornR := cons_of_consB (by decide +kernel)

/-- **It tears among joint sources**: the two bytes of `R`, one access, read from two write
accesses (`A`'s: group `1`, thread `[0]`, first event `0`; `B`'s: group `2`, thread `[1]`), both
of `R`'s extent. -/
theorem tornR_tears : ¬ (bSC.graph tornR).NoTearJ ByteMode.group ByteMode.idx := fun h => by
  have := h ⟨3, 0⟩ ⟨3, 1⟩ (3, 3, 0) (1, 1, 0) (2, 2, 0) (by rw [Key.graph_eq]; decide +kernel)
    (by rw [Key.graph_eq]; decide +kernel) (by rw [Key.graph_eq]; decide +kernel)
    (by rw [Key.graph_eq]; decide +kernel)
  exact absurd this (by decide)

/-- **Without tearing among joint sources the torn read is rejected.** -/
theorem tornR_not : ¬ bNT.Cons tornR := not_cons_of tornR_tears

/-- `R` reads `B` at both bytes, the coherence-latest writes. -/
def wholeR : BLog Event := logWAB ++ [ev [0, 0] (rd 3 0 (b8 2) 2), ev [0, 0] (rd 3 1 (b8 2) 2)]

/-- **Reading one write is consistent without tearing.** -/
theorem wholeR_cons : bNT.Cons wholeR :=
  consNT_of (cons_of_consB (by decide +kernel)) (by decide +kernel)

/-! ## A mixed-size read -/

/-- An `i8` at offset 1 of block 3: byte 1 of `x2`. -/
def x1 : AccLoc := { blk := 3, off := 1, size := 1 }

/-- `W` writes `0` to `x2` (thread `[]`); `V` (thread `[0]`, group `1`) writes `7` to `x1`,
`seq_cst`, key `1`. -/
def logWV : BLog Event :=
  [] ++ tagAccs [] (wQ.accs [0]) ++ tagAccs [0] ((BReq.write scM 1 x1 [b8 7]).accs [1])

/-- `R` (thread `[1]`, group `2`) reads byte 0 (`0`) from `W` and byte 1 (`7`) from `V`. -/
def mixedR : BLog Event := logWV ++ [ev [1] (rd 2 0 (b8 0) 0), ev [1] (rd 2 1 (b8 7) 1)]

/-- **The mixed-size read is consistent without tearing among joint sources**: `V` is apart from
`R`. -/
theorem mixedR_cons : bNT.Cons mixedR :=
  consNT_of (cons_of_consB (by decide +kernel)) (by decide +kernel)

/-- **No tearing among untorn sources rejects it**: `R` reads from the write accesses of `W`
(group `0`, thread `[]`) and `V` (group `1`, thread `[0]`). -/
theorem mixedR_noTear_not : ¬ (bSC.graph mixedR).NoTear ByteMode.group ByteMode.idx := by
  intro h
  have := h ⟨2, 0⟩ ⟨2, 1⟩ (2, 2, 0) (0, 0, 0) (1, 1, 0) (by rw [Key.graph_eq]; decide +kernel)
    (by rw [Key.graph_eq]; decide +kernel) (by rw [Key.graph_eq]; decide +kernel)
    (by rw [Key.graph_eq]; decide +kernel)
  exact absurd this (by decide)

/-! ## A group named twice -/

/-- One thread: `W1` writes `1` (group `1`, key `1`), `R` reads it (group `5`), `W2` writes `2`
(group `2`, key `2`), `R'` reads it (group `5`). -/
def reuse : BLog Event :=
  [] ++ tagAccs [] ((stQ 1 1).accs [1]) ++
    [ev [] (rd 5 0 (b8 1) 1), ev [] (rd 5 1 (b8 1) 1)] ++ tagAccs [] ((stQ 2 2).accs [2]) ++
    [ev [] (rd 5 0 (b8 2) 2), ev [] (rd 5 1 (b8 2) 2)]

/-- **Two accesses in one group are two accesses**: consistent without tearing among joint
sources. -/
theorem reuse_cons : bNT.Cons reuse :=
  consNT_of (cons_of_consB (by decide +kernel)) (by decide +kernel)

/-- **No tearing among untorn sources keeps it**: the reads in group `5` are two accesses (first
events `2` and `6`), each reading one write access. The verdict flipped in FVM v0.3.0, whose no
tearing compares sources and reads by access (group, thread and first event, `Lab.aacc`) rather
than by group alone: by group, the two reads were one read of two writes, and this run was
rejected. -/
theorem reuse_noTear : (bSC.graph reuse).NoTear ByteMode.group ByteMode.idx := by
  rw [Key.graph_eq]
  exact noTear_of_noTearPB (by decide +kernel)

/-! ## The decoder and the bindings -/

/-- No thread is joined in a log of accesses, decided: every entry is an access. -/
theorem notJoined_of_accs {L : BLog Event} (h : L.all (fun e => match e.2 with
    | .mem _ => true | _ => false) = true) (t : Tid) : bNT.NotJoined L t := by
  intro e he hl
  have := List.all_eq_true.mp h e he
  obtain ⟨u, p⟩ := e
  cases p with
  | mem a =>
    cases a <;>
      simp [Binding.lab, Binding.plab, PoolEv.labVia, Binding.alab, Concurrency.Access.lab,
        Lab.mapMd] at hl
  | _ => simp at this

theorem logWAB_greaches : bNT.GReaches logWAB () :=
  greaches_req [1] (stQ 2 2) [2] (greaches_req [0] (stQ 1 1) [1] (greaches_req [] wQ [0] .nil))

theorem logWAB_pre : bNT.Pre logWAB :=
  (consNT_of (cons_of_consB (by decide +kernel)) (by decide +kernel)).pre

/-- **The decoder's nonemptiness, instantiated**: after `W`, `A`, `B`, an `i16` read of `x2` by
thread `[0, 0]` has an answer keeping the log `pre`-consistent without tearing. -/
example : ∃ c, bNT.choose logWAB [0, 0] (.read scM 3 x2) c :=
  llvmSCNT'_choose_nonempty logWAB () logWAB_greaches [0, 0] _ logWAB_pre
    (notJoined_of_accs (by decide +kernel) _)

/-- **The bindings are lawful.** -/
example : bNT.Lawful := llvmSCNT'_lawful _
example : (llvmRC11NT' (O := Empty) RC11.rs20 fun _ : Event => none).Lawful :=
  llvmRC11NT'_lawful RC11.rs20_loops _
example : (llvmSCPoisonNT' (O := Empty) RC11.rs20 fun _ : Event => none).LawfulW :=
  llvmSCPoisonNT'_lawfulW _ _

/-! ## The index -/

/-- **The named models are the index's.** -/
example : (llvmSCModelNT' : SplitModel ByteMode ByteLoc Byte Empty) =
    llvmModel { base := .sc, upd := .all, tear := .ntj } := rfl

/-- **LLVM's no-tearing models take the atomic modes as untorn**, the default of `untorn`. -/
example : (llvmSCModelNT' : SplitModel ByteMode ByteLoc Byte Empty) =
    (llvmCore .sc .all).withNoTearJ ByteMode.group ByteMode.idx ModeClass.atomic := rfl
example : (llvmRC11ModelNT RC11.rs20 : SplitModel ByteMode ByteLoc Byte Empty) =
    (llvmCore (.rc11 RC11.rs20) .all).withNoTear ByteMode.group ByteMode.idx ModeClass.atomic :=
      rfl

/-- **The rule's bindings are the index's**: `llvmSCPoisonNT'` is `llvmPoison` over its model. -/
example : llvmSCPoisonNT' (O := Empty) RC11.rs20 (fun _ : Event => none) =
    llvmPoison llvmSCModelNT' RC11.rs20 (fun _ => none) := rfl

/-- **A fit index's binding is lawful on whole runs**: RC11 with update atomicity among joint
sources and no tearing among them, under the rule. -/
example : (llvmBind (O := Empty) { base := .rc11 RC11.rs20, upd := .joint .event, tear := .ntj }
    (.rule RC11.rs20) fun _ : Event => none).LawfulW :=
  llvmBind_lawfulW (ix := { base := .rc11 RC11.rs20, upd := .joint .event, tear := .ntj })
    { base := RC11.rs20_loops, upd := JointRel.event_bounded, tear := LlvmTear.ntj_ne } _ _

/-! ## LLVM's default -/

/-- **The default is the rule over coherence-only with `rs20`, every source joint and no tearing in
coherence, with updates that read no write seeing their predecessors beside it.** -/
example : llvmDefault (O := Empty) (fun _ : Event => none) =
    byteRuleW (llvmModel { base := .coh RC11.rs20, upd := .joint .any, tear := .ntc }) RC11.rs20
      LlvmUpdNoneOk launchKinds (fun _ => none) := rfl

/-- **Its RC11 variant is the same over RC11.** -/
example : llvmDefaultRC11 (O := Empty) (fun _ : Event => none) =
    byteRuleW (llvmModel { base := .rc11 RC11.rs20, upd := .joint .any, tear := .ntc }) RC11.rs20
      LlvmUpdNoneOk launchKinds (fun _ => none) := rfl

/-- **Its model is the split over `llvmInit` with every source joint, no tearing in coherence.** -/
example : (llvmDefaultModel : SplitModel ByteMode ByteLoc Byte Empty) =
    (Coh.splitInitJ ByteMode.group ByteMode.idx llvmInit RC11.rs20 .any).withNoTearC
      ByteMode.group ByteMode.idx := rfl

/-- **It is lawful on whole runs, with no hypothesis.** -/
example : (llvmDefault (O := Empty) fun _ : Event => none).LawfulW := llvmDefault_lawfulW _

/-- **The RC11 variant's model is truncation-exact; the default's decoder is nonempty after the log
of `W`, `A`, `B`.** -/
example : (llvmDefaultRC11Model (O := Empty)).TruncExact := llvmDefaultRC11Model_truncExact
example (hG : (llvmDefault (O := Empty) fun _ : Event => none).GReaches logWAB ())
    (hP : (llvmDefault (O := Empty) fun _ : Event => none).Pre logWAB)
    (hJ : (llvmDefault (O := Empty) fun _ : Event => none).NotJoined logWAB [0, 0]) :
    ∃ c, (llvmDefault (O := Empty) fun _ : Event => none).choose logWAB [0, 0]
      (.read scM 3 x2) c :=
  llvmDefault_choose_nonempty logWAB () hG [0, 0] _ hP hJ

/-! ## LLVM's instance of the byte binding: the same terms -/

section Instance
variable {O : Type}

/-- **The initial value is poison.** -/
example : (ByteInit.v₀ : Byte) = Byte.poison := rfl

/-- **Apart at bytes is mixed extents**: no two of LLVM's access modes are apart. -/
example (m m' : ByteMode) : ModeClass.apart m m' = m.acc.mixed m'.acc := rfl

/-- **Byte labels pad with poison.** -/
example (g : Nat) (m : AccMode) (x : AccLoc) (v : List Byte) :
    ILab.expand (O := O) g (.rd m x v) =
      (List.range x.size).map fun i =>
        .rd { md := m, grp := g, acc := x, idx := i } (x.byte i) (v.getD i Byte.poison) := rfl

/-- **The sequential memory starts at `llvmInit`.** -/
example : (SMem.init : SMem) = llvmInit := rfl

/-- **The models are the splits over `llvmInit`**, at every base and update atomicity. -/
example : (llvmSCModel : SplitModel ByteMode ByteLoc Byte O) = SC.splitInit llvmInit :=
  rfl
example (rs : RE ByteMode ByteLoc Byte O) :
    llvmRC11Model rs = RC11.splitInit llvmInit rs := rfl
example (J : JointRel ByteMode ByteLoc Byte O) :
    (llvmModel { base := .sc, upd := .joint J, tear := .ntj } :
        SplitModel ByteMode ByteLoc Byte O) =
      (SC.splitInitJ ByteMode.group ByteMode.idx llvmInit J).withNoTearJ
        ByteMode.group ByteMode.idx := rfl
example (rs : RE ByteMode ByteLoc Byte O) (J : JointRel ByteMode ByteLoc Byte O) :
    llvmModel { base := .rc11 rs, upd := .joint J, tear := .nt } =
      (RC11.splitInitJ ByteMode.group ByteMode.idx llvmInit rs J).withNoTear
        ByteMode.group ByteMode.idx := rfl

/-- **The race rule reads poison.** -/
example (ix : LlvmIx O) (rs : RE ByteMode ByteLoc Byte O) (obs : Event → Option O) :
    llvmBind ix (.rule rs) obs =
      llvmBinding ((llvmModel ix).raceVal rs (Lab.ReadsVal Byte.poison)) (llvmRaceRule rs) obs := rfl

end Instance

end LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear
