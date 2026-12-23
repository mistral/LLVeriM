import LLVM2Lean.Tests.IR.Concurrency.Bind.WholeJ
import LLVM2Lean.Tests.IR.Concurrency.Bind.UpdNoneCheck

/-!
# Atomic accesses that read a plain or initializer write, at LLVM's default
(`IR/Concurrency/Bind/Req.lean`)

A global's initializer is logged as plain writes (`IR/Concurrency/LogHeap.lean`, `plainWrite`), and
so is `pthread_mutex_init` (one plain `64`-bit store, `SyncObjects/Mutex.lean`, `Mutex.init`).
LangRef constrains an atomic access that reads one: a read does not tear from any write it reads
(`c46feed:4165-4168`), the initializer counts as an atomic write (`c46feed:4126-4129`), and
`atomicrmw` and a successful `cmpxchg` are atomic (`c46feed:12805-12807`, `12711-12713`). LLVM's
default (`llvmDefault`) asks no tearing in coherence (`Graph.NoTearC`, decided by `noTearCL`) and
makes every update atomic towards the write it reads (`JointRel.any`); an update that reads no write
is read in two parts, and sees its coherence predecessor (`LlvmUpdNoneOk`, decided by `updNoneL`).
The logs below are of the default's events, as the guessing memory logs them, judged as a whole.

**Rejected by the default, as LangRef forbids them** (each was accepted when update atomicity and
no tearing covered only atomic sources of the reader's extent):

* **A load torn between the initializer and a store** (`tornInit`): `@x = global i16 0` (the plain
  write `I`), then thread `[0]` stores `0x0101` (`monotonic`), and thread `[1]` loads `@x`
  (`monotonic`), byte 0 from `I`, byte 1 from the store. `I`'s byte 0 is coherence-before the
  store's (`tornInit_ntc`), so the default rejects it (`tornInit_not_default`).
* **A lost update on an initialised counter** (`lostUInit`): `I`, then threads `[0]` and `[1]` each
  `atomicrmw add 1` (`seq_cst`), both reading `I`. `B` reads `I`, and `A`'s write is between them
  in coherence, so the default rejects it (`lostUInit_not_default`), as every update atomic does
  (`lostUInit_not_all`).
* **Two first locks after `pthread_mutex_init` both succeed** (`mutexFirst`): the init's plain
  `64`-bit store of `0`, then threads `[0]` and `[1]` each `cmpxchg` the `i32` lock word from `0`
  (`acquire`), both reading the init and both succeeding. Rejected (`mutexFirst_not_default`,
  `mutexFirst_not_all`).
* **So the mutex protects nothing, no more** (`mutexRace`): after both locks, `[0]` stores to an
  initialised counter and `[1]` loads it, both plain. The critical sections race
  (`mutexRace_racy`, `mutexRace_loadRacy`); under LangRef's race rule the load may not read the
  store (`mutexSeen_not_default`), and the run in which it reads poison is rejected too
  (`mutexRace_not_default`): every revaluation of the racing load keeps the locks' sources and
  coherence, so `[1]`'s lock still has `[0]`'s write between its source and itself
  (`not_cohAny_of_between`).
* **Exchanges reading a store of another extent** (`mixedU`): a `monotonic` `i32` store that
  happens before two `seq_cst` `i16` exchanges of its low half, both reading it. Rejected
  (`mixedU_not_default`); the per-access joint reading (`llvmAccJ`) reads both in two parts and
  accepts it (`mixedU_accJ`).

**Accepted, as LangRef allows each**:

* **Two `monotonic` exchanges reading no write** (`lostUMono`): no write happens before either,
  nor does `X`'s write before `Y` once `Y` reads it (`monotonic` does not synchronise), so both
  read `undef` (`c46feed:4155-4156`). Accepted (`lostUMono_default`); every update atomic rejects
  it (`lostUMono_not_all`), which is why the default keeps updates that read no write out of plain
  atomicity.
* **An `acquire` fence after an update that reads no write** (`fenceAfter`): a `release` store
  `W`, coherence-before a `monotonic` exchange `U` of another thread that reads no write, then an
  `acquire` fence. Read from `W`, `U` makes `W` happen before the fence, not before `U`, so `U`
  may read `undef`: accepted (`fenceAfter_default`). With `U` itself `acquire` (`acqU`), `W` would
  happen before `U`: rejected (`acqU_not_default`).
* **A load whose second byte reads no write** (`tornNone`): byte 0 reads a store, byte 1 no write,
  `undef`, which the tearing rule exempts (`tornNone_default`).
* **Loads of never-written memory beside an atomic store** (`beside`): thread `[]` stores `A`
  (`monotonic`), thread `[0]` loads twice (`monotonic`); nothing synchronises, so no write happens
  before either load and LangRef makes both `undef` (`c46feed:4155-4156`). Each load may read no
  write, poison (`beside_none_default`), or `A`'s value (`beside_noneA_default`,
  `beside_AA_default`): a value `undef` may take. Once the first reads `A`, the second may not read
  no write (`beside_Anone_not_default`, coherence), but the run in which both read none is there:
  no read of never-written memory is more defined than LangRef's `undef`.
* **A racing byte next to a sourced byte** (`raceNext`): a load whose byte 0 may see an atomic
  store and a plain `i8` store that race (`raceNext_racy0`), so it reads poison under the rule,
  and whose byte 1 reads the atomic store (`raceNext_default`).
* **A shadowed write** (`shadow`): an atomic `i16` store `W` happens before a plain `i8` store `W′`
  to byte 0, which happens before a load reading byte 0 from `W′` and byte 1 from `W`. Byte 0 may
  not see `W`, so the load does not tear in LangRef's sense (`shadow_default`).
* **A failed `cmpxchg` that reads a plain write** (`casFail`): the lock word is stored plainly as
  held, then another thread stores `0` atomically; a `cmpxchg` from `0` reads the plain write and
  fails, a load (`c46feed:12711-12713`), not an update (`casFail_default`).

**`LlvmUpdNoneOk` is judged on whole runs; it is not closed under prefixes of a log, either way**:
an update that races in the whole log, and so is not constrained, may not race in a prefix that
ends before the racing write, where it is (`updNone_prefix_racy`); and a write logged after the
update but coherence-between its predecessor and itself is its predecessor in the whole log only
(`updNone_prefix_co`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.AtomicSources

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (graphL graph_eq' cgC b8 x2 scM)
open LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault (bD rlxM wcons_coh_of updFirstL
  updNoneOk_of_updFirstL default_of_raceFree rule_of_default)
open LLVM2Lean.Tests.IR.Concurrency.Bind.NoTear (noTearCL not_noTearC_of_noTearCL)
open LLVM2Lean.Tests.IR.Concurrency.Bind.UpdNoneCheck (updNoneL updNoneBadL updNoneOk_of_updNoneL
  not_updNoneOk_of_updNoneBadL racyAB_iff)
open LLVM2Lean.Tests.IR.Concurrency.Bind.WholeJ (coLOf not_racyRead_of acqM)
open FVM.Concurrency.Check (mkG wfB wfB_iff evAt exists_evAt anyBelow anyBelow_iff
  allBelow allBelow_iff bget isRB isRB_iff isWB isWB_iff sameLocB sameLocB_iff)
open FVM.Memory.Binding.DRF (raceFreeA_of_check racyA_of_check raceB raceAB atomicB
  atomicB_iff apartB_iff)
open FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec evs_spec mayseeB mayseeB_iff
  raceB_iff)
open FVM.Concurrency.Check (not_cons_of_check)

/-! ## Deciding the default's judgement -/

/-- **The default's model with every update atomic** (C++'s reading), the rest as the default's. -/
abbrev allModel : SplitModel ByteMode ByteLoc Byte Empty :=
  llvmModel { base := .coh RC11.rs20, upd := .all, tear := .ntc }

/-- **It rejects a log** whose graph coherence-only with every update atomic rejects. -/
theorem not_all_of_check {L : BLog Event}
    (h : ¬ (Coh.cat RC11.rs20).cons .anyValue (graphL L)) : ¬ allModel.pre (graphL L) :=
  fun hc => h hc.1.1

/-- **The default's model rejects a log** whose graph coherence-only with every source joint
rejects. -/
theorem not_coh_of {L : BLog Event}
    (h : ¬ (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 .any).cons .anyValue (graphL L)) :
    ¬ (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons L :=
  fun hc => by
    have := hc.2.1.1.1
    rw [graph_eq'] at this
    exact h this

/-- **The default's model rejects a log whose graph tears in coherence** (`noTearCL`). -/
theorem not_coh_of_tear {L : BLog Event} (h : noTearCL L = false) :
    ¬ (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons L :=
  fun hc => by
    have := hc.2.1.2
    rw [graph_eq'] at this
    exact not_noTearC_of_noTearCL h this

/-- **The default rejects a race-free log its model rejects**: the rule is the model there
(`llvmPoison_wcons_iff`). -/
theorem not_default_of_raceFree {L : BLog Event} (hf : (graphL L).RaceFreeA RC11.rs20)
    (h : ¬ (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons
      L) : ¬ bD.WCons L := fun hd =>
  h ((llvmPoison_wcons_iff (sm := llvmDefaultModel) (rs := RC11.rs20) (race := (llvmRaceRule RC11.rs20))
    (llvmModel_readsEvents (ix := llvmDefaultIx) LlvmTear.ntc_ne)
    (by rw [graph_eq']; exact hf.raceFree) (by rw [graph_eq']; exact hf.apartFree)).mp
    (rule_of_default hd).1)

/-- **Coherence-only with every source joint rejects an update with a write coherence-between its
source and itself** (`RE.atomicityJ`, through `JointRel.any`). -/
theorem not_cohAny_of_between {G : Graph ByteMode ByteLoc Byte Empty} {src : Sourceless}
    (hc : (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 .any).cons src G) {u s w : Eid}
    (hUu : G.has Lab.isU u) (hms : (G.lab s).isSome) (hrf : G.rf u = some s) (hsw : G.co s w)
    (hwu : G.co w u) (hne : u ≠ w) : False := by
  obtain ⟨lu, hlu, hU⟩ := hUu
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hms
  have hirr : Irrefl ((RE.atomicityJ (JointRel.any : JointRel ByteMode ByteLoc Byte Empty)).den
      G) := hc.2.2 (.irrefl _) (by simp [Coh.catJ, RC11.cohAxsJ])
  refine hirr u ?_
  simp only [RE.atomicityJ, RE.updJ, RE.den, RE.rfJ, JointRel.any, Rel.seq, Rel.inter, Rel.inv,
    Graph.fr, Graph.rfE, and_true]
  exact ⟨u, ⟨⟨lu, lu, hlu, hlu, by simp [hU]⟩, ⟨lu, lu, hlu, hlu, by simp⟩, s,
    ⟨hrf, ls, lu, hls, hlu⟩, hrf, ls, lu, hls, hlu⟩, w, ⟨hne, s, hrf, hsw⟩, hwu⟩

section Lists
variable {thr : List (List (BLab Empty))} {rfL coL : List (Eid × Eid)}
  {rs : RE ByteMode ByteLoc Byte Empty}

/-- **A racing read of a graph from lists**, read off the rows of happens-before over `rs`: it and
the writes it may see include two accesses `a`, `b` that race (each `r` itself or seen by it). -/
theorem racyRead_of_rows (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {r a b : Eid} (hr : (mkG thr rfL coL).isR r)
    (h : anyBelow (mkG thr rfL coL).events.length (fun i =>
      decide (evAt (mkG thr rfL coL).events i = r) &&
        anyBelow (mkG thr rfL coL).events.length fun j =>
          decide (evAt (mkG thr rfL coL).events j = a) &&
            anyBelow (mkG thr rfL coL).events.length fun k =>
              decide (evAt (mkG thr rfL coL).events k = b) &&
                (decide (j = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
                  (hbRows thr rfL coL rs) i j) &&
                (decide (k = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
                  (hbRows thr rfL coL rs) i k) &&
                raceB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k) =
      true) :
    (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)) r := by
  have hs := hb_spec (rs := rs) hw hok
  rw [anyBelow_iff] at h
  obtain ⟨i, hi, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [anyBelow_iff] at h
  obtain ⟨j, hj, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [anyBelow_iff] at h
  obtain ⟨k, hk, h⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, m1⟩, m2⟩, hr2⟩ := h
  refine ⟨hr, _, _, ?_, ?_, .inl ((raceB_iff hs hj hk).mp hr2)⟩
  · rcases m1 with e | m1
    · exact .inl (congrArg _ e)
    · exact .inr ((mayseeB_iff hs evs_spec hi hj).mp m1)
  · rcases m2 with e | m2
    · exact .inl (congrArg _ e)
    · exact .inr ((mayseeB_iff hs evs_spec hi hk).mp m2)

/-- **A race of either kind between two listed events shows in the rows** (`raceAB`). -/
theorem raceAB_of (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true) {j k : Nat}
    (hj : j < (mkG thr rfL coL).events.length) (hk : k < (mkG thr rfL coL).events.length)
    (h : (mkG thr rfL coL).RaceA ((RC11.hb rs).den (mkG thr rfL coL))
      (evAt (mkG thr rfL coL).events j) (evAt (mkG thr rfL coL).events k)) :
    raceAB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k = true := by
  have hs := hb_spec (rs := rs) hw hok
  obtain ⟨hab, hba⟩ := h.not_hb
  have hjk : bget (hbRows thr rfL coL rs) j k = false := by
    cases e : bget (hbRows thr rfL coL rs) j k
    · rfl
    · exact absurd ((hs j k hj hk).mp e) hab
  have hkj : bget (hbRows thr rfL coL rs) k j = false := by
    cases e : bget (hbRows thr rfL coL rs) k j
    · rfl
    · exact absurd ((hs k j hk hj).mp e) hba
  have hw' : (isWB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) ||
      isWB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)) = true := by
    have hw : (mkG thr rfL coL).isW (evAt (mkG thr rfL coL).events j) ∨
        (mkG thr rfL coL).isW (evAt (mkG thr rfL coL).events k) := by
      rcases h with ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> exact h
    rcases hw with h | h <;> simp [isWB_iff.mpr h]
  unfold raceAB
  rcases h with ⟨hne, hloc, -, hna, -⟩ | ⟨hne, hloc, -, hap, -⟩
  · have hna' : (atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) &&
        atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k)) = false := by
      cases h1 : atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j) <;>
        cases h2 : atomicB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events k) <;> try rfl
      exact absurd ⟨atomicB_iff.mp h1, atomicB_iff.mp h2⟩ hna
    simp [hne, sameLocB_iff.mpr hloc, hw', hna', hjk, hkj]
  · simp [hne, sameLocB_iff.mpr hloc, hw', apartB_iff.mpr hap, hjk, hkj]

/-- **Every racing read names no source and has an accepted label**, read off the rows of
happens-before over `rs`: each read reads no write with a label `okB` accepts, or no two of it
and the writes it may see race, of either kind (`raceAB`: mixed extents included, which
`RaceVal.racyOk_of_check` leaves out). -/
theorem racyOk_of_rows {ok : BLab Empty → Prop} {okB : BLab Empty → Bool}
    (hokB : ∀ l, okB l = true ↔ ok l) (hw : wfB thr rfL coL = true)
    (hok : hbOk thr rfL coL rs = true)
    (h : allBelow (mkG thr rfL coL).events.length (fun i =>
      !isRB (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i) ||
      (decide ((mkG thr rfL coL).rf (evAt (mkG thr rfL coL).events i) = none) &&
        ((mkG thr rfL coL).lab (evAt (mkG thr rfL coL).events i)).any okB) ||
      allBelow (mkG thr rfL coL).events.length fun j =>
        allBelow (mkG thr rfL coL).events.length fun k =>
          !((decide (j = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
              (hbRows thr rfL coL rs) i j) &&
            (decide (k = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
              (hbRows thr rfL coL rs) i k) &&
            raceAB (mkG thr rfL coL) (mkG thr rfL coL).events (hbRows thr rfL coL rs) j k)) =
      true) :
    ∀ r, (mkG thr rfL coL).RacyRead ((RC11.hb rs).den (mkG thr rfL coL)) r →
      (mkG thr rfL coL).rf r = none ∧ ∃ l, (mkG thr rfL coL).lab r = some l ∧ ok l := by
  have hs := hb_spec (rs := rs) hw hok
  intro r hr
  obtain ⟨i, hi, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_has hr.1))
  have hi' := allBelow_iff.mp h i hi
  rw [isRB_iff.mpr hr.1, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hi'
  rcases hi' with hl | hno
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hl
    obtain ⟨hrf, l, hl, hokl⟩ := hl
    exact ⟨hrf, l, hl, (hokB l).mp hokl⟩
  · exfalso
    have side : ∀ z, (z = evAt (mkG thr rfL coL).events i ∨
        (mkG thr rfL coL).MaySee ((RC11.hb rs).den (mkG thr rfL coL))
          (evAt (mkG thr rfL coL).events i) z) →
        ∃ j < (mkG thr rfL coL).events.length, evAt (mkG thr rfL coL).events j = z ∧
          (decide (j = i) || mayseeB (mkG thr rfL coL) (mkG thr rfL coL).events
            (hbRows thr rfL coL rs) i j) = true := by
      rintro z (rfl | hz)
      · exact ⟨i, hi, rfl, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := exists_evAt (evs_spec _ (Graph.mem_of_has hz.1))
        exact ⟨j, hj, rfl, by rw [(mayseeB_iff hs evs_spec hi hj).mpr hz, Bool.or_true]⟩
    obtain ⟨-, a, b, ha, hb', hab⟩ := hr
    obtain ⟨j, hj, rfl, mj⟩ := side a ha
    obtain ⟨k, hk, rfl, mk⟩ := side b hb'
    have := allBelow_iff.mp (allBelow_iff.mp hno j hj) k hk
    rw [mj, mk, raceAB_of hw hok hj hk hab] at this
    simp at this

end Lists

/-! ## The accesses -/

/-- `@x`'s initializer `I`: a plain write of `0` to both bytes of `x2`, in group `0`. -/
def iQ : BReq Unit := .write .na 0 x2 [b8 0, b8 0]

/-- Its keys: `1` at both bytes. -/
def kI : iQ.Ch := [1, 1]

/-- **The guessing memory under the default**, for reachability. -/
abbrev smD : SplitModel ByteMode ByteLoc Byte Empty := llvmDefaultRule

/-! ## Rejected by the default, as LangRef forbids them -/

/-! ### A load torn between the initializer and a store -/

/-- `S`: a `monotonic` store of `0x0101` to `x2`, in group `1`. -/
def sQ : BReq Unit := .write rlxM 1 x2 [b8 1, b8 1]

/-- `R`: a `monotonic` load of `x2`, in group `2`. -/
def rQ : BReq (List Byte) := .read rlxM 2 x2

/-- `R`'s choice: byte 0 reads `I`'s `0` (key `1`), byte 1 `S`'s `1` (key `2`). -/
def cR : rQ.Ch := [(b8 0, some 1), (b8 1, some 2)]

/-- The log: `I` and the spawns of `[0]` and `[1]` by thread `[]`, `S` by `[0]` (key `2`), `R` by
`[1]`. Events: `I` `⟨0, 0⟩`, `⟨0, 1⟩`; `S` `⟨1, 0⟩`, `⟨1, 1⟩`; `R` `⟨2, 0⟩`, `⟨2, 1⟩`. -/
def tornInit : BLog Event :=
  [] ++ tagAccs [] (iQ.accs kI) ++ [([], .spawn [0])] ++ [([], .spawn [1])] ++
    tagAccs [0] (sQ.accs [2]) ++ tagAccs [1] (rQ.accs cR)

/-- **The guessing memory reaches it.** -/
theorem tornInit_greaches : bD.GReaches tornInit () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] rQ cR
    (greaches_req [0] sQ [2] (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
      (greaches_req [] iQ kI .nil) fun _ h => by cases h) fun _ h => by cases h))

/-- **It has no race of either kind**: `I` happens before the rest (the spawns), and `S` and `R`
are atomic, of one extent. -/
theorem tornInit_raceFree : (graphL tornInit).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default rejects the torn load**: `R` reads byte 1 from `S`, and byte 0 from `I`,
whose byte 0 is coherence-before `S`'s (no tearing in coherence, `tornInit_ntc`). -/
theorem tornInit_not_default : ¬ bD.WCons tornInit :=
  not_default_of_raceFree tornInit_raceFree (not_coh_of_tear (by decide +kernel))

/-- **It tears in coherence.** -/
theorem tornInit_ntc : noTearCL tornInit = false := by decide +kernel

/-! ### A lost update on an initialised counter -/

/-- `atomicrmw add ptr @x, i16 1 seq_cst` on `0`, in group `g`: it writes `1`, the sum on the `0`
both read. -/
def incQ (g : Nat) : BReq (List Byte) := .upd scM scM g x2 fun _ => some [b8 1, b8 0]

/-- `A`'s choice: both bytes read `I` (key `1`); it takes key `2`. -/
def cA : (incQ 1).Ch := ([(b8 0, some 1), (b8 0, some 1)], [2])

/-- `B`'s choice: both bytes read `I`; it takes key `3`, after `A`'s write. -/
def cB : (incQ 2).Ch := ([(b8 0, some 1), (b8 0, some 1)], [3])

/-- The log: `I` and the spawns by `[]`, `A` by `[0]`, `B` by `[1]`. Events: `I` `⟨0, 0⟩`,
`⟨0, 1⟩`; `A` `⟨1, 0⟩`, `⟨1, 1⟩`; `B` `⟨2, 0⟩`, `⟨2, 1⟩`. -/
def lostUInit : BLog Event :=
  [] ++ tagAccs [] (iQ.accs kI) ++ [([], .spawn [0])] ++ [([], .spawn [1])] ++
    tagAccs [0] ((incQ 1).accs cA) ++ tagAccs [1] ((incQ 2).accs cB)

/-- **The guessing memory reaches it.** -/
theorem lostUInit_greaches : bD.GReaches lostUInit () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] (incQ 2) cB
    (greaches_req [0] (incQ 1) cA (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
      (greaches_req [] iQ kI .nil) fun _ h => by cases h) fun _ h => by cases h))

/-- **It has no race of either kind.** -/
theorem lostUInit_raceFree : (graphL lostUInit).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default rejects the lost update**: each `atomicrmw` is atomic towards the write it
reads, plain or not; `B` reads `I`, and `A`'s write is between them in coherence. -/
theorem lostUInit_not_default : ¬ bD.WCons lostUInit :=
  not_default_of_raceFree lostUInit_raceFree
    (not_coh_of (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- **Every update atomic rejects it too.** -/
theorem lostUInit_not_all : ¬ allModel.pre (graphL lostUInit) :=
  not_all_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **It does not tear in coherence**: each update reads one write at both bytes. -/
theorem lostUInit_ntc : noTearCL lostUInit = true := by decide +kernel

/-! ### Two first locks after `pthread_mutex_init` -/

/-- The mutex: its `64`-bit word, block `5`. -/
def m8 : AccLoc := { blk := 5, off := 0, size := 8 }

/-- Its lock word, the first `32` bits. -/
def m4 : AccLoc := { blk := 5, off := 0, size := 4 }

/-- `pthread_mutex_init`: a plain store of `0` to the `64`-bit word, in group `0`. -/
def initQ : BReq Unit := .write .na 0 m8 (List.replicate 8 (b8 0))

/-- Its keys: `1` at every byte. -/
def kInit : initQ.Ch := List.replicate 8 1

/-- The four bytes of `0` read from the write of key `k`. -/
def zeros (k : Nat) : List BCh := List.replicate 4 (b8 0, some k)

/-- A `cmpxchg` of the lock word from `0` to `w`: it writes `w` when it reads `0`, else nothing. -/
def casF (w : BitVec 8) : List Byte → Option (List Byte) := fun bs =>
  if bs = List.replicate 4 (b8 0) then some [b8 w, b8 0, b8 0, b8 0] else none

/-- `pthread_mutex_lock`'s `cmpxchg` (`acquire`, `acquire` on failure) to the owner word `w`, in
group `g`. -/
def lockQ (g : Nat) (w : BitVec 8) : BReq (List Byte) := .upd acqM acqM g m4 (casF w)

/-- `[0]`'s lock: it reads the init's `0` (key `1`), writes `1` at key `2`. -/
def cL0 : (lockQ 1 1).Ch := (zeros 1, [2])

/-- `[1]`'s lock: it reads the init's `0` too, writes `2` at key `3`. -/
def cL1 : (lockQ 2 2).Ch := (zeros 1, [3])

/-- The log: the init and the spawns by `[]`, then each thread's first lock. Events: the init
`⟨0, 0⟩` to `⟨0, 7⟩`; `[0]`'s lock `⟨1, 0⟩` to `⟨1, 3⟩`; `[1]`'s `⟨2, 0⟩` to `⟨2, 3⟩`. -/
def mutexFirst : BLog Event :=
  [] ++ tagAccs [] (initQ.accs kInit) ++ [([], .spawn [0])] ++ [([], .spawn [1])] ++
    tagAccs [0] ((lockQ 1 1).accs cL0) ++ tagAccs [1] ((lockQ 2 2).accs cL1)

/-- **Both locks succeed**: each `cmpxchg` writes. -/
example : (lockQ 1 1).accs cL0 =
    [.update (m4.byte 0) (b8 0) (b8 1) (BReq.bm acqM 1 m4 0, some 1, some 2),
    .update (m4.byte 1) (b8 0) (b8 0) (BReq.bm acqM 1 m4 1, some 1, some 2),
    .update (m4.byte 2) (b8 0) (b8 0) (BReq.bm acqM 1 m4 2, some 1, some 2),
    .update (m4.byte 3) (b8 0) (b8 0) (BReq.bm acqM 1 m4 3, some 1, some 2)] := by
  decide +kernel

/-- **The guessing memory reaches it.** -/
theorem mutexFirst_greaches : bD.GReaches mutexFirst () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] (lockQ 2 2) cL1
    (greaches_req [0] (lockQ 1 1) cL0 (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
      (greaches_req [] initQ kInit .nil) fun _ h => by cases h) fun _ h => by cases h))

/-- **It has no race of either kind**: the init happens before both locks, which are atomic and of
one extent. -/
theorem mutexFirst_raceFree : (graphL mutexFirst).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default rejects both first locks succeeding**: a successful `cmpxchg` is atomic
towards the init's plain store it reads; `[1]`'s lock reads the init, and `[0]`'s write is between
them in coherence. -/
theorem mutexFirst_not_default : ¬ bD.WCons mutexFirst :=
  not_default_of_raceFree mutexFirst_raceFree
    (not_coh_of (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- **Every update atomic rejects it too.** -/
theorem mutexFirst_not_all : ¬ allModel.pre (graphL mutexFirst) :=
  not_all_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **It does not tear in coherence.** -/
theorem mutexFirst_ntc : noTearCL mutexFirst = true := by decide +kernel

/-! ### So the mutex protects nothing -/

/-- The counter: an `i8`, block `6`. -/
def c1 : AccLoc := { blk := 6, off := 0, size := 1 }

/-- Its initializer: a plain `0`, in group `3`. -/
def ciQ : BReq Unit := .write .na 3 c1 [b8 0]

/-- `[0]`'s store in its critical section: a plain `1`, in group `4`. -/
def csQ : BReq Unit := .write .na 4 c1 [b8 1]

/-- `[1]`'s load in its critical section: plain, in group `5`. -/
def clQ : BReq (List Byte) := .read .na 5 c1

/-- The log with `[1]`'s load choice `c`: the mutex's init and the counter's (key `1`) by `[]`,
the spawns, `[0]`'s lock and store (key `2`), `[1]`'s lock and load. Events: the mutex's init
`⟨0, 0⟩` to `⟨0, 7⟩`, the counter's `⟨0, 8⟩`; `[0]`'s lock `⟨1, 0⟩` to `⟨1, 3⟩`, its store
`⟨1, 4⟩`; `[1]`'s lock `⟨2, 0⟩` to `⟨2, 3⟩`, its load `⟨2, 4⟩`. -/
def mutexRaceOf (c : clQ.Ch) : BLog Event :=
  [] ++ tagAccs [] (initQ.accs kInit) ++ tagAccs [] (ciQ.accs [1]) ++ [([], .spawn [0])] ++
    [([], .spawn [1])] ++ tagAccs [0] ((lockQ 1 1).accs cL0) ++ tagAccs [0] (csQ.accs [2]) ++
    tagAccs [1] ((lockQ 2 2).accs cL1) ++ tagAccs [1] (clQ.accs c)

/-- **The run under the rule**: `[1]`'s load reads poison and names no source. -/
def mutexRace : BLog Event := mutexRaceOf [(.poison, none)]

/-- **The run a mutex is for**: `[1]`'s load reads `[0]`'s store. -/
def mutexSeen : BLog Event := mutexRaceOf [(b8 1, some 2)]

/-- Its graph. -/
abbrev gM : Graph ByteMode ByteLoc Byte Empty := graphL mutexRace

/-- Happens-before in `gM`, over `rs20`. -/
abbrev hbM : Rel := (RC11.hb RC11.rs20).den gM

/-- **The guessing memory reaches the run.** -/
theorem mutexRace_greaches : bD.GReaches mutexRace () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] clQ
    [(.poison, none)] (greaches_req [1] (lockQ 2 2) cL1 (greaches_req [0] csQ [2]
      (greaches_req [0] (lockQ 1 1) cL0 (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
        (greaches_req [] ciQ [1] (greaches_req [] initQ kInit .nil)) fun _ h => by cases h)
        fun _ h => by cases h))))

/-- **The critical sections race**: the two locks do not synchronise (each reads the init's plain
store), so `[0]`'s store and `[1]`'s load are not ordered by happens-before. -/
theorem mutexRace_racy : ¬ gM.RaceFreeA RC11.rs20 :=
  racyA_of_check (by decide +kernel) (by decide +kernel)

/-- **`[1]`'s load is a racing read** (with `[0]`'s store, which it may see). -/
theorem mutexRace_loadRacy : gM.RacyRead hbM ⟨2, 4⟩ :=
  racyRead_of_rows (a := ⟨2, 4⟩) (b := ⟨1, 4⟩) (by decide +kernel) (by decide +kernel)
    (isRB_iff.mp (by decide +kernel)) (by decide +kernel)

/-- **So the default rejects the run in which the load reads the store**: a racing read names no
source under the rule. -/
theorem mutexSeen_not_default : ¬ bD.WCons mutexSeen := fun h => by
  have e : bD.graph mutexSeen = graphL mutexSeen := graph_eq' _ _ _
  obtain ⟨-, -, hrv, -⟩ := h
  rw [e] at hrv
  obtain ⟨hok, -⟩ := (Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs20 _)).mp hrv
  have hr : (graphL mutexSeen).RacyRead ((RC11.hb RC11.rs20).den (graphL mutexSeen)) ⟨2, 4⟩ :=
    racyRead_of_rows (a := ⟨2, 4⟩) (b := ⟨1, 4⟩) (by decide +kernel) (by decide +kernel)
      (isRB_iff.mp (by decide +kernel)) (by decide +kernel)
  have hrf : (graphL mutexSeen).rf ⟨2, 4⟩ = some ⟨1, 4⟩ := by decide +kernel
  have := (hok ⟨2, 4⟩ hr).1
  rw [hrf] at this
  cases this

/-- `gM` is well formed. -/
theorem wfM : gM.Wf := wfB_iff.mp (by decide +kernel)

/-- **Every racing read of `gM` names no source and reads poison**: the reads with a source are
the locks', which race with nothing. -/
theorem mutexRace_racyOk : ∀ r, gM.RacyRead hbM r →
    gM.rf r = none ∧ ∃ l, gM.lab r = some l ∧ poisonRead l :=
  racyOk_of_rows (okB := fun l => decide (l.rval? = some Byte.poison))
    (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`[1]`'s lock does not race**: the only writes its bytes may see are atomic, of its extent. -/
theorem mutexRace_lockNotRacy : ¬ gM.RacyRead hbM ⟨2, 0⟩ := fun h => by
  have e : evAt gM.events 16 = ⟨2, 0⟩ := by decide +kernel
  rw [← e] at h
  have := (racyAB_iff (thr := UpdNoneCheck.thrLog mutexRace) (rfL := UpdNoneCheck.rfLog mutexRace)
    (coL := NoTear.coLog mutexRace) (rs := RC11.rs20) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).mpr h
  revert this
  decide +kernel

/-- **LLVM's default rejects the run in which both threads hold the mutex** and the protected load
reads poison: the rule's revaluations of `gM` change the racing load only, so each keeps `[1]`'s
lock reading the init's byte with `[0]`'s lock's write between them in coherence, which update
atomicity rejects (`not_cohAny_of_between`). -/
theorem mutexRace_not_default : ¬ bD.WCons mutexRace := fun h => by
  have e : bD.graph mutexRace = gM := graph_eq' _ _ _
  obtain ⟨-, -, ⟨⟨-, G', -, hrv, hc⟩, -⟩⟩ := h
  rw [e, (RaceRule.raceVal_c11 RC11.rs20 _).racyReadR_eq] at hrv
  obtain ⟨hco, hrf, hlab⟩ := hrv
  have hu : G'.lab ⟨2, 0⟩ = gM.lab ⟨2, 0⟩ :=
    (hlab _).resolve_right fun h => mutexRace_lockNotRacy h.1
  have hs : G'.lab ⟨0, 0⟩ = gM.lab ⟨0, 0⟩ :=
    (hlab _).resolve_right fun h => absurd (isRB_iff.mpr h.1.1) (by decide +kernel)
  refine not_cohAny_of_between (u := ⟨2, 0⟩) (s := ⟨0, 0⟩) (w := ⟨1, 0⟩) hc.1.1.1
    ((Graph.has_iff _ _).mpr (by rw [hu]; decide +kernel)) (by rw [hs]; decide +kernel)
    ((hrf _ mutexRace_lockNotRacy).trans (by decide +kernel)) ?_ ?_ (by decide)
  · rw [hco]
    exact (show ((⟨0, 0⟩ : Eid), (⟨1, 0⟩ : Eid)) ∈ NoTear.coLog mutexRace by decide +kernel)
  · rw [hco]
    exact (show ((⟨1, 0⟩ : Eid), (⟨2, 0⟩ : Eid)) ∈ NoTear.coLog mutexRace by decide +kernel)

/-! ### Exchanges reading a store of another extent -/

/-- The low half of the lock word: an `i16` at offset `0` of block `5`. -/
def h2 : AccLoc := { blk := 5, off := 0, size := 2 }

/-- `S`: a `monotonic` `i32` store of `0` to `m4`, in group `0`. -/
def s4Q : BReq Unit := .write rlxM 0 m4 (List.replicate 4 (b8 0))

/-- A `seq_cst` exchange of `h2` writing `v` at byte 0, in group `g`. -/
def xhQ (g : Nat) (v : BitVec 8) : BReq (List Byte) :=
  .upd scM scM g h2 fun _ => some [b8 v, b8 0]

/-- `A`'s choice: both bytes read `S` (key `1`); it takes key `2`. -/
def cHA : (xhQ 1 1).Ch := ([(b8 0, some 1), (b8 0, some 1)], [2])

/-- `B`'s choice: both bytes read `S`; it takes key `3`, after `A`'s write. -/
def cHB : (xhQ 2 2).Ch := ([(b8 0, some 1), (b8 0, some 1)], [3])

/-- The log: `S` and the spawns by `[]`, `A` by `[0]`, `B` by `[1]`. Events: `S` `⟨0, 0⟩` to
`⟨0, 3⟩`; `A` `⟨1, 0⟩`, `⟨1, 1⟩`; `B` `⟨2, 0⟩`, `⟨2, 1⟩`. -/
def mixedU : BLog Event :=
  [] ++ tagAccs [] (s4Q.accs [1, 1, 1, 1]) ++ [([], .spawn [0])] ++ [([], .spawn [1])] ++
    tagAccs [0] ((xhQ 1 1).accs cHA) ++ tagAccs [1] ((xhQ 2 2).accs cHB)

/-- **The guessing memory reaches it.** -/
theorem mixedU_greaches : bD.GReaches mixedU () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] (xhQ 2 2) cHB
    (greaches_req [0] (xhQ 1 1) cHA (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
      (greaches_req [] s4Q [1, 1, 1, 1] .nil) fun _ h => by cases h) fun _ h => by cases h))

/-- **It has no race of either kind**: `S` happens before both exchanges, which are atomic and of
one extent. -/
theorem mixedU_raceFree : (graphL mixedU).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default rejects it**: each exchange is atomic towards the store it reads, of another
extent; `B` reads `S`, and `A`'s write is between them in coherence. -/
theorem mixedU_not_default : ¬ bD.WCons mixedU :=
  not_default_of_raceFree mixedU_raceFree
    (not_coh_of (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- **The per-access joint reading accepts it**: `S` is not of the exchanges' extent, so each is
read in two parts there. -/
theorem mixedU_accJ :
    cgC (Coh.catJ ByteMode.group ByteMode.idx RC11.rs20 llvmAccJ) mixedU = true := by
  decide +kernel

/-! ## Accepted by the default, as LangRef allows them -/

/-- `A`: a `monotonic` store of `0x0101` to `x2`, in group `0`. -/
def aQ : BReq Unit := .write rlxM 0 x2 [b8 1, b8 1]

/-! ### Two `monotonic` exchanges reading no write -/

/-- A `monotonic` exchange of `x2` writing `v` at both bytes, in group `g`. -/
def xmQ (g : Nat) (v : BitVec 8) : BReq (List Byte) :=
  .upd rlxM rlxM g x2 fun _ => some [b8 v, b8 v]

/-- `X`'s choice: both bytes read no write (poison); key `1`. -/
def cMX : (xmQ 1 1).Ch := ([(.poison, none), (.poison, none)], [1])

/-- `Y`'s choice: both bytes read no write; key `2`. -/
def cMY : (xmQ 2 2).Ch := ([(.poison, none), (.poison, none)], [2])

/-- The log: `X` by `[]`, `Y` by `[0]`, on memory no write initialised. Events: `X` `⟨0, 0⟩`,
`⟨0, 1⟩`; `Y` `⟨1, 0⟩`, `⟨1, 1⟩`. -/
def lostUMono : BLog Event :=
  [] ++ tagAccs [] ((xmQ 1 1).accs cMX) ++ tagAccs [0] ((xmQ 2 2).accs cMY)

/-- **The guessing memory reaches it.** -/
theorem lostUMono_greaches : bD.GReaches lostUMono () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] (xmQ 2 2) cMY
    (greaches_req [] (xmQ 1 1) cMX .nil)

/-- **It has no race of either kind.** -/
theorem lostUMono_raceFree : (graphL lostUMono).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts it**: no write happens before either exchange, nor does `X`'s write
before `Y` once `Y` reads it (`monotonic` does not synchronise; `LlvmUpdNoneOk`, `updNoneL`), so
both read `undef` (`c46feed:4155-4156`). -/
theorem lostUMono_default : bD.WCons lostUMono :=
  default_of_raceFree lostUMono_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updNoneL (by decide +kernel))

/-- **Every update atomic rejects it** (an update that reads no write is first in coherence, and
both cannot be), so that reading would drop a run LangRef allows. -/
theorem lostUMono_not_all : ¬ allModel.pre (graphL lostUMono) :=
  not_all_of_check (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- **It does not tear in coherence.** -/
theorem lostUMono_ntc : noTearCL lostUMono = true := by decide +kernel

/-! ### An `acquire` fence after an update that reads no write -/

/-- `W`: a `release` store of `0x0101` to `x2`, in group `0`. -/
def wRQ : BReq Unit := .write WholeJ.relM 0 x2 [b8 1, b8 1]

/-- `U`: an exchange of `x2` with mode `m` writing `0x0202`, in group `1`. -/
def uQ (m : AccMode) : BReq (List Byte) := .upd m m 1 x2 fun _ => some [b8 2, b8 2]

/-- `U`'s choice: both bytes read no write (poison); it takes key `2`, after `W`'s. -/
def cU (m : AccMode) : (uQ m).Ch := ([(.poison, none), (.poison, none)], [2])

/-- `F`: an `acquire` fence, in group `2`. -/
def fQ : BReq Unit := .fence acqM 2 { blk := 0, off := 0, size := 0 }

/-- The log: thread `[]` spawns `[0]`, then stores `W` (key `1`); `[0]` runs a `monotonic` `U`,
reading no write, then `F`. Events: the spawn `⟨0, 0⟩`, `W` `⟨0, 1⟩`, `⟨0, 2⟩`; `U` `⟨1, 0⟩`,
`⟨1, 1⟩`; `F` `⟨1, 2⟩`. -/
def fenceAfter : BLog Event :=
  [] ++ [([], .spawn [0])] ++ tagAccs [] (wRQ.accs [1]) ++ tagAccs [0] ((uQ rlxM).accs (cU rlxM)) ++
    tagAccs [0] (fQ.accs ())

/-- The same with `U` `acquire` and no fence. -/
def acqU : BLog Event :=
  [] ++ [([], .spawn [0])] ++ tagAccs [] (wRQ.accs [1]) ++ tagAccs [0] ((uQ acqM).accs (cU acqM))

/-- **The guessing memory reaches them.** -/
theorem fenceAfter_greaches : bD.GReaches fenceAfter () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] fQ ()
    (greaches_req [0] (uQ rlxM) (cU rlxM) (greaches_req [] wRQ [1]
      (.pool [] (.spawn [0]) .nil fun _ h => by cases h)))

theorem acqU_greaches : bD.GReaches acqU () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] (uQ acqM)
    (cU acqM) (greaches_req [] wRQ [1] (.pool [] (.spawn [0]) .nil fun _ h => by cases h))

/-- **They have no race of either kind**: `W` and `U` are atomic and of one extent. -/
theorem fenceAfter_raceFree : (graphL fenceAfter).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

theorem acqU_raceFree : (graphL acqU).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts the fence after the update**: read from `W`, its coherence
predecessor, `U` makes `W` happen before `F`, not before `U`, so no write happens before `U` and
it may read `undef` (`c46feed:4155-4156`; `LlvmUpdNoneOk`, `updNoneL`). -/
theorem fenceAfter_default : bD.WCons fenceAfter :=
  default_of_raceFree fenceAfter_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updNoneL (by decide +kernel))

/-- **It rejects an `acquire` update in its place**: read from `W`, which releases, `U`
synchronises with it, so `W` happens before `U`, which then cannot read no write. -/
theorem acqU_not_default : ¬ bD.WCons acqU := fun h =>
  not_updNoneOk_of_updNoneBadL (by decide +kernel) (rule_of_default h).2

/-- **Its model accepts the `acquire` update reading no write**: the rejection is the condition
beside the rule. -/
theorem acqU_coh :
    (llvmBinding (llvmDefaultModel (O := Empty)) (llvmRaceRule RC11.rs20) (fun _ : Event => none)).WCons acqU :=
  wcons_coh_of (by decide +kernel) (by decide +kernel)

/-! ### A load whose second byte reads no write -/

/-- `R`: a `monotonic` load of `x2`, in group `1`. -/
def rnQ : BReq (List Byte) := .read rlxM 1 x2

/-- `R`'s choice: byte 0 reads `A`'s `1` (key `1`), byte 1 no write (poison). -/
def cRN : rnQ.Ch := [(b8 1, some 1), (.poison, none)]

/-- The log: `A` by `[]` (key `1`), `R` by `[0]`. -/
def tornNone : BLog Event := [] ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [0] (rnQ.accs cRN)

/-- **The guessing memory reaches it.** -/
theorem tornNone_greaches : bD.GReaches tornNone () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] rnQ cRN
    (greaches_req [] aQ [1] .nil)

/-- **It has no race of either kind.** -/
theorem tornNone_raceFree : (graphL tornNone).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts it**: byte 1 reads no write, `undef` by `c46feed:4155-4156`, which the
tearing rule exempts (`c46feed:4165-4168`, "or return `undef`"). -/
theorem tornNone_default : bD.WCons tornNone :=
  default_of_raceFree tornNone_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updFirstL (by decide +kernel))

/-- **It does not tear in coherence.** -/
theorem tornNone_ntc : noTearCL tornNone = true := by decide +kernel

/-! ### Loads of never-written memory beside an atomic store -/

/-- `R1` and `R2`: `monotonic` loads of `x2`, in groups `1` and `2`. -/
def bQ (g : Nat) : BReq (List Byte) := .read rlxM g x2

/-- A load's choice: both bytes read no write (poison). -/
def cNoW (g : Nat) : (bQ g).Ch := [(.poison, none), (.poison, none)]

/-- A load's choice: both bytes read `A`'s `1` (key `1`). -/
def cSeesA (g : Nat) : (bQ g).Ch := [(b8 1, some 1), (b8 1, some 1)]

/-- The log: `A` by `[]` (key `1`), then `R1` and `R2` by `[0]`, with choices `c1` and `c2`.
Events: `A` `⟨0, 0⟩`, `⟨0, 1⟩`; `R1` `⟨1, 0⟩`, `⟨1, 1⟩`; `R2` `⟨1, 2⟩`, `⟨1, 3⟩`. -/
def beside (c1 : (bQ 1).Ch) (c2 : (bQ 2).Ch) : BLog Event :=
  [] ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [0] ((bQ 1).accs c1) ++ tagAccs [0] ((bQ 2).accs c2)

/-- **The guessing memory reaches them.** -/
theorem beside_greaches (c1 : (bQ 1).Ch) (c2 : (bQ 2).Ch) : bD.GReaches (beside c1 c2) () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0]
    (bQ 2) c2 (greaches_req [0] (bQ 1) c1 (greaches_req [] aQ [1] .nil))

/-- **Both loads read no write**: accepted, so each may read `undef` (poison here) though an atomic
store it could read is there. -/
theorem beside_none_default : bD.WCons (beside (cNoW 1) (cNoW 2)) :=
  default_of_raceFree (raceFreeA_of_check (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (updNoneOk_of_updFirstL (by decide +kernel))

/-- **The first reads no write, the second `A`**: accepted. -/
theorem beside_noneA_default : bD.WCons (beside (cNoW 1) (cSeesA 2)) :=
  default_of_raceFree (raceFreeA_of_check (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (updNoneOk_of_updFirstL (by decide +kernel))

/-- **Both read `A`**: accepted. -/
theorem beside_AA_default : bD.WCons (beside (cSeesA 1) (cSeesA 2)) :=
  default_of_raceFree (raceFreeA_of_check (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (updNoneOk_of_updFirstL (by decide +kernel))

/-- **The first reads `A`, the second no write**: rejected (coherence: `R1` reads `A`, which the
no-write source of `R2`, after it, precedes). -/
theorem beside_Anone_not_default : ¬ bD.WCons (beside (cSeesA 1) (cNoW 2)) :=
  not_default_of_raceFree (raceFreeA_of_check (by decide +kernel) (by decide +kernel))
    (not_coh_of (not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-! ### A racing byte next to a sourced byte -/

/-- `W0`: a plain `i8` store of `5` to byte 0 of `x2`, in group `1`. -/
def w0Q : BReq Unit := .write .na 1 { blk := 3, off := 0, size := 1 } [b8 5]

/-- `R`: a `monotonic` load of `x2`, in group `2`. -/
def rrQ : BReq (List Byte) := .read rlxM 2 x2

/-- `R`'s choice under the rule: byte 0 poison with no source, byte 1 `A`'s `1` (key `1`). -/
def cRR : rrQ.Ch := [(.poison, none), (b8 1, some 1)]

/-- The log: `A` by `[]` (key `1`), `W0` by `[0]` (key `2`), `R` by `[1]`. Events: `A` `⟨0, 0⟩`,
`⟨0, 1⟩`; `W0` `⟨1, 0⟩`; `R` `⟨2, 0⟩`, `⟨2, 1⟩`. -/
def raceNext : BLog Event :=
  [] ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [0] (w0Q.accs [2]) ++ tagAccs [1] (rrQ.accs cRR)

/-- Its graph. -/
abbrev gN : Graph ByteMode ByteLoc Byte Empty := graphL raceNext

/-- **The guessing memory reaches it.** -/
theorem raceNext_greaches : bD.GReaches raceNext () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] rrQ cRR
    (greaches_req [0] w0Q [2] (greaches_req [] aQ [1] .nil))

/-- **`R`'s byte 0 is a racing read**: it may see `A`'s byte 0 and `W0`, which race. -/
theorem raceNext_racy0 : gN.RacyRead ((RC11.hb RC11.rs20).den gN) ⟨2, 0⟩ :=
  racyRead_of_rows (a := ⟨0, 0⟩) (b := ⟨1, 0⟩) (by decide +kernel) (by decide +kernel)
    (isRB_iff.mp (by decide +kernel)) (by decide +kernel)

/-- **LLVM's default accepts it**: byte 0 races, so it reads poison and
names no source, and the model accepts the graph as it is (no write happens before byte 0); byte 1
reads `A`, and its other byte reads no write. -/
theorem raceNext_default : bD.WCons raceNext := by
  have e : bD.graph raceNext = gN := graph_eq' _ _ _
  have h := wcons_coh_of (L := raceNext) (by decide +kernel) (by decide +kernel)
  have h1 := h.1
  have h2 := h.2
  rw [graph_eq'] at h1 h2
  have hok : ∀ r, gN.RacyRead ((RC11.hb RC11.rs20).den gN) r →
      gN.rf r = none ∧ ∃ l, gN.lab r = some l ∧ poisonRead l :=
    racyOk_of_rows (okB := fun l => decide (l.rval? = some Byte.poison))
      (fun _ => decide_eq_true_iff) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_, trivial, ?_, ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact (Graph.raceRuleOk_iff_raceValOk (RaceRule.raceVal_c11 RC11.rs20 _)).mpr ⟨hok, gN, h1, Graph.RevalAt.refl _ _, h2⟩
  · rw [e]; exact updNoneOk_of_updFirstL (by decide +kernel)

/-- **It does not tear in coherence.** -/
theorem raceNext_ntc : noTearCL raceNext = true := by decide +kernel

/-! ### A shadowed write -/

/-- `W′`: a plain `i8` store of `5` to byte 0 of `x2`, in group `1`. -/
def wpQ : BReq Unit := .write .na 1 { blk := 3, off := 0, size := 1 } [b8 5]

/-- `R`: a `monotonic` load of `x2`, in group `2`. -/
def rsQ : BReq (List Byte) := .read rlxM 2 x2

/-- `R`'s choice: byte 0 reads `W′`'s `5` (key `2`), byte 1 `W`'s `1` (key `1`). -/
def cRS : rsQ.Ch := [(b8 5, some 2), (b8 1, some 1)]

/-- The log: `W` (`aQ`, key `1`), `W′` (key `2`) and the spawn of `[0]` by `[]`, `R` by `[0]`. -/
def shadow : BLog Event :=
  [] ++ tagAccs [] (aQ.accs [1]) ++ tagAccs [] (wpQ.accs [2]) ++ [([], .spawn [0])] ++
    tagAccs [0] (rsQ.accs cRS)

/-- **The guessing memory reaches it.** -/
theorem shadow_greaches : bD.GReaches shadow () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [0] rsQ cRS
    (.pool [] (.spawn [0]) (greaches_req [] wpQ [2] (greaches_req [] aQ [1] .nil))
      fun _ h => by cases h)

/-- **It has no race of either kind**: everything is ordered by program order and the spawn. -/
theorem shadow_raceFree : (graphL shadow).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts it**: `W` happens before `W′`, which happens before `R`, so `R`'s byte
0 may not see `W` and the tearing rule asks nothing of it. -/
theorem shadow_default : bD.WCons shadow :=
  default_of_raceFree shadow_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updFirstL (by decide +kernel))

/-- **It does not tear in coherence**: `W′` is coherence-after `W`'s byte 0, not before. -/
theorem shadow_ntc : noTearCL shadow = true := by decide +kernel

/-! ### A failed `cmpxchg` that reads a plain write -/

/-- The lock word stored plainly as held: `1`, in group `0`. -/
def heldQ : BReq Unit := .write .na 0 m4 [b8 1, b8 0, b8 0, b8 0]

/-- Another thread stores `0` to it, `release`, in group `1`. -/
def relQ : BReq Unit := .write WholeJ.relM 1 m4 (List.replicate 4 (b8 0))

/-- `pthread_mutex_trylock`'s `cmpxchg` from `0` to `2` (`acquire`, `monotonic` on failure), in
group `2`. -/
def tryQ : BReq (List Byte) := .upd acqM rlxM 2 m4 (casF 2)

/-- It reads the held word (key `1`), so it fails and writes nothing. -/
def cTry : tryQ.Ch := ([(b8 1, some 1), (b8 0, some 1), (b8 0, some 1), (b8 0, some 1)], [3])

/-- The log: the held word (key `1`) and the spawns by `[]`, the store of `0` by `[0]` (key `2`),
the `cmpxchg` by `[1]`. -/
def casFail : BLog Event :=
  [] ++ tagAccs [] (heldQ.accs [1, 1, 1, 1]) ++ [([], .spawn [0])] ++ [([], .spawn [1])] ++
    tagAccs [0] (relQ.accs [2]) ++ tagAccs [1] (tryQ.accs cTry)

/-- **The `cmpxchg` logs reads**, at its failure mode. -/
example : tryQ.accs cTry = (List.range 4).map fun i =>
    .read (m4.byte i) (if i = 0 then b8 1 else b8 0) (BReq.bm rlxM 2 m4 i, some 1, none) := by
  decide +kernel

/-- **The guessing memory reaches it.** -/
theorem casFail_greaches : bD.GReaches casFail () :=
  greaches_req (sm := smD) (race := (llvmRaceRule RC11.rs20)) (obs := fun _ : Event => none) [1] tryQ cTry
    (greaches_req [0] relQ [2] (.pool [] (.spawn [1]) (.pool [] (.spawn [0])
      (greaches_req [] heldQ [1, 1, 1, 1] .nil) fun _ h => by cases h) fun _ h => by cases h))

/-- **It has no race of either kind.** -/
theorem casFail_raceFree : (graphL casFail).RaceFreeA RC11.rs20 :=
  raceFreeA_of_check (by decide +kernel) (by decide +kernel)

/-- **LLVM's default accepts it**: a failed `cmpxchg` is an atomic load
(`c46feed:12711-12713`), which may read the plain write while the `release` store, not happening
before it, is later in coherence. -/
theorem casFail_default : bD.WCons casFail :=
  default_of_raceFree casFail_raceFree (by decide +kernel) (by decide +kernel)
    (updNoneOk_of_updFirstL (by decide +kernel))

/-- **Every update atomic accepts it too**: it has no update. -/
theorem casFail_all : (Coh.cat RC11.rs20).cons .anyValue (graphL casFail) :=
  FVM.Concurrency.Check.cons_of_check (by decide +kernel) (by decide +kernel)

/-- **It does not tear in coherence.** -/
theorem casFail_ntc : noTearCL casFail = true := by decide +kernel

/-! ## `LlvmUpdNoneOk` is not closed under prefixes of a log -/

/-- `P`: a plain `i16` store of `0x0303` to `x2`, in group `2`. -/
def pQ : BReq Unit := .write .na 2 x2 [b8 3, b8 3]

/-- `acqU`, then thread `[]` spawns `[1]`, which stores `P` (key `3`): `P` races with `U`. -/
def racyLog : BLog Event := acqU ++ [([], .spawn [1])] ++ tagAccs [1] (pQ.accs [3, 3])

/-- **An update that races in the whole log is constrained in a prefix**: in `racyLog` `U` may see
`P`, a plain write that races with it, so `U` races and the condition asks nothing of it; in its
prefix `acqU`, without `P`, `U` does not race, reads `W` once it reads its predecessor, and
synchronises with it. -/
theorem updNone_prefix_racy :
    acqU <+: racyLog ∧ LlvmUpdNoneOk (O := Empty) (graphL racyLog) ∧
      ¬ LlvmUpdNoneOk (O := Empty) (graphL acqU) :=
  ⟨by unfold racyLog; exact ⟨_, (List.append_assoc _ _ _).symm⟩,
    updNoneOk_of_updNoneL (by decide +kernel),
    not_updNoneOk_of_updNoneBadL (by decide +kernel)⟩

/-- `W₀`: a `monotonic` store of `0x0000` to `x2`, in group `0`. -/
def w0R : BReq Unit := .write rlxM 0 x2 [b8 0, b8 0]

/-- `U` `acquire`, reading no write, at key `3`. -/
def cU3 : (uQ acqM).Ch := ([(.poison, none), (.poison, none)], [3])

/-- `W`, `release`, at key `2`. -/
def wR2 : BReq Unit := .write WholeJ.relM 2 x2 [b8 1, b8 1]

/-- The prefix: thread `[]` spawns `[0]`, stores `W₀` (key `1`); `[0]` runs `U` (key `3`). -/
def preCo : BLog Event :=
  [] ++ [([], .spawn [0])] ++ tagAccs [] (w0R.accs [1]) ++ tagAccs [0] ((uQ acqM).accs cU3)

/-- The whole log: then thread `[]` spawns `[1]`, which stores `W` at key `2`, coherence-between
`W₀` and `U`. -/
def wholeCo : BLog Event := preCo ++ [([], .spawn [1])] ++ tagAccs [1] (wR2.accs [2])

/-- **A write logged after an update can become its predecessor**: in `preCo` `U`'s
coherence-immediate predecessor is `W₀`, `monotonic`, so reading it `U` synchronises with nothing;
in `wholeCo` it is `W`, which releases, so reading it `U` synchronises with it. -/
theorem updNone_prefix_co :
    preCo <+: wholeCo ∧ LlvmUpdNoneOk (O := Empty) (graphL preCo) ∧
      ¬ LlvmUpdNoneOk (O := Empty) (graphL wholeCo) :=
  ⟨by unfold wholeCo; exact ⟨_, (List.append_assoc _ _ _).symm⟩,
    updNoneOk_of_updNoneL (by decide +kernel),
    not_updNoneOk_of_updNoneBadL (by decide +kernel)⟩

end LLVM2Lean.Tests.IR.Concurrency.Bind.AtomicSources
