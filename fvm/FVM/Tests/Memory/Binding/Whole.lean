import FVM.Libraries.Memory.Binding.Whole
import FVM.Tests.Memory.Binding.Reorder

/-!
# Tests of `FVM.Libraries.Memory.Binding.Whole`: the whole-run judgement on the toy binding

* **A log the whole-run judgement accepts and the in-order one rejects** (`logR`): thread `[0]`
  reads `2` from the main thread's write, which comes later in the log. The graph of the whole log
  is SC-consistent; its prefix that ends at the read names a write it does not have.
* **Undefined behaviour under the whole-run judgement**: on `badJ`
  (`FVM.Tests.Memory.Binding.Pool`), the run with the bad join before the child's write (`logB'`, a
  run of arbitrary continuation by the closure under common-thread re-orderings,
  `FVM.Libraries.Memory.Binding.Reorder`) is consistent as a whole, so it is a UB behaviour
  (`BehavesW.ub`); every in-order behaviour is a whole-run one (`Behaves.whole`), and the whole-run
  UB is what arbitrary continuation reports (`reportsW_iff`).
* **Arbitrary continuation is sound for the whole-run judgement** (`arb_sound_whole`) on `exitW`,
  which has no UB: a run of a replacement of its UB steps consistent as a whole is one of its runs.
* **Lawful under the whole-run judgement** (`Lawful.lawfulW`): the toy bound to SC, with
  one-thread agreement read on whole logs.
* **Prefix-reachability by common-thread re-orderings is false** for the toy bound to SC
  (`not_prefixReachable`): two failed joins of one thread for the same reason are not ordered by
  the graph, but every common-thread re-ordering keeps their order, and the read before the first
  comes before the write after the second, which it reads (`logF`).
* **A failed join is ordered before the creation of the thread it names** (`logE`): a read before
  it cannot see that thread's write in an SC-consistent graph, so the whole-run judgement does not
  report a UB no SC run has.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Whole

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang
open FVM.Tests.Memory.Binding.Reorder

/-! ## Whole versus in order -/

/-- Thread `[0]` reads `2` from key `1`, the main thread's write of `2` with key `1`, which comes
after it in the log. -/
def logR : Lg :=
  [([], .spawn [0]), ([0], .mem (.read 0 2 (.plain, some 1))), ([], .mem (.write 0 2 (.plain, some 1)))]

/-- **Consistent as a whole, not in order.** -/
example : B.WCons logR ∧ ¬ B.Cons logR := by
  refine ⟨cg_of_cgB (by decide +kernel), fun h => ?_⟩
  exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
    (key := PoolEv.key B.wkey) (r := ⟨1, 0⟩) (by decide +kernel) (h 2).1

/-- **A bad join the graph cannot see**: thread `[0]` reads `x = 1` from thread `[0,1]`'s write,
then joins `[0,1]`, which thread `[1]` creates only later in the log: a bad join, UB. -/
def logE : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([0], .mem (.read 0 1 (.plain, some 1))),
   ([0], .badJoin [0, 1] .absent), ([1], .spawn [0, 1]), ([0, 1], .mem (.write 0 1 (.plain, some 1)))]

/-- **The whole-run judgement does not report its UB**: the failed join is ordered before the
creation of `[0,1]` (`Lab.early`, `Graph.badE`), so the read, before the join, cannot see
`[0,1]`'s write in an SC-consistent graph: the log is not consistent as a whole. (Before that
edge, its graph was SC-consistent, and the whole-run judgement reported a UB no SC run has.) -/
example : ¬ B.WCons logE := by
  rintro ⟨hW, hpre, -⟩
  -- the model threads: the main thread `0`, `[0]` `1`, `[1]` `2`, `[0,1]` `6`
  have hac := (toy_lawful (O := Empty)).trunc_exact.porf.porf _ hW hpre
  have h1 : (B.graph logE).lab ⟨1, 1⟩ = some (.early 6) := by decide +kernel
  have h2 : (B.graph logE).lab ⟨2, 0⟩ = some (.spawn 6) := by decide +kernel
  have h3 : (B.graph logE).mem ⟨6, 0⟩ := by decide +kernel
  have h4 : (B.graph logE).rf ⟨1, 0⟩ = some ⟨6, 0⟩ := by decide +kernel
  have h5 : (B.graph logE).mem ⟨1, 1⟩ := by decide +kernel
  -- the failed join, the creation, the write, the read, the failed join
  have e1 : (B.graph logE).porf ⟨1, 1⟩ ⟨2, 0⟩ :=
    .inl (.single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inr (.inl (.inl ⟨6, h1, h2⟩))))))))
  have e2 : (B.graph logE).porf ⟨2, 0⟩ ⟨6, 0⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨h2, h3⟩))))
  have e3 : (B.graph logE).porf ⟨6, 0⟩ ⟨1, 0⟩ := .inr h4
  have e4 : (B.graph logE).porf ⟨1, 0⟩ ⟨1, 1⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, h5⟩)))
  exact hac _ (.tail (.tail (.tail (.single e1) e2) e3) e4)

/-- **A self-join is consistent**: its failed join orders nothing (no label), so a run that ends
in it can be reported (with the join's label, the self-join was ordered after itself and no run
ending in it was consistent). -/
example : B.WCons [((Tid.root : Tid), (.badJoin Tid.root .self : PoolEv Empty _))] :=
  cg_of_cgB (by decide +kernel)

/-! ## Undefined behaviour -/

/-- The re-ordered run of `badJ` is consistent as a whole. -/
theorem wcons_logB' : B.WCons logB' := cg_of_cgB (by decide +kernel)

/-- **The run with the bad join before the child's write is undefined behaviour** under the
whole-run judgement. -/
example : ∃ i f, B.BehavesW badJ pick poB .m0 logB' (.ub i f) := by
  obtain ⟨i, f, hk, hf⟩ := faultRun_logB'
  exact ⟨i, f, .ub hk hf wcons_logB'⟩

/-- **Every in-order behaviour is a whole-run one**: the bad join, reported in order. -/
example : ∃ L i f, B.BehavesW badJ pick poB .m0 L (.ub i f) := by
  obtain ⟨L, i, f, h⟩ := (B.reports_iff).mp reports_stop
  exact ⟨L, i, f, Binding.Behaves.whole h⟩

/-- **Arbitrary continuation reports it** under the whole-run judgement. -/
example : PostUB.Reports (ε := Empty) .arb B.wholeModel BP poB (B.initCfg .m0) := by
  obtain ⟨L, i, f, h⟩ := (B.reports_iff).mp reports_stop
  exact Binding.reportsW_iff.mpr ⟨L, i, f, Binding.Behaves.whole h⟩

/-! ## Soundness -/

/-- **Arbitrary continuation is sound for the whole-run judgement**: `exitW` has no UB, so a run
of any replacement of its UB steps that is consistent as a whole is a run of `exitW`. -/
example (g : Tid → XCtl → Bool → Next BX.TSt BX.LMem XCtl Nat) (L : Lg)
    (k : Cfg BX.TSt BX.LMem Empty XCtl Nat)
    (h : Reach { BX.prog exitW pick with step := (BX.prog exitW pick).replWith g } poX
      (BX.initCfg .m0) L k) (hw : BX.WCons L) :
    Reach (BX.prog exitW pick) poX (BX.initCfg .m0) L k :=
  (Binding.arb_sound_whole (Prog.replWith_repl _ g) (exitW_no_ub _)).1 L k h hw

/-! ## Prefix-reachability by common-thread re-orderings is false -/

/-- **Two failed joins of one thread for the same reason**: `[0]` reads `x = 1` from `[1]`'s
write, then joins `[2]`, never created; `[1]` joins `[2]`, then writes. -/
def logF : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([0], .mem (.read 0 1 (.plain, some 1))),
    ([0], .badJoin [2] .absent), ([1], .badJoin [2] .absent),
    ([1], .mem (.write 0 1 (.plain, some 1)))]

/-- **The log is consistent as a whole**: the graph does not order the two failed joins. -/
theorem wcons_logF : B.WCons logF := cg_of_cgB (by decide +kernel)

/-- The prefix with the first spawn and the read names a write it does not have. -/
theorem not_wcons_F2 : ¬ B.WCons (logF.take 1 ++ [logF[2]]) := by
  rintro ⟨hW, -⟩
  exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
    (key := PoolEv.key B.wkey) (r := ⟨1, 0⟩) (by decide +kernel) hW

/-- The prefix with both spawns and the read names a write it does not have. -/
theorem not_wcons_F3 : ¬ B.WCons (logF.take 3) := by
  rintro ⟨hW, -⟩
  exact not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc)
    (key := PoolEv.key B.wkey) (r := ⟨1, 0⟩) (by decide +kernel) hW

/-- Every split of a list into the items before one, the item, and the items after it. -/
def splits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | a :: l => ([], a, l) :: (splits l).map fun s => (a :: s.1, s.2.1, s.2.2)

theorem mem_splits {α : Type} : ∀ (A : List α) {a : α} {B : List α}, (A, a, B) ∈ splits (A ++ a :: B)
  | [], _, _ => by simp [splits]
  | c :: A, a, B => by
    simp only [List.cons_append, splits, List.mem_cons, List.mem_map]
    exact .inr ⟨_, mem_splits A, rfl⟩

/-- Two entries about no common thread among `ts`. -/
def apartOn (ts : List Tid) (a d : Ev Empty (Access Nat Nat (AM Mode))) : Bool :=
  ts.all fun t => !(about t a && about t d)

theorem apartOn_of {ts : List Tid} {a d : Ev Empty (Access Nat Nat (AM Mode))}
    (h : Apart about a d) : apartOn ts a d = true := by
  simp only [apartOn, List.all_eq_true]
  intro t _
  cases ha : about t a
  · simp
  · simp [h t ha]

/-- **The prefixes of length `k` of the common-thread re-orderings of a log**, over-approximated:
the first entry is one apart, on the threads `ts`, from every entry before it in the log
(`SameProj.cons_split`). -/
def commonPrefixes (ts : List Tid) : Nat → Lg → List Lg
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | k + 1, c :: l => ((splits (c :: l)).filter fun s => s.1.all (apartOn ts s.2.1)).flatMap
      fun s => (commonPrefixes ts k (s.1 ++ s.2.2)).map (s.2.1 :: ·)

/-- **Every prefix of a common-thread re-ordering is one of them.** -/
theorem take_mem_commonPrefixes (ts : List Tid) :
    ∀ (k : Nat) {L L' : Lg}, SameCommon L L' → L'.take k ∈ commonPrefixes ts k L
  | 0, _, _, _ => by simp [commonPrefixes]
  | k + 1, L, [], h => by
    have hp : L.Perm [] := SameProj.perm (ab := about) Prod.fst (fun e => by simp [about]) h
    rw [List.perm_nil.mp hp]
    simp [commonPrefixes]
  | k + 1, L, a :: L', h => by
    obtain ⟨A, B, rfl, hA, h'⟩ :=
      SameProj.cons_split (ab := about) Prod.fst (fun e => by simp [about]) h
    have ih := take_mem_commonPrefixes ts k h'
    obtain ⟨c, l, hcl⟩ : ∃ c l, A ++ a :: B = c :: l := by
      cases A <;> exact ⟨_, _, rfl⟩
    rw [List.take_succ_cons, hcl, commonPrefixes, ← hcl]
    refine List.mem_flatMap.mpr ⟨(A, a, B), List.mem_filter.mpr ⟨mem_splits A, ?_⟩,
      List.mem_map.mpr ⟨_, ih, rfl⟩⟩
    exact List.all_eq_true.mpr fun d hd => apartOn_of (hA d hd)

/-- **No common-thread re-ordering of `logF` is consistent in order**: every one starts with the
first spawn and the read, or with both spawns and the read (`commonPrefixes`), and both prefixes
name the write they read, which comes after the second failed join. -/
theorem not_prefixReachable : ¬ PrefixReachableBy SameCommon B.WCons := by
  intro h
  obtain ⟨L', hs, hp⟩ := h logF wcons_logF
  have hm := take_mem_commonPrefixes [[], [0], [1], [2]] 3 hs
  have key : ∀ q ∈ commonPrefixes [[], [0], [1], [2]] 3 logF,
      q = logF.take 3 ∨ q.take 2 = logF.take 1 ++ [logF[2]] := by decide +kernel
  rcases key _ hm with h3 | h2
  · exact not_wcons_F3 (h3 ▸ hp 3)
  · rw [List.take_take, show min 2 3 = 2 from rfl] at h2
    exact not_wcons_F2 (h2 ▸ hp 2)

/-! ## Lawful under the whole-run judgement -/

/-- **The toy bound to SC is lawful under the whole-run judgement** (`Lawful.lawfulW`: its model
is truncation-exact, so on one thread the two judgements agree). -/
example : B.LawfulW := inferInstance

/-- **One-thread agreement under the whole-run judgement**: the sequential memory's run answering
`x := 1; r := x` with `1` is a guessing run whose log is consistent as a whole. -/
example : ∃ m H, B.GRun .root B.init [] (Toy.tr 1) m H ∧ B.WCons H :=
  (Binding.LawfulW.one_thread (b := B) (Toy.tr 1)).mp Toy.seq1

/-- **And no guessing run answering `2` is consistent as a whole.** -/
example : ¬ ∃ m H, B.GRun .root B.init [] (Toy.tr 2) m H ∧ B.WCons H :=
  fun h => Toy.not_seq2 ((Binding.LawfulW.one_thread (b := B) (Toy.tr 2)).mpr h)

end FVM.Tests.Memory.Binding.Whole
