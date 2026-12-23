import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Tests.Memory.Binding.RC11

/-!
# The toy language bound to coherence-only, lawful under the whole-run judgement

The tests of `FVM.Libraries.Memory.WeakModels.Extension.Coh`. The toy language with five access
modes (`ToyRC11.Mode`) bound to coherence-only over registers that start at `0`
(`Coh.splitInit (fun _ => 0) rs`), for a release sequence that only loops at a sink. Coherence-only
is fit for the toy under the whole-run judgement (`model_okW`: extensible by a sink, `Coh.snoc_pre`;
one thread sees the latest write, `Coh.seesLatest_of_graph`), so the binding is lawful under it
(`toy_lawfulW`, `ToyLang.binding_lawfulW`), with either release sequence.

**Load buffering** (`lb`): the main thread spawns `[0]`, reads `x` and writes `y := 1`; `[0]` reads
`y` and writes `x := 1`, all relaxed. In the run `logLB` each read returns `1`, the main thread's
from `[0]`'s write of `x`, which comes later in the log.

* The pool computes the run (`run_lb`), and it is a behaviour under the whole-run judgement
  (`lb_behaviour`): its graph is coherence-only consistent (`lb_whole`).
* The in-order judgement rejects it (`lb_not_cons`): the prefix that ends at the main thread's read
  names a write it does not have.
* RC11 rejects it as a whole (`lb_not_rc11`): its graph has a `po ∪ rf` cycle (`lb_cycle`), so
  coherence-only is not truncation-exact (`not_truncExact`) and the binding is not lawful in order
  (`not_lawful`).
* **The infinite form** on a log's stream is the whole-run judgement (`Binding.infCons_ofList`,
  with `Coh.cons_restrict` and `Coh.readsEvents`): the stream of `logLB` is consistent.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.ToyCoh

open FVM FVM.Memory FVM.Concurrency Graph
  FVM.Tests.Memory.Binding.ToyLang
open FVM.Tests.Memory.Binding.ToyRC11 (Mode mpPick)
open FVM.Tests.Memory.Binding (okLog reach_of_okLog)
open FVM.Concurrency.Check (mkG wfB okB consB coOf wfB_iff cons_of_check)

variable {O : Type}

/-- The model: coherence-only over the release sequence `rs`, on registers that start at `0`. -/
abbrev model (rs : RE Mode Nat Nat O) : SplitModel Mode Nat Nat O :=
  Coh.splitInit (fun _ => 0) rs

/-- **Coherence-only with initial values is fit for the toy under the whole-run judgement**, for a
release sequence that only loops at a sink. -/
theorem model_okW {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) : ModelOkW (model rs) where
  fin_of_pre _ _ := trivial
  pre_empty G _ hm := ⟨Cat.cons_empty _ _ ‹_› hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (mem_of_lab hl) (hm r)⟩
  snoc_pre := Coh.snoc_pre hrs
  seesLatest := Coh.seesLatest_of_graph

/-- **The toy bound to coherence-only on many threads**, races undefined behaviour (a rule of
C11's shape over `rs`, every race an error of kind `ub`). -/
abbrev toy (rs : RE Mode Nat Nat O) : Binding (Req Mode) Empty O Mode Nat Nat O :=
  binding (model rs) (RaceRule.c11 rs .model fun _ _ => some .ub)

/-- **The toy bound to coherence-only is lawful under the whole-run judgement.** -/
theorem toy_lawfulW {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) : (toy rs).LawfulW :=
  binding_lawfulW (model_okW hrs)

/-- with the C++11 release sequence -/
instance toy11_lawfulW : (toy (O := O) RC11.rs11).LawfulW := toy_lawfulW RC11.rs11_loops

/-- with the C++20 release sequence -/
instance toy20_lawfulW : (toy (O := O) RC11.rs20).LawfulW := toy_lawfulW RC11.rs20_loops

/-! ## One-thread agreement -/

/-- **A consistent guessing run answers `1`** to `x := 1; r := x`, judged as a whole. -/
example : ∃ m H, (toy (O := Empty) RC11.rs11).GRun .root (toy RC11.rs11).init []
    (ToyRC11.tr 1) m H ∧ (toy RC11.rs11).WCons H :=
  (toy11_lawfulW.one_thread (ToyRC11.tr 1)).mp ToyRC11.seq1

/-- **No consistent guessing run answers `2`.** -/
example : ¬ ∃ m H, (toy (O := Empty) RC11.rs11).GRun .root (toy RC11.rs11).init []
    (ToyRC11.tr 2) m H ∧ (toy RC11.rs11).WCons H :=
  fun h => ToyRC11.not_seq2 ((toy11_lawfulW.one_thread (ToyRC11.tr 2)).mpr h)

/-! ## Load buffering -/

/-- The toy bound to coherence-only with the C++11 release sequence, with no own events. -/
abbrev T : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy RC11.rs11

/-- The logs of the toy. -/
abbrev Lg := TLog Mode Empty

instance : DecidableEq (Access Nat Nat T.AMd) :=
  inferInstanceAs (DecidableEq (Access Nat Nat (AM Mode)))

/-- Coherence-only with initial values accepts the graph of the log, decided. -/
def cgB (L : Lg) : Bool :=
  let thr := (poolLabels T.plab (T.mlog L) (numThr (T.mlog L))).thr
  let rfL := rfList T.plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) (T.mlog L) (numThr (T.mlog L))
  let coL := coList T.plab (PoolEv.key Prod.snd) (T.mlog L) (numThr (T.mlog L))
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    (Coh.cat RC11.rs11) && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL)
      (mkG thr rfL coL).events .anyValue (Coh.cat RC11.rs11) && initB (mkG thr rfL coL))

theorem cg_of_cgB {L : Lg} (h : cgB L = true) : T.CG T.model.toModel L := by
  simp only [cgB, Bool.and_eq_true] at h
  obtain ⟨hw, ⟨hok, hc⟩, hi⟩ := h
  rw [Binding.CG, show T.graph L = _ from poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h]
  exact ⟨wfB_iff.mp hw, ⟨cons_of_check hw (by rw [FVM.Concurrency.Check.checkB_eq, hok, hc]; rfl),
    initVal_of_initB hi⟩, trivial⟩

/-- The controls of `lb`. -/
inductive LCtl where
  /-- the main thread, before the spawn -/
  | m0
  /-- the main thread, before its read -/
  | m1
  /-- the main thread, having read `a`, before its write -/
  | m2 (a : Nat)
  /-- the main thread, done, having read `a` -/
  | mfin (a : Nat)
  /-- the child, before its read -/
  | c0
  /-- the child, having read `b`, before its write -/
  | c1 (b : Nat)
  /-- the child, done, having read `b` -/
  | c2 (b : Nat)

/-- **Load buffering**: the main thread spawns `[0]`, reads `x` (register `0`), then writes
`y := 1` (register `1`); `[0]` reads `y`, then writes `x := 1`; all relaxed. Each thread returns
the value it read. -/
def lb : RProg (Req Mode) LCtl Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.read .rlx 0) fun a => .m2 a
    | .m2 a => .req (.write .rlx 1 1) fun _ => .mfin a
    | .mfin a => .done a
    | .c0 => .req (.read .rlx 1) fun b => .c1 b
    | .c1 b => .req (.write .rlx 0 1) fun _ => .c2 b
    | .c2 b => .done b

/-- **The schedule and oracles of load buffering**: the main thread runs to its write, then `[0]`
to its end; each read takes the value `1` from key `1`, each write the key `1`. -/
def lbOrc : POrc :=
  ⟨fun _ => ⟨fun n => [11, 1].getD n 0, fun _ => 0⟩, fun n => [0, 0, 0, 1, 1, 1].getD n 0⟩

/-- The run of load buffering: each read returns `1`, the main thread's from `[0]`'s write, which
comes after it in the log. -/
def logLB : Lg :=
  [([], .spawn [0]), ([], .mem (.read 0 1 (.rlx, some 1))), ([], .mem (.write 1 1 (.rlx, some 1))),
    ([0], .mem (.read 1 1 (.rlx, some 1))), ([0], .mem (.write 0 1 (.rlx, some 1)))]

/-- **The pool computes the run.** -/
theorem run_lb : okLog (runN (T.prog lb mpPick) lbOrc 10 (0, T.initCfg .m0)) = some logLB := by
  decide +kernel

/-- **The graph of the whole log is coherence-only consistent.** -/
theorem lb_whole : T.WCons logLB := cg_of_cgB (by decide +kernel)

/-- **Load buffering is a behaviour of `lb` under the whole-run judgement.** -/
theorem lb_behaviour : T.BehavesW lb mpPick lbOrc .m0 logLB .run :=
  let ⟨_, h⟩ := reach_of_okLog run_lb; .run h lb_whole

/-- **The in-order judgement rejects it**: the prefix that ends at the main thread's read names
key `1` for `x`, which no write of the prefix has. -/
theorem lb_not_cons : ¬ T.Cons logLB := fun h =>
  not_wf_of_srcOf_missing (lab := T.plab) (src := PoolEv.src T.rsrc)
    (key := PoolEv.key T.wkey) (r := ⟨0, 1⟩) (by decide +kernel) (h 2).1

/-- **The load-buffering cycle**: the main thread's read, its write, `[0]`'s read of it, `[0]`'s
write, read by the main thread's read. -/
theorem lb_cycle : ¬ Acyclic (T.graph logLB).porf := by
  intro hac
  have h1 : (T.graph logLB).mem ⟨0, 2⟩ := by decide +kernel
  have h2 : (T.graph logLB).rf ⟨1, 0⟩ = some ⟨0, 2⟩ := by decide +kernel
  have h3 : (T.graph logLB).mem ⟨1, 1⟩ := by decide +kernel
  have h4 : (T.graph logLB).rf ⟨0, 1⟩ = some ⟨1, 1⟩ := by decide +kernel
  have e1 : (T.graph logLB).porf ⟨0, 1⟩ ⟨0, 2⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, h1⟩)))
  have e2 : (T.graph logLB).porf ⟨0, 2⟩ ⟨1, 0⟩ := .inr h2
  have e3 : (T.graph logLB).porf ⟨1, 0⟩ ⟨1, 1⟩ := .inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, h3⟩)))
  have e4 : (T.graph logLB).porf ⟨1, 1⟩ ⟨0, 1⟩ := .inr h4
  exact hac _ (.tail (.tail (.tail (.single e1) e2) e3) e4)

/-- **RC11 rejects load buffering as a whole**: RC11 is truncation-exact, so its consistent graphs
are porf-acyclic. -/
theorem lb_not_rc11 : ¬ (ToyRC11.B RC11.rs11).WCons logLB := fun ⟨hW, hpre, _⟩ =>
  lb_cycle ((ToyRC11.toy_lawful (O := Empty) RC11.rs11_loops).trunc_exact.porf.porf _ hW hpre)

/-- **Coherence-only is not truncation-exact.** -/
theorem not_truncExact : ¬ T.model.TruncExact := fun h =>
  lb_cycle (h.porf.porf _ lb_whole.1 lb_whole.2.1)

/-- **The toy bound to coherence-only is not lawful in order**: lawfulness asks for a
truncation-exact model. -/
theorem not_lawful : ¬ T.Lawful := fun h => not_truncExact h.trunc_exact

/-! ## The infinite form on a log's stream -/

/-- **On the stream of a log, the infinite form is the whole-run judgement.** -/
theorem infCons_iff (L : Lg) : T.InfCons (Str.ofList L) ↔ T.WCons L :=
  Binding.infCons_ofList (b := T) Coh.cons_restrict (Coh.readsEvents _ _) L

/-- The stream of load buffering is consistent. -/
example : T.InfCons (Str.ofList logLB) := (infCons_iff logLB).mpr lb_whole

/-- The whole-run model judges the run of load buffering consistent. -/
example : T.wholeModel (.fin logLB) := lb_whole

end FVM.Tests.Memory.Binding.ToyCoh
