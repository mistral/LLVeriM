import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.PhaseRule`: a tree reduction over a shared array

The program, over the memory layer's toy (block 0 of four cells), for any inputs `v`:

* **main** creates a strict barrier of four members (two phases, keys `[0]` and `[1]`), spawns
  four workers `0 … 3`, passing worker `j` the barrier's slot `j` and the cell `(0,j)`, joins them
  in order, then loads `(0,0)` and finishes with it;
* **worker `j`**: writes `v j` into its cell, arrives at the barrier (phase 0); round 0: an even
  worker reads its cell and its partner's (`j + 1`) and writes their sum into its cell; it arrives
  again (phase 1); round 1: worker 0 reads cells 0 and 2 and writes their sum into cell 0; then
  every worker drops its slot, a drop of kind `unsync` (a member that ends leaves the barrier),
  and finishes.

The protocol (`protocol`): at phase 0 each worker hands in its cell, and an even worker takes out
its own and its partner's; at phase 1 each even worker hands in its two cells, and worker 0 takes
out all four. The phase rule (`protocol.phase_rule`) is a reassociation of the cells.

Proved with the barrier logic (`BarPSpec`), for every input and under every schedule:

* **the sum** (`main_result`): whenever main has finished, its result is
  `(v 0 + v 1) + (v 2 + v 3)`, and cell `(0,0)` holds it;
* **race-free** (`race_free`): no two threads are ever both about to run a step that accesses
  the same cell; each step accesses only cells its thread owns in full;
* **no barrier fault** (`no_bar_fault`, `stuck` included), no join fault and no UB
  (`run_ok`, `no_report`).

The program uses every barrier move the logic covers: a creation, arrivals (the last of each
phase completing it with the phase rule), leaves and drops, with slots passed at spawns. Two
schedules are also run (`runPick`): both end with the sum.

**A child of an unordered spawn at a barrier** (`Agent`), pure steps only: main creates a barrier
of two members, not strict (one phase, nothing handed in: `Agent.proto`), spawns a child with a
spawn that orders nothing, passing it slot 1 and keeping slot 0; each arrives at the barrier,
main's arrival synchronising and the child's synchronising with nothing, then drops its slot; main
detaches the child and finishes with 1, the child with 7. The child starts with its slot and the
empty resource (`barNextAssn`); its arrival hands in only the empty resource
(`BarProtocol.handIn`), which holds of no cell (`Agent.handIn_unsync_noCell`); the detach
consumes main's permission to join it.
Proved under every schedule: main finishes with 1 (`Agent.main_result`), no barrier fault
(`Agent.no_bar_fault`), no join fault (`Agent.no_join_fault`, `Agent.run_ok`); two runs of the
scheduler end with 1 (`Agent.mainOut`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.PhaseRule

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false own_ownPt
  mem₀_wf)

/-! ## The program -/

/-- The controls: main creates the barrier (`m0`), spawns workers (`ms b j ts`: `j` spawned, of
ids `ts`), joins them (`mj ts k`: `ts` left, the first of index `k`), finishes (`mf`); worker `j`
of barrier `b` at phase `ph` (`w b j ph`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main has spawned `j` workers, of ids `ts`, for barrier `b` -/
  | ms (b : Tid) (j : Nat) (ts : List Tid)
  /-- main joins the workers `ts`, the first of index `k` -/
  | mj (ts : List Tid) (k : Nat)
  /-- main reads the sum and finishes -/
  | mf
  /-- worker `j` of barrier `b` at phase `ph` -/
  | w (b : Tid) (j ph : Nat)

/-- One step of a thread, for inputs `v`. -/
def step (v : Nat → Nat) : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 4 true (fun b => .ms b 0 []) true)))
  | _, .ms b j ts =>
    if j < 4 then pure (.spawn (.w b j 0) mem₀ fun n => .ms b (j + 1) (ts ++ [n]))
    else pure (.cont (.mj ts 0))
  | _, .mj [] _ => pure (.cont .mf)
  | _, .mj (t :: ts) k => pure (.block (.join t fun _ => .mj ts (k + 1)))
  | _, .mf => acc (.load (0, 0)) >>= fun x => pure (.done x)
  | _, .w b j 0 => acc (.store (0, j) (v j)) >>= fun _ =>
      pure (.block (.bar (.arrive b [0] (.w b j 1))))
  | _, .w b j 1 =>
    if j % 2 = 0 then
      acc (.load (0, j)) >>= fun x => acc (.load (0, j + 1)) >>= fun y =>
        acc (.store (0, j) (x + y)) >>= fun _ => pure (.block (.bar (.arrive b [1] (.w b j 2))))
    else pure (.block (.bar (.arrive b [1] (.w b j 2))))
  | _, .w b j 2 =>
    if j = 0 then
      acc (.load (0, 0)) >>= fun x => acc (.load (0, 2)) >>= fun y =>
        acc (.store (0, 0) (x + y)) >>= fun _ => pure (.block (.bar (.drop b .unsync (.w b j 3))))
    else pure (.block (.bar (.drop b .unsync (.w b j 3))))
  | _, .w _ _ _ => pure (.done 0)

/-- The program, for inputs `v`. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := step v, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,j)` holding `x`, in full. -/
abbrev cl (j x : Nat) : MP := cellPt (0, j) Perm.full x

/-- Cell `(0,j)` at any value. -/
def anyc (j : Nat) : MP := fun r => ∃ x, cl j x r

/-- Cells `j … 3`, at any values. -/
def rest (j : Nat) : MP := sepAll (List.range' j (4 - j)) anyc

/-- What slot `j` hands in at phase `n`: its cell at phase 0; an even worker's two cells, the
first holding the pair's sum, at phase 1. -/
def pre (v : Nat → Nat) : Nat → Nat → MP
  | 0, j => cl j (v j)
  | 1, 0 => cl 0 (v 0 + v 1) ∗ cl 1 (v 1)
  | 1, 2 => cl 2 (v 2 + v 3) ∗ cl 3 (v 3)
  | _, _ => emp

/-- What slot `j` takes out at phase `n`: an even worker its cell and its partner's at phase 0;
worker 0 all four at phase 1. -/
def post (v : Nat → Nat) : Nat → Nat → MP
  | 0, 0 => cl 0 (v 0) ∗ cl 1 (v 1)
  | 0, 2 => cl 2 (v 2) ∗ cl 3 (v 3)
  | 1, 0 => (cl 0 (v 0 + v 1) ∗ cl 1 (v 1)) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))
  | _, _ => emp

/-- The sum the tree computes. -/
def total (v : Nat → Nat) : Nat := (v 0 + v 1) + (v 2 + v 3)

/-- The four cells at the end: cell 0 holds the sum. -/
def cells4 (v : Nat → Nat) : MP :=
  (cl 0 (total v) ∗ cl 1 (v 1)) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))

theorem range4 : List.range 4 = [0, 1, 2, 3] := rfl

/-- **The tree's protocol**: four slots, two phases, strict, keys `[0]` and `[1]`. -/
def protocol (v : Nat → Nat) : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 4
  phases := 2
  level _ := 0
  strict := true
  key n := [n]
  pre := pre v
  post := post v
  phase_rule n hn a ha := by
    rw [range4] at ha ⊢
    match n, hn with
    | 0, _ =>
      simp only [sepAll, pre, post, emp_sep, sep_emp] at ha ⊢
      have e : (cl 0 (v 0) ∗ cl 1 (v 1) ∗ cl 2 (v 2) ∗ cl 3 (v 3) : MP) =
          ((cl 0 (v 0) ∗ cl 1 (v 1)) ∗ cl 2 (v 2) ∗ cl 3 (v 3)) := by ac_rfl
      rw [← e]; exact ha
    | 1, _ =>
      simp only [sepAll, pre, post, emp_sep, sep_emp] at ha ⊢
      exact ha

/-! ## The specification -/

/-- The threads' roles: main, and worker `j`. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- worker `j` -/
  | wk (j : Nat)

/-- A view holding slot `j` of `b` alone, at phase `n`. -/
def Solo (v : Nat → Nat) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid) (j n : Nat) : Prop :=
  V b j = some (protocol v, n) ∧ ∀ b' s, ¬ (b' = b ∧ s = j) → V b' s = none

/-- Worker `j`'s view at phase `ph`: its slot alone, until it drops it after the last phase. -/
def WV (v : Nat → Nat) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid) (j : Nat) : Nat → Prop
  | 0 => Solo v V b j 0
  | 1 => Solo v V b j 1
  | 2 => Solo v V b j 2
  | _ => ∀ b' s, V b' s = none

/-- Worker `j`'s cells at phase `ph`: its own at phase 0, what it took out of the previous phase
after, and, once it has dropped its slot, the four cells for worker 0. -/
def WR (v : Nat → Nat) (j : Nat) : Nat → MP
  | 0 => anyc j
  | 1 => post v 0 j
  | 2 => post v 1 j
  | _ => fun r => if j = 0 then cells4 v r else emp r

/-- The threads' assertions. Main: before the barrier, no slot and the four cells; spawning, the
slots and cells of the workers not spawned yet, and the permissions of those spawned; joining,
no slot, the permissions left, and all four cells once worker 0 is joined. Worker `j` at phase
`ph`: `WV` and `WR`. -/
def Iv (v : Nat → Nat) : Tid → Role → Perms Role → BarView Nat (Nat × Nat) Nat Nat → K → SA
  | _, .main, _, V, .m0 => fun _ _ _ r => (∀ b s, V b s = none) ∧ rest 0 r
  | _, .main, P, V, .ms b j ts => fun _ _ _ r => j ≤ 4 ∧ ts.length = j ∧
    (∀ s, j ≤ s → s < 4 → V b s = some (protocol v, 0)) ∧
    (∀ b' s, ¬ (b' = b ∧ j ≤ s ∧ s < 4) → V b' s = none) ∧
    (∀ idx (h : idx < ts.length), P ts[idx] = some (.wk idx)) ∧ rest j r
  | _, .main, P, V, .mj ts k => fun _ _ _ r => ts.length + k = 4 ∧ (∀ b s, V b s = none) ∧
    (∀ idx (h : idx < ts.length), P ts[idx] = some (.wk (k + idx))) ∧
    (if k = 0 then emp r else cells4 v r)
  | _, .main, _, V, .mf => fun _ _ _ r => (∀ b s, V b s = none) ∧ cells4 v r
  | _, .wk j', _, V, .w b j ph => fun _ _ _ r => j' = j ∧ j < 4 ∧ ph ≤ 3 ∧ WV v V b j ph ∧
    WR v j ph r
  | _, _, _, _, _ => fun _ _ _ _ => False

/-- Main finishes with the sum and the four cells; worker 0 with the four cells, the others with
nothing. -/
def Po (v : Nat → Nat) : Tid → Role → Nat → SA
  | _, .main, x => fun _ _ _ r => x = total v ∧ cells4 v r
  | _, .wk j, x => fun _ _ _ r => x = 0 ∧ (if j = 0 then cells4 v r else emp r)

/-- Main waits for the worker of index `k`, holding the permissions of those after it; a worker
waits for a phase holding its slot alone (moved on), and nothing else: it handed in all it had. -/
def Wt' (v : Nat → Nat) : Tid → Role → Perms Role → BarView Nat (Nat × Nat) Nat Nat →
    Wait TM K Nat → SA
  | _, .main, P, V, .join t f => fun _ _ _ r => ∃ ts k, (∀ x, f x = .mj ts (k + 1)) ∧
    P t = some (.wk k) ∧ ts.length + k + 1 = 4 ∧ (∀ b s, V b s = none) ∧
    (∀ idx (h : idx < ts.length), P ts[idx] = some (.wk (k + 1 + idx))) ∧
    (if k = 0 then emp r else cells4 v r)
  | _, .wk j, _, V, .bar (.phase b n c) => fun _ _ _ r => j < 4 ∧ n + 1 ≤ 2 ∧
    c = .w b j (n + 1) ∧ Solo v V b j (n + 1) ∧ emp r
  | _, _, _, _, _ => fun _ _ _ _ => False

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

theorem withS_S0 (P : SA) : withS L S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

theorem rest_succ {j : Nat} (hj : j < 4) : rest j = (anyc j ∗ rest (j + 1)) := by
  unfold rest
  obtain ⟨m, hm⟩ : ∃ m, 4 - j = m + 1 := ⟨3 - j, by omega⟩
  rw [hm, List.range'_succ, show 4 - (j + 1) = m by omega]
  rfl

theorem rest_four : rest 4 = emp := rfl

/-! ## The steps' triples -/

section Triples

variable (v : Nat → Nat)

/-- The postcondition of a thread's step in the logic. -/
abbrev NB (i : Tid) (x : Role) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) :
    Next TM TM K Nat → SA :=
  fun nx => barNextAssn (Iv v) (Po v) (Wt' v) (fun _ _ _ W => W = BarView.empty) L i x P V nx

theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat}
    {D : DivPost Nat} (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

theorem triple_m0 (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) :
    LTriple L ((prog v).step i .m0) (Iv v i .main P V .m0) (NB v i .main P V) (QEk i)
      (fun _ => True) := by
  refine tpure _ fun o s hi r ⟨hV, hr⟩ => ⟨trivial, fun b _ => ⟨protocol v, rfl, rfl, ?_⟩⟩
  refine ⟨Nat.zero_le _, rfl, fun s _ hs => ?_, fun b' s hn => ?_,
    fun idx h => absurd h (Nat.not_lt_zero _), hr⟩
  · simp [BarView.add, hs, protocol]
  · by_cases hb' : b' = b
    · subst hb'
      have : ¬ s < 4 := fun h => hn ⟨rfl, Nat.zero_le _, h⟩
      simp [BarView.add, this, protocol]
    · simp [BarView.add, hb', hV]

theorem triple_ms (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (j : Nat) (ts : List Tid) :
    LTriple L ((prog v).step i (.ms b j ts)) (Iv v i .main P V (.ms b j ts)) (NB v i .main P V)
      (QEk i) (fun _ => True) := by
  by_cases hj : j < 4
  · have e : (prog v).step i (.ms b j ts) =
        pure (.spawn (.w b j 0) mem₀ fun n => .ms b (j + 1) (ts ++ [n])) := by
      simp [prog, step, hj]
    rw [e]
    refine tpure _ fun o s hi r ⟨hj4, hlen, hVb, hVo, hP, hr⟩ n o' _ hn => ?_
    rw [rest_succ hj] at hr
    obtain ⟨a₁, a₂, h12, hA, hR⟩ := hr
    refine ⟨.wk j, Perms.empty, BarView.empty.set b j (some (protocol v, 0)), Perms.empty_sub _,
      fun b' s' y hy => ?_, a₂, a₁, h12.comm, ⟨by omega, by simp [hlen], fun s' h1 h2 => ?_,
        fun b' s' hn' => ?_, fun idx h => ?_, hR⟩,
      ⟨rfl, hj, Nat.zero_le _, ⟨by simp [BarView.set], fun b' s' h => by
        simp [BarView.set, BarView.empty, h]⟩, hA⟩⟩
    · simp only [BarView.set, BarView.empty] at hy
      split at hy
      · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; exact hVb _ (Nat.le_refl _) hj
      · cases hy
    · have : s' ≠ j := by omega
      simp [BarView.without, BarView.set, BarView.empty, this, hVb s' (by omega) h2]
    · by_cases he : b' = b ∧ s' = j
      · obtain ⟨rfl, rfl⟩ := he; simp [BarView.without, BarView.set]
      · simp only [BarView.without, BarView.set, BarView.empty, he, ite_false, Option.isSome_none,
          Bool.false_eq_true]
        refine hVo b' s' fun ⟨h1, h2, h3⟩ => hn' ⟨h1, ?_, h3⟩
        have : s' ≠ j := fun e => he ⟨h1, e⟩
        omega
    · rw [Perms.without_empty]
      simp only [List.length_append, List.length_singleton] at h
      by_cases hidx : idx < ts.length
      · rw [List.getElem_append_left hidx]
        have hne : ts[idx] ≠ n := fun e => by have := hP idx hidx; rw [e, hn] at this; cases this
        simp [Perms.add, hne, hP idx hidx]
      · have : idx = ts.length := by omega
        subst this
        simp [Perms.add, hlen]
  · have e : (prog v).step i (.ms b j ts) = pure (.cont (.mj ts 0)) := by simp [prog, step, hj]
    rw [e]
    refine tpure _ fun o s hi r ⟨hj4, hlen, _, hVo, hP, hr⟩ => ⟨trivial, ?_⟩
    have hj' : j = 4 := by omega
    subst hj'
    refine ⟨by omega, fun b' s' => hVo b' s' fun ⟨_, h1, h2⟩ => by omega,
      fun idx h => by simpa using hP idx h, ?_⟩
    simpa [rest_four] using hr

theorem triple_mj (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat)
    (ts : List Tid) (k : Nat) :
    LTriple L ((prog v).step i (.mj ts k)) (Iv v i .main P V (.mj ts k)) (NB v i .main P V)
      (QEk i) (fun _ => True) := by
  cases ts with
  | nil =>
    refine tpure _ fun o s hi r ⟨hl, hV, _, hr⟩ => ⟨trivial, hV, ?_⟩
    have : k = 4 := by simpa using hl
    subst this; simpa using hr
  | cons t ts =>
    refine tpure _ fun o s hi r ⟨hl, hV, hP, hr⟩ =>
      ⟨(fun b s' π n h => by rw [hV] at h; cases h), ⟨_, hP 0 (by simp)⟩, ts, k, fun _ => rfl,
        by exact hP 0 (by simp), by simp at hl; omega, hV, fun idx h => ?_, hr⟩
    rw [show k + 1 + idx = k + (idx + 1) by omega]
    exact hP (idx + 1) (by simpa using h)

theorem triple_mf (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) :
    LTriple L ((prog v).step i .mf) (Iv v i .main P V .mf) (NB v i .main P V) (QEk i)
      (fun _ => True) := by
  by_cases hV : ∀ b s, V b s = none
  · refine LTriple.bind (Q := fun x _ _ _ r => x = total v ∧ cells4 v r)
      ((load_fr (0, 0) (total v) (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))) _ _).conseq
        (fun _ _ _ r h => ?_) (fun x _ _ _ r h => ?_) (fun _ _ _ _ h => h)) fun x => ?_
    · have h2 := h.2; unfold cells4 at h2; rw [sep_assoc] at h2; exact h2
    · exact ⟨h.1, by unfold cells4; rw [sep_assoc]; exact h.2⟩
    · exact tpure _ fun o s hi r ⟨hx, hr⟩ => ⟨(fun b s' π n h => by rw [hV] at h; cases h), hx, hr⟩
  · exact triple_of_false fun _ _ _ _ h => hV h.1

/-- Worker `j`'s first step: it writes its input and arrives at phase 0, handing in its cell. -/
theorem triple_w0 (i : Tid) (j' : Nat) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat)
    (b : Tid) (j : Nat) :
    LTriple L ((prog v).step i (.w b j 0)) (Iv v i (.wk j') P V (.w b j 0))
      (NB v i (.wk j') P V) (QEk i) (fun _ => True) := by
  by_cases hf : j' = j ∧ j < 4 ∧ Solo v V b j 0
  · obtain ⟨rfl, hj, hV1, hV2⟩ := hf
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl j' (v j') ∗ emp) r)
      ((store_fr (0, j') (v j') emp _ _).conseq (fun _ _ _ r h => ?_) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun _ => ?_
    · obtain ⟨x, hx⟩ := h.2.2.2.2; exact ⟨x, by rw [sep_emp]; exact hx⟩
    · refine tpure _ fun o s hi r ⟨a₁, a₂, h12, h1, h2⟩ => ⟨trivial, rfl, j', protocol v, 0, hV1,
        hj, by show 0 < 2; omega, fun _ => rfl, (fun b' s' π' n' hne h' _ => by
          rw [hV2 b' s' hne] at h'; cases h'), rfl,
        rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
        BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, a₁, a₂, h12, h1, hj,
        by omega, rfl,
        ⟨by simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set], fun b' s' h => by
          simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set, h, hV2 b' s' h]⟩, h2⟩
  · exact triple_of_false fun _ _ _ _ h => hf ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- Round 0 of an even worker: it adds its partner's cell into its own, and arrives at phase 1,
handing both in. -/
theorem triple_round0 (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (j : Nat) (hj : j < 4) (he : j % 2 = 0) (hS : Solo v V b j 1)
    (hpo : post v 0 j = (cl j (v j) ∗ cl (j + 1) (v (j + 1))))
    (hpr : pre v 1 j = (cl j (v j + v (j + 1)) ∗ cl (j + 1) (v (j + 1)))) :
    LTriple L ((prog v).step i (.w b j 1)) (fun _ _ _ r => post v 0 j r) (NB v i (.wk j) P V)
      (QEk i) (fun _ => True) := by
  have e : (prog v).step i (.w b j 1) = (acc (.load (0, j)) >>= fun x =>
      acc (.load (0, j + 1)) >>= fun y => acc (.store (0, j) (x + y)) >>= fun _ =>
        pure (.block (.bar (.arrive b [1] (.w b j 2))))) := by
    simp [prog, step, he]
  rw [e]
  refine LTriple.bind (Q := fun x _ _ _ r => x = v j ∧ (cl j (v j) ∗ cl (j + 1) (v (j + 1))) r)
    ((load_fr (0, j) (v j) (cl (j + 1) (v (j + 1))) _ _).conseq
      (fun _ _ _ r h => by rw [hpo] at h; exact h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun x => ?_
  by_cases hx : x = v j
  · subst hx
    refine LTriple.bind (Q := fun y _ _ _ r => y = v (j + 1) ∧
        (cl (j + 1) (v (j + 1)) ∗ cl j (v j)) r)
      ((load_fr (0, j + 1) (v (j + 1)) (cl j (v j)) _ _).conseq
        (fun _ _ _ r h => by rw [sep_comm]; exact h.2) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun y => ?_
    by_cases hy : y = v (j + 1)
    · subst hy
      refine LTriple.bind
        (Q := fun _ _ _ _ r => (cl j (v j + v (j + 1)) ∗ cl (j + 1) (v (j + 1))) r)
        ((store_fr (0, j) (v j + v (j + 1)) (cl (j + 1) (v (j + 1))) _ _).conseq
          (fun _ _ _ r h => ⟨v j, by rw [sep_comm]; exact h.2⟩) (fun _ _ _ _ _ h => h)
          (fun _ _ _ _ h => h)) fun _ => ?_
      refine tpure _ fun o s hi r hr => ⟨trivial, rfl, j, protocol v, 1, hS.1, hj,
        by show 1 < 2; omega,
        fun _ => rfl, (fun b' s' π' n' hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'), rfl,
        rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
        BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, r,
        Res.emp,
        join_emp r, (by rw [hpr]; exact hr : pre v 1 j r), hj, by omega, rfl,
        ⟨by simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set], fun b' s' h => by
          simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set, h, hS.2 b' s' h]⟩, rfl⟩
    · exact triple_of_false fun _ _ _ _ h => hy h.1
  · exact triple_of_false fun _ _ _ _ h => hx h.1

/-- Round 0 of an odd worker: it arrives at phase 1 with nothing to hand in. -/
theorem triple_idle0 (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (j : Nat) (hj : j < 4) (ho : j % 2 = 1) (hS : Solo v V b j 1) (hpo : post v 0 j = emp)
    (hpr : pre v 1 j = emp) :
    LTriple L ((prog v).step i (.w b j 1)) (fun _ _ _ r => post v 0 j r) (NB v i (.wk j) P V)
      (QEk i) (fun _ => True) := by
  have e : (prog v).step i (.w b j 1) = pure (.block (.bar (.arrive b [1] (.w b j 2)))) := by
    simp [prog, step, ho]
  rw [e]
  refine tpure _ fun o s hi r hr => ⟨trivial, rfl, j, protocol v, 1, hS.1, hj,
    by show 1 < 2; omega,
    fun _ => rfl, (fun b' s' π' n' hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'), rfl,
    rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
    BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, r,
    Res.emp,
    join_emp r, (by rw [hpr]; rw [hpo] at hr; exact hr : pre v 1 j r), hj, by omega, rfl,
    ⟨by simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set], fun b' s' h => by
      simp [BarView.arriveSet_eq_set (π := protocol v) rfl, BarView.set, h, hS.2 b' s' h]⟩, rfl⟩

/-- The drop after the last phase: the slot goes, the view is empty. -/
theorem drop_ok {j : Nat} {V : BarView Nat (Nat × Nat) Nat Nat} {b : Tid} (hS : Solo v V b j 2) :
    V b j = some (protocol v, (protocol v).phases) ∧ V.Only b j ∧
      WV v (V.set b j none) b j 3 := by
  refine ⟨hS.1, fun s' hne => hS.2 b s' fun h => hne h.2, fun b' s' => ?_⟩
  by_cases he : b' = b ∧ s' = j
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- Round 1 of worker 0: it adds cell 2 into cell 0, then drops its slot with the four cells. -/
theorem triple_round1 (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (hS : Solo v V b 0 2) :
    LTriple L ((prog v).step i (.w b 0 2)) (fun _ _ _ r => post v 1 0 r) (NB v i (.wk 0) P V)
      (QEk i) (fun _ => True) := by
  have e : (prog v).step i (.w b 0 2) = (acc (.load (0, 0)) >>= fun x =>
      acc (.load (0, 2)) >>= fun y => acc (.store (0, 0) (x + y)) >>= fun _ =>
        pure (.block (.bar (.drop b .unsync (.w b 0 3))))) := by
    simp [prog, step]
  rw [e]
  have e1 : (post v 1 0) = (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3)))) := by
    show ((_ ∗ _) ∗ _) = _; rw [sep_assoc]
  have e2 : (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))) : MP) =
      (cl 2 (v 2 + v 3) ∗ (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ cl 3 (v 3)))) := by ac_rfl
  have e3 : (cl 2 (v 2 + v 3) ∗ (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ cl 3 (v 3))) : MP) =
      (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3)))) := by ac_rfl
  refine LTriple.bind (Q := fun x _ _ _ r => x = v 0 + v 1 ∧
      (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3)))) r)
    ((load_fr (0, 0) (v 0 + v 1) (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))) _ _).conseq
      (fun _ _ _ r h => by rw [e1] at h; exact h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun x => ?_
  by_cases hx : x = v 0 + v 1
  · subst hx
    refine LTriple.bind (Q := fun y _ _ _ r => y = v 2 + v 3 ∧
        (cl 2 (v 2 + v 3) ∗ (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ cl 3 (v 3)))) r)
      ((load_fr (0, 2) (v 2 + v 3) (cl 0 (v 0 + v 1) ∗ (cl 1 (v 1) ∗ cl 3 (v 3))) _ _).conseq
        (fun _ _ _ r h => by rw [← e2]; exact h.2) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun y => ?_
    by_cases hy : y = v 2 + v 3
    · subst hy
      refine LTriple.bind (Q := fun _ _ _ _ r =>
          (cl 0 (total v) ∗ (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3)))) r)
        ((store_fr (0, 0) (total v) (cl 1 (v 1) ∗ (cl 2 (v 2 + v 3) ∗ cl 3 (v 3))) _ _).conseq
          (fun _ _ _ r h => ⟨v 0 + v 1, by rw [← e3]; exact h.2⟩) (fun _ _ _ _ _ h => h)
          (fun _ _ _ _ h => h)) fun _ => ?_
      obtain ⟨h1, h2, h3⟩ := drop_ok v hS
      refine tpure _ fun o s hi r hr => ⟨trivial, 0, protocol v, h1, rfl, h2, rfl, by decide, by decide,
        h3, ?_⟩
      show cells4 v r
      unfold cells4; rw [sep_assoc]; exact hr
    · exact triple_of_false fun _ _ _ _ h => hy h.1
  · exact triple_of_false fun _ _ _ _ h => hx h.1

/-- Round 1 of the other workers: they drop their slot, with nothing. -/
theorem triple_idle1 (i : Tid) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat) (b : Tid)
    (j : Nat) (hj : j < 4) (hj0 : j ≠ 0) (hS : Solo v V b j 2) (hpo : post v 1 j = emp) :
    LTriple L ((prog v).step i (.w b j 2)) (fun _ _ _ r => post v 1 j r) (NB v i (.wk j) P V)
      (QEk i) (fun _ => True) := by
  have e : (prog v).step i (.w b j 2) = pure (.block (.bar (.drop b .unsync (.w b j 3)))) := by
    simp [prog, step, hj0]
  rw [e]
  obtain ⟨h1, h2, h3⟩ := drop_ok v hS
  refine tpure _ fun o s hi r hr => ⟨trivial, j, protocol v, h1, rfl, h2, rfl, hj, by decide, h3, ?_⟩
  show if j = 0 then cells4 v r else emp r
  simp only [hj0, ite_false]; rw [hpo] at hr; exact hr

/-- After its drop, a worker finishes, with the four cells for worker 0. -/
theorem triple_w3 (i : Tid) (j' : Nat) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat)
    (b : Tid) (j : Nat) :
    LTriple L ((prog v).step i (.w b j 3)) (Iv v i (.wk j') P V (.w b j 3))
      (NB v i (.wk j') P V) (QEk i) (fun _ => True) := by
  refine tpure _ fun o s hi r ⟨hjj, _, _, hV, hr⟩ => ⟨fun b' s' π n h => ?_, rfl, ?_⟩
  · rw [hV b' s'] at h; cases h
  · subst hjj; exact hr

/-- Every worker step. -/
theorem triple_w (i : Tid) (j' : Nat) (P : Perms Role) (V : BarView Nat (Nat × Nat) Nat Nat)
    (b : Tid) (j ph : Nat) :
    LTriple L ((prog v).step i (.w b j ph)) (Iv v i (.wk j') P V (.w b j ph))
      (NB v i (.wk j') P V) (QEk i) (fun _ => True) := by
  match ph with
  | 0 => exact triple_w0 v i j' P V b j
  | 1 =>
    by_cases hf : j' = j ∧ j < 4 ∧ Solo v V b j 1
    · obtain ⟨rfl, hj, hS⟩ := hf
      refine (?_ : LTriple L _ (fun _ _ _ r => post v 0 j' r) _ _ _).conseq
        (fun _ _ _ _ h => h.2.2.2.2) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
      · exact triple_round0 v i P V b 0 hj rfl hS rfl rfl
      · exact triple_idle0 v i P V b 1 hj rfl hS rfl rfl
      · exact triple_round0 v i P V b 2 hj rfl hS rfl rfl
      · exact triple_idle0 v i P V b 3 hj rfl hS rfl rfl
    · exact triple_of_false fun _ _ _ _ h => hf ⟨h.1, h.2.1, h.2.2.2.1⟩
  | 2 =>
    by_cases hf : j' = j ∧ j < 4 ∧ Solo v V b j 2
    · obtain ⟨rfl, hj, hS⟩ := hf
      refine (?_ : LTriple L _ (fun _ _ _ r => post v 1 j' r) _ _ _).conseq
        (fun _ _ _ _ h => h.2.2.2.2) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
      · exact triple_round1 v i P V b hS
      · exact triple_idle1 v i P V b 1 hj (by decide) hS rfl
      · exact triple_idle1 v i P V b 2 hj (by decide) hS rfl
      · exact triple_idle1 v i P V b 3 hj (by decide) hS rfl
    · exact triple_of_false fun _ _ _ _ h => hf ⟨h.1, h.2.1, h.2.2.2.1⟩
  | 3 => exact triple_w3 v i j' P V b j
  | n + 4 => exact triple_of_false fun _ _ _ _ h => by have := h.2.2.1; omega

end Triples

/-! ## The specification's rules -/

theorem withS_S0' (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- **The tree reduction's specification** in the barrier logic, by its parts, for inputs `v`. -/
def specB (v : Nat → Nat) : BarSpec (prog v) Role where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P V c := by
    simp only [withS_S0']
    cases x with
    | main =>
      cases c with
      | m0 => exact triple_m0 v i P V
      | ms b j ts => exact triple_ms v i P V b j ts
      | mj ts k => exact triple_mj v i P V ts k
      | mf => exact triple_mf v i P V
      | w => exact triple_of_false fun _ _ _ _ h => h
    | wk j' =>
      cases c with
      | w b j ph => exact triple_w v i j' P V b j ph
      | _ => exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ x _ _ c _ _ _ _ _ _ _ _ h := by cases x <;> cases c <;> exact h
  stablePost _ _ _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact h
  stableWt _ _ _ x _ _ w _ _ _ _ _ _ _ _ h := by
    cases x <;> rcases w with ⟨t, f⟩ | ⟨q, c⟩ | r <;> (try cases r) <;> exact h
  join _ x P V t f xt x' _ _ _ _ _ _ a hxt ha := by
    cases x with
    | wk j => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨c, d, hj, ⟨ts, k, hf, hPt, hlen, hV, hP, hc⟩, hpost⟩ := ha
      rw [hPt] at hxt; cases hxt
      rw [hf x']
      obtain ⟨-, hd⟩ := hpost
      refine ⟨by omega, hV, fun idx h => ?_, ?_⟩
      · have hne : ts[idx] ≠ t := fun e => by
          have := hP idx h; rw [e, hPt] at this; simp at this; omega
        simp only [Perms.erase, hne, ite_false]
        rw [hP idx h]
      · simp only [Nat.add_one_ne_zero, ite_false]
        by_cases hk : k = 0
        · simp only [hk, ite_true] at hc hd
          have : a = d := by subst hc; exact Res.Join.emp_left_iff.1 hj
          subst this; exact hd
        · simp only [hk, ite_false] at hc hd
          have : a = c := by subst hd; exact Res.Join.emp_left_iff.1 hj.comm
          subst this; exact hc
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact (h : False).elim
  leave _ x P V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    cases x with
    | main => exact (sep_elim_left ha fun _ h => h).elim
    | wk j =>
      obtain ⟨c₁, d, hj, ⟨hj4, hn, rfl, hS, hc⟩, hpost⟩ := ha
      have hsl : sl = j := by
        by_cases hne : sl = j
        · exact hne
        · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
      subst hsl
      rw [hS.1] at hv; cases hv
      have : a = d := by subst hc; exact Res.Join.emp_left_iff.1 hj
      subst this
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact ⟨rfl, hj4, by decide, hS, hpost⟩
      · exact ⟨rfl, hj4, by decide, hS, hpost⟩

/-- **The tree reduction's specification** in the barrier logic, for inputs `v`. -/
def spec (v : Nat → Nat) : BarPSpec (prog v) Role (specB v).carry := (specB v).toBarPSpec

/-! ## Every schedule: the sum, no fault, no race -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main owns the four cells at the start. -/
theorem own_rest : own (rest 0) mem₀ := by
  have hin : ∀ l : Nat × Nat, l.1 = 0 ∧ l.2 < 4 → TM.cell mem₀ l = some 0 := by
    rintro ⟨b, i⟩ ⟨rfl, hi⟩
    show (if i < 4 then some 0 else none) = some 0
    simp [hi]
  have ho := own_ownPt mem₀ (fun l => l = (0, 0) ∨ (l = (0, 1) ∨ (l = (0, 2) ∨ l = (0, 3))))
    (fun _ => 0) (by rintro l (rfl | rfl | rfl | rfl) <;> exact hin _ ⟨rfl, by decide⟩)
  rw [← ownPt_union (S₁ := (· = (0, 0))) (S₂ := fun l => l = (0, 1) ∨ (l = (0, 2) ∨ l = (0, 3)))
      (by rintro l rfl h; simp at h),
    ← ownPt_union (S₁ := (· = (0, 1))) (S₂ := fun l => l = (0, 2) ∨ l = (0, 3))
      (by rintro l rfl h; simp at h),
    ← ownPt_union (S₁ := (· = (0, 2))) (S₂ := (· = (0, 3))) (by rintro l rfl h; simp at h),
    ← cellPt_eq_ownPt, ← cellPt_eq_ownPt, ← cellPt_eq_ownPt, ← cellPt_eq_ownPt] at ho
  refine own_mono (fun r h => ?_) ho
  show (anyc 0 ∗ (anyc 1 ∗ (anyc 2 ∗ (anyc 3 ∗ emp)))) r
  obtain ⟨a₀, r₁, h₀, c₀, a₁, r₂, h₁, c₁, a₂, a₃, h₂, c₂, c₃⟩ := h
  exact ⟨a₀, r₁, h₀, ⟨_, c₀⟩, a₁, r₂, h₁, ⟨_, c₁⟩, a₂, a₃, h₂, ⟨_, c₂⟩, a₃, Res.emp,
    join_emp a₃, ⟨_, c₃⟩, rfl⟩

/-- **The invariant at the start**, main alone with the four cells, no barrier yet. -/
theorem start_inv (v : Nat → Nat) (po : POrc) :
    BarPInv (spec v) po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init (spec v) po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩) own_rest

/-- Cell `(0,x)` owned in full at `val`. -/
def HasV (x val : Nat) (r : Res Nat (Nat × Nat) Nat Nat) : Prop :=
  r.cells (0, x) = some (Perm.full, val)

theorem hasV_join {x val : Nat} {a b r : Res Nat (Nat × Nat) Nat Nat} (hj : Res.Join a b r)
    (ha : HasV x val a) : HasV x val r := by
  have := hj.1 (0, x)
  unfold HasV at ha ⊢
  rw [ha] at this
  cases hb : b.cells (0, x) with
  | none => rw [hb] at this; exact (EJoin.none_right).1 this
  | some e => rw [hb] at this; obtain ⟨p, w⟩ := e; exact (EJoin.full_excl this).elim

theorem hasV_left {x val : Nat} {A B : MP} {r : Res Nat (Nat × Nat) Nat Nat} (h : (A ∗ B) r)
    (hA : ∀ a, A a → HasV x val a) : HasV x val r := by
  obtain ⟨a, b, hj, ha, -⟩ := h; exact hasV_join hj (hA a ha)

theorem hasV_right {x val : Nat} {A B : MP} {r : Res Nat (Nat × Nat) Nat Nat} (h : (A ∗ B) r)
    (hB : ∀ b, B b → HasV x val b) : HasV x val r := by
  obtain ⟨a, b, hj, -, hb⟩ := h; exact hasV_join hj.comm (hB b hb)

/-- Two parts of a resource never both own a cell in full. -/
theorem hasV_excl {x v₁ v₂ : Nat} {a b r : Res Nat (Nat × Nat) Nat Nat} (hj : Res.Join a b r)
    (ha : HasV x v₁ a) (hb : HasV x v₂ b) : False := by
  have := hj.1 (0, x); unfold HasV at ha hb; rw [ha, hb] at this; exact EJoin.full_excl this

/-- **The sum, under every schedule**: whenever main has finished, its result is the sum of the
inputs, and cell `(0,0)` holds it. -/
theorem main_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) :
    x = total v ∧ TM.cell k.mem (0, 0) = some (total v) := by
  obtain ⟨y, hy, hown⟩ := (spec v).adequacy_done (start_inv v po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  obtain ⟨b, c, hjn, hx, hb⟩ := hown
  have h0 : HasV 0 (total v) b := hasV_left hb fun a ha => hasV_left ha fun a ha => ha.1
  exact ⟨hx, Res.cell_of_join hjn h0⟩

/-- **No barrier fault, `stuck` included, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  (spec v).no_bar_fault (start_inv v po) hr he

/-- **The scheduler-driven run ends in no join fault, no barrier fault and no UB**, at every pool
oracle. -/
theorem run_ok (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat}
    {i : Tid} {f : Fault TErr} (h : run (prog v) po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  (spec v).run_safe (fun _ _ _ _ => rfl) po (start_inv v po) h

/-- **No UB is reported, for any model of runs.** -/
theorem no_report (v : Nat → Nat) (po : POrc) (Mdl : RunModel (Ev Nat Unit)) :
    ¬ PostUB.Reports .arb Mdl (prog v) po k₀ :=
  (spec v).safe_no_report (fun _ _ _ _ => rfl) (start_inv v po) Mdl

/-- The cells a step from control `c` accesses. -/
def foot : K → List Nat
  | .mf => [0]
  | .w _ j 0 => [j]
  | .w _ j 1 => if j % 2 = 0 then [j, j + 1] else []
  | .w _ 0 2 => [0, 2]
  | _ => []

/-- A running thread owns, in full, every cell its next step accesses. -/
theorem hasV_of_inv (v : Nat → Nat) {i : Tid} {x : Role} {P : Perms Role}
    {V : BarView Nat (Nat × Nat) Nat Nat} {c : K} {o : Orc} {s : TM} {hi : List Nat}
    {r : Res Nat (Nat × Nat) Nat Nat} (h : Iv v i x P V c o s hi r) {y : Nat} (hy : y ∈ foot c) :
    ∃ val, HasV y val r := by
  cases x with
  | main =>
    cases c with
    | mf =>
      simp only [foot, List.mem_singleton] at hy; subst hy
      exact ⟨_, hasV_left h.2 fun a ha => hasV_left ha fun a ha => ha.1⟩
    | m0 => simp [foot] at hy
    | ms => simp [foot] at hy
    | mj => simp [foot] at hy
    | w => exact (h : False).elim
  | wk j' =>
    cases c with
    | w b j ph =>
      obtain ⟨rfl, hj, hph, -, hr⟩ := h
      match ph, hph, hy, hr with
      | 0, _, hy, hr =>
        simp only [foot, List.mem_singleton] at hy; subst hy
        obtain ⟨val, hcl⟩ := hr; exact ⟨_, hcl.1⟩
      | 1, _, hy, hr =>
        obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
        · simp [foot] at hy
          rcases hy with rfl | rfl
          · exact ⟨_, hasV_left hr fun a ha => ha.1⟩
          · exact ⟨_, hasV_right hr fun a ha => ha.1⟩
        · simp [foot] at hy
        · simp [foot] at hy
          rcases hy with rfl | rfl
          · exact ⟨_, hasV_left hr fun a ha => ha.1⟩
          · exact ⟨_, hasV_right hr fun a ha => ha.1⟩
        · simp [foot] at hy
      | 2, _, hy, hr =>
        cases j' with
        | zero =>
          simp [foot] at hy
          rcases hy with rfl | rfl
          · exact ⟨_, hasV_left hr fun a ha => hasV_left ha fun a ha => ha.1⟩
          · exact ⟨_, hasV_right hr fun a ha => hasV_left ha fun a ha => ha.1⟩
        | succ j'' => simp [foot] at hy
      | 3, _, hy, _ => simp [foot] at hy
    | m0 => exact (h : False).elim
    | ms => exact (h : False).elim
    | mj => exact (h : False).elim
    | mf => exact (h : False).elim

/-- **Race-free, under every schedule**: no two threads are ever both about to run a step that
accesses the same cell; each owns, in full, the cells its next step accesses, and two threads'
resources are separate. -/
theorem race_free (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {t u : Tid} {tht thu : Thr TM TM Nat K Nat} {ct cu : K}
    (htu : t ≠ u) (ht : k.get t = some tht) (hu : k.get u = some thu)
    (hst : tht.status = .run ct) (hsu : thu.status = .run cu) {y : Nat} (hyt : y ∈ foot ct)
    (hyu : y ∈ foot cu) : False := by
  obtain ⟨g, bg, hk, -⟩ := (spec v).adequacy (start_inv v po) hr
  obtain ⟨-, hjd, -, hres, hids⟩ := hk
  have hjt : tht.joined = false := joined_false hjd ht (by rw [hst]; intro r h; cases h)
  have hju : thu.joined = false := joined_false hjd hu (by rw [hsu]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get ht) hids.nodup,
    sepAll_pick (upd _ t emp) (Cfg.mem_ids_of_get hu) hids.nodup, upd_ne _ _ (Ne.symm htu),
    threadAssn_of ht hjt, threadAssn_of hu hju, hst, hsu] at hres
  obtain ⟨b, c, -, x₁, x₂, -, -, y₁, y₂, -, ⟨a₁, a₂, h12, hA, z₁, z₂, hz, hB, -⟩, -⟩ := hres
  obtain ⟨v₁, h₁⟩ := hasV_of_inv v hA hyt
  obtain ⟨v₂, h₂⟩ := hasV_of_inv v hB hyu
  exact hasV_excl h12 h₁ (hasV_join hz h₂)

/-! ## Two schedules, run -/

/-- The run in which the scheduler moves the first ready thread (or the last), within `fuel`
moves: main's result once no thread can move. -/
def runPick (v : Nat → Nat) (last : Bool) : Nat → Cfg TM TM Nat K Nat → Option Nat
  | 0, _ => none
  | n + 1, k =>
    match (if last then k.readyList.reverse else k.readyList) with
    | [] => (k.get .root).bind fun th => match th.status with
      | .done r => some r
      | _ => none
    | i :: _ =>
      match move (prog v) ⟨fun _ => Orc.zero, fun _ => 0⟩ k i with
      | some (.ret _ (.ok (), k')) => runPick v last n k'
      | _ => none

-- the sum of `1, 10, 100, 1000` under both schedules
#guard runPick (fun j => 10 ^ j) false 200 k₀ = some 1111
#guard runPick (fun j => 10 ^ j) true 200 k₀ = some 1111

/-! ## A child of an unordered spawn at a barrier, and a detach -/

namespace Agent

open FVM.Tests.Concurrency.PoolLogic.Logic.Sibling (pf)

/-- The controls. Main creates the barrier (`m0`), spawns the agent with a spawn that orders
nothing (`m1 b`), arrives at `b` (`m2 b a`, `a` the agent), drops its slot (`m3 b a`), detaches the
agent (`m4 a`) and finishes (`m5`); the agent arrives with an arrival that synchronises with
nothing (`a0 b`), drops its slot (`a1 b`) and finishes (`a2`). -/
inductive K where
  | m0
  | m1 (b : Tid)
  | m2 (b a : Tid)
  | m3 (b a : Tid)
  | m4 (a : Tid)
  | m5
  | a0 (b : Tid)
  | a1 (b : Tid)
  | a2

/-- One step of a thread: pure steps only. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 2 false (fun b => .m1 b) false)))
  | _, .m1 b => pure (.spawn (.a0 b) mem₀ (fun a => .m2 b a) .unsync)
  | _, .m2 b a => pure (.block (.bar (.arrive b [0] (.m3 b a))))
  | _, .m3 b a => pure (.block (.bar (.drop b .unsync (.m4 a))))
  | _, .m4 a => pure (.block (.detach a .m5))
  | _, .m5 => pure (.done 1)
  | _, .a0 b => pure (.block (.bar (.arrive b [0] (.a1 b) { kd := .unsync })))
  | _, .a1 b => pure (.block (.bar (.drop b .unsync .a2)))
  | _, .a2 => pure (.done 7)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-- **The protocol**: two slots, one phase, not strict, nothing handed in or taken out. -/
def proto : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := false
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- The threads' roles: main and the agent. -/
inductive Role where
  | main
  | agent

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- A view holding both slots of `b` at phase 0, and nothing else: the creator's. -/
def Both (V : BV) (b : Tid) : Prop :=
  V b 0 = some (proto, 0) ∧ V b 1 = some (proto, 0) ∧ ∀ b' s, ¬ (b' = b ∧ s < 2) → V b' s = none

/-- A view holding slot `j` of `b` alone, at phase `n`. -/
def Solo (V : BV) (b : Tid) (j n : Nat) : Prop :=
  V b j = some (proto, n) ∧ ∀ b' s, ¬ (b' = b ∧ s = j) → V b' s = none

/-- What a thread knows at a control: its slots, exactly, and main the permission to join the
agent from the spawn to the detach. -/
def IvP : Role → Perms Role → BV → K → Prop
  | .main, _, V, .m0 => NoSlot V
  | .main, _, V, .m1 b => Both V b
  | .main, P, V, .m2 b a => Solo V b 0 0 ∧ P a = some .agent
  | .main, P, V, .m3 b a => Solo V b 0 1 ∧ P a = some .agent
  | .main, P, V, .m4 a => NoSlot V ∧ P a = some .agent
  | .main, _, V, .m5 => NoSlot V
  | .agent, _, V, .a0 b => Solo V b 1 0
  | .agent, _, V, .a1 b => Solo V b 1 1
  | .agent, _, V, .a2 => NoSlot V
  | _, _, _, _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K) : SA :=
  fun _ _ _ => pf (IvP x P V c)

/-- Main finishes with 1, the agent with 7. -/
def Po : Tid → Role → Nat → SA
  | _, .main, r => fun _ _ _ => pf (r = 1)
  | _, .agent, r => fun _ _ _ => pf (r = 7)

/-- A thread waits only for the phase, its slot moved on, to resume at its drop. -/
def WtP : Role → Perms Role → BV → Wait TM K Nat → Prop
  | .main, P, V, .bar (.phase b _ c) => ∃ a, c = .m3 b a ∧ Solo V b 0 1 ∧ P a = some .agent
  | .agent, _, V, .bar (.phase b _ c) => c = .a1 b ∧ Solo V b 1 1
  | _, _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (P : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP x P V w)

/-- An arrival with slot `j` of `b` alone, at phase 0: the level rule holds, and the slot is
alone at phase 1 after. -/
theorem arrive_ok {V : BV} {b : Tid} {j : Nat} (hS : Solo V b j 0) :
    V.LevelOk b j (proto.level 0) ∧ Solo (V.set b j (some (proto, 1))) b j 1 :=
  ⟨(fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'),
    by simp [BarView.set], fun b' s' h => by simp [BarView.set, h, hS.2 b' s' h]⟩

/-- A drop of slot `j` of `b`, alone and its phase over: the request's conditions, and no slot
after. -/
theorem drop_ok {V : BV} {b : Tid} {j : Nat} (hS : Solo V b j 1) :
    V b j = some (proto, proto.phases) ∧ V.Only b j ∧ NoSlot (V.set b j none) := by
  refine ⟨hS.1, fun s' hne => hS.2 b s' fun h => hne h.2, fun b' s' => ?_⟩
  by_cases he : b' = b ∧ s' = j
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-- At a leave with slot `j` of `b` alone at phase 1, the barrier hands out nothing: the
resource stays empty. -/
theorem leave_emp {V : BV} {b : Tid} {j n sl : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat}
    {d a : Res Nat (Nat × Nat) Nat Nat} (hS : Solo V b j 1) (hv : V b sl = some (π, n + 1))
    (hj : Res.Join Res.emp d a) (hd : π.post n sl d) : emp a := by
  have hsl : sl = j := by
    by_cases hne : sl = j
    · exact hne
    · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
  subst hsl
  rw [hS.1] at hv; cases hv
  rw [Res.Join.emp_left_iff.1 hj]; exact hd

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K)
    (nx : Next TM TM K Nat) (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **The agent's specification** in the barrier logic, by its parts. -/
def specB : BarSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P V c := by
    simp only [withS_S0']
    cases x <;> cases c
    case main.m0 =>
      refine triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun b _ => ⟨proto, rfl, rfl, ⟨?_, ?_, fun b' s' hn => ?_⟩, hr⟩⟩
      · simp [BarView.add, proto]
      · simp [BarView.add, proto]
      · by_cases hb' : b' = b
        · subst hb'
          have : ¬ s' < 2 := fun h => hn ⟨rfl, h⟩
          simp [BarView.add, this, proto]
        · simp only [BarView.add, hb', ite_false]; exact hV b' s'
    case main.m1 b =>
      -- the agent gets slot 1 and starts with the empty resource; main keeps its whole one
      refine triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨h0, h1, ho⟩, hr⟩ n _ _ _ =>
        ⟨.agent, Perms.empty, BarView.empty.set b 1 (some (proto, 0)), Perms.empty_sub _,
          fun b' s' y hy => ?_, ⟨⟨⟨?_, fun b' s' hn => ?_⟩, Perms.add_self _ _ _⟩, hr⟩,
          ⟨by simp [BarView.set], fun b' s' h => by simp [BarView.set, BarView.empty, h]⟩, rfl⟩
      · simp only [BarView.set, BarView.empty] at hy
        split at hy
        · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; exact h1
        · cases hy
      · simp [BarView.without, BarView.set, BarView.empty, h0]
      · by_cases he : b' = b ∧ s' = 1
        · obtain ⟨rfl, rfl⟩ := he; simp [BarView.without, BarView.set]
        · simp only [BarView.without, BarView.set, BarView.empty, he, ite_false,
            Option.isSome_none, Bool.false_eq_true]
          refine ho b' s' fun ⟨hb, hs⟩ => he ⟨hb, ?_⟩
          have : s' ≠ 0 := fun e => hn ⟨hb, e⟩
          omega
    case main.m2 b a =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨⟨hS, ha⟩, hr⟩ =>
        ⟨trivial, rfl, 0, proto, 0, hS.1, by decide, Nat.one_pos, fun _ => rfl, (arrive_ok hS).1,
          rfl, rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, r,
          Res.emp, join_emp r, hr, ⟨a, rfl, (arrive_ok hS).2, ha⟩, rfl⟩
    case main.m3 b a =>
      refine triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hS, ha⟩, hr⟩ => ?_
      obtain ⟨h1, h2, h3⟩ := drop_ok hS
      exact ⟨trivial, 0, proto, h1, rfl, h2, ⟨h3, ha⟩, hr⟩
    case main.m4 a =>
      -- the detach: the permission to join the agent, consumed
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨⟨hV, ha⟩, hr⟩ =>
        ⟨trivial, ⟨_, ha⟩, hV, hr⟩
    case main.m5 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, rfl, hr⟩
    case agent.a0 b =>
      -- an arrival that synchronises with nothing hands in the empty resource
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hS, hr⟩ =>
        ⟨trivial, rfl, 1, proto, 0, hS.1, by decide, Nat.one_pos, fun _ => rfl, (arrive_ok hS).1,
          rfl, rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, r,
          Res.emp, join_emp r, ⟨hr, hr⟩, ⟨rfl, (arrive_ok hS).2⟩, rfl⟩
    case agent.a1 b =>
      refine triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hS, hr⟩ => ?_
      obtain ⟨h1, h2, h3⟩ := drop_ok hS
      exact ⟨trivial, 1, proto, h1, rfl, h2, h3, hr⟩
    case agent.a2 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨idle_of hV, rfl, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h.1
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    cases x <;> exact sep_elim_left ha fun _ h => False.elim h.1
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact False.elim h.1
  leave _ x _ _ _ _ _ _ _ _ _ _ _ hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    cases x with
    | main =>
      obtain ⟨_, d, hj, ⟨⟨a, rfl, hS, ha⟩, rfl⟩, hd⟩ := ha
      exact ⟨⟨hS, ha⟩, leave_emp hS hv hj hd⟩
    | agent =>
      obtain ⟨_, d, hj, ⟨⟨rfl, hS⟩, rfl⟩, hd⟩ := ha
      exact ⟨hS, leave_emp hS hv hj hd⟩

/-- **The agent's specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (po : POrc) :
    BarPInv spec po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ pf (NoSlot BarView.empty)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, fun _ _ => rfl, rfl⟩

/-- **Main finishes with 1**, having met the agent at the barrier and detached it, in every
interleaving. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {x : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done x) (hj : th.joined = false) : x = 1 := by
  obtain ⟨y, hy, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : y = .main := hy (by decide)
  exact own_elim hown fun _ h => h.1

/-- **No barrier fault, `stuck` included**, in every interleaving: the agent is a member like
any other. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

/-- **No join fault**, the detach's included, in every interleaving. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} (hr : Reach prog po k₀ l k) {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') :
    False :=
  spec.no_join_fault (start_inv po) hr he

/-- **The scheduler-driven run ends in no join fault, no barrier fault and no disallowed
error**, at every pool oracle. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  spec.run_safe (fun _ _ _ _ => rfl) po (start_inv po) h

/-- Main's result, if the scheduler-driven run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

-- under two schedules, main finishes with 1
#guard mainOut [] = some 1
#guard mainOut [1, 0, 1, 0, 1, 0, 1] = some 1

/-- **An arrival that synchronises with nothing hands in no cell**: where what the protocol's slot
hands in (`hand`, its `pre` for a protocol without transactions) owns a cell, what such an arrival
hands in holds of no resource. -/
theorem handIn_unsync_noCell (π : BarProtocol Nat (Nat × Nat) Nat Nat) (l : Nat × Nat)
    (n s : Nat) (hp : ∀ r, π.hand n s r → ∃ v, cellPt l Perm.full v r)
    (r : Res Nat (Nat × Nat) Nat Nat) : ¬ π.handIn .unsync n s r := fun ⟨he, hpre⟩ => by
  obtain ⟨v, hv⟩ := hp r hpre
  subst he
  exact absurd hv.1 (by simp [Res.emp, Frag.emp])

end Agent

end FVM.Tests.Concurrency.PoolLogic.PhaseRule
