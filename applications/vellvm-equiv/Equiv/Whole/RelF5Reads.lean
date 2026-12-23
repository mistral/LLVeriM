import Equiv.Ops.FloatOracleList

/-!
# Layer 1: the oracle of a run machine, by position

`FloatOracleList` answers a given list of requests (`Req`) with `oracleOf`. Here the requests come
from a run machine: a step relation `S` on positions and the requests `Rq x` that the step leaving
`x` makes of LLVM2Lean's internal oracle (`[.free]` at an allocating head, `[.nan cs i]` at a float
instruction whose result is a NaN Vellvm picks as `cs[i]`, `[]` otherwise). The F5 instance is
`S := GlueF4.VStep4 q F` (`RelF5.lean`).

* `ReadsTo S Rq x rs z`: a run from `x` to `z` makes the requests `rs`, in order.
* `OracleFrom S Rq o x k`: on every run from `x`, the `j`-th request is answered at `o.int (k + j)`.
  It is the run-level half of `RelF5`; the state-level half is `tick s .int = k`.
* `oracleFrom_step` (preservation): one step from `x` moves `k` past `Rq x`.
  `oracleFrom_handoff` (the step's interface): at a state whose counter is `k`, the step's own
  requests are `OracleAt`, so `oracleAt_free`/`oracleAt_nan` answer them.
* `oracleRun S Rq x0` (the witness): answer `n` is the `n`-th request of a run from `x0` that has
  one, else `0`. It is well defined when the runs' request lists are prefix-comparable
  (`ReadsDet`): Vellvm's run is deterministic, so this is the determinism of the machine on
  reached positions. Then `OracleFrom S Rq (oracleRun S Rq x0) x0 0` (`oracleFrom_oracleRun`), and
  `oracleRun` is `LibOk` when every request is well formed (`libOk_oracleRun`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false

universe u

namespace Equiv.Whole.RelF5

open Equiv.Ops.FOracle (Req ansList OracleAt)

section
variable {α : Type u} (S : α → α → Prop) (Rq : α → List Req)

/-- **The requests of a run**: `ReadsTo S Rq x rs z` when a run of `S` from `x` reaches `z`, and its
steps make the requests `rs`, in order. -/
inductive ReadsTo : α → List Req → α → Prop where
  | refl (x : α) : ReadsTo x [] x
  | step {x y z : α} {rs : List Req} : S x y → ReadsTo y rs z → ReadsTo x (Rq x ++ rs) z

/-- **The oracle answers the run from `x` from counter `k`**: on every run from `x`, the `j`-th
request is answered at `o.int (k + j)`. -/
def OracleFrom (o : FVM.Orc) (x : α) (k : Nat) : Prop :=
  ∀ rs z, ReadsTo S Rq x rs z → ∀ j (hj : j < rs.length), o.int (k + j) = rs[j].ans

/-- **The runs from `x0` are deterministic in their requests**: the request lists of any two runs
are prefix-comparable. -/
def ReadsDet (x0 : α) : Prop :=
  ∀ rs z rs' z', ReadsTo S Rq x0 rs z → ReadsTo S Rq x0 rs' z' → rs <+: rs' ∨ rs' <+: rs

/-- **Every request of a run from `x0` is well formed** (`Req.Ok`: Vellvm's index is one of
LLVM2Lean's candidates). -/
def ReadsOk (x0 : α) : Prop :=
  ∀ rs z, ReadsTo S Rq x0 rs z → ∀ r ∈ rs, r.Ok

/-- **The oracle of the runs from `x0`**: answer `n` is `Req.ans` of the `n`-th request of a run that
makes more than `n` requests, else `0`; every environment answer is `0`. -/
noncomputable def oracleRun (x0 : α) : FVM.Orc :=
  haveI := Classical.propDecidable
  ⟨fun n => if h : ∃ rs z, ReadsTo S Rq x0 rs z ∧ n < rs.length then
      (Classical.choose h)[n]'(Classical.choose_spec (Classical.choose_spec h)).2 |>.ans
    else 0,
   fun _ => 0⟩

end

section
variable {α : Type u} {S : α → α → Prop} {Rq : α → List Req}

/-- **Preservation**: one step from `x` moves the counter past the step's own requests. -/
theorem oracleFrom_step {o : FVM.Orc} {x y : α} {k : Nat} (h : OracleFrom S Rq o x k)
    (hs : S x y) : OracleFrom S Rq o y (k + (Rq x).length) := by
  intro rs z hr j hj
  have := h _ _ (ReadsTo.step hs hr) ((Rq x).length + j) (by simp; omega)
  rw [show k + ((Rq x).length + j) = k + (Rq x).length + j by omega] at this
  rw [this, List.getElem_append_right (by omega)]
  simp

/-- **The hand-off**: at a state whose internal counter is `k`, the step's own requests are
`OracleAt`, so `FOracle.oracleAt_free`/`oracleAt_nan` answer them one by one. -/
theorem oracleFrom_handoff {H : Type} {o : FVM.Orc} {x y : α} {k : Nat} (h : OracleFrom S Rq o x k)
    (hs : S x y) {s : LLVM2Lean.IR.StG H} (ht : FVM.HasTicks.tick s .int = k) :
    OracleAt o s (ansList (Rq x)) := by
  intro j hj
  have hj' : j < (Rq x).length := by simpa [ansList] using hj
  have := h _ _ (ReadsTo.step hs (ReadsTo.refl y)) j (by simpa using hj')
  rw [ht, this]
  simp [ansList]

/-- **The witness**: under `ReadsDet`, `oracleRun` answers the runs from `x0` from counter `0`. -/
theorem oracleFrom_oracleRun {x0 : α} (hD : ReadsDet S Rq x0) :
    OracleFrom S Rq (oracleRun S Rq x0) x0 0 := by
  intro rs z hr j hj
  have hex : ∃ rs z, ReadsTo S Rq x0 rs z ∧ (0 + j) < rs.length := ⟨rs, z, hr, by omega⟩
  simp only [oracleRun, Nat.zero_add] at hex ⊢
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨z', hr', hj'⟩ := Classical.choose_spec hex
  congr 1
  rcases hD _ _ _ _ hr' hr with hp | hp
  · exact hp.getElem hj'
  · exact (hp.getElem hj).symm

/-- **A deterministic machine is request-deterministic**: if every position a run from `x0` reaches
has at most one successor, the runs from `x0` make prefix-comparable requests. -/
theorem readsDet_of_det {x0 : α}
    (hdet : ∀ x y y', (∃ rs, ReadsTo S Rq x0 rs x) → S x y → S x y' → y = y') :
    ReadsDet S Rq x0 := by
  intro rs z rs' z' h h'
  induction h generalizing rs' with
  | refl x => exact .inl (List.nil_prefix)
  | @step x y z rs hs hr ih =>
    cases h' with
    | refl => exact .inr (List.nil_prefix)
    | @step _ y' _ rs'' hs' hr' =>
      obtain rfl := hdet _ _ _ ⟨[], .refl _⟩ hs hs'
      have hdet' : ∀ a b b', (∃ rs, ReadsTo S Rq y rs a) → S a b → S a b' → b = b' :=
        fun a b b' ⟨rs0, h0⟩ => hdet a b b' ⟨_, .step hs h0⟩
      rcases ih hdet' rs'' hr' with hp | hp
      · exact .inl ((List.prefix_append_right_inj _).2 hp)
      · exact .inr ((List.prefix_append_right_inj _).2 hp)

/-- **`oracleRun` is `LibOk`** when every request of a run from `x0` is well formed. -/
theorem libOk_oracleRun (m : LLVM2Lean.IR.Module) (file : String) {x0 : α}
    (hOk : ReadsOk S Rq x0) : Equiv.Whole.LibOk m file (oracleRun S Rq x0) := by
  refine ⟨fun n => ?_, fun _ => rfl⟩
  simp only [oracleRun]
  split
  · rename_i hex
    obtain ⟨z', hr', hj'⟩ := Classical.choose_spec hex
    have hok := hOk _ _ hr' _ (List.getElem_mem hj')
    generalize (Classical.choose hex)[n] = r at hok ⊢
    cases r with
    | nan cs i => exact Equiv.Ops.FOracle.pickAns_ne_one cs hok
    | free => simp [Req.ans]
  · simp

end

/-! ## Rule 6: instance and mutations -/

namespace Examples

/-- A two-step machine: `0 → 1 → 2`. The first step allocates (a free read), the second picks a
NaN that Vellvm resolves as candidate `1` of two. -/
def S2 (x y : Nat) : Prop := y = x + 1 ∧ x < 2

def cs2 : List (BitVec 8) := [0x7f, 0xff]

def Rq2 : Nat → List Req
  | 0 => [.free]
  | 1 => [.nan cs2 1]
  | _ => []

theorem readsTo_S2 : ReadsTo S2 Rq2 0 [.free, .nan cs2 1] 2 :=
  .step (y := 1) ⟨rfl, by decide⟩ (.step (y := 2) ⟨rfl, by decide⟩ (.refl 2))

/-- The requests of a run of `S2` from `x ≤ 2` are those of `Rq2` from `x` up to its end. -/
theorem readsTo_S2_inv {x : Nat} {rs : List Req} {z : Nat} (h : ReadsTo S2 Rq2 x rs z) :
    x ≤ z ∧ rs = ((List.range (z - x)).map (· + x)).flatMap Rq2 := by
  induction h with
  | refl x => simp
  | @step x y z rs hs _ ih =>
    obtain ⟨rfl, hx⟩ := hs
    obtain ⟨h1, rfl⟩ := ih
    refine ⟨by omega, ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, z = x + 1 + d := ⟨z - (x + 1), by omega⟩
    rw [show x + 1 + d - x = d + 1 by omega, show x + 1 + d - (x + 1) = d by omega,
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.flatMap_cons, Nat.zero_add]
    congr 2
    apply List.map_congr_left; intro i _; simp only [Function.comp]; omega

/-- **Instance**: `S2` is request-deterministic from `0`, all its requests are well formed, and
`oracleRun` answers `[0, 3]` (index `1` avoided as `1 + 2`), the candidate `0xff` at the NaN read. -/
theorem readsDet_S2 : ReadsDet S2 Rq2 0 := by
  intro rs z rs' z' h h'
  obtain ⟨-, rfl⟩ := readsTo_S2_inv h
  obtain ⟨-, rfl⟩ := readsTo_S2_inv h'
  simp only [Nat.sub_zero, Nat.add_zero, List.map_id'] at *
  rcases Nat.le_total z z' with hl | hl
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [List.range_add, List.flatMap_append]; exact List.prefix_append _ _
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [List.range_add, List.flatMap_append]; exact List.prefix_append _ _

theorem readsOk_S2 : ReadsOk S2 Rq2 0 := by
  intro rs z h r hr
  obtain ⟨-, rfl⟩ := readsTo_S2_inv h
  simp only [Nat.sub_zero, List.mem_flatMap] at hr
  obtain ⟨i, -, hi⟩ := hr
  match i, hi with
  | 0, hi => simp [Rq2] at hi; subst hi; trivial
  | 1, hi => simp [Rq2] at hi; subst hi; show 1 < cs2.length; decide
  | _ + 2, hi => simp [Rq2] at hi

theorem oracleRun_S2 : (oracleRun S2 Rq2 0).int 0 = 0 ∧ (oracleRun S2 Rq2 0).int 1 = 3 := by
  have h := oracleFrom_oracleRun readsDet_S2 _ _ readsTo_S2
  exact ⟨h 0 (by decide), h 1 (by decide)⟩

theorem decode_S2 : LLVM2Lean.IR.decCand cs2 ((oracleRun S2 Rq2 0).int 1) = .val 0xff := by
  rw [oracleRun_S2.2]; decide

/-- **Instance of the hand-off**: after the first step (one free read, counter `1`), the second
step's NaN request is `OracleAt`. -/
theorem handoff_S2 {H : Type} (s : LLVM2Lean.IR.StG H) (ht : FVM.HasTicks.tick s .int = 1) :
    OracleAt (oracleRun S2 Rq2 0) s (ansList [.nan cs2 1]) :=
  oracleFrom_handoff (oracleFrom_step (oracleFrom_oracleRun readsDet_S2) ⟨rfl, by decide⟩)
    (y := 2) ⟨rfl, by decide⟩ ht

/-- **Mutation (no `ReadsDet`)**: a machine that branches at `0` and whose two runs to `3` make
different NaN requests. It is not `ReadsDet`, and no oracle is `OracleFrom` it: `ReadsDet` is
needed. -/
def Sb2 (x y : Nat) : Prop := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)

def Rqb2 : Nat → List Req
  | 1 => [.nan cs2 0]
  | 2 => [.nan cs2 1]
  | _ => []

theorem not_readsDet_Sb2 : ¬ ReadsDet Sb2 Rqb2 0 := by
  intro h
  have h1 : ReadsTo Sb2 Rqb2 0 [.nan cs2 0] 3 :=
    .step (y := 1) (.inl ⟨rfl, rfl⟩) (.step (y := 3) (.inr (.inr (.inl ⟨rfl, rfl⟩))) (.refl 3))
  have h2 : ReadsTo Sb2 Rqb2 0 [.nan cs2 1] 3 :=
    .step (y := 2) (.inr (.inl ⟨rfl, rfl⟩)) (.step (y := 3) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (.refl 3))
  rcases h _ _ _ _ h1 h2 with hp | hp <;>
    · have := hp.getElem (show 0 < 1 by decide); simp at this

theorem not_oracleFrom_Sb2 (o : FVM.Orc) : ¬ OracleFrom Sb2 Rqb2 o 0 0 := by
  intro h
  have h1 := h _ _ (.step (y := 1) (.inl ⟨rfl, rfl⟩)
    (.step (y := 3) (.inr (.inr (.inl ⟨rfl, rfl⟩))) (.refl 3))) 0 (by decide)
  have h2 := h _ _ (.step (y := 2) (.inr (.inl ⟨rfl, rfl⟩))
    (.step (y := 3) (.inr (.inr (.inr ⟨rfl, rfl⟩))) (.refl 3))) 0 (by decide)
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- **Mutation (no counter move)**: keeping the counter at `0` after the first step (as if its free
read did not tick) loses `OracleFrom`: answer `0` is not the NaN request's `3`. -/
theorem not_oracleFrom_stale : ¬ OracleFrom S2 Rq2 (oracleRun S2 Rq2 0) 1 0 := by
  intro h
  have := h _ _ (.step (y := 2) ⟨rfl, by decide⟩ (.refl 2)) 0 (by decide)
  rw [oracleRun_S2.1] at this
  exact absurd this (by decide)

end Examples

end Equiv.Whole.RelF5

