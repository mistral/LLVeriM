import LLVM2Lean.IR.Spec.Inst

/-!
# Choices among floating-point candidates

(docs: program logic, "Floating point specifications"; floating point, "NaNs")

A floating-point math operation resolves its candidates with `pick` (`Sem/Float.lean`). Its specs:

* `Spec.pickM`, the **∀-spec of a choice among candidates**: the postcondition must hold for every
  candidate, and for poison when there is none; the internal oracle's counter advances as
  `FpCfg.reads` says (`pickTicks`); `Spec.pick_cands` over a result's candidates (`FP.Res.cands`,
  never empty) has no poison case;
* candidate lists without duplicates (`FP.nodup_ofCore`), so that without flags the candidates of
  `Sem/Float.lean` are exactly the value layer's;
* `RetsIn x R`: `x` returns one of `R` with no event and no error, changing only the oracle
  counters (`pick`, `either`, `map`), and its ∀-spec over `R` at any counters (`RetsIn.spec`), for
  `llvm.fmuladd`'s two branches.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## Choosing among candidates -/

/-- The oracle counters after `pick` over `n` candidates: the internal counter advances when
`pick` reads it (`FpReads`). -/
def pickTicks (fp : FpCfg) (n : Nat) (t : Ticks) : Ticks :=
  if fp.reads == .always || 2 ≤ n then t.bump .int else t

/-- The decoder of a result gives poison exactly on the empty list, and a candidate otherwise. -/
theorem decCand_cases {w : Nat} (cs : List (BitVec w)) (n : Nat) :
    cs = [] ∧ decCand cs n = .poison ∨ ∃ c ∈ cs, decCand cs n = .val c := by
  cases cs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons d ds => exact Or.inr ⟨_, decList_mem d ds n, rfl⟩

theorem pick_run {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) (o : Orc) (s : St) :
    (pick fp cs).run o s = .ret [] (.ok (if fp.reads == .always || 2 ≤ cs.length then
      decCand cs (o.int s.ticks.int) else decCand cs 0),
      s.setTicks (pickTicks fp cs.length s.ticks)) := by
  unfold pick pickTicks
  split
  all_goals rfl

section Pick
variable {w : Nat} (fp : FpCfg) (E : SemM.EPost Outcome St Event)

/-- **`pick`, a ∀-spec**: poison if there is no candidate, and every candidate otherwise. -/
@[spec] theorem Spec.pickM (Q : PVal w → SemM.Assn St Event) (cs : List (BitVec w)) :
    Triple (pick fp cs)
      ((fun o s h => cs = [] → Q .poison o (s.setTicks (pickTicks fp cs.length s.ticks)) h) ⊓
        (fun o s h => ∀ c ∈ cs, Q (.val c) o (s.setTicks (pickTicks fp cs.length s.ticks)) h))
      Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨h0, h1⟩ := hp
  rw [M.wp_of_run (pick_run fp cs o s)]
  split
  all_goals
    rcases decCand_cases cs (_ : Nat) with ⟨hc, hd⟩ | ⟨c, hc, hd⟩
    · rw [hd]; exact h0 hc
    · rw [hd]; exact h1 c hc

/-- `pick` over no candidate: poison. -/
@[spec high] theorem Spec.pick_nil (Q : PVal w → SemM.Assn St Event) :
    Triple (pick fp ([] : List (BitVec w)))
      (fun o s h => Q .poison o (s.setTicks (pickTicks fp 0 s.ticks)) h) Q E :=
  ⟨fun o s h hq => by
    rw [M.wp_of_run (pick_run fp [] o s)]
    split <;> exact hq⟩

/-- `pick` over a result's candidates (`FP.Res.cands`, never empty): every candidate. -/
@[spec high] theorem Spec.pick_cands (Q : PVal w → SemM.Assn St Event) (r : FP.Res w) :
    Triple (pick fp r.cands)
      (fun o s h => ∀ c : BitVec w, c ∈ r.cands →
        Q (.val c) o (s.setTicks (pickTicks fp r.cands.length s.ticks)) h) Q E :=
  ⟨fun o s h hq => (Spec.pickM fp E Q r.cands).le_wp o s h (by
    simp only [meet_apply_3]; exact ⟨fun h0 => absurd h0 (FP.Res.cands_ne_nil r), hq⟩)⟩

variable (Q : Val → SemM.Assn St Event)

/-- `pick`, its result wrapped by `g`: `Spec.pickM` through the wrapper. -/
theorem Spec.pick_ret (cs : List (BitVec w)) (g : PVal w → Val) :
    Triple (do return g (← pick fp cs) : M Val)
      ((fun o s h => cs = [] → Q (g .poison) o (s.setTicks (pickTicks fp cs.length s.ticks)) h) ⊓
        (fun o s h => ∀ c ∈ cs, Q (g (.val c)) o (s.setTicks (pickTicks fp cs.length s.ticks)) h))
      Q E :=
  Triple.bind _ _ _ (Spec.pickM fp E (fun r => Q (g r)) cs) fun _ =>
    Triple.pure _ PartialOrder.rel_refl

/-- `pick` over a non-empty list, its result wrapped by `g`: every candidate. -/
theorem Spec.pick_ret_ne {cs : List (BitVec w)} (hne : cs ≠ []) (g : PVal w → Val) :
    Triple (do return g (← pick fp cs) : M Val)
      (fun o s h => ∀ c ∈ cs, Q (g (.val c)) o (s.setTicks (pickTicks fp cs.length s.ticks)) h)
      Q E :=
  ⟨fun o s h hq => (Spec.pick_ret fp E Q cs g).le_wp o s h (by
    simp only [meet_apply_3]; exact ⟨fun h0 => absurd h0 hne, hq⟩)⟩

end Pick

/-! ## Candidate lists without duplicates -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups _⟩
    simp [List.mem_eraseDups, List.mem_filter]
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.eraseDups_cons, List.filter_eq_self.mpr, eraseDups_of_nodup hl]
    intro b hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    rintro rfl; exact ha hb

/-- A NaN result lists each of LangRef's NaNs once. -/
theorem FP.nodup_nanRes (nd : NanDefault) (f : FTy) (ins : List (BitVec f.width))
    (apf : BitVec f.width) : (FP.nanRes nd f ins apf).cands.Nodup := by
  simp only [FP.nanRes, FP.Res.cands]
  refine List.nodup_cons.mpr ⟨?_, (nodup_eraseDups _).filter _⟩
  simp [List.mem_filter]

/-- The result of a core operation lists each candidate once. -/
theorem FP.nodup_ofCore (nd : NanDefault) (f : FTy) (ins : List (BitVec f.width))
    (u : Float.Model.UnpackedFloat) (apf : BitVec f.width) :
    (FP.ofCore nd f ins u apf).cands.Nodup := by
  unfold FP.ofCore
  split
  · exact FP.nodup_nanRes ..
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

/-- A candidate of a result that is not a NaN is its bits. -/
theorem FP.Res.eq_of_mem_cands_bits {w : Nat} {r : FP.Res w} {b c : BitVec w} (h : r = .bits b)
    (hc : c ∈ r.cands) : c = b := by
  subst h; exact List.mem_singleton.mp hc

/-- A candidate of a result that is a NaN is a NaN, when the result comes from a core operation
(`FP.ofCore`: `FBinOp.bits`, `FP.fma`, `FP.fpcast`, …). -/
theorem FP.Res.isNaN_of_mem_cands_ofCore {nd : NanDefault} {f : FTy} {ins : List (BitVec f.width)}
    {u : Float.Model.UnpackedFloat} {apf d c : BitVec f.width} {rest : List (BitVec f.width)}
    (h : FP.ofCore nd f ins u apf = .nan d rest) (hc : c ∈ (FP.ofCore nd f ins u apf).cands) :
    FP.isNaN f c = true :=
  FP.isNaN_of_ofCore_eq_nan h c (by rw [h] at hc; exact hc)

/-! ## Computations that return one of a list -/

/-- A computation that returns, with no event and no error, one of `R`, the state changed in its
oracle counters only. -/
def RetsIn {α : Type} (x : M α) (R : List α) : Prop :=
  ∀ o s, ∃ r ∈ R, ∃ t, x.run o s = .ret [] (.ok r, s.setTicks t)

/-- The ∀-spec of a computation that returns one of `R`: every element, at any counters. -/
theorem RetsIn.spec {α : Type} {x : M α} {R : List α} (hx : RetsIn x R)
    (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple x (fun o s h => ∀ r ∈ R, ∀ t, Q r o (s.setTicks t) h) Q E :=
  ⟨fun o s h hq => by
    obtain ⟨r, hr, t, hrun⟩ := hx o s
    rw [M.wp_of_run hrun]; exact hq r hr t⟩

theorem RetsIn.pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    RetsIn (pick fp cs) (if cs = [] then [.poison] else cs.map .val) := by
  have key : ∀ n, decCand cs n ∈ (if cs = [] then [PVal.poison] else cs.map PVal.val) := by
    intro n
    rcases decCand_cases cs n with ⟨hc, hd⟩ | ⟨c, hc, hd⟩
    · subst hc; simp [hd]
    · have hne := List.ne_nil_of_mem hc
      simp only [hd, hne, ↓reduceIte, List.mem_map]
      exact ⟨c, hc, rfl⟩
  intro o s
  refine ⟨_, ?_, _, pick_run fp cs o s⟩
  cases (fp.reads == FpReads.always || decide (2 ≤ cs.length)) <;> exact key _

theorem RetsIn.mono {α : Type} {x : M α} {R R' : List α} (hx : RetsIn x R)
    (h : ∀ r ∈ R, r ∈ R') : RetsIn x R' := by
  intro o s
  obtain ⟨r, hr, t, hrun⟩ := hx o s
  exact ⟨r, h r hr, t, hrun⟩

theorem RetsIn.map {α β : Type} {x : M α} {R : List α} (hx : RetsIn x R) (g : α → β) :
    RetsIn (do return g (← x)) (R.map g) := by
  intro o s
  obtain ⟨r, hr, t, hrun⟩ := hx o s
  refine ⟨g r, List.mem_map_of_mem hr, t, ?_⟩
  rw [SemM.run_bind, hrun]; rfl

/-- `either` returns what one of its branches returns. -/
theorem RetsIn.either {α : Type} {X Y : M α} {RX RY : List α} (hX : RetsIn X RX)
    (hY : RetsIn Y RY) : RetsIn (FVM.either .int X Y) (RX ++ RY) := by
  intro o s
  have hd : SemM.run (chooseBool .int : M Bool) o s =
      .ret [] (.ok (decBool (o.int s.ticks.int)), s.setTicks (s.ticks.bump .int)) := rfl
  unfold FVM.either
  rw [SemM.run_bind, hd, T.ret_bind, T.prepend_nil]
  cases decBool (o.int s.ticks.int)
  · obtain ⟨r, hr, t, h⟩ := hY o (s.setTicks (s.ticks.bump .int))
    exact ⟨r, List.mem_append_right _ hr, t, h⟩
  · obtain ⟨r, hr, t, h⟩ := hX o (s.setTicks (s.ticks.bump .int))
    exact ⟨r, List.mem_append_left _ hr, t, h⟩

end LLVM2Lean.IR
