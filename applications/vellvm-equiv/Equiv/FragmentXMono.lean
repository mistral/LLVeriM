import Equiv.FragmentX

/-!
# Monotonicity of the fragment deciders

The fragments are cumulative: `F1fr ⊆ F2fr ⊆ … ⊆ F6fr`, with or without `freeze` (`fr`).

* `fxfr?_mono`: `k ≤ k' → fxfr? k fr p → fxfr? k' fr p`, so `fxfr?_succ` gives
  F`k` ⊆ F`(k+1)` for `k = 2 … 5`. Crossing from F2 to F3 takes `x3OkP p` (F3's per-definition
  clauses: `argvUnused`, `@main` does not use `argv`, D-0020; and
  `ptrConstOk`, no aggregate constant with a pointer leaf). F2 has no
  pointer operations, but its deciders do not check operand types, so a load through `argv` is in
  F2. From F3 on the clause is part of F`k` (`fxfr?_succ3`).
* `f1fr?_f2fr?`: `f1fr? fr p → f2fr? fr p` (`Equiv/Fragment.lean`'s F1 is inside F2), and
  `f1fr?_fxfr?` for every `k ≥ 2`.

Each clause of `FragmentX.lean` is guarded by `j ≤ k` and only widens with `k`, so the proofs are
structural (`simp`, `split`, `omega`; no `native_decide`, no `decide` on programs). Axioms:
`propext`, `Classical.choice`, `Quot.sound` (`#print axioms f1fr?_fxfr?`).

The version in `Equiv/` adds the `Prop` fragments `InF2` … `InF6fr`, `freeze`-monotonicity
(`fxfr?_fr`: F`k` ⊆ F`k`fr) and the `InF…` forms of the inclusions.
-/

namespace Equiv.FragX

open Equiv.Fragment Vellvm.Syntax.LLVMAst

/-! ## F`k` ⊆ F`k'` for `2 ≤ k ≤ k'` -/

theorem tyOk_mono {k k' : Nat} (hk : k ≤ k') (t : typ) (h : tyOk k t = true) : tyOk k' t = true := by
  refine tyOk.induct (motive_1 := fun t => tyOk k t = true → tyOk k' t = true)
    (motive_2 := fun ts => tyOkL k ts = true → tyOkL k' ts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  all_goals intros
  all_goals (try simp_all [tyOk, tyOkL]) <;> try omega

theorem tyOkL_mono {k k' : Nat} (hk : k ≤ k') (ts : List typ) (h : tyOkL k ts = true) :
    tyOkL k' ts = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp_all [tyOkL, tyOk_mono hk t]

theorem atomX_mono {k k' : Nat} (hk : k ≤ k') (gl : List global_id) (e : exp typ)
    (h : atomX k gl e = true) : atomX k' gl e = true := by
  refine atomX.induct (motive_1 := fun e => atomX k gl e = true → atomX k' gl e = true)
    (motive_2 := fun fs => atomXL k gl fs = true → atomXL k' gl fs = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e h
  all_goals intros
  all_goals (try simp_all [atomX, atomXL, tyOk_mono hk]) <;> try omega

theorem memTyOk_mono {k k' : Nat} (hk : k ≤ k') (t : typ) (h : memTyOk k t = true) :
    memTyOk k' t = true := by
  refine memTyOk.induct (motive_1 := fun t => memTyOk k t = true → memTyOk k' t = true)
    (motive_2 := fun ts => memTyOkL k ts = true → memTyOkL k' ts = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t h
  all_goals intros
  all_goals (try simp_all [memTyOk, memTyOkL]) <;> try omega

theorem tatom_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {x : typ × exp typ}
    (h : tatom k gl x = true) : tatom k' gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h ⊢
  exact ⟨tyOk_mono hk t h.1, atomX_mono hk gl e h.2⟩

theorem opF2_mono {k k' : Nat} (hk : k ≤ k') {fr : Bool} {gl : List global_id} {e : exp typ}
    (h : opF2 k fr gl e = true) : opF2 k' fr gl e = true := by
  have ha := atomX_mono hk gl
  have ht := @tatom_mono k k' hk gl
  unfold opF2 at h ⊢
  split at h <;> simp_all

theorem opF3_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {e : exp typ}
    (h : opF3 k gl e = true) : opF3 k' gl e = true := by
  have ha := atomX_mono hk gl
  have hm := memTyOk_mono hk
  unfold opF3 at h ⊢
  split at h <;> simp_all
  exact fun a b hab => (h.1.2 a b hab).1 |> fun h1 => ⟨h1, ha _ (h.1.2 a b hab).2⟩

theorem opF5_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {e : exp typ}
    (h : opF5 k gl e = true) : opF5 k' gl e = true := by
  have ha := atomX_mono hk gl
  unfold opF5 at h ⊢
  split at h <;> simp_all

theorem opF6_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {e : exp typ}
    (h : opF6 k gl e = true) : opF6 k' gl e = true := by
  have ha := atomX_mono hk gl
  unfold opF6 at h ⊢
  split at h <;> simp_all

theorem opX_mono {k k' : Nat} (hk : k ≤ k') {fr : Bool} {gl : List global_id} {e : exp typ}
    (h : opX k fr gl e = true) : opX k' fr gl e = true := by
  unfold opX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, opF2_mono hk h2⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨by omega, opF3_mono hk h2⟩))
  · exact Or.inl (Or.inr ⟨by omega, opF5_mono hk h2⟩)
  · exact Or.inr ⟨by omega, opF6_mono hk h2⟩

theorem callX_mono {k k' : Nat} (hk : k ≤ k') {env : Env} {ha : Bool} {id : instr_id}
    {i : instr typ} (h : callX k env ha id i = true) : callX k' env ha id i = true := by
  have ht := @tatom_mono k k' hk env.gl
  have hty := tyOk_mono hk
  unfold callX at h ⊢
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun a ha' => ?_⟩, h5⟩, ?_⟩, h7⟩, h8⟩
    · obtain ⟨a, attrs⟩ := a
      have := h4 _ ha'
      exact ⟨ht this.1, this.2⟩
    · split at h6 <;> simp_all
  · exact absurd h (by simp)

theorem instrF3_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id}
    {i : instr_id × instr typ} (h : instrF3 k gl i = true) : instrF3 k' gl i = true := by
  have ha := atomX_mono hk gl
  have hm := memTyOk_mono hk
  unfold instrF3 at h ⊢
  split at h <;> simp_all

theorem instrX_mono {k k' : Nat} (hk : k ≤ k') {fr : Bool} {env : Env} {ha : Bool}
    {i : instr_id × instr typ} (h : instrX k fr env ha i = true) : instrX k' fr env ha i = true := by
  unfold instrX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (h | h) | ⟨h1, h2⟩
  · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inr ?_)
    split at h
    · exact opX_mono hk h
    · exact callX_mono hk h
    · cases h
  · exact Or.inr ⟨by omega, instrF3_mono hk h2⟩

theorem termX_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {rt : Option typ}
    {t : terminator typ} (h : termX k gl rt t = true) : termX k' gl rt t = true := by
  unfold termX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    split at h2 <;> simp_all [tatom_mono hk]

theorem phiX_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {ph : phi typ}
    (h : phiX k gl ph = true) : phiX k' gl ph = true := by
  unfold phiX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h2 ⊢
    exact ⟨⟨h2.1.1, tyOk_mono hk _ h2.1.2⟩, fun x hx => atomX_mono hk gl _ (h2.2 x hx)⟩

theorem blockX_mono {k k' : Nat} (hk : k ≤ k') {fr : Bool} {env : Env} {ha : Bool}
    {rt : Option typ} {b : block typ} (h : blockX k fr env ha rt b = true) :
    blockX k' fr env ha rt b = true := by
  unfold blockX at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨⟨_, ph⟩, md⟩ := x
    have := h1 _ hx
    exact ⟨phiX_mono hk this.1, this.2⟩
  · obtain ⟨i, md⟩ := x
    have := h2 _ hx
    exact ⟨instrX_mono hk this.1, this.2⟩
  · obtain ⟨⟨_, t⟩, md⟩ := b.blk_term
    try simp only [Bool.and_eq_true] at h3 ⊢
    exact ⟨termX_mono hk h3.1, h3.2⟩

theorem protoX_mono {k k' : Nat} (hk : k ≤ k') {t : typ} {r : Option typ}
    (h : protoX k t = some r) : protoX k' t = some r := by
  unfold protoX at h ⊢
  split at h
  · rename_i r0 ps
    by_cases hp : tyOkL k ps = true
    · simp only [hp, tyOkL_mono hk ps hp, ↓reduceIte] at h ⊢
      split at h
      · exact h
      · by_cases hc : (tyOk k r0 && (decide (6 ≤ k) || !hasPtr r0)) = true
        · simp only [hc, ↓reduceIte] at h
          have hc' : (tyOk k' r0 && (decide (6 ≤ k') || !hasPtr r0)) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
            exact ⟨tyOk_mono hk _ hc.1, hc.2.elim (fun h6 => Or.inl (by omega)) Or.inr⟩
          simp only [hc', ↓reduceIte]; exact h
        · simp only [hc, ↓reduceIte, reduceCtorEq] at h
    · simp only [hp, ↓reduceIte, reduceCtorEq] at h
  · cases h

theorem globalOk_mono {k k' : Nat} (hk : k ≤ k') {gl : List global_id} {g : global typ}
    (h : globalOk k gl g = true) : globalOk k' gl g = true := by
  unfold globalOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨h1, h2⟩, memTyOk_mono hk _ h3⟩, h4⟩, ?_⟩, h6⟩
  split at h5
  · exact atomX_mono hk gl _ h5
  · cases h5

theorem tleX_mono {k k' : Nat} (hk : k ≤ k') {p : Prog} {gl : List global_id}
    {e : toplevel_entity typ (block typ × List (block typ))}
    (h : tleX k p gl e = true) : tleX k' p gl e = true := by
  unfold tleX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨by omega, ?_⟩
    split at h2
    · exact globalOk_mono hk h2
    · exact h2
    · cases h2

theorem defX_mono {k k' : Nat} (hk : k ≤ k') {p : Prog} {fr : Bool} {env : Env}
    {d : definition typ (block typ × List (block typ))}
    (ha : k < 3 → 3 ≤ k' → x3Ok d = true)
    (h : defX k p fr env d = true) : defX k' p fr env d = true := by
  unfold defX at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  · next rt hrt =>
    have hrt' : (if isMain d.df_prototype.dc_name = true then
        (if mainProtoOk d.df_prototype.dc_type = true then some (some (TYPE_I 32)) else none)
        else protoX k' d.df_prototype.dc_type) = some rt := by
      split at hrt
      · simp_all
      · simp only [*]; exact protoX_mono hk hrt
    rw [hrt']
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h5⟩, h4⟩ := h
    refine ⟨⟨⟨h1, fun b hb => blockX_mono hk (h2 b hb)⟩, h3, ?_⟩, h4.imp_left (fun h => ⟨by omega, h.2⟩)⟩
    by_cases hk' : k' < 3
    · exact Or.inl hk'
    · rcases h5 with h5 | h5
      · exact Or.inr (ha h5 (by omega))
      · exact Or.inr h5

/-- Below F4 the reserved-prefix clause is vacuous: an F`k` entity (`k < 4`) is `tleOk`, so `p` has
no global and no declaration, the only names `reservedFree` checks. -/
theorem reservedFree_of_tleX {k : Nat} (hk : k < 4) {p : Prog} {gl : List global_id}
    (h : p.all (tleX k p gl) = true) : reservedFree p = true := by
  have h' : p.all tleOk = true := List.all_eq_true.2 fun e he => by
    have := List.all_eq_true.1 h e he
    simpa [tleX, show ¬ 4 ≤ k by omega] using this
  have hg : globals p = [] := by
    simp only [globals, List.filterMap_eq_nil_iff]
    intro e he
    have := List.all_eq_true.1 h' e he
    cases e <;> simp_all [tleOk]
  have hd : decls p = [] := by
    simp only [decls, List.filterMap_eq_nil_iff]
    intro e he
    have := List.all_eq_true.1 h' e he
    cases e <;> simp_all [tleOk]
  simp [reservedFree, hg, hd]

/-- **The reserved-prefix clause is `true` below F4** (`reservedOk`'s `decide (k < 4)` disjunct), for
every `p`: so `f2fr?`/`f3fr?` (and F0..F3) are unchanged as sets by the clause, though clos4 reaches the
F2/F3 headlines through `fxfr?` syntactically. -/
theorem reservedOk_lt4 {k : Nat} {p : Prog} (h : k < 4) : reservedOk k p = true := by
  simp [reservedOk, h]

/-- **The fragments are cumulative**: F`k` (with or without `freeze`) is part of F`k'` for
`k ≤ k'`. -/
theorem fxfr?_mono {k k' : Nat} (hk : k ≤ k') {fr : Bool} {p : Prog}
    (ha : k < 3 → 3 ≤ k' → x3OkP p = true)
    (h : fxfr? k fr p = true) : fxfr? k' fr p = true := by
  unfold fxfr? at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩ := h
  refine ⟨⟨⟨⟨⟨fun e he => tleX_mono hk (h1 e he), h2⟩, h3⟩, fun d hd => defX_mono hk
    (fun h3 h3' => List.all_eq_true.1 (ha h3 h3') d hd) (h4 d hd)⟩, h5⟩, h6, ?_⟩
  unfold reservedOk at h7 ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h7 ⊢
  rcases h7 with h7 | h7
  · exact Or.inr (reservedFree_of_tleX h7 (List.all_eq_true.2 h1))
  · exact Or.inr h7

/-- `fxfr?`'s globals clause: the module-size bound, when there is a global. -/
theorem globalsSmallX_of_fxfr {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true) :
    globalsSmallX p = true := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true] at h
  exact h.2.1

/-- F`k` ⊆ F`(k+1)`. -/
theorem fxfr?_succ {k : Nat} {fr : Bool} {p : Prog} (ha : k = 2 → x3OkP p = true)
    (h : fxfr? k fr p = true) : fxfr? (k + 1) fr p = true :=
  fxfr?_mono (Nat.le_succ k) (fun h1 h2 => ha (by omega)) h

/-- F`k` ⊆ F`(k+1)` from F3 on: `argvUnused` is already a clause of F`k`. -/
theorem fxfr?_succ3 {k : Nat} (hk : 3 ≤ k) {fr : Bool} {p : Prog} (h : fxfr? k fr p = true) :
    fxfr? (k + 1) fr p = true := fxfr?_succ (fun h2 => absurd h2 (by omega)) h

/-! ## F1 ⊆ F2 -/

theorem intTy_tyOk {k : Nat} {t : typ} (h : intTy t = true) : tyOk k t = true := by
  cases t <;> simp_all [intTy, tyOk]

theorem atom_atomX {k : Nat} {gl : List global_id} {e : exp typ} (h : atom e = true) :
    atomX k gl e = true := by
  unfold atomX; split <;> simp_all [atom]

theorem intAtom_tatom {k : Nat} {gl : List global_id} {x : typ × exp typ}
    (h : intAtom x = true) : tatom k gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [intAtom, tatom, Bool.and_eq_true] at h ⊢
  exact ⟨intTy_tyOk h.1, atom_atomX h.2⟩

theorem sameTy_tyEq {a b : typ} (h : sameTy a b = true) : tyEq a b = true := by
  unfold sameTy at h; split at h <;> simp_all [tyEq]

theorem sameTyL_tyEqL : ∀ {ps as : List typ}, ps.length = as.length →
    (ps.zip as).all (fun (p, a) => sameTy p a) = true → tyEqL ps as = true
  | [], [], _, _ => by simp [tyEqL]
  | p :: ps, a :: as, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [tyEqL, Bool.and_eq_true]
    exact ⟨sameTy_tyEq h.1, sameTyL_tyEqL (by simpa using hl) h.2⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem sigOk_sigX {ft t : typ} {args : List typ} (h : sigOk ft t args = true) :
    sigX ft t args = true := by
  unfold sigOk at h; unfold sigX
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact by simp only [Bool.and_eq_true]; exact ⟨sameTy_tyEq h.1.1, sameTyL_tyEqL h.1.2 h.2⟩
  · cases h

theorem tleOk_globals {p : Prog} (h : p.all tleOk = true) : globals p = [] := by
  simp only [globals, List.filterMap_eq_nil_iff]
  intro e he
  have := List.all_eq_true.1 h e he
  cases e <;> simp_all [tleOk]

theorem tleOk_decls {p : Prog} (h : p.all tleOk = true) : decls p = [] := by
  simp only [decls, List.filterMap_eq_nil_iff]
  intro e he
  have := List.all_eq_true.1 h e he
  cases e <;> simp_all [tleOk]

theorem outputUnused_nil (d : definition typ (block typ × List (block typ))) :
    outputUnused [] d = true := by
  unfold outputUnused
  simp only [List.all_eq_true]
  intro x hx
  simp only [List.mem_flatMap, List.mem_filterMap] at hx
  obtain ⟨b, _, i, _, hi⟩ := hx
  split at hi <;> simp_all

theorem callOk_callX {k : Nat} {env : Env} {defs : List (function_id × typ)} {id : instr_id}
    {i : instr typ} (hs : env.sigs = defs) (hl : env.libs = [])
    (h : callOk defs id i = true) : callX k env false id i = true := by
  unfold callOk at h; unfold callX
  split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨?_, by simp [libArgsOk, hl]⟩, h2⟩, ?_⟩, ?_⟩, ?_⟩, by simp [memIntrNoTail, hl]⟩,
      by simp [heapNoTail, hl]⟩
    · rw [hs]; split at h1
      · next heq => rw [heq]; exact sigOk_sigX h1
      · cases h1
    · intro a ha
      have := h3 a ha
      try simp only [Bool.and_eq_true] at this
      exact ⟨intAtom_tatom this.1, this.2⟩
    · intro a ha
      have := h4 a ha
      split at this <;> simp_all
    · split at h5 <;> simp_all [tyOk]
  · cases h

theorem instrOk_instrX {k : Nat} {fr : Bool} {env : Env} {defs : List (function_id × typ)}
    (hs : env.sigs = defs) (hl : env.libs = []) {i : instr_id × instr typ}
    (h : instrOk fr (some defs) i = true) : instrX k fr env false i = true := by
  unfold instrX
  simp only [Bool.or_eq_true]
  left
  rcases i with ⟨id, ins⟩
  cases ins with
  | INSTR_Comment => left; simp [instrOk]
  | INSTR_Op op => left; cases id <;> simp_all [instrOk]
  | INSTR_Call fn args anns obs => right; cases id <;> exact callOk_callX hs hl h
  | _ => simp [instrOk] at h

theorem instrOk_noAlloca {fr : Bool} {c : Option (List (function_id × typ))}
    {id : instr_id} {t : typ} {anns : List (annotation typ)} :
    instrOk fr c (id, INSTR_Alloca t anns) = false := by
  cases id <;> rfl

theorem termOk_termX {k : Nat} {gl : List global_id} {rt : Option typ} {t : terminator typ}
    (h : termOk (rt.map fun _ => ()) t = true) : termX k gl rt t = true := by
  unfold termX; rw [h]; rfl

theorem phiOk_phiX {k : Nat} {gl : List global_id} {ph : phi typ} (h : phiOk ph = true) :
    phiX k gl ph = true := by
  unfold phiX; rw [h]; rfl

theorem blockOk_blockX {k : Nat} {fr : Bool} {env : Env} {defs : List (function_id × typ)}
    (hs : env.sigs = defs) (hl : env.libs = []) {rt : Option typ} {b : block typ}
    (h : blockOk fr (some defs) (rt.map fun _ => ()) b = true) :
    blockX k fr env false rt b = true := by
  unfold blockOk at h; unfold blockX
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · have := h1 x hx
    exact ⟨phiOk_phiX this.1, this.2⟩
  · have := h2 x hx
    exact ⟨instrOk_instrX hs hl this.1, this.2⟩
  · exact ⟨termOk_termX h3.1, h3.2⟩

theorem intTyL_tyOkL {k : Nat} : ∀ {ps : List typ}, ps.all intTy = true → tyOkL k ps = true
  | [], _ => by simp [tyOkL]
  | p :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [tyOkL, Bool.and_eq_true]
    exact ⟨intTy_tyOk h.1, intTyL_tyOkL h.2⟩

theorem protoRet_protoX {ft : typ} {rt0 : Option Unit} (h : protoRet true ft = some rt0) :
    ∃ rt, protoX 2 ft = some rt ∧ rt.map (fun _ => ()) = rt0 := by
  unfold protoRet at h
  split at h
  · next r ps =>
    split at h
    · next hp =>
      have hp' := intTyL_tyOkL (k := 2) hp
      cases r <;> simp_all [protoX, tyOk, hasPtr]
    · cases h
  · cases h

theorem blockOk_noAlloca {fr : Bool} {c : Option (List (function_id × typ))} {rt : Option Unit}
    {d : definition typ (block typ × List (block typ))}
    (h : ∀ b ∈ blocksOf d, blockOk fr c rt b = true) : hasAllocaDef d = false := by
  unfold hasAllocaDef
  simp only [List.any_eq_false]
  intro b hb hx
  have hb' := h b hb
  unfold blockOk at hb'
  simp only [Bool.and_eq_true, List.all_eq_true] at hb'
  obtain ⟨x, hx, hxa⟩ := List.any_eq_true.1 hx
  obtain ⟨⟨i, ins⟩, md⟩ := x
  have := (hb'.1.2 _ hx).1
  cases ins <;> simp_all [instrOk_noAlloca]

theorem defOk_defX {p : Prog} {fr : Bool} {env : Env} (hs : env.sigs = defSigs p)
    (hl : env.libs = []) {d : definition typ (block typ × List (block typ))}
    (h : defOk p fr (some (defSigs p)) d = true) : defX 2 p fr env d = true := by
  unfold defOk at h
  simp only at h
  split at h
  · cases h
  · next rt0 hrt0 =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hrt : ∃ rt, (if isMain d.df_prototype.dc_name = true then
        (if mainProtoOk d.df_prototype.dc_type = true then some (some (TYPE_I 32)) else none)
        else protoX 2 d.df_prototype.dc_type) = some rt ∧ rt.map (fun _ => ()) = rt0 := by
      split
      · next hm =>
        simp only [hm, ↓reduceIte] at hrt0
        split at hrt0
        · next hmp => simp only [hmp, ↓reduceIte]; cases hrt0; exact ⟨_, rfl, rfl⟩
        · cases hrt0
      · next hm =>
        simp only [hm, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at hrt0
        exact protoRet_protoX hrt0
    obtain ⟨rt, hrt, hmap⟩ := hrt
    subst hmap
    have hbs : ∀ b ∈ blocksOf d, blockOk fr (some (defSigs p)) (rt.map fun _ => ()) b = true := by
      intro b hb
      simp only [blocksOf, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact h5
      · exact h6 b hb
    have hha : hasAllocaDef d = false := blockOk_noAlloca hbs
    unfold defX
    simp only
    rw [hrt]
    have hf : freeOk env.libs d = true := by simp [freeOk, hl]
    simp only [hha, hl ▸ outputUnused_nil d, hf, Bool.or_true, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true, show decide (2 < 3) = true from rfl, Bool.true_or]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun b hb => blockOk_blockX hs hl (hbs b hb)⟩


theorem tleOk_tleX {k : Nat} {p : Prog} {gl : List global_id}
    {e : toplevel_entity typ (block typ × List (block typ))} (h : tleOk e = true) :
    tleX k p gl e = true := by
  unfold tleX; simp [h]

/-- **F1 ⊆ F2** (with or without `freeze`). -/
theorem f1fr?_f2fr? {fr : Bool} {p : Prog} (h : f1fr? fr p = true) : f2fr? fr p = true := by
  unfold f1fr? at h
  unfold f2fr? fxfr?
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hg := tleOk_globals (List.all_eq_true.2 h1)
  have hd := tleOk_decls (List.all_eq_true.2 h1)
  simp only [hg, hd, List.map_nil, List.append_nil]
  exact ⟨⟨⟨⟨⟨fun e he => tleOk_tleX (h1 e he), h2⟩, by simpa using h3⟩,
    fun d hd' => defOk_defX rfl rfl (h4 d hd')⟩, h5⟩, by simp [globalsSmallX, hg], rfl⟩

/-- F`k` ⊆ F`k'` from F1 on: `f1fr? fr p → fxfr? k fr p` for `2 ≤ k`. -/
theorem f1fr?_fxfr? {k : Nat} (hk : 2 ≤ k) {fr : Bool} {p : Prog}
    (ha : 3 ≤ k → x3OkP p = true) (h : f1fr? fr p = true) :
    fxfr? k fr p = true := fxfr?_mono hk (fun _ h3 => ha h3) (f1fr?_f2fr? h)

/-! ## F`k` ⊆ F`k`fr (`freeze` only widens) -/

theorem opF2_fr {k : Nat} {gl : List global_id} {e : exp typ}
    (h : opF2 k false gl e = true) : opF2 k true gl e = true := by
  unfold opF2 at h ⊢
  split at h <;> simp_all

theorem opX_fr {k : Nat} {gl : List global_id} {e : exp typ}
    (h : opX k false gl e = true) : opX k true gl e = true := by
  unfold opX at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (((h | ⟨h1, h2⟩) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (opOk_fr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, opF2_fr h2⟩)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem instrX_fr {k : Nat} {env : Env} {ha : Bool} {i : instr_id × instr typ}
    (h : instrX k false env ha i = true) : instrX k true env ha i = true := by
  unfold instrX at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (instrOk_fr h))
  · refine Or.inl (Or.inr ?_)
    split at h
    · exact opX_fr h
    · exact h
    · cases h
  · exact Or.inr h

theorem blockX_fr {k : Nat} {env : Env} {ha : Bool} {rt : Option typ} {b : block typ}
    (h : blockX k false env ha rt b = true) : blockX k true env ha rt b = true := by
  unfold blockX at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, fun x hx => ?_⟩, h3⟩
  obtain ⟨i, md⟩ := x
  have := h2 _ hx
  exact ⟨instrX_fr this.1, this.2⟩

theorem defX_fr {k : Nat} {p : Prog} {env : Env} {d : definition typ (block typ × List (block typ))}
    (h : defX k p false env d = true) : defX k p true env d = true := by
  unfold defX at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  · next rt _ =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨⟨h1, fun b hb => blockX_fr (h2 b hb)⟩, h3⟩, h4⟩

/-- **F`k` ⊆ F`k`fr**: allowing `freeze` only widens the fragment. -/
theorem fxfr?_fr {k : Nat} {p : Prog} (h : fxfr? k false p = true) : fxfr? k true p = true := by
  unfold fxfr? at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun d hd => defX_fr (h4 d hd)⟩, h5⟩, h6⟩

end Equiv.FragX

/-! ## The `Prop` fragments F2 … F6 and their inclusions

As `InF0`/`InF1` in `Equiv/Fragment.lean`: the fragment is "the decider says `true`". -/

namespace Equiv.Fragment

open Equiv.FragX

/-- **`InF2 p`**: `p` is in F2 (aggregates and vectors), section 2.5. -/
def InF2 (p : Prog) : Prop := f2? p = true
/-- **`InF3 p`**: `p` is in F3 (stack memory). -/
def InF3 (p : Prog) : Prop := f3? p = true
/-- **`InF4 p`**: `p` is in F4 (globals, the heap, libc output). -/
def InF4 (p : Prog) : Prop := f4? p = true
/-- **`InF5 p`**: `p` is in F5 (`float`, `double`). -/
def InF5 (p : Prog) : Prop := f5? p = true
/-- **`InF6 p`**: `p` is in F6 (addresses). -/
def InF6 (p : Prog) : Prop := f6? p = true
/-- **`InF2fr p`**: F2 with `freeze`; for the E2 statements at a fixed oracle (D-0037). -/
def InF2fr (p : Prog) : Prop := f2fr? true p = true
/-- **`InF3fr p`**: F3 with `freeze`. -/
def InF3fr (p : Prog) : Prop := f3fr? true p = true
/-- **`InF4fr p`**: F4 with `freeze`. -/
def InF4fr (p : Prog) : Prop := f4fr? true p = true
/-- **`InF5fr p`**: F5 with `freeze`. -/
def InF5fr (p : Prog) : Prop := f5fr? true p = true
/-- **`InF6fr p`**: F6 with `freeze`. -/
def InF6fr (p : Prog) : Prop := f6fr? true p = true

instance (p : Prog) : Decidable (InF2 p) := inferInstanceAs (Decidable (f2? p = true))
instance (p : Prog) : Decidable (InF3 p) := inferInstanceAs (Decidable (f3? p = true))
instance (p : Prog) : Decidable (InF4 p) := inferInstanceAs (Decidable (f4? p = true))
instance (p : Prog) : Decidable (InF5 p) := inferInstanceAs (Decidable (f5? p = true))
instance (p : Prog) : Decidable (InF6 p) := inferInstanceAs (Decidable (f6? p = true))
instance (p : Prog) : Decidable (InF2fr p) := inferInstanceAs (Decidable (f2fr? true p = true))
instance (p : Prog) : Decidable (InF3fr p) := inferInstanceAs (Decidable (f3fr? true p = true))
instance (p : Prog) : Decidable (InF4fr p) := inferInstanceAs (Decidable (f4fr? true p = true))
instance (p : Prog) : Decidable (InF5fr p) := inferInstanceAs (Decidable (f5fr? true p = true))
instance (p : Prog) : Decidable (InF6fr p) := inferInstanceAs (Decidable (f6fr? true p = true))

/-! ### F1 ⊆ F2 ⊆ … ⊆ F6, with and without `freeze`, and F`k` ⊆ F`k`fr -/

theorem InF1.inF2 {p : Prog} (h : InF1 p) : InF2 p := f1fr?_f2fr? h
/-- F2 ⊆ F3 for programs whose `@main` does not use `argv` (`argvUnused`, F3's clause). -/
theorem InF2.inF3 {p : Prog} (h : InF2 p) (ha : x3OkP p = true) : InF3 p :=
  fxfr?_succ (fun _ => ha) h
theorem InF3.inF4 {p : Prog} (h : InF3 p) : InF4 p := fxfr?_succ3 (by omega) h
theorem InF4.inF5 {p : Prog} (h : InF4 p) : InF5 p := fxfr?_succ3 (by omega) h
theorem InF5.inF6 {p : Prog} (h : InF5 p) : InF6 p := fxfr?_succ3 (by omega) h

theorem InF1fr.inF2fr {p : Prog} (h : InF1fr p) : InF2fr p := f1fr?_f2fr? h
theorem InF2fr.inF3fr {p : Prog} (h : InF2fr p) (ha : x3OkP p = true) : InF3fr p :=
  fxfr?_succ (fun _ => ha) h
theorem InF3fr.inF4fr {p : Prog} (h : InF3fr p) : InF4fr p := fxfr?_succ3 (by omega) h
theorem InF4fr.inF5fr {p : Prog} (h : InF4fr p) : InF5fr p := fxfr?_succ3 (by omega) h
theorem InF5fr.inF6fr {p : Prog} (h : InF5fr p) : InF6fr p := fxfr?_succ3 (by omega) h

theorem InF2.inF2fr {p : Prog} (h : InF2 p) : InF2fr p := fxfr?_fr h
theorem InF3.inF3fr {p : Prog} (h : InF3 p) : InF3fr p := fxfr?_fr h
theorem InF4.inF4fr {p : Prog} (h : InF4 p) : InF4fr p := fxfr?_fr h
theorem InF5.inF5fr {p : Prog} (h : InF5 p) : InF5fr p := fxfr?_fr h
theorem InF6.inF6fr {p : Prog} (h : InF6 p) : InF6fr p := fxfr?_fr h

/-- **The whole chain**: F0 is in F6fr. -/
theorem InF0.inF6fr {p : Prog} (h : InF0 p) (ha : x3OkP p = true) : InF6fr p :=
  (h.inF1.inF2.inF3 ha).inF4.inF5.inF6.inF6fr

end Equiv.Fragment
