import Equiv.Whole.FnF4AggI64RunHypPuts

/-!
# `c_constWrite` and `c_boundMalloc` for `@h0(i64 7)` from position facts

Both clauses are reduced to small facts about the state at a head of `@h0`, which `H0St`
gives:

* `not_badConstWrite_h0_of`: at every `store` head whose address operand is a local `%y` (the
  heads `store … %p1`, `store … %p4`, `store … %q7`), `%y` holds a pointer whose allocation is
  no `constant` global's (`NoConstAid`). Every other head of `@h0` is no `store` (`headStore = none`).
* `not_badBoundMalloc_h0_of`: at the `%h6 = malloc(i64 8)` head, Vellvm's live bytes plus `8` stay
  within `BV` and its next `malloc` address plus `8` below `2^62`. The other two conjuncts of
  `AllocOk` (`8 < 2^63`, `mallocAlign ≤ B`) hold outright. Every other head is no `malloc`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypStore

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypRun Equiv.Whole.FnF4AggI64RunHypPuts
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- An instruction that names its result (`IId`): it is no `store`. -/
def namesResult (i : VInstrT) : Bool :=
  match i.1.1 with
  | IId _ => true
  | IVoid _ => false

/-- The last four instructions of `@h0` (`icmp`, `or`, `urem`, `insertvalue`) name their results. -/
theorem h0_tail_named : ∀ i ∈ h0B0.blk_code.drop 14, namesResult i = true := by
  decide +kernel

theorem headStore_of_named {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hi : namesResult i = true) : headStore x = none := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases iid <;> cases ins <;> simp_all [headStore, namesResult]

theorem headMalloc_of_noCall {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hi : isCall i = false) : headMalloc x = none := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [headMalloc, hc]
  cases ins <;> simp_all [isCall]

/-! ## `c_constWrite` -/

/-- **The allocation `aid` is no `constant` global's** at `x`: no `constant` global of `q` is bound,
in Vellvm's global environment at `x`, to a pointer of `aid`. -/
def NoConstAid (q : mcfg dtyp) (x : VPos) (aid : N) : Prop :=
  ∀ g ∈ q.m_globals, g.g_constant = true → ∀ gv gaddr,
    Maps.lookup g.g_ident (globals x.st) = some gv → ptrOf gv ≠ some (gaddr, aid)

/-- A `store` through a local holding a pointer of a non-`constant` allocation is no
`BadConstWrite`. -/
theorem not_badConstWrite_store {q : mcfg dtyp} {F : FTab} {x : VPos} {n : int_ast} {t : texp dtyp} {du : dtyp}
    {y : raw_id} {anns : List (annotation dtyp)} {m : List (metadata dtyp)} {c : code dtyp}
    {a : Z} {aid : N}
    (hc : x.top.code = ((IVoid n, INSTR_Store t (du, EXP_Ident (ID_Local y)) anns), m) :: c)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hn : NoConstAid q x aid) : ¬ BadConstWrite q F x := by
  rintro ⟨t', du', e, v, gv, addr, gaddr, aid', g, hh, hev, hp, hg, hgc, hgv, hgp⟩
  simp only [headStore, hc, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  have hv' : EvalTo F (some du) (EXP_Ident (ID_Local y)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal, hy])
  cases RunHypF3Reach.EvalTo.det hev hv'
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact hn g hg hgc gv gaddr hgv hgp

/-- **`c_constWrite` from the store heads' address facts.** `hStore` is `H0St`'s fact at the three
`store` heads of `@h0` (`k = 1, 5, 10`: through `%p1`, `%p4`, `%q7`): the address local holds a
pointer whose allocation is no `constant` global's. Every other head is no `store`. -/
theorem not_badConstWrite_h0_of
    (hStore : ∀ F x n t du y anns m c, Reach4Call i64P s64 "h0" argsV7 F x →
      x.top.code = ((IVoid n, INSTR_Store t (du, EXP_Ident (ID_Local y)) anns), m) :: c →
      ∃ a aid, Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
        NoConstAid (Equiv.Corr.lower i64P) x aid)
    (F : FTab) (x : VPos) (h : Reach4Call i64P s64 "h0" argsV7 F x) :
    ¬ BadConstWrite (Equiv.Corr.lower i64P) F x := by
  intro hB
  have hh0 := hB
  obtain ⟨t, du, e, -, -, -, -, -, -, hh, -⟩ := hh0
  have h' := h
  obtain ⟨fv0, a', s0, x0, -, hE, hS, hV, rfl⟩ := h'
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  obtain ⟨-, -, -, j, hj, hcj, -⟩ := h0pos_steps (h0pos_entry _ _) hS
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -⟩ := h0_code
  have hT := h0_tail_named
  rw [hc0] at hT
  simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hT
  obtain ⟨hn15, hn16, hn17, hn18⟩ := hT
  have hc0' : (entryFrm h0Df h0B0 (some va)).code = _ := hc0
  rw [hc0'] at hcj
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
        j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
  all_goals simp only [List.drop] at hcj
  all_goals first
    | (obtain ⟨a, aid, hy, hn⟩ := hStore F _ _ _ _ _ _ _ _ h hcj
       exact not_badConstWrite_store hcj hy hn hB)
    | (rw [headStore_of_named hcj (by first | exact hn15 | exact hn16 | exact hn17 | exact hn18)]
          at hh; cases hh)
    | (simp only [headStore, hcj] at hh; cases hh)

/-! ## `c_boundMalloc` -/

/-- The request of `malloc(i64 8)`. -/
theorem req8 : (Z.to_N (dvalue_base_int_unsigned
    (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8)))).toNat = 8 := by decide +kernel

theorem mallocAlign8 : mallocAlign.toNat = 8 := by decide +kernel

/-- The `%h6 = malloc(i64 8)` instruction of `@h0`, with its metadata. -/
abbrev mallocH6 (m : List (metadata dtyp)) : VInstrT := ((IId (Name (string% "h6")), iH6), m)

/-- **`c_boundMalloc` from the budget at the `malloc` head.** `hBound` is `H0St`'s fact at `k = 7`
(the `malloc(i64 8)` head): Vellvm's live bytes plus `8` are within `BV`, and its next address at
`malloc`'s alignment plus `8` is below `2^62`. The other two conjuncts of `AllocOk` hold outright
(`8 < 2^63`, `mallocAlign = 8 ≤ B`). Every other head of `@h0` is no `malloc`. -/
theorem not_badBoundMalloc_h0_of
    (hBound : ∀ F x m c, Reach4Call i64P s64 "h0" argsV7 F x → x.top.code = mallocH6 m :: c →
      vlive x.st.1 + 8 ≤ BV ∧ nextAddr x.st.1 8 + 8 < 2 ^ 62)
    (F : FTab) (x : VPos) (h : Reach4Call i64P s64 "h0" argsV7 F x) : ¬ BadBoundMalloc F x := by
  intro hB
  obtain ⟨t, e, v, vb, hh, hev, hvb, hnot⟩ := hB
  have h' := h
  obtain ⟨fv0, a', s0, x0, -, hE, hS, hV, rfl⟩ := h'
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  obtain ⟨-, -, -, j, hj, hcj, -⟩ := h0pos_steps (h0pos_entry _ _) hS
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 (some va)).code = _ := hc0
  rw [hc0'] at hcj
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  by_cases h7 : j = 7
  · subst h7
    simp only [List.drop] at hcj
    obtain ⟨hl, ha⟩ := hBound F _ m8 _ h hcj
    have hM : isMallocExp (EXP_Ident (ID_Global (Name (string% "malloc")))) = true := by
      decide +kernel
    simp only [headMalloc, hcj, hM, ite_true, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hl8 : EvalTo F (some i64) (dec Decimal.Nil.D8) x.st
        (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
      intro T O r _ k
      exact VRun_atom r _ _ k _ _ (atom_dec8 _)
    cases RunHypF3Reach.EvalTo.det hev hl8
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    simp only [req8, mallocAlign8] at hnot
    exact hnot ⟨by decide, hl, by decide, ha⟩
  · exfalso
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
          j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    all_goals simp only [List.drop] at hcj
    all_goals first
      | (rw [headMalloc_of_noCall hcj (by first | exact hq15 | exact hq16 | exact hq17 | exact hq18)]
          at hh; cases hh; done)
      | (simp only [headMalloc, hcj] at hh; cases hh; done)
      | (have hF : isMallocExp (EXP_Ident (ID_Global (Name (string% "free")))) = false := by
            decide +kernel
         simp only [headMalloc, hcj, hF] at hh; cases hh)

end Equiv.Whole.FnF4AggI64RunHypStore
