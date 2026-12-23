import Equiv.Whole.F6RunHypInst
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.RunHypF3Ctl

/-!
# N2 part (A), F4 clauses: `RunHypF4At` on `sir_store_ok.ll` over `Reach6`

Each of F4's six run-hypothesis clauses (`FnF4.RunHypF4At`) is refuted at every `Reach6` position of
`sir_store_okP`, read off the run invariant `F6RunHypInst.reach_inv`:

* **`RunHypF3.Bad`** (read over `withLogG`; the program has no global, so `logG` is `x.log`,
  `logG_so`):
  * `BadAccess`/`BadAlign` at the four accesses (`store i32 42, ptr %x`, `store ptr %x, ptr %s`,
    `load ptr, ptr %s`, `load i32, ptr %q`): the address is the slot's base (`Slot`), in
    `(0, lowBound + 37)`, and the log entry is the slot's own `⟨a, Store_size t, declAlign t [al]⟩`,
    so the access is at offset 0 of an allocation of exactly its size, with an alignment that
    divides the declared one (`access_ok_so`).
  * `BadBound` at the two `alloca`s: Vellvm's keys are below `lowBound + keyB k ≤ 137`, which bounds
    its live bytes (`vlive_lt`) and its next address (`nextKey_le`); a 4- or 8-byte request fits
    every `AllocOk` conjunct.
  * `BadInbounds`: no `getelementptr`.
* **`BadConstWrite`**: no global.
* **`BadBoundMalloc`**, **`BadPutsByte`**, **`BadIntrAccess`**, **`BadFree`**: no `call`.

`runHypF4At_sir_store_ok` is the six together; with part (B)'s `runHypF6_sir_store_ok_of`
(`F6RunHypInstClauses`) it gives the closed `runHypF6_sir_store_ok : RunHypF6 sir_store_okP`
(N2: the whole `RunHypF6` at every `Reach6` position of one F6-only program with a pointer in
memory). Everything rests on `reach_inv`, which is proved.
-/

namespace Equiv.Whole.F6RunHypInstF4
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6RunHypInst
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 c42)
open Equiv.Whole.F6Mutations (soDf soB0 sId qId so_facts modF4_so lowBound_so)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Helpers -/

/-- A local bound to a value evaluates to it. -/
theorem evalTo_loc {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-- `sir_store_ok.ll` has no global, so the global overlay of the log adds nothing. -/
theorem logG_so (x : VPos) (aid : N) : GlueF4.logG (lower sir_store_okP) x aid = x.log aid := by
  unfold GlueF4.logG GlueF4.globalLogE
  rw [lower_sir_store_ok, so_facts.2.1]
  simp

/-- `F6RunHypInst.Slot`'s bound with `lowBound_so`: the slot ends below `137`. -/
theorem slot_lt {x : VPos} {id : raw_id} {t : dtyp} {al : annotation dtyp} {n : Nat} {a : Z} {aid : N}
    (h : Slot x id t al n a aid) : 0 < a.toInt ∧ a.toInt + n ≤ 137 := by
  have hlb := lowBound_so
  have h4 := h.2.2.2.1
  push_cast at h4
  exact ⟨h.2.2.1, by omega⟩

/-- **An access at offset 0 of an allocation of exactly its size** (the slot's own log entry), at a
nonnegative address below `2^64`, with an access alignment dividing the declared one, is neither a
bad access nor misaligned. -/
theorem access_ok_so {F : FTab} {y : VPos} {t : dtyp} {anns : List (annotation dtyp)}
    {al : annotation dtyp} {e : exp dtyp} {a : Z} {aid : N}
    (hA : headAccess y = some (t, accAlign t anns, ptrT, e))
    (hev : EvalTo F (some ptrT) e y.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : y.log aid = some ⟨a, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
      declAlign t [al]⟩)
    (h0 : 0 ≤ a.toInt)
    (hhi : a.toInt + ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat : Int) ≤ 2 ^ 64)
    (hal : (accAlign t anns).toNat ∣ (declAlign t [al]).toNat) :
    ¬ BadAccess F y ∧ ¬ BadAlign F y := by
  refine ⟨?_, ?_⟩
  · rintro (⟨t', k, du, e', v, a', aid', hh, he, hp, hn⟩ | ⟨t', k, du, e', v, a', aid', le, hh, he, hp, hle, hn⟩)
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      exact hn ⟨h0, hhi⟩
    · rw [hA] at hh; cases hh
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
      cases hp
      rw [hlog] at hle; cases hle
      revert hn
      simp [inAlloc]
  · rintro ⟨t', k, du, e', v, a', aid', le, hh, he, hp, hle, hn⟩
    rw [hA] at hh; cases hh
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he
    cases hp
    rw [hlog] at hle; cases hle
    exact hn ⟨hal, by simp⟩

/-- `Bad` from its four parts. -/
theorem not_bad_of {F : FTab} {y : VPos} (hA : ¬ BadAccess F y) (hI : ¬ BadInbounds F y)
    (hL : ¬ BadAlign F y) (hB : ¬ BadBound F y) : ¬ Bad F y := by
  rintro (h | h | h | h)
  · exact hA h
  · exact hI h
  · exact hL h
  · exact hB h

/-- An empty code list has no `Bad` head. -/
theorem not_bad_nil {F : FTab} {y : VPos} (h : y.top.code = []) : ¬ Bad F y := by
  have hA : headAccess y = none := by unfold headAccess; rw [h]
  refine not_bad_of (not_badAccess_of_none hA) ?_ (not_badAlign_of_none hA) ?_
  · intro hb
    obtain ⟨_, _, _, _, _, _, _, _, h'⟩ := badInbounds_head hb
    rw [h] at h'; cases h'
  · rintro ⟨_, _, _, _, _, _, h', -⟩
    rw [h] at h'; cases h'

/-- **An `alloca` of `req ≤ 8` bytes at alignment `al ∈ {4, 8}`, under keys below `B ≤ 137`, is
within the budget.** -/
theorem allocOk_so {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 137)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 4 ∨ al = 8)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

/-! ## Clause 1: `RunHypF3.Bad` over `withLogG` -/

set_option maxRecDepth 10000 in
theorem not_bad_so : ∀ F x, Reach6 sir_store_okP F x →
    ¬ Bad F (GlueF4.withLogG (lower sir_store_okP) x) := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, hK, -, h1⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  have hlb := lowBound_so
  have hkb := keyB_le k
  have hkb1 : 13 ≤ keyB k := by rcases k with _ | _ | _ | k <;> simp [keyB]
  have hok := fun al req hal hreq =>
    allocOk_so (σ := x.st.1) (B := LBso + keyB k) (by omega) (by omega) hK al req hal hreq
  have hyl : ∀ aid, (GlueF4.withLogG (lower sir_store_okP) x).log aid = x.log aid := logG_so x
  have hy : (GlueF4.withLogG (lower sir_store_okP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower sir_store_okP) x).st = x.st := rfl
  generalize GlueF4.withLogG (lower sir_store_okP) x = y at hyl hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hss4 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat : Int) = 4 := by
    decide +kernel
  have hss8 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat : Int) = 8 := by
    decide +kernel
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
  · -- `k = 0`: `%x = alloca i32, align 4`
    rw [← hyc] at hcode
    have hA := headAccess_none_of_alloca hcode
    refine not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c, n, h', hn, hno⟩
    rw [hcode] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (hok 4 4 (.inl rfl) (by decide))
  · -- `k = 1`: `store i32 42, ptr %x, align 4`
    rw [← hyc] at hcode
    obtain ⟨ax, aidx, hS, -⟩ := h1 (by omega)
    obtain ⟨h0, hhi⟩ := slot_lt hS
    have hA : headAccess y = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local xId)) := by
      unfold headAccess; rw [hcode]
    obtain ⟨hA', hL⟩ := access_ok_so (F := F) (al := al4) hA (by rw [hys]; exact evalTo_loc hS.1)
      (by rw [hyl]; exact hS.2.2.2.2.2) (by omega) (by rw [hss4]; omega) (by decide +kernel)
    exact not_bad_of hA' (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) hL
      (not_badBound_of_head hcode (by intro _ _ _ h; cases h))
  · -- `k = 2`: `%s = alloca ptr, align 8`
    rw [← hyc] at hcode
    have hA := headAccess_none_of_alloca hcode
    refine not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c, n, h', hn, hno⟩
    rw [hcode] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (hok 8 8 (.inr rfl) (by decide))
  · -- `k = 3`: `store ptr %x, ptr %s, align 8`
    rw [← hyc] at hcode
    obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, hS, -⟩ := h3 (by omega)
    obtain ⟨h0, hhi⟩ := slot_lt hS
    have hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, EXP_Ident (ID_Local sId)) := by
      unfold headAccess; rw [hcode]
    obtain ⟨hA', hL⟩ := access_ok_so (F := F) (al := al8) hA (by rw [hys]; exact evalTo_loc hS.1)
      (by rw [hyl]; exact hS.2.2.2.2.2) (by omega) (by rw [hss8]; omega) (by decide +kernel)
    exact not_bad_of hA' (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) hL
      (not_badBound_of_head hcode (by intro _ _ _ h; cases h))
  · -- `k = 4`: `%q = load ptr, ptr %s, align 8`
    rw [← hyc] at hcode
    obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, hS, -⟩ := h3 (by omega)
    obtain ⟨h0, hhi⟩ := slot_lt hS
    have hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, EXP_Ident (ID_Local sId)) := by
      unfold headAccess; rw [hcode]
    obtain ⟨hA', hL⟩ := access_ok_so (F := F) (al := al8) hA (by rw [hys]; exact evalTo_loc hS.1)
      (by rw [hyl]; exact hS.2.2.2.2.2) (by omega) (by rw [hss8]; omega) (by decide +kernel)
    exact not_bad_of hA' (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) hL
      (not_badBound_of_head hcode (by intro _ _ _ h; cases h))
  · -- `k = 5`: `%v = load i32, ptr %q, align 4` (`%q` is `%x`'s pointer)
    rw [← hyc] at hcode
    obtain ⟨ax, aidx, hS, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, -, -, -, -, -, h5⟩ := h3 (by omega)
    obtain ⟨h0, hhi⟩ := slot_lt hS
    have hA : headAccess y = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local qId)) := by
      unfold headAccess; rw [hcode]
    obtain ⟨hA', hL⟩ := access_ok_so (F := F) (al := al4) hA (by rw [hys]; exact evalTo_loc (h5 (by omega)))
      (by rw [hyl]; exact hS.2.2.2.2.2) (by omega) (by rw [hss4]; omega) (by decide +kernel)
    exact not_bad_of hA' (not_badInbounds_of_head hcode (by intro _ _ _ _ _ _ h; cases h)) hL
      (not_badBound_of_head hcode (by intro _ _ _ h; cases h))
  · -- `k = 6`: only the `ret` is left
    exact not_bad_nil (hyc.trans hcode)
  · omega

/-! ## Clauses 2 to 6 -/

/-- No global, so no store into a `constant` global. -/
theorem not_badConstWrite_so : ∀ F x, Reach6 sir_store_okP F x →
    ¬ GlueF4.BadConstWrite (lower sir_store_okP) F x := by
  rintro F x - ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_sir_store_ok, so_facts.2.1] at hg
  simp at hg

set_option maxRecDepth 10000 in
/-- No `call`, so no `malloc`. -/
theorem not_badBoundMalloc_so : ∀ F x, Reach6 sir_store_okP F x → ¬ GlueF4.BadBoundMalloc F x := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  rintro ⟨t, e, v, vb, hm, -⟩
  unfold GlueF4.headMalloc at hm
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

set_option maxRecDepth 10000 in
/-- No `call`, so no `puts`. -/
theorem not_badPutsByte_so : ∀ F x, Reach6 sir_store_okP F x → ¬ GlueF4.BadPutsByte F x := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, j, d, hc, -⟩
  rw [hcode] at hc
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hc

set_option maxRecDepth 10000 in
/-- No `call`, so no memory intrinsic. -/
theorem not_badIntrAccess_so : ∀ F x, Reach6 sir_store_okP F x →
    ¬ GlueF4.BadIntrAccess (lower sir_store_okP) F x := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  unfold GlueF4.headMemIntr at hm
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

set_option maxRecDepth 10000 in
/-- No `call`, so no `free`. -/
theorem not_badFree_so : ∀ F x, Reach6 sir_store_okP F x → ¬ GlueF4.BadFree F x := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  rintro ⟨t, e, v, addr, hm, -⟩
  unfold GlueF4.headFree at hm
  rw [hcode] at hm
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

/-! ## The six together -/

/-- **N2 part (A), F4's clauses: `RunHypF4At` on `sir_store_ok.ll` over `Reach6`.** With part (B)'s
`F6RunHypInstClauses.runHypF6_sir_store_ok_of`, this gives `RunHypF6 sir_store_okP`. -/
theorem runHypF4At_sir_store_ok :
    FnF4.RunHypF4At (Equiv.Corr.lower sir_store_okP) (Reach6 sir_store_okP) :=
  ⟨not_bad_so, not_badConstWrite_so, not_badBoundMalloc_so, not_badPutsByte_so, not_badIntrAccess_so,
    not_badFree_so⟩

/-- **N2: `RunHypF6` on `sir_store_ok.ll`.** All eight conjuncts at every `Reach6` position:
`RunHypF4At` (`runHypF4At_sir_store_ok`, part (A)) and the seven F6 clauses
(`F6RunHypInstClauses.runHypF6_sir_store_ok_of`, part (B)). -/
theorem runHypF6_sir_store_ok : RunHypF6 sir_store_okP :=
  F6RunHypInstClauses.runHypF6_sir_store_ok_of runHypF4At_sir_store_ok

end Equiv.Whole.F6RunHypInstF4
