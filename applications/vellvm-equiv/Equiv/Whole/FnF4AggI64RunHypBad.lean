import Equiv.Whole.FnF4AggI64RunHypInv
import Equiv.Whole.RunHypF3Pairs
import Equiv.Whole.RunHypF3NoMem

/-!
# `c_bad` for `@h0(i64 7)`

No `Reach4Call` position of `@h0(i64 7)` is `Bad` over `logG`. `reach_ipos` puts every position at
instruction `k ≤ 18` of `@h0`'s single block with `H0Inv`. Case by case:

* the two `alloca`s (`k = 0, 4`) are within the budget: `H0Ptr`'s key bound `kb k` bounds the live
  bytes (`vlive_lt`) and the next address (`nextKey_le`);
* the five `load`s/`store`s (`k = 1, 2, 5, 6, 10, 12`) go through a pointer local that `H0Ptr`
  binds, whose allocation `H0Mem` logs; the access is in range and aligned (`access_bad_ok`);
* the two `gep inbounds i8, ptr %h6, i64 n` (`k = 9, 11`) start at the logged `malloc` block's base
  and stay within its 8 bytes (`gep1_ok`);
* every other head (the `mul`, the three calls, the four quiet instructions, the empty code before
  the `ret`) has no memory instruction (`not_bad_of_noMem`).
-/

namespace Equiv.Whole.FnF4AggI64RunHypBad

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypInv
open Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

local notation "SS" => Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp

/-- A logged entry stays logged over `logG`. -/
theorem logG_of {q : mcfg dtyp} {x : VPos} {i : N} {le : LogE} (h : x.log i = some le) :
    (withLogG q x).log i = some le := by
  show (x.log i).or _ = _
  rw [h]; rfl

/-- **An `alloca` under a key bound `B`** is within the budget. -/
theorem alloca_kb {F : FTab} {y : VPos} {id : raw_id} {dt : dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp} {B : Nat}
    (h : y.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c)
    (hn : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1) B) (hB : 1 ≤ B)
    (hsz : B + (SS dt).toNat ≤ 2 ^ 21) (hal : (declAlign dt anns).toNat ≤ 2 ^ 22)
    (htop : B + (declAlign dt anns).toNat + (SS dt).toNat < 2 ^ 62) : ¬ Bad F y := by
  refine RunHypF3Pairs.alloca_ok h hn ⟨by omega, ?_, by unfold Equiv.Ops.PlaceOk.B; exact hal, ?_⟩
  · have := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
    unfold vlive; unfold Equiv.Ops.LiveBound.VLive at this
    unfold BV Equiv.Ops.PlaceOk.B; omega
  · have := (Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat (declAlign dt anns).toNat)).2
    rw [Equiv.Bridge.Num.N_toNat_ofNat] at this
    simp only [Equiv.Ops.memV] at this
    unfold nextAddr; omega

/-- **A `load`/`store` through a pointer local** at offset `off` of its logged allocation, in range
and aligned. -/
theorem acc_ok {F : FTab} {y : VPos} {t : dtyp} {kk : N} {pid : raw_id} {a : Z} {i : N} {base : Z}
    {size al : N} (off : Int)
    (hA : headAccess y = some (t, kk, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pid)))
    (hl : Maps.lookup pid (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (hlog : y.log i = some ⟨base, size, al⟩) (ha : a.toInt = base.toInt + off)
    (h0 : 0 ≤ a.toInt) (hhi : a.toInt + (SS t).toNat ≤ 2 ^ 64)
    (hin0 : 0 ≤ off) (hin : off + (SS t).toNat ≤ size.toNat)
    (hal1 : kk.toNat ∣ al.toNat) (hal2 : (kk.toNat : Int) ∣ off) : ¬ Bad F y := by
  refine RunHypF3Pairs.access_bad_ok a i _ hA hl hlog h0 hhi ?_ ⟨hal1, ?_⟩
  · simp only [inAlloc, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [show a.toInt - base.toInt = off by omega]; exact hal2

/-- The `i64` constant of a `gep` index. -/
def dvI (d : Decimal.uint) : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos d)))))

theorem atom_dec (d : Decimal.uint) (l : Vellvm.Semantics.Handlers.Local.local_env) :
    atomVal l (some i64) (dec d) = some (dvI d) := rfl

/-- **`gep inbounds i8, ptr %h6, i64 n`** from the base of `%h6`'s logged 8-byte block, `n ≤ 8`. -/
theorem gep_h6_ok {F : FTab} {y : VPos} {dst : raw_id} {d : Decimal.uint} {md : List (metadata dtyp)}
    {c : code dtyp} {a : Z} {i : N} (n : Int) (hn0 : 0 ≤ n) (hn8 : n ≤ 8)
    (hgs : RunHypF3Pairs.isSteps1 n (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dvI d]) = true)
    (h : y.top.code = ((IId dst, INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local nH6))
      [(i64, dec d)])), md) :: c)
    (hl : Maps.lookup nH6 (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (hlog : y.log i = some ⟨a, 8, mallocAlign⟩) : ¬ Bad F y := by
  obtain ⟨k, sz, hst, hk, hsz⟩ := RunHypF3Pairs.steps1_of n _ hgs
  exact RunHypF3Pairs.gep1_ok h (atom_dec d) k sz hst (by omega) hsz (by omega) a i _ hl hlog rfl
    (by rw [hk]; show n ≤ ((8 : Nat) : Int); omega)

/-- The head of a code, if any, has no memory instruction. -/
def headQuiet : code dtyp → Bool
  | i :: _ => RunHypF3NoMem.noMemI i
  | [] => true

set_option maxRecDepth 100000 in
theorem quiet_heads :
    ([3, 7, 8, 13, 14, 15, 16, 17, 18] : List Nat).all (fun k => headQuiet (h0B0.blk_code.drop k)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gep_steps_2 : RunHypF3Pairs.isSteps1 2
    (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dvI Decimal.Nil.D2]) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem gep_steps_6 : RunHypF3Pairs.isSteps1 6
    (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dvI Decimal.Nil.D6]) = true := by decide +kernel

theorem ss_v1i64 : (SS v1i64).toNat = 8 := by decide +kernel
theorem ss_i8 : (SS i8).toNat = 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **No position of `@h0` with the invariant is `Bad`** over `logG`. -/
theorem not_bad_ipos {q : mcfg dtyp} {F : FTab} {x : VPos} {va : Option _} {st0 : FusedS} {k : Nat}
    (hk : k ≤ 18) (hc : x.top.code = (entryFrm h0Df h0B0 va).code.drop k)
    (hI : H0Inv st0 k x.st x.log) : ¬ Bad F (withLogG q x) := by
  have hc' : x.top.code = h0B0.blk_code.drop k := hc
  -- the quiet heads
  by_cases hq : k ∈ ([3, 7, 8, 13, 14, 15, 16, 17, 18] : List Nat)
  · have := List.all_eq_true.1 quiet_heads k hq
    refine RunHypF3NoMem.not_bad_of_noMem (x := withLogG q x) fun i c h => ?_
    have h' : x.top.code = i :: c := h
    rw [← hc', h'] at this; exact this
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hcode, -⟩ := h0_code
  rw [hcode] at hc'
  obtain ⟨-, ⟨hK, -, hP1, hP4, hH6⟩, ⟨-, hM1, hM4, hM6⟩⟩ := hI
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  all_goals simp only [List.drop] at hc'
  · -- k = 0: `%p1 = alloca <1 x i64>, align 128`
    refine alloca_kb (y := withLogG q x) (B := 200) hc' (by decide +kernel) hK (by decide) ?_ ?_ ?_ <;>
      (try rw [ss_v1i64]) <;> decide +kernel
  · -- k = 1: `store <1 x i64> …, ptr %p1, align 8`
    obtain ⟨a, i, hl, -, -, ha0, haK, -⟩ := hP1 (by decide)
    simp only [KB] at haK; push_cast at haK
    have hA : headAccess x = some (v1i64, accAlign v1i64 [al Decimal.Nil.D8], ptrT, EXP_Ident (ID_Local nP1)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign v1i64 [al Decimal.Nil.D8]).toNat = 8 := by decide +kernel
    refine acc_ok (y := withLogG q x) 0 hA hl (logG_of ((hM1 (by decide) a i hl).1)) (by omega) (by omega)
      ?_ (Int.le_refl _) ?_ ?_ ?_ <;> simp only [ss_v1i64, hac] <;> first | decide | omega
  · -- k = 2: `load <1 x i64>, ptr %p1, align 8`
    obtain ⟨a, i, hl, -, -, ha0, haK, -⟩ := hP1 (by decide)
    simp only [KB] at haK; push_cast at haK
    have hA : headAccess x = some (v1i64, accAlign v1i64 [al Decimal.Nil.D8], ptrT, EXP_Ident (ID_Local nP1)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign v1i64 [al Decimal.Nil.D8]).toNat = 8 := by decide +kernel
    refine acc_ok (y := withLogG q x) 0 hA hl (logG_of ((hM1 (by decide) a i hl).1)) (by omega) (by omega)
      ?_ (Int.le_refl _) ?_ ?_ ?_ <;> simp only [ss_v1i64, hac] <;> first | decide | omega
  · -- k = 4: `%p4 = alloca i8, align 16`
    refine alloca_kb (y := withLogG q x) (B := 336) hc' (by decide +kernel) hK (by decide) ?_ ?_ ?_ <;>
      (try rw [ss_i8]) <;> decide +kernel
  · -- k = 5: `store i8 41, ptr %p4, align 1`
    obtain ⟨a, i, hl, -, -, ha0, haK, -⟩ := hP4 (by decide)
    simp only [KB] at haK; push_cast at haK
    have hA : headAccess x = some (i8, accAlign i8 [al Decimal.Nil.D1], ptrT, EXP_Ident (ID_Local nP4)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign i8 [al Decimal.Nil.D1]).toNat = 1 := by decide +kernel
    refine acc_ok (y := withLogG q x) 0 hA hl (logG_of ((hM4 (by decide) a i hl).1)) (by omega) (by omega)
      ?_ (Int.le_refl _) ?_ ?_ ?_ <;> simp only [ss_i8, hac] <;> first | decide | omega
  · -- k = 6: `load i8, ptr %p4, align 1`
    obtain ⟨a, i, hl, -, -, ha0, haK, -⟩ := hP4 (by decide)
    simp only [KB] at haK; push_cast at haK
    have hA : headAccess x = some (i8, accAlign i8 [al Decimal.Nil.D1], ptrT, EXP_Ident (ID_Local nP4)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign i8 [al Decimal.Nil.D1]).toNat = 1 := by decide +kernel
    refine acc_ok (y := withLogG q x) 0 hA hl (logG_of ((hM4 (by decide) a i hl).1)) (by omega) (by omega)
      ?_ (Int.le_refl _) ?_ ?_ ?_ <;> simp only [ss_i8, hac] <;> first | decide | omega
  · -- k = 9: `%q7 = getelementptr inbounds i8, ptr %h6, i64 2`
    obtain ⟨a, i, ⟨hl, -⟩, -, -⟩ := hH6 (by decide)
    exact gep_h6_ok (y := withLogG q x) 2 (by decide) (by decide) gep_steps_2 hc' hl
      (logG_of ((hM6 (by decide) a i hl).1))
  · -- k = 10: `store i8 44, ptr %q7, align 1`
    obtain ⟨a, i, ⟨hl6, -, -, ha0, haK, -⟩, hq7, -⟩ := hH6 (by decide)
    simp only [KB] at haK; push_cast at haK
    obtain ⟨a', ha', hl⟩ := hq7 (by decide)
    have hA : headAccess x = some (i8, accAlign i8 [al Decimal.Nil.D1], ptrT, EXP_Ident (ID_Local nQ7)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign i8 [al Decimal.Nil.D1]).toNat = 1 := by decide +kernel
    refine acc_ok (y := withLogG q x) 2 hA hl (logG_of ((hM6 (by decide) a i hl6).1)) ha' (by omega)
      ?_ (by decide) ?_ ?_ ?_ <;> simp only [ss_i8, hac] <;> first | decide | omega
  · -- k = 11: `%q8 = getelementptr inbounds i8, ptr %h6, i64 6`
    obtain ⟨a, i, ⟨hl, -⟩, -, -⟩ := hH6 (by decide)
    exact gep_h6_ok (y := withLogG q x) 6 (by decide) (by decide) gep_steps_6 hc' hl
      (logG_of ((hM6 (by decide) a i hl).1))
  · -- k = 12: `load i8, ptr %q8, align 1`
    obtain ⟨a, i, ⟨hl6, -, -, ha0, haK, -⟩, -, hq8⟩ := hH6 (by decide)
    simp only [KB] at haK; push_cast at haK
    obtain ⟨a', ha', hl⟩ := hq8 (by decide)
    have hA : headAccess x = some (i8, accAlign i8 [al Decimal.Nil.D1], ptrT, EXP_Ident (ID_Local nQ8)) := by
      unfold headAccess; rw [hc']
    have hac : (accAlign i8 [al Decimal.Nil.D1]).toNat = 1 := by decide +kernel
    refine acc_ok (y := withLogG q x) 6 hA hl (logG_of ((hM6 (by decide) a i hl6).1)) ha' (by omega)
      ?_ (by decide) ?_ ?_ ?_ <;> simp only [ss_i8, hac] <;> first | decide | omega

/-- **`c_bad`**: no `Reach4Call` position of `@h0(i64 7)` is `Bad` over `logG`. -/
theorem c_bad_of : ∀ F x, Reach4Call i64P s64 "h0" argsV7 F x →
    ¬ Bad F (withLogG (Equiv.Corr.lower i64P) x) := by
  intro F x h
  obtain ⟨va, st0, s0, -, ⟨-, -, -, k, hk, hc, hI⟩, -, -⟩ := reach_ipos h
  exact not_bad_ipos hk hc hI

end Equiv.Whole.FnF4AggI64RunHypBad
