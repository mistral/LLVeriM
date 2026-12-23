import LLVM2Lean.IR.Spec.Mem

/-!
# Whole-state specifications of `llvm.memcpy`, `llvm.memmove` and `llvm.memset`

A call of a memory intrinsic of a defined length, not volatile (`i1 false`) and under no
`bulkLimit` cap (`Intrinsic.exec`, docs: intrinsic functions, "Standard C library intrinsics") is
its effect checks, then the memory's operation (`Mem.memcpy`, `Mem.memmove`, `Mem.memset`):

* **checked** (`Spec.exec_memcpy_checked`, `Spec.exec_memmove_checked`, `Spec.exec_memset_checked`),
  under any activations: a length `n ≠ 0`; the source's read check (`checkRead`) runs to nothing
  masked and no unmarked `initializes` byte, the state unchanged, a guard on the state; what is
  left is the destination's write check (`checkEffect`), whose answer is discarded, then the
  operation. The guard and that check are the access policy's verdicts
  (`IR/Own/MemIntrinsic.lean`, `PolRead`, `PolPass`), which hold inside a function under
  `memory(argmem: readwrite)` for accesses through its pointer parameters;
* **on the fast path** (`Spec.exec_memcpy`, `Spec.exec_memmove`, `Spec.exec_memset`, `@[spec]`,
  `StG.accessFree`: no activation restricts an access), any length: both checks do nothing
  (`checkEffect_run_free`), and the call is the operation.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR
open FVM

section
variable {w : Who}

/-- On the fast path (`St.accessFree`) the effect check of an access does nothing and masks no
byte. -/
theorem checkEffect_run_free (q : PPtr) (n : Nat) (w : Bool) (o : Orc) (s : St)
    (hf : s.accessFree = true) : (checkEffect q n w).run o s = .ret [] (.ok [], s) := by
  unfold checkEffect
  rw [M.run_get_bind]
  simp only [hf, ↓reduceIte]; rfl

/-- A discarded step is the step followed by `pure ()`. -/
theorem discard_eq_bind {α : Type} (x : M α) : (discard x : M Unit) = (x >>= fun _ => pure ()) := by
  simp only [discard, Functor.mapConst, Function.comp_def]; rfl

/-- The destination's effect check of a memory intrinsic, its result discarded, on the fast
path: nothing. -/
theorem wp_discard_checkEffect_free {α : Type} (q : PPtr) (n : Nat) (w : Bool) (k : M α)
    (Q : α → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hf : s.accessFree = true) :
    wp (discard (checkEffect q n w) >>= fun _ => k) Q E o s h = wp k Q E o s h := by
  rw [discard_eq_bind, bind_assoc, M.wp_bind_of_run (checkEffect_run_free q n w o s hf), pure_bind]

/-- On the fast path the read check of a memory intrinsic's source runs to nothing masked and no
unmarked `initializes` byte, the state unchanged. -/
theorem checkRead_run_free (q : PPtr) (n : Nat) (o : Orc) (s : St) (hf : s.accessFree = true) :
    (checkRead q n).run o s = .ret [] (.ok ([], none), s) := by
  have hu : s.unmarkedInits q n = none := by simp [StG.unmarkedInits, hf]
  rw [checkRead_run_ok (checkEffect_run_free q n false o s hf), hu]

/-- A memory intrinsic that is not volatile ends with no trap (`volatileAfter`). -/
@[simp] theorem volatileAfter_false : (volatileAfter false : M Unit) = pure () := rfl

/-! ## Under any activations -/

/-- **`llvm.memmove` of `n ≠ 0` bytes, under any activations**: where the source's read check keeps
the state and masks nothing (a guard), the call is the destination's write check, then
`Mem.memmove`. -/
theorem Spec.exec_memmove_checked {w : Nat} (d p : Ptr) (n : BitVec w) (t₁ t₂ t₄ r : Ty)
    (va : Bool) (cfg : SemCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memmove [.ptr (.val d), .ptr (.val p), .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ s _ => cfg.bulkLimit.any (· < n.toNat) = false ∧ n.toNat ≠ 0 ∧
          ∀ o, (checkRead (.val p) n.toNat).run o s = .ret [] (.ok ([], none), s)) ⊓
        wp (do discard (checkEffect (.val d) n.toNat true)
               memWrite (·.memmove (.val d) (.val p) n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hb, hn, hr⟩, hq⟩ := hp
    have hv : ((0#1 : BitVec 1) == 1) = false := rfl
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
      volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, checkInlineRanges, hb, hv,
      pure_bind, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
    simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [M.wp_bind_of_run (hr o)]
    have hc : ∀ (x : Who) (a b : PPtr) (k : Nat),
        (LHeap.access (H := Mem) x (.copy True a b k) : M Unit) = memWrite (·.memmove a b k) :=
      fun _ _ _ _ => rfl
    simpa [hc, InitPz.outside, poisonInits, List.isEmpty_nil] using hq⟩

/-- **`llvm.memcpy` of `n ≠ 0` bytes, under any activations**: as `Spec.exec_memmove_checked`,
`Mem.memcpy` (UB on overlapping ranges). -/
theorem Spec.exec_memcpy_checked {w : Nat} (d p : Ptr) (n : BitVec w) (t₁ t₂ t₄ r : Ty)
    (va : Bool) (cfg : SemCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memcpy [.ptr (.val d), .ptr (.val p), .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ s _ => cfg.bulkLimit.any (· < n.toNat) = false ∧ n.toNat ≠ 0 ∧
          ∀ o, (checkRead (.val p) n.toNat).run o s = .ret [] (.ok ([], none), s)) ⊓
        wp (do discard (checkEffect (.val d) n.toNat true)
               memWrite (·.memcpy (.val d) (.val p) n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hb, hn, hr⟩, hq⟩ := hp
    have hv : ((0#1 : BitVec 1) == 1) = false := rfl
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
      volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, checkInlineRanges, hb, hv,
      pure_bind, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.isEmpty_nil]
    simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [M.wp_bind_of_run (hr o)]
    have hc : ∀ (x : Who) (a b : PPtr) (k : Nat),
        (LHeap.access (H := Mem) x (.copy False a b k) : M Unit) = memWrite (·.memcpy a b k) :=
      fun _ _ _ _ => rfl
    simpa [hc, InitPz.outside, poisonInits, List.isEmpty_nil] using hq⟩

/-- **`llvm.memset` of `n ≠ 0` bytes, under any activations**: the destination's write check, then
`Mem.memset`; there is no source. -/
theorem Spec.exec_memset_checked {w : Nat} (d : Ptr) (v : PVal 8) (n : BitVec w)
    (t₁ t₂ t₄ r : Ty) (va : Bool) (cfg : SemCfg)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memset [.ptr (.val d), .int 8 v, .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ _ _ => cfg.bulkLimit.any (· < n.toNat) = false ∧ n.toNat ≠ 0) ⊓
        wp (do discard (checkEffect (.val d) n.toNat true)
               memWrite (·.memset (.val d) v n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hb, hn⟩, hq⟩ := hp
    have hv : ((0#1 : BitVec 1) == 1) = false := rfl
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
      volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, hb, hv, pure_bind,
      Bool.false_eq_true, ↓reduceIte]
    simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
    simpa using hq⟩

/-! ## On the fast path -/

/-- **`llvm.memcpy`** on the fast path: Clang's `-O0` copy of a constant initialiser into a local
(`memcpy(ptr %a, ptr @__const.main.x, i64 8, i1 false)`): `Mem.memcpy`. -/
@[spec] theorem Spec.exec_memcpy {w : Nat} (d p : Ptr) (n : BitVec w) (t₁ t₂ t₄ r : Ty)
    (va : Bool) (cfg : SemCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memcpy [.ptr (.val d), .ptr (.val p), .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ s _ => s.accessFree = true ∧ cfg.bulkLimit.any (· < n.toNat) = false) ⊓
        wp (do memWrite (·.memcpy (.val d) (.val p) n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hf, hb⟩, hq⟩ := hp
    by_cases hn : n.toNat = 0
    · have hv : ((0#1 : BitVec 1) == 1) = false := rfl
      simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
        volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, checkInlineRanges,
        hb, hv, pure_bind, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, List.isEmpty_nil]
      simp only [hn, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← hn]; exact hq
    · refine (Spec.exec_memcpy_checked d p n t₁ t₂ t₄ r va cfg Q E).le_wp o s h ?_
      simp only [meet_apply_3]
      refine ⟨⟨hb, hn, fun o => checkRead_run_free _ _ o s hf⟩, ?_⟩
      rw [wp_discard_checkEffect_free _ _ _ _ Q E o s h hf]
      exact hq⟩

/-- **`llvm.memmove`** on the fast path: as `llvm.memcpy`, the ranges allowed to overlap:
`Mem.memmove`. -/
@[spec] theorem Spec.exec_memmove {w : Nat} (d p : Ptr) (n : BitVec w) (t₁ t₂ t₄ r : Ty)
    (va : Bool) (cfg : SemCfg) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memmove [.ptr (.val d), .ptr (.val p), .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ s _ => s.accessFree = true ∧ cfg.bulkLimit.any (· < n.toNat) = false) ⊓
        wp (do memWrite (·.memmove (.val d) (.val p) n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hf, hb⟩, hq⟩ := hp
    by_cases hn : n.toNat = 0
    · have hv : ((0#1 : BitVec 1) == 1) = false := rfl
      simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
        volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, checkInlineRanges,
        hb, hv, pure_bind, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      simp only [hn, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← hn]; exact hq
    · refine (Spec.exec_memmove_checked d p n t₁ t₂ t₄ r va cfg Q E).le_wp o s h ?_
      simp only [meet_apply_3]
      refine ⟨⟨hb, hn, fun o => checkRead_run_free _ _ o s hf⟩, ?_⟩
      rw [wp_discard_checkEffect_free _ _ _ _ Q E o s h hf]
      exact hq⟩

/-- **`llvm.memset`** on the fast path: Clang's `-O0` zeroing of a local (`int a[4] = {0}`:
`memset(ptr %a, i8 0, i64 16, i1 false)`), the byte any `i8`, poison included: `Mem.memset`. -/
@[spec] theorem Spec.exec_memset {w : Nat} (d : Ptr) (v : PVal 8) (n : BitVec w)
    (t₁ t₂ t₄ r : Ty) (va : Bool) (cfg : SemCfg)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Intrinsic.exec .memset [.ptr (.val d), .int 8 v, .int w (.val n), .int 1 (.val 0#1)]
        ⟨[t₁, t₂, .int w, t₄], r, va⟩ cfg)
      ((fun _ s _ => s.accessFree = true ∧ cfg.bulkLimit.any (· < n.toNat) = false) ⊓
        wp (do memWrite (·.memset (.val d) v n.toNat); pure Val.unit) Q E) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    obtain ⟨⟨hf, hb⟩, hq⟩ := hp
    have hv : ((0#1 : BitVec 1) == 1) = false := rfl
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, memLen, immBool, PVal.getDefined,
      volatileBulk, volatileAfter_false, PPtr.resolveP_val, Bool.not_false, hb, hv, pure_bind,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hn : n.toNat = 0
    · simp only [hn, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← hn]; exact hq
    · simp only [hn, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [wp_discard_checkEffect_free _ _ _ _ Q E o s h hf]
      exact hq⟩

end

end LLVM2Lean.IR
