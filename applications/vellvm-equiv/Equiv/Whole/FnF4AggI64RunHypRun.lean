import Equiv.Whole.FnF4AggI64RunHypPos
import Equiv.Whole.AllocF4Off8

/-!
# The run of `@h0(i64 7)` in F4ca-14

The entry position of `@h0` and the positions reachable from it, used by
`FnF4AggI64RunHypProof`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypRun

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000
set_option autoImplicit false

theorem h0_args : df_args h0Df = [Name (string% "a0")] := rfl

/-- The entry position of `@h0(i64 7)`. -/
theorem h0_entry {F : FTab} {fv : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (Equiv.Corr.lower i64P) F "h0" fv argsV7 s0 x0) :
    ∃ va σ2, x0 = ⟨entryFrm h0Df h0B0 (some va), [],
      callStV s0 σ2 [(Name (string% "a0"), (DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))))], fun _ => none⟩ := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, -, -, rfl⟩ := hE
  cases h0_unique df hdf hn
  rw [h0_find] at hb; cases hb
  rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [h0_args]; rfl)] at hcomb
  cases hcomb
  refine ⟨va, σ2, ?_⟩
  have h : (df_args h0Df).zip argsV7 = [(Name (string% "a0"), (DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))))] := by rw [h0_args]; rfl
  exact congrArg (fun l => (⟨entryFrm h0Df h0B0 (some va), [], callStV s0 σ2 l, fun _ => none⟩ : VPos)) h

/-! ## The reachable positions (skeleton; the invariant is being filled in) -/

/-- The state after `@h0`'s first `k` instructions, from the entry state `st0`. At `k = 0` it is
the entry's state with the empty log. The later conjuncts (the locals `p1`, `p4`, `h6`, `q7`, `q8`
and their allocation ids, the `malloc` log entry, ownership of the `malloc` block's bytes after the
`memcpy`) are being added. -/
def H0St (st0 : FusedS) (k : Nat) (s : FusedS) (l : N → Option LogE) : Prop :=
  (k = 0 → s = st0 ∧ l = fun _ => none)

/-- The positions reachable from `@h0`'s entry frame `fr0`: its code with the first `k ≤ 18`
instructions run, no callers, and `H0St`. -/
def H0Pos (fr0 : VFrm) (st0 : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.va = fr0.va ∧ x.top.term = fr0.term ∧
    ∃ k ≤ 18, x.top.code = fr0.code.drop k ∧ H0St st0 k x.st x.log

theorem h0pos_entry (fr0 : VFrm) (st0 : FusedS) :
    H0Pos fr0 st0 ⟨fr0, [], st0, fun _ => none⟩ :=
  ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- At a head that is either an ordinary non-call instruction or an intrinsic call, every `VStep4`
drops the head and keeps the frame's other fields and the callers. -/
theorem step_shape' {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c)
    (hi : (isCall i = false ∧ libIntr? i = none) ∨ (libIntr? i).isSome = true)
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) : y.callers = cs ∧ y.top = { fr with code := c } := by
  rcases hi with ⟨hnc, hli⟩ | hli
  · exact AllocF4Off8.step_shape hc hnc hli h
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hli
    have hl := VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc hn h
    cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'; exact ⟨rfl, rfl⟩
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'; exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- One `VStep4` from `@h0`'s code after `k` instructions runs instruction `k`: `k < 18`, and the
step drops it, keeping the frame's other fields and no callers. -/
theorem h0_step_next {q : mcfg dtyp} {F : FTab} {va : Option _} {x y : VPos} {k : Nat}
    (hk0 : x.callers = []) (hva : x.top.va = (entryFrm h0Df h0B0 va).va)
    (ht : x.top.term = (entryFrm h0Df h0B0 va).term) (hk18 : k ≤ 18)
    (hc : x.top.code = (entryFrm h0Df h0B0 va).code.drop k) (h : VStep4 q F x y) :
    k < 18 ∧ y.callers = [] ∧ y.top.va = (entryFrm h0Df h0B0 va).va ∧
      y.top.term = (entryFrm h0Df h0B0 va).term ∧ y.top.code = (entryFrm h0Df h0B0 va).code.drop (k + 1) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, ⟨iid, dt, op, mdT, ht0⟩, -, hq⟩ := h0_code
  obtain ⟨fr, cs, s, log⟩ := x
  simp only at hk0 hva ht hc
  subst hk0
  have hc0' : (entryFrm h0Df h0B0 va).code = _ := hc0
  rw [hc0'] at hc
  have fin : ∀ c, fr.code = c → ∀ i c', c = i :: c' →
      ((isCall i = false ∧ libIntr? i = none) ∨ (libIntr? i).isSome = true) →
      c' = (entryFrm h0Df h0B0 va).code.drop (k + 1) → k + 1 ≤ 18 →
      k < 18 ∧ y.callers = [] ∧ y.top.va = (entryFrm h0Df h0B0 va).va ∧
        y.top.term = (entryFrm h0Df h0B0 va).term ∧ y.top.code = (entryFrm h0Df h0B0 va).code.drop (k + 1) := by
    rintro c hfc i c' rfl hi hc' hk1
    obtain ⟨h1, h2⟩ := step_shape' hfc hi h
    exact ⟨by omega, h1, by rw [h2]; exact hva, by rw [h2]; exact ht, by rw [h2, hc']⟩
  have hq15 := hq i15 (by simp); have hq16 := hq i16 (by simp)
  have hq17 := hq i17 (by simp); have hq18 := hq i18 (by simp)
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals simp only [List.drop] at hc
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inr rfl) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inr rfl) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl ⟨rfl, rfl⟩) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inr rfl) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl hq15) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl hq16) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl hq17) (by rw [hc0']; rfl) (by omega)
  · exact fin _ hc _ _ rfl (Or.inl hq18) (by rw [hc0']; rfl) (by omega)
  · -- `ret`: nothing steps
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans ht0))
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- One `VStep4` keeps `H0Pos`. -/
theorem h0pos_step {q : mcfg dtyp} {F : FTab} {va : Option _} {st0 : FusedS} {x y : VPos}
    (hx : H0Pos (entryFrm h0Df h0B0 va) st0 x) (h : VStep4 q F x y) :
    H0Pos (entryFrm h0Df h0B0 va) st0 y := by
  obtain ⟨hk, hva, ht, k, hk18, hc, -⟩ := hx
  obtain ⟨hlt, h1, h2, h3, h4⟩ := h0_step_next hk hva ht hk18 hc h
  exact ⟨h1, h2, h3, k + 1, hlt, h4, fun h => absurd h (by omega)⟩

theorem h0pos_steps {q : mcfg dtyp} {F : FTab} {va : Option _} {st0 : FusedS} {x y : VPos}
    (hx : H0Pos (entryFrm h0Df h0B0 va) st0 x) (h : VSteps4 q F x y) :
    H0Pos (entryFrm h0Df h0B0 va) st0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (h0pos_step hx h1)

end Equiv.Whole.FnF4AggI64RunHypRun
