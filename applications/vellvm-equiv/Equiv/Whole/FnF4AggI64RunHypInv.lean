import Equiv.Whole.FnF4AggI64RunHypEnt
import Equiv.Whole.FnF4AggI64RunHypStore
import Equiv.Whole.FnF4AggI64RunHypStep
import Equiv.Whole.FnF4AggI64RunHypPtrRun
import Equiv.Whole.FnF4AggI64RunHypMem912
import Equiv.Whole.FnF4AggI64RunHypMem7813
import Equiv.Whole.FnF4AggI64RunHypMem456
import Equiv.Whole.FnF4AggI64RunHypPtr0

/-!
# The per-position invariant of `@h0(i64 7)`

`H0Inv st0 k s l` describes the state `s` and log `l` after `@h0`'s first `k` instructions, run
from the call's entry state `st0`. It has two halves:

* `H0Ptr`: the locals `%p1`, `%p4`, `%h6`, `%q7`, `%q8` hold pointers whose
  allocation ids are fresh (above `st0`'s provenance, hence not a global's), with in-range,
  aligned addresses; and every Vellvm key stays below `kb k ≤ 369`.
* `H0Mem`: the log entries of those allocations, ownership of their bytes up to
  the `free` (`k ≤ 13`), the `malloc` block live in the heap from `k = 8` to `k = 13`, and every
  logged id fresh.

Each half's preservation across instruction `k` is its own lemma, `ptr_step_k` / `mem_step_k`.
`H0Mem`'s conjuncts quantify over the pointer a local holds, so neither half's witnesses are
shared, and either side's lemmas may assume the other half at `k` (and `H0Ptr` at `k + 1`).

The call's global facts are not part of `H0Inv`: that the global environment is kept and every
global's allocation id is at most `s0`'s provenance come from `reach_ipos` together with
`keysGenv_of_vpreC`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypInv

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypRun
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.LLVMEvents (Alloca Store)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev nP1 : raw_id := Name (string% "p1")
abbrev nP4 : raw_id := Name (string% "p4")
abbrev nH6 : raw_id := Name (string% "h6")
abbrev nQ7 : raw_id := Name (string% "q7")
abbrev nQ8 : raw_id := Name (string% "q8")

/-- The provenance counter of a state. -/
abbrev prov (s : FusedS) : N := s.1.state_provenance

/-- The key bound of the whole run: the entry's keys are below `lowBound i64V < 200`; `%p1` adds 8
bytes at alignment 128, `%p4` 1 byte at 16, the `malloc` 8 bytes at 8. -/
abbrev KB : Nat := 512

/-- The keys bound after `k` instructions: below `lowBound i64V < 200` at the entry; `%p1`'s
alloca (`align 128`, 8 bytes) starts at most at `200 + 128`; `%p4`'s (`align 16`, 1 byte) at most at
`336 + 16`; the `malloc` block (alignment 8, 8 bytes) at most at `353 + 8` (`nextKey_le`). -/
def kb (k : Nat) : Nat :=
  if k = 0 then 200 else if k ≤ 4 then 336 else if k ≤ 7 then 353 else 369

/-- `y` holds a pointer `(a, [i])` with a fresh id `i` (above `st0`'s provenance and at most
`s`'s), at an address `a` with `0 < a`, `a + n ≤ KB` and `al ∣ a`. -/
def FreshPtr (st0 s : FusedS) (y : raw_id) (n al : Nat) (a : Z) (i : N) : Prop :=
  Maps.lookup y (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))) ∧
    (prov st0).toNat < i.toNat ∧ i.toNat ≤ (prov s).toNat ∧ 0 < a.toInt ∧ a.toInt + n ≤ KB ∧ (al : Int) ∣ a.toInt

/-- `y` holds the pointer `(a + off, [i])`. -/
def OffPtr (s : FusedS) (y : raw_id) (a : Z) (off : Int) (i : N) : Prop :=
  ∃ a' : Z, a'.toInt = a.toInt + off ∧
    Maps.lookup y (locals s) = some (DVALUE_Base (DVALUE_Pointer (a', some [i])))

/-- **The pointer half**: the keys bound, the provenance only grows, and the five
pointer locals once defined. -/
def H0Ptr (st0 : FusedS) (k : Nat) (s : FusedS) : Prop :=
  Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) (kb k) ∧ (prov st0).toNat ≤ (prov s).toNat ∧
    (1 ≤ k → ∃ a i, FreshPtr st0 s nP1 8 128 a i) ∧
    (5 ≤ k → ∃ a i, FreshPtr st0 s nP4 1 16 a i) ∧
    (8 ≤ k → ∃ a i, FreshPtr st0 s nH6 8 8 a i ∧
      (10 ≤ k → OffPtr s nQ7 a 2 i) ∧ (12 ≤ k → OffPtr s nQ8 a 6 i))

/-- The `n` bytes at `a` are owned by `i`. -/
def OwnN (s : FusedS) (a : Z) (n : Nat) (i : N) : Prop :=
  ∀ j < n, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + j)) = some (mb, some i)

/-- **The memory half**: whatever pointer a defined local holds, its log entry,
the ownership of its bytes up to the `free`, and the `malloc` block live until the `free`; every
logged id is fresh. -/
def H0Mem (st0 : FusedS) (k : Nat) (s : FusedS) (l : N → Option LogE) : Prop :=
  (∀ i e, l i = some e → (prov st0).toNat < i.toNat) ∧
    (1 ≤ k → ∀ a i, Maps.lookup nP1 (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))) →
      l i = some ⟨a, 8, 128⟩ ∧ (k ≤ 13 → OwnN s a 8 i)) ∧
    (5 ≤ k → ∀ a i, Maps.lookup nP4 (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))) →
      l i = some ⟨a, 1, 16⟩ ∧ (k ≤ 13 → OwnN s a 1 i)) ∧
    (8 ≤ k → ∀ a i, Maps.lookup nH6 (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))) →
      l i = some ⟨a, 8, mallocAlign⟩ ∧ (k ≤ 13 → OwnN s a 8 i ∧ LiveHeapStart s.1 a i))

/-- **The invariant after `k` instructions.** -/
def H0Inv (st0 : FusedS) (k : Nat) (s : FusedS) (l : N → Option LogE) : Prop :=
  (k = 0 → s = st0 ∧ l = fun _ => none) ∧ H0Ptr st0 k s ∧ H0Mem st0 k s l

/-- The positions reachable from `@h0`'s entry frame `fr0` with the invariant. -/
def H0IPos (fr0 : VFrm) (st0 : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.va = fr0.va ∧ x.top.term = fr0.term ∧
    ∃ k ≤ 18, x.top.code = fr0.code.drop k ∧ H0Inv st0 k x.st x.log

/-! ## Entry -/

/-- The entry facts: `st0`'s keys are below 200 (the premise `hK`). (From `keysGenv_of_vpreC` and the entry's
empty varargs alloca and store.) -/
theorem h0inv_entry {st0 : FusedS} (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st0.1) 200) :
    H0Inv st0 0 st0 (fun _ => none) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ⟨hK, Nat.le_refl _, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals first | (intro h; omega) | (intro _ _ h; simp at h)

/-! ## Preservation, one lemma per instruction and half -/

/-- `H0Ptr` across instruction `k`. -/
def PtrStep (k : Nat) : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (va : Option _) (st0 : FusedS) (x y : VPos),
    x.top.code = (entryFrm h0Df h0B0 va).code.drop k → H0Inv st0 k x.st x.log →
    VStep4 q F x y → H0Ptr st0 (k + 1) y.st

/-- `H0Mem` across instruction `k`, given `H0Ptr` after it. -/
def MemStep (k : Nat) : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (va : Option _) (st0 : FusedS) (x y : VPos),
    x.top.code = (entryFrm h0Df h0B0 va).code.drop k → H0Inv st0 k x.st x.log →
    VStep4 q F x y → H0Ptr st0 (k + 1) y.st → H0Mem st0 (k + 1) y.st y.log

-- The pointer and key-bound half.

set_option maxRecDepth 100000 in
theorem h0_drop2 : ∃ md c, h0B0.blk_code.drop 2 = ((IId (Name (string% "v2")), iV2), md) :: c ∧
    Equiv.Corr.loadMdNone md = true := ⟨_, _, rfl, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem h0_drop6 : ∃ md c, h0B0.blk_code.drop 6 = ((IId (Name (string% "v5")), iV5), md) :: c ∧
    Equiv.Corr.loadMdNone md = true := ⟨_, _, rfl, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem h0_drop1 : ∃ md c, h0B0.blk_code.drop 1 = ((IVoid 0, iSt1), md) :: c := ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
theorem h0_drop5 : ∃ md c, h0B0.blk_code.drop 5 = ((IVoid 1, iSt4), md) :: c := ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
theorem h0_drop0 : ∃ md c, h0B0.blk_code.drop 0 = ((IId nP1, iP1), md) :: c := ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
theorem h0_drop4 : ∃ md c, h0B0.blk_code.drop 4 = ((IId nP4, iP4), md) :: c := ⟨_, _, rfl⟩

/-- `H0Ptr` carries over to a state with no more bytes, the same provenance counter and the same
five pointer locals, when no new pointer local is due. -/
theorem H0Ptr.mono {st0 s s' : FusedS} {k k' : Nat} (h : H0Ptr st0 k s) (hkb : kb k ≤ kb k')
    (ht : ∀ t ∈ [1, 5, 8, 10, 12], t ≤ k' → t ≤ k)
    (hK : ∀ z, (read_byte_raw_mem (Equiv.Ops.memV s'.1) z).isSome → (read_byte_raw_mem (Equiv.Ops.memV s.1) z).isSome)
    (hP : prov s' = prov s)
    (hL : ∀ y ∈ [nP1, nP4, nH6, nQ7, nQ8], Maps.lookup y (locals s') = Maps.lookup y (locals s)) :
    H0Ptr st0 k' s' := by
  obtain ⟨hKB, hpr, h1, h5, h8⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ht hL
  obtain ⟨l1, l4, l6, l7, l8⟩ := hL
  refine ⟨fun z b hz => ?_, by rw [hP]; exact hpr, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have := hK z (by rw [hz]; rfl)
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 this
    have := hKB z b' hb'
    have := hkb
    omega
  · obtain ⟨a, i, f1, f2, f3, f4⟩ := h1 (ht.1 hk)
    exact ⟨a, i, by rw [l1]; exact f1, f2, by rw [hP]; exact f3, f4⟩
  · obtain ⟨a, i, f1, f2, f3, f4⟩ := h5 (ht.2.1 hk)
    exact ⟨a, i, by rw [l4]; exact f1, f2, by rw [hP]; exact f3, f4⟩
  · obtain ⟨a, i, ⟨f1, f2, f3, f4⟩, o7, o8⟩ := h8 (ht.2.2.1 hk)
    refine ⟨a, i, ⟨by rw [l6]; exact f1, f2, by rw [hP]; exact f3, f4⟩, fun hk' => ?_, fun hk' => ?_⟩
    · obtain ⟨a', e, h⟩ := o7 (ht.2.2.2.1 hk'); exact ⟨a', e, by rw [l7]; exact h⟩
    · obtain ⟨a', e, h⟩ := o8 (ht.2.2.2.2 hk'); exact ⟨a', e, by rw [l8]; exact h⟩

/-- `H0Ptr` across a step that only binds a local other than the five pointer locals. -/
theorem H0Ptr.bind {st0 s : FusedS} {k k' : Nat} {id : raw_id} {v : dvalue} (h : H0Ptr st0 k s) (hkb : kb k ≤ kb k')
    (ht : ∀ t ∈ [1, 5, 8, 10, 12], t ≤ k' → t ≤ k) (hid : id ∉ [nP1, nP4, nH6, nQ7, nQ8]) :
    H0Ptr st0 k' (withLocals s (Maps.add id v (locals s))) :=
  h.mono hkb ht (fun _ h => h) rfl fun y hy => by
    simp only [locals_withLocals]
    exact Equiv.Sim.RMLaw.lookup_add_ne _ _ (fun e => hid (e ▸ hy))

/-- `%p1 = alloca <1 x i64>, align 128`. -/
theorem ptr_step_0 : PtrStep 0 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd⟩ := h0_drop0
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  simp only at hI
  obtain ⟨h0, hP, -⟩ := hI
  obtain ⟨hs, -⟩ := h0 rfl
  subst hs
  obtain ⟨a, hl, -, hpr, ha0, haB, hdv, hK⟩ := FnF4AggI64RunHypPtr0.alloca_step (al := 128) (B := 200) hc
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hP.1 h
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v1i64).toNat = 8 := by decide +kernel
  have h128 : (128 : N).toNat = 128 := rfl
  rw [hss, h128] at hK; rw [h128] at haB hdv
  have hgt := Equiv.Ops.next_provenance_toNat_gt (prov s)
  have hpy : (prov y.st).toNat = (Vellvm.Semantics.Interfaces.Provenance.next_provenance (prov s)).toNat := by
    rw [prov, hpr]
  refine ⟨hK, by rw [hpy]; omega, fun _ => ⟨a, _, hl, hgt, by rw [hpy]; exact Nat.le_refl _, ha0, by simp only [KB]; omega, hdv⟩,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
/-- `store <1 x i64> <i64 31>, ptr %p1`. -/
theorem ptr_step_1 : PtrStep 1 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd⟩ := h0_drop1
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  have hP := hI.2.1
  obtain ⟨a, i, hl, -⟩ := hP.2.2.1 (by decide)
  obtain ⟨w, hw⟩ : ∃ w, Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some _) (EXP_Vector [(i64, dec Decimal.Nil.D3.D1)]) = some w :=
    ⟨_, rfl⟩
  obtain ⟨hL, hpr, hK⟩ := FnF4AggI64RunHypPtr0.store_step hc hw hl h
  exact hP.mono (by decide) (by decide) (fun z hz => by rw [← hK z]; exact hz) hpr
    (fun y _ => by rw [hL])
/-- `%v2 = load <1 x i64>, ptr %p1`. -/
theorem ptr_step_2 : PtrStep 2 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd, hmd⟩ := h0_drop2
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  have hP := hI.2.1
  obtain ⟨a, i, hl, -⟩ := hP.2.2.1 (by decide)
  obtain ⟨v, hv⟩ := FnF4AggI64RunHypPtr0.load_step hc hmd (a := DVALUE_Base (DVALUE_Pointer (a, some [i]))) hl h
  rw [hv]
  exact hP.bind (by decide) (by decide) (by decide +kernel)
/-- `%v3 = mul i64 %a0, %a0`. -/
theorem ptr_step_3 : PtrStep 3 := by
  intro q F va st0 x y hc hI h
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hcode, -⟩ := h0_code
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hcode, List.drop] at hc
  obtain ⟨v, hv⟩ := FnF4AggI64RunHypPtr0.op_step hc h
  rw [hv]
  exact hI.2.1.bind (by decide) (by decide) (by decide +kernel)
/-- `%p4 = alloca i8, align 16`. -/
theorem ptr_step_4 : PtrStep 4 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd⟩ := h0_drop4
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  simp only at hI
  obtain ⟨hK0, hpr0, h1, -, -⟩ := hI.2.1
  obtain ⟨a, hl, hne, hpr, ha0, haB, hdv, hK⟩ := FnF4AggI64RunHypPtr0.alloca_step (al := 16) (B := 336) hc
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hK0 h
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 := by decide +kernel
  have h16 : (16 : N).toNat = 16 := rfl
  rw [hss, h16] at hK; rw [h16] at haB hdv
  have hgt := Equiv.Ops.next_provenance_toNat_gt (prov s)
  obtain ⟨a1, i1, f1, f2, f3, f4⟩ := h1 (by decide)
  have hpy : (prov y.st).toNat = (Vellvm.Semantics.Interfaces.Provenance.next_provenance (prov s)).toNat := by
    rw [prov, hpr]
  refine ⟨hK, by rw [hpy]; omega, fun _ => ⟨a1, i1, ?_, f2, by rw [hpy]; simp only [prov] at f3 hgt ⊢; omega, f4⟩,
    fun _ => ⟨a, _, hl, by simp only [prov] at hpr0 hgt ⊢; omega, by rw [hpy]; exact Nat.le_refl _, ha0, by simp only [KB]; omega, hdv⟩, fun h => absurd h (by decide)⟩
  rw [hne nP1 (by decide +kernel)]; exact f1
/-- `store i8 41, ptr %p4`. -/
theorem ptr_step_5 : PtrStep 5 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd⟩ := h0_drop5
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  have hP := hI.2.1
  obtain ⟨a, i, hl, -⟩ := hP.2.2.2.1 (by decide)
  obtain ⟨w, hw⟩ : ∃ w, Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some i8) (dec Decimal.Nil.D4.D1) = some w :=
    ⟨_, rfl⟩
  obtain ⟨hL, hpr, hK⟩ := FnF4AggI64RunHypPtr0.store_step hc hw hl h
  exact hP.mono (by decide) (by decide) (fun z hz => by rw [← hK z]; exact hz) hpr
    (fun y _ => by rw [hL])
/-- `%v5 = load i8, ptr %p4`. -/
theorem ptr_step_6 : PtrStep 6 := by
  intro q F va st0 x y hc hI h
  obtain ⟨md, c, hd, hmd⟩ := h0_drop6
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  have hP := hI.2.1
  obtain ⟨a, i, hl, -⟩ := hP.2.2.2.1 (by decide)
  obtain ⟨v, hv⟩ := FnF4AggI64RunHypPtr0.load_step hc hmd (a := DVALUE_Base (DVALUE_Pointer (a, some [i]))) hl h
  rw [hv]
  exact hP.bind (by decide) (by decide) (by decide +kernel)
-- helpers for `ptr_step_7 … 13` and `ptr_step_quiet`.
/-- A quiet head of `@h0`: a pure operation writing none of the five pointer locals. -/
def quietOk : List ((instr_id × instr dtyp) × List (metadata dtyp)) → Bool
  | ((IId id, INSTR_Op op), _) :: _ =>
    Equiv.Corr.opOkD4 false [] op && id != nP1 && id != nP4 && id != nH6 && id != nQ7 && id != nQ8
  | _ => false

theorem quietOk_spec {l : List ((instr_id × instr dtyp) × List (metadata dtyp))} (h : quietOk l = true) :
    ∃ id op md c, l = ((IId id, INSTR_Op op), md) :: c ∧ Equiv.Corr.opOkD4 false [] op = true ∧
      id ≠ nP1 ∧ id ≠ nP4 ∧ id ≠ nH6 ∧ id ≠ nQ7 ∧ id ≠ nQ8 := by
  unfold quietOk at h
  split at h
  · rename_i id op md c
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨id, op, md, c, rfl, h1, h2, h3, h4, h5, h6⟩
  · cases h

set_option maxRecDepth 100000 in
theorem h0_quietOk (k : Nat) (h1 : 14 ≤ k) (h2 : k ≤ 17) : quietOk (h0B0.blk_code.drop k) = true := by
  have h : (List.range 4).all (fun j => quietOk (h0B0.blk_code.drop (14 + j))) = true := by
    decide +kernel
  have := List.all_eq_true.mp h (k - 14) (List.mem_range.mpr (by omega))
  rwa [show 14 + (k - 14) = k by omega] at this

/-- `H0Ptr` from `k ≥ 12` survives a write of a local other than the five pointer locals. -/
theorem h0ptr_write {st0 s : FusedS} {k : Nat} (hk : 12 ≤ k) (id : raw_id) (v : dvalue)
    (h1 : id ≠ nP1) (h4 : id ≠ nP4) (h6 : id ≠ nH6) (h7 : id ≠ nQ7) (h8 : id ≠ nQ8)
    (h : H0Ptr st0 k s) : H0Ptr st0 (k + 1) (withLocals s (Maps.add id v (locals s))) := by
  obtain ⟨hK, hp, hP1, hP4, hH6⟩ := h
  have hkb : kb (k + 1) = kb k := by
    simp only [kb, show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ 4 by omega, show ¬ k + 1 ≤ 7 by omega,
      show k ≠ 0 by omega, show ¬ k ≤ 4 by omega, show ¬ k ≤ 7 by omega, if_false]
  have L : ∀ y, y ≠ id → Maps.lookup y (locals (withLocals s (Maps.add id v (locals s)))) =
      Maps.lookup y (locals s) := fun y hy => by
    rw [locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_ne v _ (Ne.symm hy)
  refine ⟨hkb ▸ hK, hp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨a, i, hl, hr⟩ := hP1 (by omega); exact ⟨a, i, (L _ (Ne.symm h1)).trans hl, hr⟩
  · obtain ⟨a, i, hl, hr⟩ := hP4 (by omega); exact ⟨a, i, (L _ (Ne.symm h4)).trans hl, hr⟩
  · obtain ⟨a, i, ⟨hl, hr⟩, hq7, hq8⟩ := hH6 (by omega)
    refine ⟨a, i, ⟨(L _ (Ne.symm h6)).trans hl, hr⟩, fun _ => ?_, fun _ => ?_⟩
    · obtain ⟨a', ha, hl⟩ := hq7 (by omega); exact ⟨a', ha, (L _ (Ne.symm h7)).trans hl⟩
    · obtain ⟨a', ha, hl⟩ := hq8 (by omega); exact ⟨a', ha, (L _ (Ne.symm h8)).trans hl⟩

/-- The `i64` constant `n` of a `gep` index. -/
def dvI (d : Decimal.uint) : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos d)))))

theorem atom_dec (d : Decimal.uint) (l : Vellvm.Semantics.Handlers.Local.local_env) :
    atomVal l (some i64) (dec d) = some (dvI d) := rfl

/-- One `gep inbounds i8, ptr %h6, i64 n` step from `x` (`n ≤ 1000`), with `%h6` a fresh
pointer at an address in `(0, KB]`: the step writes `dst ↦ (a + n, [i])` and keeps the rest. -/
theorem gep_h6_step {q : mcfg dtyp} {F : FTab} {fr : VFrm} {cs : List VCaller} {s : FusedS}
    {log : N → Option LogE} {y : VPos} (dst : raw_id) (d : Decimal.uint) (md : List (metadata dtyp))
    (c : code dtyp) (n : Int) (hn0 : 0 ≤ n) (hn : n ≤ 1000)
    (hgs : RunHypF3Pairs.isSteps1 n (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dvI d]) = true)
    (ht : Vellvm.Semantics.Operations.gep_trunc_violated gepIB [dvI d] = false)
    (hc : fr.code = ((IId dst, INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local nH6)) [(i64, dec d)])), md) :: c)
    (a : Z) (i : N) (hl : Maps.lookup nH6 (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (h0 : 0 < a.toInt) (h1 : a.toInt ≤ 1000) (hS : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ a' : Z, a'.toInt = a.toInt + n ∧
      y = ⟨{ fr with code := c }, cs, withLocals s (Maps.add dst (DVALUE_Base (DVALUE_Pointer (a', some [i]))) (locals s)), log⟩ := by
  obtain ⟨k, sz, hst, hk, hsz⟩ := RunHypF3Pairs.steps1_of n _ hgs
  obtain ⟨a', ha', hrun⟩ := RunHypF3Pairs.gep1_step F dst nH6 gepIB i8 i64 (dec d) md fr.va s (dvI d)
    (atom_dec d) k sz hst ht (by omega) hsz (by omega) a (some [i]) hl h0 h1
  refine ⟨a', by rw [ha', hk], ?_⟩
  exact AllocF4Off8.step_det hc rfl rfl (fun _ _ _ _ hl => hl) hrun hS



theorem kb_ge8 (k : Nat) (h : 8 ≤ k) : kb k = 369 := by
  simp only [kb, show k ≠ 0 by omega, show ¬ k ≤ 4 by omega, show ¬ k ≤ 7 by omega, ite_false]

theorem lookup_wl_ne {s : FusedS} {id y : raw_id} (v : dvalue) (h : y ≠ id) :
    Maps.lookup y (locals (withLocals s (Maps.add id v (locals s)))) = Maps.lookup y (locals s) := by
  rw [locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_ne v _ (Ne.symm h)

theorem lookup_wl_eq {s : FusedS} {id : raw_id} (v : dvalue) :
    Maps.lookup id (locals (withLocals s (Maps.add id v (locals s)))) = some v := by
  rw [locals_withLocals]; exact Equiv.Sim.RMLaw.lookup_add_eq id v _

set_option maxRecDepth 100000 in
theorem h0_drop9 (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : ∃ md c,
    (entryFrm h0Df h0B0 va).code.drop 9 =
      ((IId nQ7, INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local nH6)) [(i64, dec Decimal.Nil.D2)])), md) :: c := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hc, -⟩ := h0_code
  exact ⟨m10, _, by show List.drop 9 h0B0.blk_code = _; rw [hc]; rfl⟩

set_option maxRecDepth 100000 in
theorem h0_drop11 (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : ∃ md c,
    (entryFrm h0Df h0B0 va).code.drop 11 =
      ((IId nQ8, INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local nH6)) [(i64, dec Decimal.Nil.D6)])), md) :: c := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hc, -⟩ := h0_code
  exact ⟨m12, _, by show List.drop 11 h0B0.blk_code = _; rw [hc]; rfl⟩

/-- `RunHypF3Reach.store_base` with the provenance counter kept. -/
theorem store_base_prov (dtb : dtyp_base) (dv : dvalue_base) (σ : state) (a : Z) (aid : N)
    (hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    ∃ σ', Vellvm.Semantics.Handlers.Memory.memM_interp (E := Vellvm.Semantics.LLVMEvents.MCFGEbot) (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ = Ret (σ', ()) ∧
      σ'.state_provenance = σ.state_provenance := by
  obtain ⟨bs, hser, hlen⟩ := RunHypF3Reach.ser_base dtb dv
  refine ⟨Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs), ?_, rfl⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  have e : Equiv.Ops.runMemE (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ =
      Equiv.Ops.runMemE (write_bytes (a, some [aid]) bs) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, hser]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ a aid bs (by rw [hlen]; exact hown)]
  rfl

/-- `KeysBelow` survives `OwnEq` (the key set is the same). -/
theorem keysBelow_ownEq {σ σ' : state} {B : Nat} (h : Equiv.Ops.OwnEq σ σ')
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ') B := by
  intro z b hb
  have := h.2 z
  rw [hb] at this
  cases hz : read_byte_raw_mem (Equiv.Ops.memV σ) z with
  | none => rw [hz] at this; cases this
  | some b' => exact hK z b' hz

/-- The `store i8` through an owned byte (`FnF4AggI64RunHypMem912.step_store_i8`) also keeps the
provenance counter. -/
theorem step_store_i8_prov {q : mcfg dtyp} {F : FTab} {fr : VFrm} {cs : List VCaller} {s : FusedS}
    {log : N → Option LogE} {y : VPos} {nv : int_ast} {ve : exp dtyp} {yI : raw_id} {md : List (metadata dtyp)}
    {c : code dtyp} {dv : dvalue_base} (hv : ∀ l, atomVal l (some i8) ve = some (DVALUE_Base dv))
    (hc : fr.code = ((IVoid nv, INSTR_Store (i8, ve) (ptrT, EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1]), md) :: c)
    {a : Z} {i : N}
    (hl : Maps.lookup yI (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [i]))))
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + (0 : Nat))) = some (mb, some i))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ σ', Equiv.Ops.OwnEq s.1 σ' ∧ σ'.state_provenance = s.1.state_provenance ∧
      y = ⟨{ fr with code := c }, cs, (σ', s.2), log⟩ := by
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8).toNat = 1 := by decide +kernel
  obtain ⟨σ', hst, hpv⟩ := store_base_prov (DTYPE_I 8) dv s.1 a i (fun j hj => by
    rw [hss] at hj
    obtain rfl : j = 0 := by omega
    exact ho)
  have hk : ∀ (dt : dtyp) (p v : dvalue),
      Equiv.Ops.KeepsOwn (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt p v)) := by
    intro dt p v; simp only [handle_memoryM]; keeps_own
  refine ⟨σ', hk _ _ _ _ _ () (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst), hpv, ?_⟩
  exact AllocF4Off8.step_det hc rfl rfl (fun _ _ _ _ hl => hl) (RunHypF3Reach.store_step F nv i8 ptrT ve
    (EXP_Ident (ID_Local yI)) [al Decimal.Nil.D1] md fr.va s _ (a, some [i]) σ' (hv _) hl
    (fun msg => RunHypF3Pairs.halK a _ _ 1 rfl (by simp) msg) hst) h

/-! ### The `malloc`, `memcpy` and `free` steps

`KeepsOP c`: every returning run of `c` keeps the owners and heap map (`Equiv.Ops.OwnEq`) and the
provenance counter; `memcpy`/`memmove` have it (`keepsOP_handle_memtransfer`). -/
section KeepsOPS
open Equiv.Ops Equiv.Bridge
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.Interfaces.Memory (memM memS_bind)

/-- `c` keeps the owners and heap map (`OwnEq`) and the provenance counter on every returning run. -/
def KeepsOP {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, runMemE c s = .raise_ret (s', x) → OwnEq s s' ∧ s'.state_provenance = s.state_provenance

namespace KeepsOP
theorem pure {X : Type} (x : X) : KeepsOP (pure x : memM X) := by
  intro s s' y h; cases h; exact ⟨OwnEq.refl s, rfl⟩
theorem ub {X : Type} (e) : KeepsOP (Vellvm.Semantics.Interfaces.Memory.memS.Mub e : memM X) := by
  intro s s' y h; cases h
theorem err {X : Type} (e) : KeepsOP (Vellvm.Semantics.Interfaces.Memory.memS.Merr e : memM X) := by
  intro s s' y h; cases h
theorem bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsOP c) (hk : ∀ x, KeepsOP (k x)) :
    KeepsOP (memS_bind c k) := by
  intro s s' y h
  rw [runMemE_bind] at h
  revert h
  cases e : runMemE c s with
  | raise_ret p =>
    intro h
    obtain ⟨h1, h2⟩ := hc s p.1 p.2 e
    obtain ⟨h3, h4⟩ := hk p.2 p.1 s' y h
    exact ⟨h1.trans h3, h4.trans h2⟩
  | _ => intro h; cases h
theorem bind' {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsOP c) (hk : ∀ x, KeepsOP (k x)) :
    KeepsOP (c >>= k) := bind hc hk
theorem lift {X : Type} (c : Vellvm.Semantics.EOU.EOU X) :
    KeepsOP (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; exact ⟨OwnEq.refl s, rfl⟩
theorem loop {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsOP (f a)) :
    ∀ l : List A, KeepsOP (Vellvm.Utils.ListUtil.loop_monad f l)
  | [] => pure ()
  | a :: l => bind (hf a) fun _ => loop hf l
theorem mapAcc {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsOP (f a)) :
    ∀ (acc : List B) (l : List A), KeepsOP (Vellvm.Utils.ListUtil.map_monad_acc.loop f acc l)
  | _, [] => pure _
  | acc, a :: l => bind (hf a) fun b => mapAcc hf (b :: acc) l
end KeepsOP

theorem keepsOP_write_byte (p : VPtr) (b : memory_byte) : KeepsOP (Write_byte p b) := by
  intro s s' x h
  refine ⟨keepsOwn_write_byte p b s s' x h, ?_⟩
  simp only [Write_byte, read_byte_raw, set_byte_raw, get_mem, upd_mem, app_mem,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind, Vellvm.Semantics.Interfaces.Memory.state_get_memory] at h
  revert h
  cases hb : read_byte_raw_mem (memV s) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    obtain ⟨mb, al⟩ := y
    intro h
    simp only [memS_bind] at h
    split at h
    · simp only [runMemE] at h
      cases h; rfl
    · cases h

theorem keepsOP_read_byte (p : VPtr) : KeepsOP (Read_byte p) := by
  intro s s' x h
  refine ⟨keepsOwn_read_byte p s s' x h, ?_⟩
  simp only [Read_byte, read_byte_raw, Vellvm.Semantics.Interfaces.Memory.get,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind] at h
  revert h
  cases read_byte_raw_mem (Memory_stack_memory (Vellvm.Semantics.Interfaces.Memory.state_get_memory s))
    (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    intro h
    simp only [memS_bind] at h
    split at h
    · cases h; rfl
    · cases h

theorem keepsOP_write_bytes (p : VPtr) (bs : List memory_byte) : KeepsOP (write_bytes p bs) :=
  KeepsOP.bind' (KeepsOP.lift _) fun _ =>
    KeepsOP.loop (fun x => by obtain ⟨q, b⟩ := x; exact keepsOP_write_byte q b) _

theorem keepsOP_read_bytes (p : VPtr) (n : N) : KeepsOP (read_bytes p n) :=
  KeepsOP.bind' (KeepsOP.lift _) fun _ => KeepsOP.mapAcc (fun q => keepsOP_read_byte q) _ _

theorem keepsOP_memcpy (src dst : VPtr) (n : N) (v : Bool) : KeepsOP (memcpy src dst n v) := by
  unfold memcpy
  split
  · exact KeepsOP.bind' (keepsOP_read_bytes _ _) fun _ => keepsOP_write_bytes _ _
  · exact KeepsOP.ub _

theorem keepsOP_memmove (src dst : VPtr) (n : N) (v : Bool) : KeepsOP (memmove src dst n v) :=
  KeepsOP.bind' (keepsOP_read_bytes _ _) fun _ => keepsOP_write_bytes _ _

theorem keepsOP_handle_memtransfer (o : Bool) (args) : KeepsOP (handle_memtransfer o args) := by
  unfold handle_memtransfer; dsimp only
  cases o <;>
  repeat (first
    | exact KeepsOP.pure _ | exact KeepsOP.ub _
    | (intro s s' y h; cases h; done)
    | exact KeepsOP.err _
    | exact KeepsOP.lift _
    | exact keepsOP_memcpy _ _ _ _ | exact keepsOP_memmove _ _ _ _
    | exact keepsOP_read_bytes _ _ | exact keepsOP_write_bytes _ _
    | exact KeepsOP.mapAcc (fun q => keepsOP_read_byte q) _ _
    | (refine KeepsOP.bind' ?_ fun _ => ?_)
    | (refine KeepsOP.bind ?_ fun _ => ?_)
    | split)

end KeepsOPS

section LibSteps
open Vellvm.Semantics.Denotation Equiv.Sim.Call Equiv.Whole.RelF4.LibInv Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.InterpretationStack

/-- A returning run of an intrinsic call with F4-atom arguments and no attributes: the handler
returned `v` in `σ'` and the state is `callWrite id v (σ', s.2)`. -/
theorem intrCall_runsTo_inv (F : FTab) (gl : List global_id) (id : instr_id) (dt : dtyp) (n : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (md : List (metadata dtyp)) (va)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hfam0 : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some fam) (hmemF : MemFam fam)
    (hargs : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && p.2.all Equiv.Corr.immargD) = true)
    (hmd : metadata_range md = none) (s s' : FusedS)
    (hrun : RunsTo F (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args [] []), md) va) s () s') :
    ∃ dvs σ' v, Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (callArgs args dvs) va)) s.1 = .raise_ret (σ', Sum.inr v) ∧
      s' = callWrite id v (σ', s.2) := by
  have hfa : ann_fun_attributes ([] : List (annotation dtyp)) = [] := rfl
  have hra : (ann_ret_attributes ([] : List (annotation dtyp))).isEmpty = true := rfl
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq id dt n args [] md va fam hfam0 hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := tauTo_bind_ret_inv4 h0
  obtain ⟨rfl, dvs, rfl, -, -⟩ := callArgs_run (mcfg_ctx F) gl msg args hargs s s1 vs ha
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) dt n _ va fam hfam0 hmemF _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp := VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt [] md hfa hra hmd
    (fun _ => Ret ()) (σ', s1.2) v
  simp only [VRunner, VRun_ret] at hp
  have hs := TauTo.ret_ret (TauTo.ret_of hp hk2)
  exact ⟨dvs, σ', v, hr, (Prod.mk.inj hs).1.symm⟩

/-- A returning `llvm.memcpy` intrinsic event keeps the owners, the heap map and the provenance. -/
theorem memcpy_intr_keepsOP (dt : dtyp) (args) (va) (σ σ' : Equiv.Bridge.VState) (x)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt
      (string% "llvm.memcpy.p0.p0.i64") args va)) σ = .raise_ret (σ', x)) :
    Equiv.Ops.OwnEq σ σ' ∧ σ'.state_provenance = σ.state_provenance := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq] at h
  obtain ⟨s₁, args', h1, h2⟩ := Equiv.Ops.runMemE_bind_ret h
  have e1 : s₁ = σ := by
    rw [Equiv.Ops.runMemE_lift] at h1; revert h1
    cases (Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd args)) <;> intro h1 <;> cases h1; rfl
  subst e1
  rw [Equiv.Ops.heap_names_intrinsic.2.2.1] at h2
  obtain ⟨s₂, u, h3, h4⟩ := Equiv.Ops.runMemE_bind_ret h2
  cases h4
  exact keepsOP_handle_memtransfer false _ _ _ _ h3

set_option maxRecDepth 100000 in
theorem h0_drop7 {va : Option _} {fr : VFrm} (hc : fr.code = (entryFrm h0Df h0B0 va).code.drop 7) :
    ∃ m8 c, metadata_range m8 = none ∧ fr.code = ((IId nH6, iH6), m8) :: c := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hcd, h8, -⟩ := h0_code
  refine ⟨m8, [((IVoid 2, iCpy), m9), ((IId (Name (string% "q7")), iQ7), m10),
      ((IVoid 3, iSt7), m11), ((IId (Name (string% "q8")), iQ8), m12), ((IId (Name (string% "v9")), iV9), m13),
      ((IVoid 4, iFree), m14), i15, i16, i17, i18], h8, ?_⟩
  rw [hc, show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hcd]; rfl

set_option maxRecDepth 100000 in
theorem h0_drop8 {va : Option _} {fr : VFrm} (hc : fr.code = (entryFrm h0Df h0B0 va).code.drop 8) :
    ∃ m9 c, metadata_range m9 = none ∧ fr.code = ((IVoid 2, iCpy), m9) :: c := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hcd, -, h9, -⟩ := h0_code
  refine ⟨m9, [((IId (Name (string% "q7")), iQ7), m10),
      ((IVoid 3, iSt7), m11), ((IId (Name (string% "q8")), iQ8), m12), ((IId (Name (string% "v9")), iV9), m13),
      ((IVoid 4, iFree), m14), i15, i16, i17, i18], h9, ?_⟩
  rw [hc, show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hcd]; rfl

set_option maxRecDepth 100000 in
theorem h0_drop13 {va : Option _} {fr : VFrm} (hc : fr.code = (entryFrm h0Df h0B0 va).code.drop 13) :
    ∃ m14 c, metadata_range m14 = none ∧ fr.code = ((IVoid 4, iFree), m14) :: c := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18, hcd, -, -, h14, -⟩ := h0_code
  refine ⟨m14, [i15, i16, i17, i18], h14, ?_⟩
  rw [hc, show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hcd]; rfl

end LibSteps

/-- `%h6 = call ptr @malloc(i64 8)`. -/
theorem ptr_step_7 : PtrStep 7 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m8, c, hm8, hc⟩ := h0_drop7 hc
  have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl hS
  cases hl with
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' => rw [hc] at hc'; cases hc'; cases hn'
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr _ =>
  rw [hc] at hc'; cases hc'
  obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr (FreeF4Examples.runsTo_intrCall F (IId nH6) FreeF4Examples.ptrT (string% "malloc") [((i64, dec Decimal.Nil.D8), [])] m8 fr.va .Intr_malloc
    Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm8 s [dvI Decimal.Nil.D8]
    rfl _ _ (FreeF4Examples.intr_malloc_run _ i64 _ _ _ _))
  obtain ⟨hK, hp, hP1, hP4, -⟩ := hI.2.1
  rw [show kb 7 = 353 from rfl] at hK
  have hlen : (generate_num_poison_bytes (Integers.unsigned 64 (Vellvm.Semantics.VellvmIntegers.repr
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))).to_N).length = 8 := by
    rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide
  have hnk : 0 < (Vellvm.Semantics.Handlers.next_key_with_alignment (Equiv.Ops.memV s.1) 8).toInt ∧
      (Vellvm.Semantics.Handlers.next_key_with_alignment (Equiv.Ops.memV s.1) 8).toInt ≤ 353 + (8 : N).toNat :=
    Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8
  rw [show (8 : N).toNat = 8 from rfl] at hnk
  have hdvd := RunHypF3frExamples.nk_dvd8 (Equiv.Ops.memV s.1)
  have hgt := Equiv.Ops.next_provenance_toNat_gt s.1.state_provenance
  refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · intro z b hb
    show 0 < z.toInt ∧ z.toInt < 369
    by_cases hin : ∃ j : Nat, j < 8 ∧ z = Z.ofInt ((Vellvm.Semantics.Handlers.next_key_with_alignment (Equiv.Ops.memV s.1) 8).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [Z.toInt_ofInt]; omega
    · simp only [RelF4.callWrite_fst] at hb
      rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ _ (fun j hj he => hin ⟨j, hlen ▸ hj, he⟩)] at hb
      have := hK z b hb; omega
  · show (prov st0).toNat ≤ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance).toNat
    have : (prov st0).toNat ≤ s.1.state_provenance.toNat := hp
    omega
  · obtain ⟨a1, i1, hl, h1, h2, hr⟩ := hP1 (by omega)
    exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, h1, by show _ ≤ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance).toNat; have : i1.toNat ≤ s.1.state_provenance.toNat := h2; omega, hr⟩
  · obtain ⟨a1, i1, hl, h1, h2, hr⟩ := hP4 (by omega)
    exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, h1, by show _ ≤ (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance).toNat; have : i1.toNat ≤ s.1.state_provenance.toNat := h2; omega, hr⟩
  · refine ⟨_, _, ⟨lookup_wl_eq _, ?_, Nat.le_refl _, ?_, ?_, ?_⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · have : (prov st0).toNat ≤ s.1.state_provenance.toNat := hp
      omega
    · exact hnk.1
    · have h2 := hnk.2
      show (Vellvm.Semantics.Handlers.next_key_with_alignment (Equiv.Ops.memV s.1) 8).toInt + ((8 : Nat) : Int) ≤ ((512 : Nat) : Int)
      omega
    · exact hdvd
/-- `call void @llvm.memcpy.p0.p0.i64(ptr %h6, ptr @g1, i64 8, i1 false)`. -/
theorem ptr_step_8 : PtrStep 8 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m9, c, hm9, hc⟩ := h0_drop8 hc
  have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl hS
  cases hl with
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' => rw [hc] at hc'; cases hc'; cases hn'
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr _ =>
  rw [hc] at hc'; cases hc'
  obtain ⟨dvs, σ', v, hh, rfl⟩ := intrCall_runsTo_inv F [Name (string% "g1")] (IVoid 2) _ _ _ m9 fr.va .Intr_memcpy
    Equiv.Ops.heap_names_intrinsic.2.2.1 (.inl rfl) (by decide +kernel) hm9 s s' hr
  obtain ⟨hO, hpv⟩ := memcpy_intr_keepsOP _ _ _ _ _ _ hh
  have hpv' : prov (σ', s.2) = prov s := hpv
  obtain ⟨hK, hp, hP1, hP4, hH6⟩ := hI.2.1
  refine ⟨by rw [kb_ge8 9 (by omega)]; rw [kb_ge8 8 (by omega)] at hK; exact keysBelow_ownEq hO hK,
    hpv' ▸ hp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP1 (by omega); exact ⟨a1, i1, hl, hpv' ▸ hr⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP4 (by omega); exact ⟨a1, i1, hl, hpv' ▸ hr⟩
  · obtain ⟨a, i, ⟨hl6, hi0, hi1, ha0, haK, hal⟩, -, -⟩ := hH6 (by omega)
    exact ⟨a, i, ⟨hl6, hi0, hpv' ▸ hi1, ha0, haK, hal⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
/-- `%q7 = getelementptr inbounds i8, ptr %h6, i64 2`. -/
theorem ptr_step_9 : PtrStep 9 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨md, c, hd⟩ := h0_drop9 va
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hK, hp, hP1, hP4, hH6⟩ := hI.2.1
  obtain ⟨a, i, ⟨hl6, hi0, hi1, ha0, haK, hal⟩, -, -⟩ := hH6 (by omega)
  obtain ⟨a', ha', rfl⟩ := gep_h6_step (y := y) nQ7 Decimal.Nil.D2 md c 2 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (hc.trans hd) a i hl6 ha0 (by simp only [KB] at haK; omega) hS
  refine ⟨by rw [kb_ge8 10 (by omega)]; rw [kb_ge8 9 (by omega)] at hK; exact hK, hp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP1 (by omega); exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, hr⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP4 (by omega); exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, hr⟩
  · exact ⟨a, i, ⟨(lookup_wl_ne _ (by decide)).trans hl6, hi0, hi1, ha0, haK, hal⟩,
      fun _ => ⟨a', ha', lookup_wl_eq _⟩, fun h => absurd h (by omega)⟩
/-- `store i8 44, ptr %q7`. -/
theorem ptr_step_10 : PtrStep 10 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨hK, hp, hP1, hP4, hH6⟩ := hI.2.1
  obtain ⟨a, i, hF6, hq7, -⟩ := hH6 (by omega)
  obtain ⟨a7, ha7, hl7⟩ := hq7 (by omega)
  obtain ⟨hown, -⟩ := (hI.2.2.2.2.2 (by omega) a i hF6.1).2 (by omega)
  obtain ⟨mb, hm⟩ := hown 2 (by omega)
  obtain ⟨σ', hO, hpv, rfl⟩ := step_store_i8_prov (fun _ => rfl) hc hl7
    ⟨mb, by rwa [show a7.toInt + ((0 : Nat) : Int) = a.toInt + ((2 : Nat) : Int) by push_cast; omega]⟩ hS
  obtain ⟨hl6, hi0, hi1, ha0, haK, hal⟩ := hF6
  have hpv' : prov (σ', s.2) = prov s := hpv
  refine ⟨by rw [kb_ge8 11 (by omega)]; rw [kb_ge8 10 (by omega)] at hK; exact keysBelow_ownEq hO hK,
    hpv' ▸ hp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP1 (by omega); exact ⟨a1, i1, hl, hpv' ▸ hr⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP4 (by omega); exact ⟨a1, i1, hl, hpv' ▸ hr⟩
  · exact ⟨a, i, ⟨hl6, hi0, hpv' ▸ hi1, ha0, haK, hal⟩, fun _ => ⟨a7, ha7, hl7⟩, fun h => absurd h (by omega)⟩
/-- `%q8 = getelementptr inbounds i8, ptr %h6, i64 6`. -/
theorem ptr_step_11 : PtrStep 11 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨md, c, hd⟩ := h0_drop11 va
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hK, hp, hP1, hP4, hH6⟩ := hI.2.1
  obtain ⟨a, i, ⟨hl6, hi0, hi1, ha0, haK, hal⟩, hq7, -⟩ := hH6 (by omega)
  obtain ⟨a', ha', rfl⟩ := gep_h6_step (y := y) nQ8 Decimal.Nil.D6 md c 6 (by omega) (by omega)
    (by decide +kernel) (by decide +kernel) (hc.trans hd) a i hl6 ha0 (by simp only [KB] at haK; omega) hS
  refine ⟨by rw [kb_ge8 12 (by omega)]; rw [kb_ge8 11 (by omega)] at hK; exact hK, hp, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP1 (by omega); exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, hr⟩
  · obtain ⟨a1, i1, hl, hr⟩ := hP4 (by omega); exact ⟨a1, i1, (lookup_wl_ne _ (by decide)).trans hl, hr⟩
  · obtain ⟨a7, ha7, hl7⟩ := hq7 (by omega)
    exact ⟨a, i, ⟨(lookup_wl_ne _ (by decide)).trans hl6, hi0, hi1, ha0, haK, hal⟩,
      fun _ => ⟨a7, ha7, (lookup_wl_ne _ (by decide)).trans hl7⟩, fun _ => ⟨a', ha', lookup_wl_eq _⟩⟩
/-- `%v9 = load i8, ptr %q8`. -/
theorem ptr_step_12 : PtrStep 12 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, hmd⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -⟩, -, hq8⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨a8, ha8, hl8⟩ := hq8 (by omega)
  obtain ⟨hown, -⟩ := (hI.2.2.2.2.2 (by omega) a i hl).2 (by omega)
  obtain ⟨mb, hm⟩ := hown 6 (by omega)
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypMem912.step_load_i8 hc hmd hl8
    ⟨mb, by rwa [show a8.toInt + ((0 : Nat) : Int) = a.toInt + ((6 : Nat) : Int) by push_cast; omega]⟩ hS
  exact h0ptr_write (by omega) _ v (by decide) (by decide) (by decide) (by decide) (by decide) hI.2.1
/-- `call void @free(ptr %h6)`. -/
theorem ptr_step_13 : PtrStep 13 := by
  intro q F va st0 x y hc hI hS
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m14, c, hm14, hc⟩ := h0_drop13 hc
  obtain ⟨a, i, hF6, hq7, hq8⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨-, hLive⟩ := (hI.2.2.2.2.2 (by omega) a i hF6.1).2 (by omega)
  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hLive.1
  have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl hS
  cases hl with
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' => rw [hc] at hc'; cases hc'; cases hn'
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr _ =>
  rw [hc] at hc'; cases hc'
  obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr (FreeF4Examples.runsTo_intrCall F (IVoid 4) (DTYPE_Base DTYPE_Void) (string% "free")
    [((FreeF4Examples.ptrT, EXP_Ident (ID_Local nH6)), [])] m14 fr.va .Intr_free
    Equiv.Ops.heap_names_intrinsic.2.1 (.inr (.inr (.inr (.inr rfl)))) rfl hm14 s [DVALUE_Base (DVALUE_Pointer (a, some [i]))]
    (by simp [List.mapM, List.mapM.loop, atomVal, hF6.1]) _ _
    (FreeF4Examples.intr_free_run _ _ a (some [i]) fr.va s.1 (by have := hF6.2.2.2.1; omega) blk hblk))
  obtain ⟨hK, hp, hP1, hP4, -⟩ := hI.2.1
  refine ⟨?_, hp, fun h => hP1 (by omega), fun h => hP4 (by omega), fun _ => ⟨a, i, hF6, fun _ => hq7 (by omega), fun _ => hq8 (by omega)⟩⟩
  rw [kb_ge8 14 (by omega)]; rw [kb_ge8 13 (by omega)] at hK
  intro z b hb
  have e := FreeF4Examples.read_freeHeap s.1 a blk z
  change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.freeHeap s.1 a blk)) z = some b at hb
  rw [show Equiv.Ops.memV (Equiv.Ops.VState.freeHeap s.1 a blk) = _ from rfl, e] at hb
  split at hb
  · cases hb
  · exact hK z b hb
/-- The four quiet instructions after the `free` (`k = 14 … 17`). -/
theorem ptr_step_quiet (k : Nat) (h1 : 14 ≤ k) (h2 : k ≤ 17) : PtrStep k := by
  intro q F va st0 x y hc hI hS
  obtain ⟨id, op, md, c, hd, hF, n1, n4, n6, n7, n8⟩ := quietOk_spec (h0_quietOk k h1 h2)
  obtain ⟨fr, cs, s, log⟩ := x
  have hc' : fr.code = ((IId id, INSTR_Op op), md) :: c := hc.trans hd
  obtain ⟨s', log', rfl, hr, -⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc' rfl
    (FnF4AggI64RunHypPtrRun.retOrStuck_op F [] id op md fr.va s hF) hS
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypPtrRun.op_runsTo_inv hF hr
  exact h0ptr_write (by omega) id v n1 n4 n6 n7 n8 hI.2.1

-- The log, ownership and heap half.
open Vellvm.Semantics.Interfaces.Provenance (next_provenance) in
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.InterpretationStack in
set_option maxRecDepth 100000 in
theorem mem_step_0 : MemStep 0 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -⟩ := h0_code
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hs0, hl0⟩ := hI.1 rfl
  simp only at hs0 hl0
  subst s log
  simp only at hc
  rw [show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hc0, List.drop_zero] at hc
  have hAl := RunHypF3Reach.alloca_al v1i64 128 st0.1 (by decide +kernel)
  generalize haddr : next_key_with_alignment st0.1.state_memory_stack.Memory_stack_memory 128 = addr at hAl
  generalize haid : next_provenance st0.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes v1i64))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  have hrun : RunsTo F _ st0 () (withLocals (σ1, st0.2) (Maps.add nP1 pv (locals st0))) :=
    RunHypF3Reach.alloca_step F nP1 v1i64 [al Decimal.Nil.D8.D2.D1] m1 fr.va rfl st0 σ1 pv hAl
  obtain ⟨s', log', rfl, hr, hl⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc rfl (Or.inl ⟨_, RunHypF3Reach.RunsTo.vrun hrun⟩) h
  cases (RunHypF3Reach.RunsTo.det hr hrun).2
  have hlp : Maps.lookup nP1 (locals (withLocals (σ1, st0.2) (Maps.add nP1 pv (locals st0)))) = some pv :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl
  have hn1 : n = 1 := hn
  subst hn1
  rw [hlp] at hv; cases hv; cases hp
  have hsz : 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v1i64 = 8 := by decide +kernel
  have hal : declAlign v1i64 [al Decimal.Nil.D8.D2.D1] = 128 := by decide +kernel
  refine ⟨?_, ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · intro i e he
    simp only at he
    split at he
    · subst i; rw [← haid]; exact Equiv.Ops.next_provenance_toNat_gt _
    · cases he
  · intro _ a i hl
    simp only at hl ⊢
    rw [hlp] at hl
    simp [pv] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨by simp [hsz, hal], fun _ => ?_⟩
    intro j hj
    rw [← hσ1]
    exact RunHypF3Pairs.owned_alloc _ aid addr addr v1i64 0 8 (by simp) (by decide +kernel) j hj
/-- **The general frame lemma of `H0Mem`**: same log, the three pointer locals unchanged, the
ownership and heap kept (`OwnEq`), and no pointer local or ownership conjunct newly required. -/
theorem h0mem_frameG {st0 s s' : FusedS} {l : N → Option LogE} {k k' : Nat}
    (k1 : 1 ≤ k' → 1 ≤ k) (k5 : 5 ≤ k' → 5 ≤ k) (k8 : 8 ≤ k' → 8 ≤ k) (k13 : k' ≤ 13 → k ≤ 13)
    (h1 : Maps.lookup nP1 (locals s') = Maps.lookup nP1 (locals s))
    (h4 : Maps.lookup nP4 (locals s') = Maps.lookup nP4 (locals s))
    (h6 : Maps.lookup nH6 (locals s') = Maps.lookup nH6 (locals s))
    (hO : Equiv.Ops.OwnEq s.1 s'.1) (hM : H0Mem st0 k s l) : H0Mem st0 k' s' l := by
  obtain ⟨hf, hp1, hp4, hh6⟩ := hM
  refine ⟨hf, fun h a i hl => ?_, fun h a i hl => ?_, fun h a i hl => ?_⟩
  · rw [h1] at hl
    obtain ⟨hl', ho⟩ := hp1 (k1 h) a i hl
    exact ⟨hl', fun h j hj => FnF4AggI64RunHypMem912.ownEq_owned hO (ho (k13 h) j hj)⟩
  · rw [h4] at hl
    obtain ⟨hl', ho⟩ := hp4 (k5 h) a i hl
    exact ⟨hl', fun h j hj => FnF4AggI64RunHypMem912.ownEq_owned hO (ho (k13 h) j hj)⟩
  · rw [h6] at hl
    obtain ⟨hl', ho⟩ := hh6 (k8 h) a i hl
    exact ⟨hl', fun h => let ⟨ho, hL⟩ := ho (k13 h)
      ⟨fun j hj => FnF4AggI64RunHypMem912.ownEq_owned hO (ho j hj), FnF4AggI64RunHypMem912.ownEq_live hO hL⟩⟩

/-- `%v3 = mul i64 %a0, %a0`: only `%v3` is written. -/
theorem mem_step_3 : MemStep 3 := by
  intro q F va st0 x y hc hI hS _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  have hF : Equiv.Corr.opOkD4 false [] (OP_IBinop (ibinop.Mul false false) i64
      (EXP_Ident (ID_Local (Name (string% "a0")))) (EXP_Ident (ID_Local (Name (string% "a0"))))) = true := by
    decide +kernel
  obtain ⟨s', log', rfl, hr, hl⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc rfl
    (FnF4AggI64RunHypPtrRun.retOrStuck_op F [] _ _ _ fr.va s hF) hS
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypPtrRun.op_runsTo_inv hF hr
  have hl' : log' = log := hl
  subst hl'
  exact h0mem_frameG (k := 3) (s := s) (fun _ => by omega) (fun h => by omega) (fun h => by omega) (fun _ => by omega)
    (lookup_wl_ne v (by decide)) (lookup_wl_ne v (by decide)) (lookup_wl_ne v (by decide))
    (Equiv.Ops.OwnEq.refl _) hI.2.2
/-- **A `VStep4` at `store t v, ptr p`** to `(a, [aid])`, in `OwnEq` form: the step keeps the log
and the locals, and its memory is an `OwnEq` change of `s`'s (`KeepsOwn` of the `Store`). -/
theorem store_step_own {q : mcfg dtyp} {F : FTab} {fr : VFrm} {n : int_ast} {t : dtyp} {v p : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos} {w : dvalue} {a : Z} {aid : N}
    (hc : fr.code = ((IVoid n, INSTR_Store (t, v) (DTYPE_Base DTYPE_Pointer, p) anns), md) :: c)
    (hv : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some t) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some (DTYPE_Base DTYPE_Pointer)) p =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (h : VStep4 q F ⟨fr, cs, s, log⟩ y) :
    ∃ σ', Equiv.Ops.OwnEq s.1 σ' ∧ y = ⟨{ fr with code := c }, cs, (σ', s.2), log⟩ := by
  obtain ⟨s', log', rfl, hr, hlg⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc rfl
    (FnF4AggI64RunHypPtr0.store_rs F n t v p anns md fr.va s w _ hv ha) h
  obtain ⟨σ', hR, rfl⟩ := Equiv.Whole.RelF4.store_run_inv F n t _ v p anns md fr.va s s' w _ rfl hv ha hr
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store t (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) w)) := by
    simp only [handle_memoryM]; keeps_own
  have hlg' : log' = log := hlg
  subst hlg'
  exact ⟨σ', hk s.1 σ' () hR, rfl⟩

/-- `store <1 x i64> <i64 31>, ptr %p1, align 8`: the store keeps every owner and the log. -/
theorem mem_step_1 : MemStep 1 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨md, c, hd⟩ := h0_drop1
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  obtain ⟨a, i, hl, -⟩ := hI.2.1.2.2.1 (by decide)
  obtain ⟨w, hw⟩ : ∃ w, Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some _)
      (EXP_Vector [(i64, dec Decimal.Nil.D3.D1)]) = some w := ⟨_, rfl⟩
  obtain ⟨σ', hO, rfl⟩ := store_step_own hc hw hl h
  exact h0mem_frameG (k := 1) (s := s) (fun _ => by omega) (fun h => by omega) (fun h => by omega)
    (fun _ => by omega) rfl rfl rfl hO hI.2.2

/-- `%v2 = load <1 x i64>, ptr %p1, align 8`: the load keeps the memory and the log, and writes only
`%v2`. -/
theorem mem_step_2 : MemStep 2 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨md, c, hd, hmd⟩ := h0_drop2
  obtain ⟨fr, cs, s, log⟩ := x
  simp only [entryFrm, hd] at hc
  obtain ⟨a, i, hl, -⟩ := hI.2.1.2.2.1 (by decide)
  obtain ⟨s', log', rfl, hr, hlg⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc rfl
    (FnF4AggI64RunHypPtr0.load_rs F _ _ _ _ md fr.va s (DVALUE_Base (DVALUE_Pointer (a, some [i]))) hmd hl) h
  obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.load_run_inv F _ _ (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local nP1)) _ md fr.va s s' (DVALUE_Base (DVALUE_Pointer (a, some [i]))) hmd hl hr
  obtain ⟨rfl, -⟩ := Equiv.Whole.RelF4.load_keeps _ _ s.1 σ' v hR
  have hlg' : log' = log := hlg
  subst hlg'
  exact h0mem_frameG (k := 2) (s := s) (fun _ => by omega) (fun h => by omega) (fun h => by omega)
    (fun _ => by omega) (lookup_wl_ne v (by decide)) (lookup_wl_ne v (by decide))
    (lookup_wl_ne v (by decide)) (Equiv.Ops.OwnEq.refl _) hI.2.2
-- instructions 4 to 6, `%p4`'s alloca, store and load.
/-- The frame lemma of `H0Mem` below the `malloc` (`k, k' < 8`): same log, `%p1`/`%p4` unchanged,
ownership kept (`OwnEq`). -/
theorem h0mem_frame_lo {st0 s s' : FusedS} {l : N → Option LogE} {k k' : Nat}
    (hk : k ≤ 13) (hk' : k' < 8) (h1k : 1 ≤ k' → 1 ≤ k) (h5k : 5 ≤ k' → 5 ≤ k)
    (h1 : Maps.lookup nP1 (locals s') = Maps.lookup nP1 (locals s))
    (h4 : Maps.lookup nP4 (locals s') = Maps.lookup nP4 (locals s))
    (hO : Equiv.Ops.OwnEq s.1 s'.1) (hM : H0Mem st0 k s l) : H0Mem st0 k' s' l := by
  obtain ⟨hf, hp1, hp4, -⟩ := hM
  refine ⟨hf, fun hk1 a i hl => ?_, fun hk5 a i hl => ?_, fun h => absurd h (by omega)⟩
  · rw [h1] at hl
    obtain ⟨hl', ho⟩ := hp1 (h1k hk1) a i hl
    exact ⟨hl', fun _ => fun j hj => FnF4AggI64RunHypMem912.ownEq_owned hO (ho hk j hj)⟩
  · rw [h4] at hl
    obtain ⟨hl', ho⟩ := hp4 (h5k hk5) a i hl
    exact ⟨hl', fun _ => fun j hj => FnF4AggI64RunHypMem912.ownEq_owned hO (ho hk j hj)⟩

open Vellvm.Semantics.Interfaces.Provenance (next_provenance) in
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.InterpretationStack in
set_option maxRecDepth 100000 in
/-- `%p4 = alloca i8, align 16`: the new log entry and byte of `%p4`; `%p1`'s entry and bytes are
kept (its id is at most the old counter, its bytes below the new key). -/
theorem mem_step_4 : MemStep 4 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, m5, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  have hAl := RunHypF3Reach.alloca_al i8 16 s.1 (by decide +kernel)
  have hfresh := (Equiv.Ops.next_key_fresh s.1.state_memory_stack.Memory_stack_memory 16).2
  have hgt : (prov s).toNat < (next_provenance s.1.state_provenance).toNat :=
    Equiv.Ops.next_provenance_toNat_gt _
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 16 = addr at hAl hfresh
  generalize haid : next_provenance s.1.state_provenance = aid at hAl hgt
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i8))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  have hrun : RunsTo F _ s () (withLocals (σ1, s.2) (Maps.add nP4 pv (locals s))) :=
    RunHypF3Reach.alloca_step F nP4 i8 [al Decimal.Nil.D6.D1] m5 fr.va rfl s σ1 pv hAl
  obtain ⟨s', log', rfl, hr, hl⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc rfl (Or.inl ⟨_, RunHypF3Reach.RunsTo.vrun hrun⟩) h
  cases (RunHypF3Reach.RunsTo.det hr hrun).2
  have hlp : Maps.lookup nP4 (locals (withLocals (σ1, s.2) (Maps.add nP4 pv (locals s)))) = some pv :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hl1 : Maps.lookup nP1 (locals (withLocals (σ1, s.2) (Maps.add nP4 pv (locals s)))) =
      Maps.lookup nP1 (locals s) := by
    rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
  obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl
  have hn1 : n = 1 := hn
  subst hn1
  rw [hlp] at hv; cases hv; cases hp
  have hsz : 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i8 = 1 := by decide +kernel
  have hal : declAlign i8 [al Decimal.Nil.D6.D1] = 16 := by decide +kernel
  have hprov : (prov st0).toNat ≤ (prov s).toNat := hI.2.1.2.1
  obtain ⟨hf, hp1, -, -⟩ := hI.2.2
  refine ⟨?_, ?_, ?_, fun h => absurd h (by omega)⟩
  · intro i e he
    simp only at he
    split at he
    · subst i; omega
    · exact hf i e he
  · intro _ a i hl
    rw [hl1] at hl
    obtain ⟨a1, i1, hF1, -, hi1, -⟩ := hI.2.1.2.2.1 (by omega)
    have hi : i.toNat ≤ (prov s).toNat := by
      have e := hl; rw [hF1] at e; simp at e; rcases e with ⟨rfl, rfl⟩; exact hi1
    obtain ⟨hlog, hown⟩ := hp1 (by omega) a i hl
    refine ⟨?_, fun _ => ?_⟩
    · show (if i = aid then _ else _) = _
      rw [if_neg (by intro e; subst e; omega)]; exact hlog
    · intro j hj
      obtain ⟨mb, hm⟩ := hown (by omega) j hj
      have hlt := hfresh _ _ hm
      refine ⟨mb, ?_⟩
      show read_byte_raw_mem (Equiv.Ops.memV σ1) _ = _
      rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      exact hm
  · intro _ a i hl
    rw [hlp] at hl
    simp [pv] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨by simp [hsz, hal], fun _ => ?_⟩
    intro j hj
    rw [← hσ1]
    exact RunHypF3Pairs.owned_alloc _ aid addr addr i8 0 1 (by simp) (by decide +kernel) j hj

/-- `store i8 41, ptr %p4, align 1`: `%p4`'s byte is owned, the store keeps every owner. -/
theorem mem_step_5 : MemStep 5 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -⟩⟩ := hI.2.1.2.2.2.1 (by omega)
  have hown := (hI.2.2.2.2.1 (by omega) a i hl).2 (by omega)
  obtain ⟨σ', hO, rfl⟩ := FnF4AggI64RunHypMem912.step_store_i8 (fun _ => rfl) hc hl (hown 0 (by omega)) h
  exact h0mem_frame_lo (k := 5) (s := s) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
    rfl rfl hO hI.2.2

/-- `%v5 = load i8, ptr %p4, align 1`: `%p4`'s byte is owned, so the load returns and writes only
`%v5`; the memory is unchanged. -/
theorem mem_step_6 : MemStep 6 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, hc, hmd⟩ := FnF4AggI64RunHypMem456.h0_drop6 hc
  obtain ⟨a, i, ⟨hl, -⟩⟩ := hI.2.1.2.2.2.1 (by omega)
  have hown := (hI.2.2.2.2.1 (by omega) a i hl).2 (by omega)
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypMem912.step_load_i8 hc hmd hl (hown 0 (by omega)) h
  exact h0mem_frame_lo (k := 6) (s := s) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (Equiv.Ops.OwnEq.refl _) hI.2.2
-- instructions 7, 8 and 13, through the run lemmas of
-- `FnF4AggI64RunHypMem7813`.
set_option maxRecDepth 100000 in
/-- The `malloc`: the new log entry, ownership and liveness of the block. -/
theorem mem_step_7 : MemStep 7 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, hm8, -, -, -⟩ := h0_code
  simp only at hc
  rw [show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hc0] at hc
  simp only [List.drop] at hc
  have hl' := VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl h
  cases hl' with
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr hla =>
    rw [hc] at hc'; cases hc'
    obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr
      (FnF4AggI64RunHypMem7813.malloc8_step F m8 hm8 fr.va s)
    have hw6 : Maps.lookup nH6 (locals (FnF4AggI64RunHypMem7813.malloc8St s nH6)) =
        some (DVALUE_Base (DVALUE_Pointer (FnF4AggI64RunHypMem7813.nk8 s,
          some [FnF4AggI64RunHypMem7813.np8 s]))) :=
      Equiv.Sim.RMLaw.lookup_add_eq _ _ _
    have hM : isMallocExp (EXP_Ident (ID_Global (Name (string% "malloc"))) : exp dtyp) = true := by
      decide +kernel
    unfold logAfterLib at hla
    simp only [hM, ↓reduceIte] at hla
    obtain ⟨v, vb, w, base, aid, hev, hvb, hw, hp, rfl⟩ := hla
    rw [hw6] at hw; cases hw
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hv := RunHypF3Reach.EvalTo.det hev
      (fun r _ k => VRun_atom r _ _ k _ _ (FnF4AggI64RunHypPuts.atom_dec8 _))
    subst hv
    cases hvb
    have hsz : Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) = 8 := by
      decide +kernel
    rw [hsz]
    have hgt : (prov s).toNat < (FnF4AggI64RunHypMem7813.np8 s).toNat :=
      Equiv.Ops.next_provenance_toNat_gt _
    have hps : (prov st0).toNat ≤ (prov s).toNat := hI.2.1.2.1
    have hne : ∀ i : N, i.toNat ≤ (prov s).toNat → i ≠ FnF4AggI64RunHypMem7813.np8 s := by
      intro i hi he; subst he; omega
    obtain ⟨hf, hp1, hp4, -⟩ := hI.2.2
    have hown : ∀ {a : Z} {n : Nat} {i : N}, OwnN s a n i →
        OwnN (FnF4AggI64RunHypMem7813.malloc8St s nH6) a n i := fun ho j hj => by
      obtain ⟨mb, hm⟩ := ho j hj
      exact ⟨mb, FnF4AggI64RunHypMem7813.read_malloc8_old s nH6 _ _ hm⟩
    refine ⟨?_, fun _ a i hl => ?_, fun _ a i hl => ?_, fun _ a i hl => ?_⟩
    · intro i e he
      simp only at he
      split at he
      · rename_i hi; subst hi; omega
      · exact hf i e he
    · simp only at hl
      change Maps.lookup nP1 (Maps.add nH6 _ (locals s)) = _ at hl
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)] at hl
      obtain ⟨a', i', ⟨hl', -, hi', -⟩⟩ := hI.2.1.2.2.1 (by omega)
      rw [hl] at hl'; simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, List.cons.injEq, and_true] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      obtain ⟨hlog, ho⟩ := hp1 (by omega) a i hl
      exact ⟨by simp only [ite_eq_right_iff]; rw [if_neg (hne i hi')]; exact hlog, fun _ => hown (ho (by omega))⟩
    · simp only at hl
      change Maps.lookup nP4 (Maps.add nH6 _ (locals s)) = _ at hl
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)] at hl
      obtain ⟨a', i', ⟨hl', -, hi', -⟩⟩ := hI.2.1.2.2.2.1 (by omega)
      rw [hl] at hl'; simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, List.cons.injEq, and_true] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      obtain ⟨hlog, ho⟩ := hp4 (by omega) a i hl
      exact ⟨by simp only [ite_eq_right_iff]; rw [if_neg (hne i hi')]; exact hlog, fun _ => hown (ho (by omega))⟩
    · simp only at hl
      rw [hw6] at hl; simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨by simp, fun _ => ⟨fun j hj => ⟨_, FnF4AggI64RunHypMem7813.read_malloc8_new s nH6 j hj⟩,
        FnF4AggI64RunHypMem7813.live_malloc8 s nH6⟩⟩
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
    rw [hc] at hc'; cases hc'; cases hn'
set_option maxRecDepth 100000 in
/-- The `memcpy` keeps the ownership (`keepsOwn_memcpy`) and the heap. -/
theorem mem_step_8 : MemStep 8 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, hm9, -, -⟩ := h0_code
  simp only at hc
  rw [show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hc0] at hc
  simp only [List.drop] at hc
  have hl' := VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl h
  cases hl' with
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr hla =>
    rw [hc] at hc'; cases hc'
    obtain ⟨σ', hO, rfl⟩ := FnF4AggI64RunHypMem7813.cpy_run_inv F m9 hm9 fr.va s s' hr
    have hlog : log' = log := hla
    subst hlog
    obtain ⟨hf, hp1, hp4, hh6⟩ := hI.2.2
    have hown : ∀ {a : Z} {n : Nat} {i : N}, OwnN s a n i → OwnN (σ', s.2) a n i :=
      fun ho j hj => FnF4AggI64RunHypMem7813.ownEq_read hO (ho j hj)
    refine ⟨hf, fun _ a i hl => ?_, fun _ a i hl => ?_, fun _ a i hl => ?_⟩
    · obtain ⟨e, ho⟩ := hp1 (by omega) a i hl
      exact ⟨e, fun _ => hown (ho (by omega))⟩
    · obtain ⟨e, ho⟩ := hp4 (by omega) a i hl
      exact ⟨e, fun _ => hown (ho (by omega))⟩
    · obtain ⟨e, ho⟩ := hh6 (by omega) a i hl
      obtain ⟨ho, hL⟩ := ho (by omega)
      exact ⟨e, fun _ => ⟨hown ho, (FreeF4Lemmas.liveHeapStart_ownEq hO a i).2 hL⟩⟩
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
    rw [hc] at hc'; cases hc'; cases hn'
-- instructions 9 to 12, through the step lemmas of
-- `FnF4AggI64RunHypMem912`.
/-- Byte ownership survives an `OwnEq` change of state. -/
theorem ownN_ownEq {s s' : FusedS} (h : Equiv.Ops.OwnEq s.1 s'.1) {a : Z} {n : Nat} {i : N}
    (ho : OwnN s a n i) : OwnN s' a n i :=
  fun j hj => FnF4AggI64RunHypMem912.ownEq_owned h (ho j hj)

/-- **The frame lemma of `H0Mem`** between `k = 8` and `k = 13`: same log, the three pointer
locals unchanged, and the ownership and heap map kept (`OwnEq`). -/
theorem h0mem_frame {st0 s s' : FusedS} {l : N → Option LogE} {k k' : Nat}
    (hk : 8 ≤ k) (hk13 : k ≤ 13)
    (h1 : Maps.lookup nP1 (locals s') = Maps.lookup nP1 (locals s))
    (h4 : Maps.lookup nP4 (locals s') = Maps.lookup nP4 (locals s))
    (h6 : Maps.lookup nH6 (locals s') = Maps.lookup nH6 (locals s))
    (hO : Equiv.Ops.OwnEq s.1 s'.1) (hM : H0Mem st0 k s l) : H0Mem st0 k' s' l := by
  obtain ⟨hf, hp1, hp4, hh6⟩ := hM
  refine ⟨hf, fun _ a i hl => ?_, fun _ a i hl => ?_, fun _ a i hl => ?_⟩
  · rw [h1] at hl
    obtain ⟨hl', ho⟩ := hp1 (by omega) a i hl
    exact ⟨hl', fun _ => ownN_ownEq hO (ho hk13)⟩
  · rw [h4] at hl
    obtain ⟨hl', ho⟩ := hp4 (by omega) a i hl
    exact ⟨hl', fun _ => ownN_ownEq hO (ho hk13)⟩
  · rw [h6] at hl
    obtain ⟨hl', ho⟩ := hh6 hk a i hl
    obtain ⟨ho, hL⟩ := ho hk13
    exact ⟨hl', fun _ => ⟨ownN_ownEq hO ho, FnF4AggI64RunHypMem912.ownEq_live hO hL⟩⟩

/-- `%q7 = getelementptr inbounds i8, ptr %h6, i64 2`: only `%q7` is written. -/
theorem mem_step_9 : MemStep 9 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -, -, h0, hKB, -⟩, -⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypMem912.step_gep 2 hc (by decide +kernel) (by omega) (by decide +kernel)
    hl h0 (by simp only [KB] at hKB; omega) h
  exact h0mem_frame (k := 9) (s := s) (by omega) (by omega)
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (Equiv.Ops.OwnEq.refl _) hI.2.2

/-- `store i8 44, ptr %q7, align 1`: the byte at `a + 2` is `%h6`'s; the store keeps every owner. -/
theorem mem_step_10 : MemStep 10 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -⟩, hq7, -⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨a7, ha7, hl7⟩ := hq7 (by omega)
  obtain ⟨hown, -⟩ := (hI.2.2.2.2.2 (by omega) a i hl).2 (by omega)
  obtain ⟨mb, hm⟩ := hown 2 (by omega)
  obtain ⟨σ', hO, rfl⟩ := FnF4AggI64RunHypMem912.step_store_i8 (fun _ => rfl) hc hl7
    ⟨mb, by rwa [show a7.toInt + ((0 : Nat) : Int) = a.toInt + ((2 : Nat) : Int) by push_cast; omega]⟩ h
  exact h0mem_frame (k := 10) (s := s) (by omega) (by omega) rfl rfl rfl hO hI.2.2

/-- `%q8 = getelementptr inbounds i8, ptr %h6, i64 6`: only `%q8` is written. -/
theorem mem_step_11 : MemStep 11 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, -⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -, -, h0, hKB, -⟩, -⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypMem912.step_gep 6 hc (by decide +kernel) (by omega) (by decide +kernel)
    hl h0 (by simp only [KB] at hKB; omega) h
  exact h0mem_frame (k := 11) (s := s) (by omega) (by omega)
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (Equiv.Ops.OwnEq.refl _) hI.2.2

/-- `%v9 = load i8, ptr %q8, align 1`: the byte at `a + 6` is `%h6`'s, so the load returns and
writes only `%v9`; the memory is unchanged. -/
theorem mem_step_12 : MemStep 12 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, hmd⟩ := FnF4AggI64RunHypMem912.h0_drop hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -⟩, -, hq8⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨a8, ha8, hl8⟩ := hq8 (by omega)
  obtain ⟨hown, -⟩ := (hI.2.2.2.2.2 (by omega) a i hl).2 (by omega)
  obtain ⟨mb, hm⟩ := hown 6 (by omega)
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypMem912.step_load_i8 hc hmd hl8
    ⟨mb, by rwa [show a8.toInt + ((0 : Nat) : Int) = a.toInt + ((6 : Nat) : Int) by push_cast; omega]⟩ h
  exact h0mem_frame (k := 12) (s := s) (by omega) (by omega)
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)])
    (Equiv.Ops.OwnEq.refl _) hI.2.2
set_option maxRecDepth 100000 in
/-- The `free`: from `k = 14` only the log and freshness conjuncts remain. -/
theorem mem_step_13 : MemStep 13 := by
  intro q F va st0 x y hc hI h _
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, hm14, -⟩ := h0_code
  simp only at hc
  rw [show (entryFrm h0Df h0B0 va).code = h0B0.blk_code from rfl, hc0] at hc
  simp only [List.drop] at hc
  obtain ⟨a, i, ⟨hl, -, -, h0, -⟩, -⟩ := hI.2.1.2.2.2.2 (by omega)
  obtain ⟨-, hL⟩ := (hI.2.2.2.2.2 (by omega) a i hl).2 (by omega)
  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hL.1
  have hl' := VStep4.lib_of_intr (x := ⟨fr, cs, s, log⟩) hc rfl h
  cases hl' with
  | intr _ _ _ _ _ s' _ log' _ hc' _ hr hla =>
    rw [hc] at hc'; cases hc'
    obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr
      (FnF4AggI64RunHypMem7813.free_h6_step F m14 hm14 fr.va s a _ hl (by omega) blk hblk)
    have hlog : log' = log := hla
    subst hlog
    obtain ⟨hf, hp1, hp4, hh6⟩ := hI.2.2
    exact ⟨hf, fun _ a i hl => ⟨(hp1 (by omega) a i hl).1, fun h => absurd h (by omega)⟩,
      fun _ a i hl => ⟨(hp4 (by omega) a i hl).1, fun h => absurd h (by omega)⟩,
      fun _ a i hl => ⟨(hh6 (by omega) a i hl).1, fun h => absurd h (by omega)⟩⟩
  | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
    rw [hc] at hc'; cases hc'; cases hn'
/-- **The frame lemma of `H0Mem`** from `k = 14` on: same log, the three pointer locals unchanged
(the ownership conjuncts are vacuous after the `free`). -/
theorem h0mem_frame14 {st0 s s' : FusedS} {l : N → Option LogE} {k k' : Nat}
    (hk : 14 ≤ k) (hk' : 14 ≤ k')
    (h1 : Maps.lookup nP1 (locals s') = Maps.lookup nP1 (locals s))
    (h4 : Maps.lookup nP4 (locals s') = Maps.lookup nP4 (locals s))
    (h6 : Maps.lookup nH6 (locals s') = Maps.lookup nH6 (locals s))
    (hM : H0Mem st0 k s l) : H0Mem st0 k' s' l := by
  obtain ⟨hf, hp1, hp4, hh6⟩ := hM
  refine ⟨hf, fun _ a i hl => ?_, fun _ a i hl => ?_, fun _ a i hl => ?_⟩
  · rw [h1] at hl; exact ⟨(hp1 (by omega) a i hl).1, fun h => absurd h (by omega)⟩
  · rw [h4] at hl; exact ⟨(hp4 (by omega) a i hl).1, fun h => absurd h (by omega)⟩
  · rw [h6] at hl; exact ⟨(hh6 (by omega) a i hl).1, fun h => absurd h (by omega)⟩

/-- The quiet heads 14 to 17: a pure operation writing none of the pointer locals. -/
theorem mem_step_quiet (k : Nat) (h1 : 14 ≤ k) (h2 : k ≤ 17) : MemStep k := by
  intro q F va st0 x y hc hI hS _
  obtain ⟨id, op, md, c, hd, hF, n1, n4, n6, -, -⟩ := quietOk_spec (h0_quietOk k h1 h2)
  obtain ⟨fr, cs, s, log⟩ := x
  have hc' : fr.code = ((IId id, INSTR_Op op), md) :: c := hc.trans hd
  obtain ⟨s', log', rfl, hr, hl⟩ := FnF4AggI64RunHypStep.vstep4_inv_rs hc' rfl
    (FnF4AggI64RunHypPtrRun.retOrStuck_op F [] id op md fr.va s hF) hS
  obtain ⟨v, rfl⟩ := FnF4AggI64RunHypPtrRun.op_runsTo_inv hF hr
  have hl' : log' = log := hl
  subst hl'
  exact h0mem_frame14 (k := k) h1 (by omega) (lookup_wl_ne v (Ne.symm n1)) (lookup_wl_ne v (Ne.symm n4))
    (lookup_wl_ne v (Ne.symm n6)) hI.2.2

theorem inv_step (k : Nat) (hk : k < 18) : PtrStep k ∧ MemStep k := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ 14 ≤ k := by omega
  · exact ⟨ptr_step_0, mem_step_0⟩
  all_goals first
    | exact ⟨ptr_step_quiet k h (by omega), mem_step_quiet k h (by omega)⟩
    | exact ⟨ptr_step_1, mem_step_1⟩ | exact ⟨ptr_step_2, mem_step_2⟩ | exact ⟨ptr_step_3, mem_step_3⟩
    | exact ⟨ptr_step_4, mem_step_4⟩ | exact ⟨ptr_step_5, mem_step_5⟩ | exact ⟨ptr_step_6, mem_step_6⟩
    | exact ⟨ptr_step_7, mem_step_7⟩ | exact ⟨ptr_step_8, mem_step_8⟩ | exact ⟨ptr_step_9, mem_step_9⟩
    | exact ⟨ptr_step_10, mem_step_10⟩ | exact ⟨ptr_step_11, mem_step_11⟩
    | exact ⟨ptr_step_12, mem_step_12⟩ | exact ⟨ptr_step_13, mem_step_13⟩

/-- One `VStep4` keeps `H0IPos`: the code shape from `h0pos_step`, the state from `inv_step`. -/
theorem h0ipos_step {q : mcfg dtyp} {F : FTab} {va : Option _} {st0 : FusedS} {x y : VPos}
    (hx : H0IPos (entryFrm h0Df h0B0 va) st0 x) (h : VStep4 q F x y) :
    H0IPos (entryFrm h0Df h0B0 va) st0 y := by
  obtain ⟨hk, hva, ht, k, hk18, hc, hS⟩ := hx
  obtain ⟨hlt, h1, h2, h3, h4⟩ := h0_step_next hk hva ht hk18 hc h
  obtain ⟨hP, hM⟩ := inv_step k hlt
  have hP' := hP q F va st0 _ _ hc hS h
  exact ⟨h1, h2, h3, k + 1, hlt, h4, fun h => absurd h (by omega), hP',
    hM q F va st0 _ _ hc hS h hP'⟩

theorem h0ipos_steps {q : mcfg dtyp} {F : FTab} {va : Option _} {st0 : FusedS} {x y : VPos}
    (hx : H0IPos (entryFrm h0Df h0B0 va) st0 x) (h : VSteps4 q F x y) :
    H0IPos (entryFrm h0Df h0B0 va) st0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (h0ipos_step hx h1)

/-- **`@h0`'s entry**, with `st0`'s keys below `200` (`keysGenv_of_vpreC`; the entry's varargs alloca
is the empty struct's, which writes no byte, and its store writes none) and its provenance above
the call's entry state's (the varargs alloca takes a fresh id). -/
theorem h0_entry_keys {F : FTab} {fv : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (Equiv.Corr.lower i64P) F "h0" fv argsV7 s0 x0) (hV : VPreCall (Equiv.Corr.lower i64P) s0) :
    ∃ va σ2, x0 = ⟨entryFrm h0Df h0B0 (some va), [],
      callStV s0 σ2 [(Name (string% "a0"), (DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))))], fun _ => none⟩ ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) 200 ∧
      s0.1.state_provenance.toNat < σ2.state_provenance.toNat := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, hA, hS, rfl⟩ := hE
  cases h0_unique df hdf hn
  rw [h0_find] at hb; cases hb
  rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [h0_args]; rfl)] at hcomb
  cases hcomb
  refine ⟨va, σ2, ?_, ?_⟩
  · have h : (df_args h0Df).zip argsV7 = [(Name (string% "a0"), (DTYPE_Base (DTYPE_I 64), DVALUE_Base (DVALUE_I 64 (Integers.repr 64 7))))] := by rw [h0_args]; rfl
    exact congrArg (fun l => (⟨entryFrm h0Df h0B0 (some va), [], callStV s0 σ2 l, fun _ => none⟩ : VPos)) h
  have hK := (Equiv.Ops.MemInvInitF4.keysGenv_of_vpreC
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_i64 corrP_i64) (Equiv.Whole.BaFX.mcfg_ba_F4 i64P inF4_i64) hV).1
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower i64P) < 200 := by rw [lower_i64]; decide +kernel
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst ([] : List (dtyp × dvalue))))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst ([] : List (dtyp × dvalue))))
        (List.map Prod.snd ([] : List (dtyp × dvalue)))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hlen0 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes (DTYPE_Struct true (List.map Prod.fst ([] : List (dtyp × dvalue))))))).length = 0 := by
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel
  constructor
  · intro z b hz
    have h1 := hown z
    rw [hz] at h1
    obtain ⟨b1, hb1⟩ : ∃ b1, read_byte_raw_mem (Equiv.Ops.memV σ1) z = some b1 := by
      cases h : read_byte_raw_mem (Equiv.Ops.memV σ1) z <;> simp_all
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc, dite_eq_right (by rw [hlen0]; omega)] at hb1
    have := hK z b1 hb1
    omega
  · rw [← hva] at hS'
    have hd : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (DTYPE_Struct true (List.map Prod.fst ([] : List (dtyp × dvalue))))
        (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst ([] : List (dtyp × dvalue)))) (List.map Prod.snd ([] : List (dtyp × dvalue)))) none = .raise_ret [] := by
      simp [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, canonicalize_agg, agg_is_poison, dtyp_is_empty, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes] <;> rfl
    have hbs := hS'
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, hd] at hbs
    change Equiv.Ops.runMemE (write_bytes _ []) σ1 = _ at hbs
    rw [Equiv.Ops.runMemE_write_bytes σ1 _ _ [] (fun i hi => absurd hi (Nat.not_lt_zero _))] at hbs
    cases hbs
    show s0.1.state_provenance.toNat < σ1.state_provenance.toNat
    rw [← hσ1]
    exact Equiv.Ops.next_provenance_toNat_gt _

/-- Every `Reach4Call` position of `@h0(i64 7)` is an `H0IPos` from the entry state `st0`, whose
global environment is the call's entry's and whose provenance is above it. -/
theorem reach_ipos {F : FTab} {x : VPos} (h : Reach4Call i64P s64 "h0" argsV7 F x) :
    ∃ va st0 s0, VPreCall (Equiv.Corr.lower i64P) s0 ∧ H0IPos (entryFrm h0Df h0B0 (some va)) st0 x ∧
      x.st.2.2 = s0.2.2 ∧ (prov s0).toNat < (prov st0).toNat := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, ⟨hV, rfl⟩⟩ := h
  obtain ⟨va, σ2, rfl, hK, hP⟩ := h0_entry_keys hE hV
  exact ⟨va, _, s0, hV, h0ipos_steps ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, h0inv_entry hK⟩ hS,
    hS.genv_eq, hP⟩

end Equiv.Whole.FnF4AggI64RunHypInv
