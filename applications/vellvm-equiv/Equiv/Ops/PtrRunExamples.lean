import Equiv.Ops.PtrRun
import Equiv.Ops.MemLoadExamples

/-!
# `PtrFragCanon` on a real pair of states

`ptrFragCanon?` decides `PtrFragCanon` by listing the pairs `(p, q)` of a Vellvm pointer byte and the
LLVM2Lean fragment at the same place (`fragPairs`, over Vellvm's bytes `IM.elements`), then checking
that one `q` never meets two `p`s. `ptrFragCanon?_sound` is its soundness.

The instance is `MemLoadExamples`' `store ptr p, q` (`ptrV`, `ptrL 0 0`, `μP`): the invariant holds
there (`ptr_canon`, `decide +kernel`), and `PtrFragCanon.ptrRun` turns it into the `PtrRun` that
`load_agree_ptr` takes (`ptr_run'`), which `ptr_run` had checked byte by byte.
-/

namespace Equiv.Ops.PtrRunExamples

open Equiv.Bridge Equiv.Ops Equiv.Ops.LoadExamples Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The pair `(p, q)` of a Vellvm byte at `x` and LLVM2Lean's byte at the same place, when they are
a pointer byte of `p` (owned by an allocation whose block is alive) and a fragment of `q`. -/
def fragPair (μ : MemMap) (m : Mem) (x : Z) (mb : memory_byte)
    (o : Option N) : Option (VPtr × LLVM2Lean.IR.Ptr) :=
  match mb, o with
  | .BYTE_Pointer p _, some aid =>
    match μ.ι.blockOf aid with
    | some (b, base) =>
      match m.meta? b with
      | some k =>
        if k.live = .alive then
          match m.byteAt b (x.toInt - base.toInt).toNat with
          | .frag q _ _ => some (p, q)
          | _ => none
        else none
      | none => none
    | none => none
  | _, _ => none

def fragPairs (μ : MemMap) (s : VState) (m : Mem) : List (VPtr × LLVM2Lean.IR.Ptr) :=
  (Vellvm.Utils.IntMaps.IM.elements (memV s)).filterMap fun e => fragPair μ m e.1 e.2.1 e.2.2

/-- The checker of `PtrFragCanon`. -/
def ptrFragCanon? (μ : MemMap) (s : VState) (m : Mem) : Bool :=
  (fragPairs μ s m).all fun a => (fragPairs μ s m).all fun c => !decide (a.2 = c.2) || decide (a.1 = c.1)

theorem fragAt_mem {μ : MemMap} {s : VState} {m : Mem} {x p q} (h : FragAt μ s m x p q) :
    (p, q) ∈ fragPairs μ s m := by
  obtain ⟨i, aid, b, base, k, j, as, hr, hb, hk, hal, hby⟩ := h
  have hm : (x, (Vellvm.Semantics.DynamicValues.BYTE_Pointer p i, some aid)) ∈
      Vellvm.Utils.IntMaps.IM.elements (memV s) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  refine List.mem_filterMap.mpr ⟨_, hm, ?_⟩
  simp only [fragPair, hb, hk, hal, ↓reduceIte, hby]

/-- **Soundness of `ptrFragCanon?`.** -/
theorem ptrFragCanon?_sound {μ : MemMap} {s : VState} {m : Mem} (h : ptrFragCanon? μ s m = true) :
    PtrFragCanon μ s m := by
  intro x1 x2 p1 p2 q h1 h2
  have := List.all_eq_true.1 (List.all_eq_true.1 h _ (fragAt_mem h1)) _ (fragAt_mem h2)
  simpa using this

/-- **The instance**: after `store ptr p, q`, the fragments of LLVM2Lean's `p` are paired with
Vellvm's `p` only. -/
theorem ptr_canon : PtrFragCanon μP (final ptrV) (ptrL 0 0) := ptrFragCanon?_sound (by decide +kernel)

/-- It is not vacuous: the eight fragments of `q`'s slot are listed. -/
example : (fragPairs μP (final ptrV) (ptrL 0 0)).length = 8 := by decide +kernel

/-- `PtrRun` for `load_agree_ptr`, from the invariant (`ptr_run` checks it byte by byte). -/
theorem ptr_run' : ∃ p, PtrRun (memV (final ptrV)) (Z.ofInt ((Z.ofInt 8).toInt + (0 : Nat))) p := by
  have h2 : ((ptrL 0 0).meta? 2).map (fun k => decide (k.live = .alive) && decide (0 + 8 ≤ k.size)) =
      some true := by decide +kernel
  obtain ⟨k, hk, hkp⟩ : ∃ k, (ptrL 0 0).meta? 2 = some k ∧
      (decide (k.live = .alive) && decide (0 + 8 ≤ k.size)) = true := by
    revert h2; cases (ptrL 0 0).meta? 2 <;> simp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkp
  obtain ⟨q, hq⟩ : ∃ q : LLVM2Lean.IR.Ptr, (ptrL 0 0).readBytes 2 0 8 = q.frags 0 :=
    ⟨⟨1, 0, []⟩, by decide +kernel⟩
  exact PtrFragCanon.ptrRun ptr_rel0 ptr_canon (aid := N.ofNat 2) (b := 2) (base := Z.ofInt 8)
    (by decide +kernel) hk hkp.1 hq hkp.2 (by decide +kernel)

/-! ## A negative instance (rule 6): the invariant discriminates

`PtrRel` is not injective: Vellvm's `(4, none)` and `(4, some [1])` are two
different pointers. `ptrV2` is `final ptrV` with Vellvm's byte at `9` (fragment 1 of the stored
pointer) replaced by fragment 1 of `(4, none)`. LLVM2Lean's byte there is still a fragment of the
same `q`, so one `q` meets two `p`s and `PtrFragCanon` fails, directly from its definition. -/

/-- The converse of `fragAt_mem`: a listed pair is a `FragAt`. -/
theorem fragAt_of_mem {μ : MemMap} {s : VState} {m : Mem} {p q}
    (h : (p, q) ∈ fragPairs μ s m) : ∃ x, FragAt μ s m x p q := by
  obtain ⟨⟨x, mb, o⟩, hm, hf⟩ := List.mem_filterMap.mp h
  have hr : read_byte_raw_mem (memV s) x = some (mb, o) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV s) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp hm
  refine ⟨x, ?_⟩
  simp only [fragPair] at hf
  split at hf <;> try cases hf
  split at hf <;> try cases hf
  split at hf <;> try cases hf
  split at hf <;> try cases hf
  split at hf <;> try cases hf
  exact ⟨_, _, _, _, _, _, _, hr, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- **Completeness of `ptrFragCanon?`**: when it answers `false`, the invariant fails. With
`ptrFragCanon?_sound`, the checker decides `PtrFragCanon` exactly. -/
theorem not_ptrFragCanon_of_check {μ : MemMap} {s : VState} {m : Mem}
    (h : ptrFragCanon? μ s m = false) : ¬ PtrFragCanon μ s m := by
  intro hc
  have : ptrFragCanon? μ s m = true := by
    refine List.all_eq_true.2 fun a ha => List.all_eq_true.2 fun c hc' => ?_
    obtain ⟨x1, h1⟩ := fragAt_of_mem (p := a.1) (q := a.2) ha
    obtain ⟨x2, h2⟩ := fragAt_of_mem (p := c.1) (q := c.2) hc'
    by_cases hq : a.2 = c.2
    · rw [← hq] at h2; simp [hc _ _ _ _ _ h1 h2]
    · simp [hq]
  rw [this] at h; cases h

/-- `final ptrV` with fragment 1 of `(4, none)` at `9`, still owned by allocation 2. -/
def ptrV2 : VState :=
  VState.setMem (final ptrV) (set_byte_raw_mem (memV (final ptrV)) (Z.ofInt 9)
    (.BYTE_Pointer (Z.ofInt 4, none) (N.ofNat 1), some (N.ofNat 2)))

/-- **The invariant fails** on `ptrV2`: `q` is paired with `(4, some [1])` (at `8`) and with
`(4, none)` (at `9`). The rule-6 mutation of `ptr_canon`. -/
theorem ptr_not_canon : ¬ PtrFragCanon μP ptrV2 (ptrL 0 0) :=
  not_ptrFragCanon_of_check (by decide +kernel)

/-- The two pointers that meet `q`'s fragments: the stored `(4, some [1])` and the forged
`(4, none)`. -/
example : ((fragPairs μP ptrV2 (ptrL 0 0)).map Prod.fst).eraseDups.length = 2 := by decide +kernel

end Equiv.Ops.PtrRunExamples
