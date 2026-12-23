import Equiv.Sim.LoadWildPairF6WDec

/-!
# A concrete leaf pair for `LeafRuns` / `WildDec` (rule 6)

These are the bytes of a stored wildcard pointer as in `g7_roundtrip.ll`
(`LdstReachedF6.g7_store_reached`: `%s`'s eight Vellvm bytes are
`BYTE_Pointer (A, none) i`, and LLVM2Lean's are the address bits of `A`). Each lemma holds for
every address `A`.

* **Instance** (`leafRuns_wild`, `wildDec_wild`): Vellvm's run of `(A, none)` against
  LLVM2Lean's address bytes of `A` satisfies `LeafRuns` at `ptr`'s one leaf. Both sides decode,
  to `(A, none)` and to a `.noprov`, and the two meet `WildPairV`. So `LeafRuns` is not vacuous.
* **Mutation** (`not_leafRuns_aid`, `not_wildPairV_aid`): put an allocation id on Vellvm's pointer,
  `(A, some [aid])`, and keep the same LLVM2Lean bytes. Then `LeafRuns` fails, and the decoded pair
  fails `WildPairV` (`WildPair`'s ← direction).
-/

open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
set_option autoImplicit false

namespace Equiv.Sim.LoadWildPairF6W
open LLVM2Lean.IR

/-- Vellvm's eight bytes of a stored pointer `pp`, in order. -/
def ptrRunV (pp : Equiv.Bridge.VPtr) : List memory_byte :=
  (List.range 8).map fun i => .BYTE_Pointer pp (N.ofNat i)

/-- LLVM2Lean's eight bytes of the address `A`, without provenance (what `LockF6 … true` puts
under a wildcard pointer's bytes). -/
def addrBytesL (A : Z) : List Byte := Bytes.ofRaw 8 (BitVec.ofInt 64 A.toInt).toNat 0

theorem ptrRunV_length (pp : Equiv.Bridge.VPtr) : (ptrRunV pp).length = 8 := by simp [ptrRunV]

theorem addrBytesL_length (A : Z) : (addrBytesL A).length = 8 := by simp [addrBytesL]

theorem ptrRunV_get (pp : Equiv.Bridge.VPtr) (k : Nat) (hk : k < 8) :
    (ptrRunV pp)[0 + k]? = some (.BYTE_Pointer pp (N.ofNat k)) := by
  simp [ptrRunV, hk]

/-- **Instance**: the wildcard run against the address bytes satisfies `LeafRuns` at `ptr`. -/
theorem leafRuns_wild (A : Z) :
    LeafRuns (ptrRunV (A, none)) (addrBytesL A) (Ty.leaves (.ptr 0) 0) := by
  intro ol hol as has
  simp only [Ty.leaves, List.mem_singleton] at hol
  subst hol
  simp only [Ty.ptr.injEq] at has
  refine ⟨has.symm, (A, none), fun k hk => ptrRunV_get _ k hk, Or.inr ⟨rfl, ?_⟩⟩
  simp [List.take_of_length_le (Nat.le_of_eq (addrBytesL_length A))]
  rfl

/-- **Instance**: on these bytes Vellvm decodes `(A, none)`, and the pair meets `WildPairV`. -/
theorem wildDec_wild (r : Byte → Byte) (A : Z) :
    memory_bytes_to_dvalue (ptrRunV (A, none)) (.DTYPE_Base .DTYPE_Pointer) =
      raise_ret (.DVALUE_Base (.DVALUE_Pointer (A, none))) ∧
    WildPairV (.DVALUE_Base (.DVALUE_Pointer (A, none)))
      (decode (.ptr 0) (resolveMask r (Ty.intMask (.ptr 0)) (addrBytesL A))) := by
  have hd := ptr_run_decodeW (p := (A, none)) (ptrRunV (A, none)) (ptrRunV_length _) (fun k hk => by
    have := ptrRunV_get (A, none) k (by rw [ptrRunV_length] at hk; exact hk)
    rw [Nat.zero_add, List.getElem?_eq_getElem hk, Option.some.injEq] at this
    exact this)
  exact ⟨hd, wildDec_ptr r _ _ _ (ptrRunV_length _) (addrBytesL_length A) (leafRuns_wild A) hd⟩

/-- **Mutation**: with an allocation id on Vellvm's pointer, the same LLVM2Lean bytes break
`LeafRuns`. Address bits are not a pointer's fragments. -/
theorem not_leafRuns_aid (A : Z) (aid : N) :
    ¬ LeafRuns (ptrRunV (A, some [aid])) (addrBytesL A) (Ty.leaves (.ptr 0) 0) := by
  intro h
  obtain ⟨-, pp, hrun, hw⟩ := h (0, .ptr 0) (by simp [Ty.leaves]) 0 rfl
  have h0 := hrun 0 (by decide)
  rw [ptrRunV_get _ 0 (by decide), Option.some.injEq] at h0
  cases h0
  rcases hw with ⟨-, q, hq⟩ | ⟨hn, -⟩
  · have := congrArg List.head? hq
    simp [addrBytesL, Bytes.ofRaw, Ptr.frags] at this
    rw [show (List.finRange 8).head? = some 0 from rfl] at this
    simp at this
  · simp at hn

/-- **Mutation**: the decoded pair, Vellvm's `(A, some [aid])` against LLVM2Lean's decoding of
the address bytes (a `.noprov`), fails `WildPairV`. -/
theorem not_wildPairV_aid (r : Byte → Byte) (A : Z) (aid : N) :
    ¬ WildPairV (.DVALUE_Base (.DVALUE_Pointer (A, some [aid])))
      (decode (.ptr 0) (resolveMask r (Ty.intMask (.ptr 0)) (addrBytesL A))) := by
  rw [show Ty.intMask (.ptr 0) = List.replicate 8 false from rfl,
    resolveMask_false r 8 _]
  show ¬ WildPair (A, some [aid]) (PPtr.decode (addrBytesL A) 0)
  rw [addrBytesL, PPtr.decode_of_raw (Bytes.raw_ofRaw_of_lt
    (by have := (BitVec.ofInt 64 A.toInt).isLt; omega) (by decide))]
  simp [WildPair]

end Equiv.Sim.LoadWildPairF6W
