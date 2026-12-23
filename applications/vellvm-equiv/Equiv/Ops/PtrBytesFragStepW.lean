import Equiv.Ops.PtrBytesFragStep

/-!
# `PtrBytesFrag … true` kept by a write and by a store

The `wild := true` twins of `PtrBytesFragStep`'s write lemmas. At
`wild := true` a Vellvm pointer byte with a provenance faces an LLVM2Lean fragment, and a wildcard
one `BYTE_Pointer (a, none) i` faces the data byte `.bits (addrByte a i) 0`
(`PtrFragCanonRange.PtrBytesFrag`'s `true` arm). A write keeps it when the bytes written face each
other the same way, per byte (`FragFacingW`):

* `FragFacingW`: `FragFacing`'s per-byte condition split on the pointer's provenance, as
  `PtrBytesFrag … true` is.
* `PtrBytesFrag.write_coreW` / `PtrBytesFrag.writeW`: `write_core` / `write` at `true`. Outside the
  written range the proof is `write_core`'s: a byte facing the written block is `aid`'s, inside the
  range by `MemRel.bytesV'`.
* `PtrBytesFrag.storeW`: `PtrBytesFrag.store` at `true`, with `FragFacingW` on the two
  serialisations (Vellvm's `dvalue_to_memory_bytes dt v none`, LLVM2Lean's `encode t w`).
* `FragFacing.toW`: at a write whose Vellvm pointer bytes all have a provenance, `FragFacing` is
  `FragFacingW`.

The serialisation lemma that gives `FragFacingW` for a stored value is in `SerFragFacingW`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Pointer bytes face what `PtrBytesFrag … true` asks**: at each index, a Vellvm pointer byte
`BYTE_Pointer p j` of `vbs` with a provenance faces an LLVM2Lean fragment of `lbs`, and one with the
wildcard provenance faces the data byte `.bits (addrByte p.1 j) 0`. -/
def FragFacingW (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) : Prop :=
  ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length) p j, vbs[i] = .BYTE_Pointer p j →
    (p.2 ≠ none → ∃ q j' as, lbs[i] = .frag q j' as) ∧
    (p.2 = none → lbs[i] = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) j.toNat) 0)

/-- `FragFacing` is `FragFacingW` when every Vellvm pointer byte written has a provenance. -/
theorem FragFacing.toW {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte}
    (h : FragFacing vbs lbs) (hp : ∀ x ∈ vbs, ∀ p j, x = .BYTE_Pointer p j → p.2 ≠ none) :
    FragFacingW vbs lbs :=
  fun i h1 h2 p j he =>
    ⟨fun _ => h i h1 h2 p j he, fun hn => absurd hn (hp _ (List.getElem_mem h1) p j he)⟩

/-- `FragFacingW` gives `FragFacing` (its provenance half) when no pointer byte written is
wildcard. -/
theorem FragFacingW.toFragFacing {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte}
    (h : FragFacingW vbs lbs) (hp : ∀ x ∈ vbs, ∀ p j, x = .BYTE_Pointer p j → p.2 ≠ none) :
    FragFacing vbs lbs :=
  fun i h1 h2 p j he => (h i h1 h2 p j he).1 (hp _ (List.getElem_mem h1) p j he)

/-! ## Write -/

/-- **A write of bytes keeps `PtrBytesFrag … true`**, in `setRange` form (`write_core` at
`true`): Vellvm's `vbs` over `aid`'s addresses from `addr`, LLVM2Lean's `lbs` at the same offset of
`aid`'s block, pointer bytes facing as `FragFacingW` says. -/
theorem PtrBytesFrag.write_coreW {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hfr : FragFacingW vbs lbs) :
    PtrBytesFrag μ (VState.setMem s (setRange (memV s) aid addr.toInt vbs))
      (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) true := by
  intro x p i aid' b base' k hr hb hk hal
  change read_byte_raw_mem (setRange (memV s) aid addr.toInt vbs) x = _ at hr
  rw [find_setRange] at hr
  rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
  split at hr
  · rename_i hin
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨hv, he⟩ := hr
    cases he
    rw [hι] at hb; cases hb
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, by omega, by omega⟩)]
    obtain ⟨hf1, hf2⟩ := hfr _ _ (by omega) p i hv
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨q, j', as, hq⟩ := hf1 hn
      refine ⟨q, j', as, ?_⟩
      rw [← hq]
      congr 1
      omega
    · rw [← hf2 hn]
      congr 1
      omega
  · rename_i hno
    split
    · rename_i hin'
      obtain ⟨hbe, h1, h2⟩ := hin'
      obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
      cases e1
      rw [hb] at e2; cases e2
      have hb' : μ.ι.blockOf aid = some (b, base) := by rw [hι, hbe]
      have := hmem.inj.2 _ _ _ _ _ hb hb'
      subst this
      rw [hι] at hb; cases hb
      exact absurd ⟨by omega, by omega⟩ hno
    · exact h x p i aid' b base' k hr hb hk hal

/-- **A successful `write_bytes` keeps `PtrBytesFrag … true`** (`write_coreW` through
`runMemE_write_bytes`; a write over an address not owned by `aid` is UB). -/
theorem PtrBytesFrag.writeW {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hfr : FragFacingW vbs lbs) {u : Unit}
    (hw : runMemE (write_bytes (addr, some [aid]) vbs) s = .raise_ret (s', u)) :
    PtrBytesFrag μ s' (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) true := by
  by_cases hall : ∀ i < vbs.length, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s addr aid vbs hall] at hw
    cases hw
    exact h.write_coreW hmem addr aid db base hι h0 vbs lbs hlen hfr
  · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s addr aid vbs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

/-! ## Store -/

section Store
open Vellvm.Semantics.LLVMEvents (Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open LLVM2Lean.IR (Ty Val Byte encode)

/-- **`store` keeps `PtrBytesFrag … true`** (`PtrBytesFrag.store` at `true`), under `store_agree`'s
hypotheses and `FragFacingW` on the bytes the two sides write. -/
theorem PtrBytesFrag.storeW (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m true)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfr : ∀ vbs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs →
      FragFacingW vbs (encode t w))
    {s' : VState} {u : Unit} {al : Nat} {m' : Mem}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s = .raise_ret (s', u))
    (hL : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m') :
    PtrBytesFrag μ s' m' true := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have hdv : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have e1 : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s =
      runMemE (write_bytes (addr, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift]
    rw [hdv]
    rfl
  rw [e1] at hr
  obtain ⟨q, k, hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hL
  cases hq
  have ho := blockPtr_off_toNat b addr base hoff.1 hoff.2
  rw [ho]
  exact h.writeW hmem addr aid b base hι (by omega) vbs (encode t w) hbr.length (hfr vbs hdv) hr

end Store

end Equiv.Ops
