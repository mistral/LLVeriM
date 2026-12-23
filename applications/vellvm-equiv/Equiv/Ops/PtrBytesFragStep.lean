import Equiv.Ops.PtrFragCanonRange
import Equiv.Ops.PtrFragCanonPres

/-!
# `PtrBytesFrag` kept by a write and by a copy

`PtrBytesFrag μ s m` (`Ops/PtrFragCanonRange.lean`): every Vellvm pointer byte owned by a mapped
allocation whose LLVM2Lean block is alive faces an LLVM2Lean fragment (`.frag`) at the same place.
This file proves that the two memory events that write pointer bytes keep it. They are stated per
write, over the bare `runMemE`/`Mem` operations, so that both `MemF6`-level callers
(`InstrF6Store.MemF6.write`/`MemF6.store`, `MemIntrF6Copy.MemF6.copy`) can use them.

* `PtrBytesFrag.write_core` / `PtrBytesFrag.write`: Vellvm writes `vbs` over addresses of `aid`
  (`write_bytes`, i.e. `setRange`), LLVM2Lean writes `lbs` at the same offset of `aid`'s block, and
  every Vellvm pointer byte written faces a fragment written (`hfr`, `FragFacing`). A byte outside
  the written range keeps its old fragment: if it is owned by a mapped allocation and faces the
  written block, injectivity of `μ.ι` makes the owner `aid`, and `MemRel.bytesV'` puts its offset
  inside the range.
* `PtrBytesFrag.store`: the `Store`/`Mem.store` pair of `Ops.store_agree`, with `FragFacing` on the
  two serialisations (Vellvm's `dvalue_to_memory_bytes dt v none`, LLVM2Lean's `encode t w`).
  `fragFacing_ptr` discharges it for a scalar `store ptr` of a `.val` pointer.
* `PtrBytesFrag.copy_core`, `.memcpy`, `.memmove`: `PtrFragCanon.copy_core`'s shape. A copied
  Vellvm pointer byte is the old byte of the source allocation `said`, so `PtrBytesFrag` at the
  source gives a fragment there when the source block is alive, and LLVM2Lean's `bytesOf` copies it.
  When the source block is `dead`, LLVM2Lean copies poison (`Mem.bytesOf`), so the copy needs the
  source block not to be dead (`hsd`; `freed` is excluded by `memcpy_okL`). The source block is
  alive at every reached copy (`MemF6`'s `LiveAgree` with the owned source bytes); `hsd` names it.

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

/-- **Pointer bytes face fragments**: at each index, a Vellvm pointer byte of `vbs` faces an
LLVM2Lean fragment of `lbs`. -/
def FragFacing (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) : Prop :=
  ∀ i (h1 : i < vbs.length) (h2 : i < lbs.length) p j, vbs[i] = .BYTE_Pointer p j →
    ∃ q j' as, lbs[i] = .frag q j' as

/-! ## Write -/

/-- **A write of bytes keeps `PtrBytesFrag`**, in `setRange` form: Vellvm's `vbs` over `aid`'s
addresses from `addr`, LLVM2Lean's `lbs` at the same offset of `aid`'s block, pointer bytes facing
fragments (`hfr`). -/
theorem PtrBytesFrag.write_core {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hfr : FragFacing vbs lbs) :
    PtrBytesFrag μ (VState.setMem s (setRange (memV s) aid addr.toInt vbs))
      (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) := by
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
    obtain ⟨q, j', as, hq⟩ := hfr _ _ (by omega) p i hv
    refine ⟨q, j', as, ?_⟩
    rw [← hq]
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

/-- **A successful `write_bytes` keeps `PtrBytesFrag`** (`write_core` through
`runMemE_write_bytes`; a write over an address not owned by `aid` is UB). -/
theorem PtrBytesFrag.write {μ : MemMap} {s s' : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs : List LLVM2Lean.IR.Byte) (hlen : vbs.length = lbs.length)
    (hfr : FragFacing vbs lbs) {u : Unit}
    (hw : runMemE (write_bytes (addr, some [aid]) vbs) s = .raise_ret (s', u)) :
    PtrBytesFrag μ s' (m.writeBytes db (addr.toInt - base.toInt).toNat lbs) := by
  by_cases hall : ∀ i < vbs.length, OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s addr aid vbs hall] at hw
    cases hw
    exact h.write_core hmem addr aid db base hι h0 vbs lbs hlen hfr
  · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s addr aid vbs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

/-! ## Store -/

/-- `FragFacing` when every LLVM2Lean byte written is a fragment. -/
theorem fragFacing_of_allFrag {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte}
    (h : ∀ b ∈ lbs, ∃ q j as, b = .frag q j as) : FragFacing vbs lbs :=
  fun _ _ h2 _ _ _ => h _ (List.getElem_mem h2)

/-- `FragFacing` from `BytesRel` when every Vellvm pointer byte written has an allocation's
provenance (`some [aid]`): `PtrRel`'s only arm with such a provenance is `alloc`, a `.val` pointer,
so `ByteRel` relates the byte to a fragment, not to `.bits` (`ByteRel.noprov` needs provenance
`none` or `some []`). -/
theorem fragFacing_of_bytesRel {ι : PtrMap} {vbs : List memory_byte} {lbs : List LLVM2Lean.IR.Byte}
    (h : BytesRel ι vbs lbs)
    (hp : ∀ x ∈ vbs, ∀ p j, x = .BYTE_Pointer p j → ∃ aid, p.2 = some [aid]) : FragFacing vbs lbs := by
  intro i h1 h2 p j he
  have hr := h.get i h1 h2
  rw [he] at hr
  obtain ⟨aid, hpa⟩ := hp _ (List.getElem_mem h1) p j he
  generalize lbs[i] = lb at hr ⊢
  cases hr with
  | frag p q _ _ _ => exact ⟨q, _, _, rfl⟩
  | noprov p a res sole i hi hpq =>
    cases hpq with
    | noprovNil => injection hpa with hpa; exact absurd hpa (List.cons_ne_nil _ _).symm
    | noprovWild => cases hpa

section Store
open Vellvm.Semantics.LLVMEvents (Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open LLVM2Lean.IR (Ty Val Byte encode)

/-- **`store` keeps `PtrBytesFrag`**, under `store_agree`'s hypotheses and `FragFacing` on the bytes
that the two sides write: Vellvm's `dvalue_to_memory_bytes dt v none`, LLVM2Lean's `encode t w`
(`PtrFragCanon.store`'s shape). -/
theorem PtrBytesFrag.store (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfr : ∀ vbs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret vbs →
      FragFacing vbs (encode t w))
    {s' : VState} {u : Unit} {al : Nat} {m' : Mem}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s = .raise_ret (s', u))
    (hL : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m') :
    PtrBytesFrag μ s' m' := by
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
  exact h.write hmem addr aid b base hι (by omega) vbs (encode t w) hbr.length (hfr vbs hdv) hr

/-- **A scalar `store ptr` of a `.val` pointer keeps `PtrBytesFrag`**: LLVM2Lean writes the eight
fragments of `q` (`Ptr.frags_eq`), so every written byte is a fragment. -/
theorem PtrBytesFrag.store_ptr (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (p : VPtr) (q : LLVM2Lean.IR.Ptr) (hpq : PtrRel μ.ι p (.val q))
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    {s' : VState} {u : Unit} {al : Nat} {m' : Mem}
    (hr : runMemE (handle_memoryM (Store (.DTYPE_Base .DTYPE_Pointer) (vptr (addr, some [aid]))
      (.DVALUE_Base (.DVALUE_Pointer p)))) s = .raise_ret (s', u))
    (hL : Mem.store m (.ptr 0) (.val (blockPtr b addr base)) (.ptr (.val q)) al = .ok m') :
    PtrBytesFrag μ s' m' := by
  refine PtrBytesFrag.store μ s m hmem h _ (.ptr 0)
    ⟨by decide +kernel, by decide +kernel⟩ (by simp [ByteVecs]) (by decide) _ _
    (.ptr p (.val q) hpq) addr aid b base hι hoff (fun vbs _ => fragFacing_of_allFrag ?_) hr hL
  intro x hx
  simp only [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags_eq] at hx
  simp at hx
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    exact ⟨_, _, _, rfl⟩

end Store

/-! ## Copy -/

/-- **A copy keeps `PtrBytesFrag`** (`PtrFragCanon.copy_core`'s shape). A Vellvm pointer byte in the
destination range is the source allocation's byte at the same distance (`hV`), which faces a
fragment there by `h` when the source block is alive; LLVM2Lean's `bytesOf` copies it. The source
block is not `dead` (`hsd`), so `bytesOf` reads it rather than writing poison, and `hL` excludes
`freed`. Outside the range, a byte facing the destination block would be `daid`'s (injectivity of
`μ.ι`) at an offset in the range, so it keeps its old fragment. -/
theorem PtrBytesFrag.copy_core {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (n : Nat)
    (hV : ∀ x mb o, read_byte_raw_mem (memV s') x = some (mb, o) →
      (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n ∧ o = some daid ∧
        read_byte_raw_mem (memV s) (Z.ofInt (sa.toInt + ((x.toInt - da.toInt).toNat : Nat)))
          = some (mb, some said)) ∨
      (¬ (da.toInt ≤ x.toInt ∧ x.toInt < da.toInt + n) ∧ read_byte_raw_mem (memV s) x = some (mb, o)))
    (hsd : ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (hL : (n = 0 ∧ m' = m) ∨ ∃ ks, m.meta? sb = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes db (blockPtr db da dbase).off.toNat
        (m.bytesOf ks (blockPtr sb sa sbase) n)) :
    PtrBytesFrag μ s' m' := by
  have hdo := blockPtr_off_toNat db da dbase (by omega) hdoff
  have hso := blockPtr_off_toNat sb sa sbase (by omega) hsoff
  intro x p i aid b base k hr hb hk hal
  rcases hV x _ _ hr with ⟨hx1, hx2, hown, hsrc⟩ | ⟨hnx, hold⟩
  · cases hown
    rw [hdι] at hb; cases hb
    rcases hL with ⟨h0, -⟩ | ⟨ks, hks, hfr, rfl⟩
    · omega
    · rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, by rw [hdo]; omega,
        by rw [hdo, length_bytesOf]; omega⟩)]
      have hks' := hsd ks hks
      have hal' : ks.live = .alive := by
        cases h' : ks.live <;> simp_all
      obtain ⟨q, j, as, hq⟩ := h _ p i said sb sbase ks hsrc hsι hks hal'
      refine ⟨q, j, as, ?_⟩
      simp only [Mem.bytesOf, hks', ite_false, LLVM2Lean.IR.Mem.readBytes, List.getElem_map,
        List.getElem_range]
      rw [← hq, hso, hdo, Z.toInt_ofInt]
      congr 1
      omega
  · rcases hL with ⟨-, rfl⟩ | ⟨ks, hks, hfr, rfl⟩
    · exact h x p i aid b base k hold hb hk hal
    · rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
      split
      · rename_i hin
        obtain ⟨hbd, h1, h2⟩ := hin
        rw [length_bytesOf, hdo] at h2
        rw [hdo] at h1
        obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, -⟩ := hmem.bytesV' _ _ _ hold (VOnly.not_mapped hb)
        cases e1
        rw [hb] at e2; cases e2
        have hb' : μ.ι.blockOf daid = some (b, dbase) := by rw [hdι, hbd]
        have := hmem.inj.2 _ _ _ _ _ hb hb'
        subst this
        rw [hdι] at hb; cases hb
        exact absurd ⟨by omega, by omega⟩ hnx
      · exact h x p i aid b base k hold hb hk hal

/-- **`memcpy` keeps `PtrBytesFrag`** (`memcpy_okV`/`memcpy_okL` into `copy_core`). -/
theorem PtrBytesFrag.memcpy {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (hsd : ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    (hL : Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    PtrBytesFrag μ s' m' :=
  h.copy_core hmem da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n
    (memcpy_okV hmem da sa daid said lsz len vsz vol n hn hr) hsd (memcpy_okL hL)

/-- **`memmove` keeps `PtrBytesFrag`** (`memmove_okV`/`memmove_okL` into `copy_core`). -/
theorem PtrBytesFrag.memmove {μ : MemMap} {s s' : VState} {m m' : Mem} (hmem : MemRel μ s m)
    (h : PtrBytesFrag μ s m)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (hsd : ∀ ks, m.meta? sb = some ks → ks.live ≠ .dead)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u))
    (hL : Mem.memmove m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n = .ok m') :
    PtrBytesFrag μ s' m' :=
  h.copy_core hmem da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff n
    (memmove_okV hmem da sa daid said lsz len vsz vol n hn hr) hsd (memmove_okL hL)

end Equiv.Ops
