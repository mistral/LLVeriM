import Equiv.Ops.PtrRun
import Equiv.Ops.PtrInj

/-!
# `PtrFragCanon` from in-range, provenance-carrying pointer bytes

`PtrFragCanon μ s m` (`Ops/PtrRun.lean`) asks that two Vellvm pointer bytes paired with fragments of
one LLVM2Lean pointer `q` hold the same Vellvm pointer. `MemRel` pairs each such byte `p` with `q` by
`PtrRel μ.ι p (.val q)` (`CellRel.frag`), and `PtrRel.val_collision` (`Ops/PtrInj.lean`) says when two
pointers related to one `.val q` differ: the wrap half (excluded by `InRange64`) or the null half
(one of them has wildcard provenance `none`). So the invariant is a consequence of `MemRel` and a
per-byte fact:

* `PtrFragCanon.of_ptrBytes`: if every Vellvm pointer byte owned by a mapped allocation holds an
  in-range pointer (`InRange64`) with a provenance (`p.2 ≠ none`), then `PtrFragCanon`.

At `@main`'s entry of an F6 module the pointer bytes are the globals' initialisers (`@g = ptr @h`,
`null`, aggregates of them; `FragmentX.atomX`, no constant `inttoptr`) and `argv`'s array, which is
Vellvm-only. The initial-memory obligation is then the per-byte fact, not the pairwise invariant.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **The per-byte condition**: every Vellvm pointer byte owned by a mapped allocation holds an
in-range pointer with a provenance.

`wild`: at the default `wild := false` (F6a) it
is the text above. At `wild := true` (F6 with `inttoptr`) a stored pointer may carry Vellvm's
wildcard provenance `p.2 = none` (an `inttoptr` result stored to memory), so only `InRange64 p` is
asked; `PtrBytesFrag … true` then makes such a byte face LLVM2Lean data bits, never a fragment, which
is what `PtrFragCanon.of_ptrBytesW` needs in place of `p.2 ≠ none`. It is defined by cases on
`wild`, so at `false` it unfolds to the text above literally. -/
def PtrBytesOk (μ : MemMap) (s : VState) : (wild : Bool := false) → Prop
  | false => ∀ x p i aid e, read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) →
    μ.ι.blockOf aid = some e → InRange64 p ∧ p.2 ≠ none
  | true => ∀ x p i aid e, read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) →
    μ.ι.blockOf aid = some e → InRange64 p

/-- **Pointer bytes are fragments**:
every Vellvm pointer byte owned by a mapped allocation whose block is alive faces an LLVM2Lean
fragment (`.frag`) at the same place. It is the per-cell converse of `FragAt`: `FragAt` starts from a
fragment and finds the Vellvm pointer byte, while `PtrBytesFrag` starts from the Vellvm pointer byte
and asks for the fragment. `MemRel`'s `ByteRel.noprov` arm would otherwise allow LLVM2Lean `.bits`
(a provenance-free address) against a Vellvm `BYTE_Pointer`. On F6a every stored pointer is a
`.val` (`LocalsLiveF6`), so `Mem.store` writes fragments, and the other writers (memset, alloca,
malloc) write no `BYTE_Pointer`. `PtrBytesFrag` is `LockF6`'s third conjunct
(`PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag`).

The offset `(x.toInt - base.toInt).toNat` does not truncate where the invariant is used: under
`MemRel`, `bytesV` (`ByteVAt`) puts every byte owned by a mapped `aid` inside its allocation,
`base.toInt ≤ x.toInt` and `(x.toInt - base.toInt).toNat < μ.size aid`, so the difference is the
byte's true offset in block `b`.

`wild`: at the default `wild := false` it is the text above. At `wild := true`
a Vellvm pointer byte with a provenance still faces a fragment, and one with the wildcard
provenance, `BYTE_Pointer (a, none) i` (Vellvm's serialisation of an `inttoptr` result), faces
LLVM2Lean's data byte `.bits (addrByte a i) 0`: byte `i` of `PPtr.encode (.noprov a ..)`
(`Bytes.ofRaw 8 a.toNat 0`, `LLVM2Lean/IR/Memory/Encode.lean`), the cell `ByteRel.noprov` relates.
So a wildcard byte is never in a `FragAt`, which excludes `PtrRel.val_collision`'s null half
(`PtrFragCanon.of_ptrBytesW`). Defined by cases on `wild`; at `false` it unfolds to the text above. -/
def PtrBytesFrag (μ : MemMap) (s : VState) (m : Mem) : (wild : Bool := false) → Prop
  | false => ∀ x p i aid b base k, read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) →
    μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.live = .alive →
    ∃ q j as, m.byteAt b (x.toInt - base.toInt).toNat = .frag q j as
  | true => ∀ x p i aid b base k, read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) →
    μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.live = .alive →
    (p.2 ≠ none → ∃ q j as, m.byteAt b (x.toInt - base.toInt).toNat = .frag q j as) ∧
    (p.2 = none →
      m.byteAt b (x.toInt - base.toInt).toNat = .bits (addrByte (BitVec.ofInt 64 p.1.toInt) i.toNat) 0)

/-- Every LLVM2Lean fragment byte lies inside its block (`Mem.store`/`initGlobal` write within the
block's size). -/
def FragsIn (m : Mem) : Prop :=
  ∀ b k o q j as, m.meta? b = some k → m.byteAt b o = .frag q j as → o < k.size

/-- **`FragsIn` from well-formedness**: a stored byte's key lies inside its block (`Mem.Wf.contents`),
and an absent key reads as `Byte.poison`, not a fragment. So `FragsIn` holds at every well-formed
memory (e.g. `MemInv.wf`), the initial one included. -/
theorem FragsIn.of_wf {m : Mem} (hw : m.Wf) : FragsIn m := by
  intro b k o q j as hk hby
  by_cases hmem : (b, o) ∈ m.contents
  · obtain ⟨k', hk', hlt⟩ := hw.contents _ _ hmem
    rw [hk] at hk'; cases hk'; exact hlt
  · have : m.byteAt b o = LLVM2Lean.IR.Byte.poison := by
      unfold LLVM2Lean.IR.Mem.byteAt
      exact Std.ExtTreeMap.getD_eq_fallback hmem
    rw [this] at hby
    cases hby

/-- A `FragAt` pairs the Vellvm pointer with the LLVM2Lean one by `PtrRel`, and its byte satisfies
`PtrBytesOk`. -/
theorem FragAt.ptrRel {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hin : FragsIn m) {x p q} (h : FragAt μ s m x p q) :
    PtrRel μ.ι p (.val q) ∧ ∃ i aid e, read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, some aid) ∧
      μ.ι.blockOf aid = some e := by
  obtain ⟨i, aid, b, base, k, j, as, hr, hb, hk, hal, hby⟩ := h
  obtain ⟨aid0, b0, base0, k0, e0, hb0, hk0, -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
  cases e0
  rw [hb] at hb0; cases hb0
  rw [hk] at hk0; cases hk0
  have hcell := hcell hal
  split at hcell
  · rw [hby] at hcell
    obtain ⟨p', i', e, -, hp⟩ := CellRel.frag hcell
    cases e
    exact ⟨hp, i, aid, _, hr, hb⟩
  · rename_i hlt
    exact absurd (hin _ _ _ _ _ _ hk hby) hlt

/-- **`PtrFragCanon` from the per-byte condition** (module docstring). -/
theorem PtrFragCanon.of_ptrBytes {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hin : FragsIn m) (hok : PtrBytesOk μ s) : PtrFragCanon μ s m := by
  intro x1 x2 p1 p2 q h1 h2
  obtain ⟨r1, i1, a1, e1, hr1, hb1⟩ := FragAt.ptrRel hmem hin h1
  obtain ⟨r2, i2, a2, e2, hr2, hb2⟩ := FragAt.ptrRel hmem hin h2
  obtain ⟨g1, n1⟩ := hok _ _ _ _ _ hr1 hb1
  obtain ⟨g2, n2⟩ := hok _ _ _ _ _ hr2 hb2
  rcases PtrRel.val_collision hmem.inj r1 r2 g1 g2 with e | ⟨-, (⟨-, e⟩ | ⟨e, -⟩)⟩
  · exact e
  · exact absurd e n2
  · exact absurd e n1

/-! ## `wild := true` -/

/-- **`PtrBytesOk` and `PtrBytesFrag` are monotone in `wild`**: at `false` every mapped pointer
byte has a provenance, so the wildcard clause of `PtrBytesFrag … true` is vacuous. -/
theorem PtrBytesOk.weaken {μ : MemMap} {s : VState} (h : PtrBytesOk μ s) : PtrBytesOk μ s true :=
  fun x p i aid e hr hb => (h x p i aid e hr hb).1

theorem PtrBytesFrag.weaken {μ : MemMap} {s : VState} {m : Mem} (hok : PtrBytesOk μ s)
    (h : PtrBytesFrag μ s m) : PtrBytesFrag μ s m true :=
  fun x p i aid b base k hr hb hk hal =>
    ⟨fun _ => h x p i aid b base k hr hb hk hal,
      fun hn => absurd hn (hok x p i aid _ hr hb).2⟩

/-- A `FragAt` byte has a provenance under `PtrBytesFrag … true`: a wildcard byte faces `.bits`. -/
theorem FragAt.prov_of_ptrBytesW {μ : MemMap} {s : VState} {m : Mem}
    (hfr : PtrBytesFrag μ s m true) {x p q} (h : FragAt μ s m x p q) : p.2 ≠ none := by
  obtain ⟨i, aid, b, base, k, j, as, hr, hb, hk, hal, hby⟩ := h
  intro hn
  have := (hfr x p i aid b base k hr hb hk hal).2 hn
  rw [hby] at this
  cases this

/-- **`PtrFragCanon` at `wild := true`**: `PtrBytesOk … true` gives `InRange64`, which excludes
the wrap half of `PtrRel.val_collision`, and `PtrBytesFrag … true` gives every `FragAt` byte a
provenance (`FragAt.prov_of_ptrBytesW`), which excludes the null half. -/
theorem PtrFragCanon.of_ptrBytesW {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hin : FragsIn m) (hok : PtrBytesOk μ s true) (hfr : PtrBytesFrag μ s m true) :
    PtrFragCanon μ s m := by
  intro x1 x2 p1 p2 q h1 h2
  have n1 := FragAt.prov_of_ptrBytesW hfr h1
  have n2 := FragAt.prov_of_ptrBytesW hfr h2
  obtain ⟨r1, i1, a1, e1, hr1, hb1⟩ := FragAt.ptrRel hmem hin h1
  obtain ⟨r2, i2, a2, e2, hr2, hb2⟩ := FragAt.ptrRel hmem hin h2
  have g1 := hok _ _ _ _ _ hr1 hb1
  have g2 := hok _ _ _ _ _ hr2 hb2
  rcases PtrRel.val_collision hmem.inj r1 r2 g1 g2 with e | ⟨-, (⟨-, e⟩ | ⟨e, -⟩)⟩
  · exact e
  · exact absurd e n2
  · exact absurd e n1

end Equiv.Ops
