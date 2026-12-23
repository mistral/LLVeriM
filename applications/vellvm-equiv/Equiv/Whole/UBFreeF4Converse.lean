import Equiv.Whole.UBFreeF4
import Equiv.Sim.InstrF4Mem

/-!
# Vellvm's `Bad` at a related position gives LLVM2Lean UB (memory layer)

Converse per-instruction lemmas. They are
`RelF3Excused.access_bad` run the other way: there, an access LLVM2Lean excuses is `Bad` for
Vellvm; here, an access that is `Bad` for Vellvm (outside the residuals `AllocEndVec`,
`BadAlignL`, `IntrRange64`) makes LLVM2Lean's step end in `.error (.ub _)`.

This file is the relation-independent layer, on LLVM2Lean's memory alone: `Mem.check`
(`../../llvm2lean/LLVM2Lean/IR/Memory/Mem.lean:964-980`, v0.3.1) tests every rule whose
breach is UB *before* its two non-UB exits (`hiddenRead`, `reusedRead`). So a write to a read-only
block, an access past the block's end, or a misaligned access is UB whatever else holds of the
block, at a non-zero size (`:969`; a zero-size access meets `checkZero`, `:951`) and unless a
`llvm.ptrmask` anchor aligns a misaligned access (`Fixed.alignsFor`, `:678`). `loadU`/`store` (:1273/:1401) run `check` after `deref` and the storable/admits checks, so
the same holds of them at a storable type and an admitted value.
Scope and obligations for the relational layer:
- `CheckUB` assumes a non-null pointer whose block exists (`meta? = some k`). `check`'s null and
  missing-block UB (`p.blk = 0`, `meta? = none`) is not covered here; no `Bad*` kind of
  `RunHypF4` needs it, since each names a logged allocation.
- `checkUB_of_misaligned` takes the access alignment as given; the step lemmas use
  `alignOr t a`. The relational layer must show Vellvm's access alignment at the head equals
  `alignOr t a` for related instructions (explicit `align`: both take it; none: ABI against
  preferred alignment), or record the difference as a residual.
- `checkUB_of_allocEnd`'s size premise must come from the prefix lock for each logged kind
  (global, alloca, malloc); D-0026's `AllocEndVec` is the stated exception where it is
  discharged.
-/

namespace Equiv.Whole.UBFreeF4Converse

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo ptrOf headAccess Reach)
open Equiv.Whole.GlueF4 (Reach4 withLogG logG BadIntrAccess headMemIntr intrAccesses)
open Equiv.Whole.UBFreeF4 (BadAlignL AlignLCand)
open LLVM2Lean.IR

/-- **`check`'s UB guards at `n ≠ 0`** (`Mem.lean:971-976`), with a non-null block that exists, in
any combination: the rules LLVM2Lean tests before its non-UB exits. At `n = 0`, `check` meets
`checkZero` instead (`:969`, `:951`), where only the alignment clause stays UB (`check_ub_align`). -/
def CheckUB (k : BlockMeta) (off : BitVec 64) (n a : Nat) (acc : Mem.Access) : Prop :=
  k.live = .freed ∨ (acc = .write ∧ (k.hidden = true ∨ k.live = .dead ∨ k.readOnly = true)) ∨
    k.size < off.toNat + n ∨ ¬ k.alignsAt off a

/-- **`check`'s sized branch reaches no non-UB exit before its alignment clause**
(`Mem.lean:969-976`): at `n ≠ 0`, either one of the UB guards `:971-975` fires, or `check` goes on
past them. Both `check_ub` and the two alignment-free corollaries below use it. -/
theorem check_sized {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hb : p.blk ≠ 0) (hk : m.meta? p.blk = some k) (hn : n ≠ 0)
    (h : k.live = .freed ∨ (acc = .write ∧ (k.hidden = true ∨ k.live = .dead ∨
      k.readOnly = true)) ∨ k.size < p.off.toNat + n) :
    ∃ why, m.check p n a acc = .error (.ub why) := by
  unfold Mem.check
  simp only [hb, if_false, hk, hn]
  by_cases h1 : k.live = .freed
  · exact ⟨_, by rw [if_pos h1]⟩
  rw [if_neg h1]
  by_cases h2 : acc = .write ∧ k.hidden = true
  · exact ⟨_, by rw [if_pos h2]⟩
  rw [if_neg h2]
  by_cases h3 : acc = .write ∧ k.live = .dead
  · exact ⟨_, by rw [if_pos h3]⟩
  rw [if_neg h3]
  by_cases h4 : acc = .write ∧ k.readOnly = true
  · exact ⟨_, by rw [if_pos h4]⟩
  rw [if_neg h4]
  by_cases h5 : k.size < p.off.toNat + n
  · exact ⟨_, by rw [if_pos h5]⟩
  exfalso
  rcases h with h | ⟨hw, h | h | h⟩ | h
  · exact h1 h
  · exact h2 ⟨hw, h⟩
  · exact h3 ⟨hw, h⟩
  · exact h4 ⟨hw, h⟩
  · exact h5 h

/-- **Without an anchor that aligns the access, a misalignment fails the access clause**
(`Fixed.alignsFor`, `Mem.lean:682-684`; `Fixed.alignsFor_iff_of_not`, `:713`): the one place the
premise `hm` is used. Since v0.3.1 an anchor that aligns the access passes the clause, so `check`
goes on (where v0.2.0 answered `maskAlignedAccess`), and `hm` is still needed. -/
theorem not_alignsFor_of_hm {k : BlockMeta} {p : Ptr} {a : Nat}
    (hm : a = 1 ∨ p.maskAligns a = false) (hal : ¬ k.alignsAt p.off a) : ¬ k.alignsFor p a := by
  rcases hm with rfl | hm
  · rintro ⟨h0, -, -⟩
    exact hal ⟨h0, Nat.mod_one _, Nat.mod_one _⟩
  · rw [BlockMeta.alignsFor_eq, Fixed.alignsFor_iff_of_not hm]
    exact hal

/-- **`check` is UB under any of its UB guards** (`Mem.lean:964-976`): the non-UB exits
`hiddenRead`/`reusedRead` come after them. An access of no byte meets `checkZero` instead (`:969`,
`:951`; `zeroSizeAccess`, unsupported, for a store to a code block; `hn`), and an access that a
`llvm.ptrmask` anchor aligns passes the alignment clause (`Fixed.alignsFor`, `:976`; `hm`). -/
theorem check_ub {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hb : p.blk ≠ 0) (hk : m.meta? p.blk = some k) (hn : n ≠ 0)
    (hm : a = 1 ∨ p.maskAligns a = false) (h : CheckUB k p.off n a acc) :
    ∃ why, m.check p n a acc = .error (.ub why) := by
  unfold Mem.check
  simp only [hb, if_false, hk, hn]
  unfold CheckUB at h
  by_cases h1 : k.live = .freed
  · exact ⟨_, by rw [if_pos h1]⟩
  rw [if_neg h1]
  by_cases h2 : acc = .write ∧ k.hidden = true
  · exact ⟨_, by rw [if_pos h2]⟩
  rw [if_neg h2]
  by_cases h3 : acc = .write ∧ k.live = .dead
  · exact ⟨_, by rw [if_pos h3]⟩
  rw [if_neg h3]
  by_cases h4 : acc = .write ∧ k.readOnly = true
  · exact ⟨_, by rw [if_pos h4]⟩
  rw [if_neg h4]
  by_cases h5 : k.size < p.off.toNat + n
  · exact ⟨_, by rw [if_pos h5]⟩
  rw [if_neg h5]
  by_cases h6 : ¬ k.alignsAt p.off a
  · exact ⟨_, by rw [if_pos (not_alignsFor_of_hm hm h6)]⟩
  exfalso
  rcases h with h | ⟨hw, h | h | h⟩ | h | h
  · exact h1 h
  · exact h2 ⟨hw, h⟩
  · exact h3 ⟨hw, h⟩
  · exact h4 ⟨hw, h⟩
  · exact h5 h
  · exact h6 h

/-- A write to a read-only block is UB (`Mem.lean:974`, D-0008), at a non-zero size. -/
theorem check_ub_readOnly {m : Mem} {p : Ptr} {n a : Nat} {k : BlockMeta}
    (hb : p.blk ≠ 0) (hk : m.meta? p.blk = some k) (hn : n ≠ 0) (hro : k.readOnly = true) :
    ∃ why, m.check p n a .write = .error (.ub why) :=
  check_sized hb hk hn (.inr (.inl ⟨rfl, .inr (.inr hro)⟩))

/-- An access past the block's end is UB (`Mem.lean:975`, D-0026's agreeing part), at a non-zero
size. -/
theorem check_ub_size {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hb : p.blk ≠ 0) (hk : m.meta? p.blk = some k) (hn : n ≠ 0)
    (hs : k.size < p.off.toNat + n) :
    ∃ why, m.check p n a acc = .error (.ub why) :=
  check_sized hb hk hn (.inr (.inr hs))

/-- A misaligned access is UB (`Mem.lean:976`, D-0009's agreeing part) at every size, where
no `llvm.ptrmask` anchor aligns it (`hm`). At `n = 0`, `checkZero` tests alignment first (`:952`); at
`n ≠ 0`, the guards `:971-975` before `:976` are UB too. Both branches test `Fixed.alignsFor`,
which `hm` makes fail (`not_alignsFor_of_hm`), so no size premise is needed; the proof walks both branches
directly, not through `check_ub`. -/
theorem check_ub_align {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hb : p.blk ≠ 0) (hk : m.meta? p.blk = some k)
    (hm : a = 1 ∨ p.maskAligns a = false) (hal : ¬ k.alignsAt p.off a) :
    ∃ why, m.check p n a acc = .error (.ub why) := by
  have hal' := not_alignsFor_of_hm hm hal
  by_cases hn : n = 0
  · refine ⟨"misaligned access", ?_⟩
    subst hn
    unfold Mem.check
    simp only [hb, if_false, hk, if_true]
    unfold Mem.checkZero
    rw [if_pos (by simpa [BlockMeta.alignsFor_eq] using hal')]
    rfl
  · -- `n ≠ 0`: each guard `:971-975` is UB if it fires; otherwise `:976` gives `misaligned`.
    by_cases hg : k.live = .freed ∨ (acc = .write ∧ (k.hidden = true ∨ k.live = .dead ∨
        k.readOnly = true)) ∨ k.size < p.off.toNat + n
    · exact check_sized hb hk hn hg
    · refine ⟨"misaligned access", ?_⟩
      unfold Mem.check
      simp only [hb, if_false, hk, hn]
      rw [if_neg (fun h => hg (.inl h)), if_neg (fun h => hg (.inr (.inl ⟨h.1, .inl h.2⟩))),
        if_neg (fun h => hg (.inr (.inl ⟨h.1, .inr (.inl h.2)⟩))),
        if_neg (fun h => hg (.inr (.inl ⟨h.1, .inr (.inr h.2)⟩))),
        if_neg (fun h => hg (.inr (.inr h))), if_pos hal']

/-- **`loadU` is UB where `check` is** (`Mem.lean:1273-1276`): through a pointer with provenance,
at a storable type of non-zero store size, unless a `llvm.ptrmask` anchor aligns it (`hm`). -/
theorem loadU_ub {m : Mem} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (hst : t.storable = true) (hb : q.blk ≠ 0) (hk : m.meta? q.blk = some k)
    (hn : t.storeSize ≠ 0) (hm : a = 1 ∨ q.maskAligns a = false)
    (h : CheckUB k q.off t.storeSize a .read) :
    ∃ why, m.loadU t (.val q) a = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hn hm h
  exact ⟨why, by
    simp only [Mem.loadU, Mem.deref, hst]
    simp [Bind.bind, Except.bind, hc]⟩

/-- **`store` is UB where `check` is** (`Mem.lean:1401-1405`): through a pointer with provenance,
at a storable type of non-zero store size and a value it admits, unless a `llvm.ptrmask` anchor
aligns it (`hm`). -/
theorem store_ub {m : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat} {k : BlockMeta}
    (hst : t.storable = true) (had : t.admits v = true) (hb : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) (hn : t.storeSize ≠ 0) (hm : a = 1 ∨ q.maskAligns a = false)
    (h : CheckUB k q.off t.storeSize a .write) :
    ∃ why, m.store t (.val q) v a = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hn hm h
  exact ⟨why, by
    simp only [Mem.store, Mem.deref, hst, had]
    simp [Bind.bind, Except.bind, hc]⟩

/-! ### Rule 6: the two premises `hn` and `hm` are necessary

On a one-block memory, `check` answers `zeroSizeAccess` (unsupported) at size 0 for a store to a
code block, where `CheckUB` holds, so `hn` cannot be dropped; and it succeeds where a
`llvm.ptrmask` anchor aligns a misaligned access (v0.3.1's `Fixed.alignsFor`), so `hm` cannot be
dropped. -/

/-- The one-block memory of the mutation examples: block 1 at alignment `al`, `size` bytes, of kind
`kd`, alive. -/
def mutMem (size al : Nat) (kd : Kind) : Mem :=
  { Mem.empty with blocks := #[BlockMeta.null,
      { size := size, align := al, addr := 64, kind := kd, live := .alive }] }

/-- `hn` is necessary: a write of no byte to an alive code block (read-only, not
`Fixed.constant`). `CheckUB` holds (read-only), but `check` answers `zeroSizeAccess` (`Mem.lean:969`,
`:953`, `zeroRefusal` `:937-942`), which is not UB. (A constant global would give UB here since
v0.3.1: `zeroUB`, `:927`.) -/
example : (mutMem 4 4 .func).check ⟨1, 0, []⟩ 0 1 .write = .error Mem.zeroSizeAccess := by
  rfl

/-- `hm` is necessary: a one-byte read at alignment 8 into a block of alignment 4, through a pointer
whose `llvm.ptrmask` anchor (`Root.mask 0 16`) aligns it to 8. `CheckUB` holds (`¬ alignsAt`), but
the anchor passes `check`'s alignment clause (`Fixed.alignsFor`, `Mem.lean:976`), and the read
succeeds. -/
example : (mutMem 4 4 .const).check ⟨1, 0, [.mask 0 16]⟩ 1 8 .read =
    .ok { size := 4, align := 4, addr := 64, kind := .const, live := .alive } := by
  rfl

/-- `check_ub_align` at size 0 (no `hn`): a zero-byte read at alignment 8 into a block
of alignment 4, through a pointer without anchors, is UB by `checkZero`'s alignment clause
(`Mem.lean:952`), as the lemma states. -/
example : ∃ why, (mutMem 4 4 .const).check ⟨1, 0, []⟩ 0 8 .read = .error (.ub why) :=
  check_ub_align (p := ⟨1, 0, []⟩) (by decide) rfl (.inr (Ptr.maskAligns_nil _ _ _)) (by decide)

/-- `hm` is discharged at a pointer without anchors (`Ptr.maskAligns_nil`, `Mem.lean:668`): the
one helper every caller of `check_ub` at an alignment other than 1 uses. (`Mem.lean:657-670`.) -/
theorem hm_of_nil (b : BlockId) (off : BitVec 64) (a : Nat) :
    a = 1 ∨ (⟨b, off, []⟩ : Ptr).maskAligns a = false :=
  .inr (Ptr.maskAligns_nil b off a)

/-- **`free` is UB on a non-null pointer into an existing block that is not its start, is freed, or
is not of the family's heap** (`Mem.lean:1656-1668`, D-0042). -/
theorem free_ub {m : Mem} {fam : Fam} {q : Ptr} {k : BlockMeta} (hnn : q ≠ Ptr.null)
    (hk : m.meta? q.blk = some k)
    (h : q.off ≠ 0 ∨ k.live = .freed ∨ k.kind ≠ .heap fam) :
    ∃ why, m.free fam (.val q) = .error (.ub why) := by
  simp only [Mem.free, hnn, if_false, hk]
  by_cases h1 : q.off ≠ 0
  · exact ⟨_, by rw [if_pos h1]⟩
  rw [if_neg h1]
  by_cases h2 : k.live = .freed
  · exact ⟨_, by rw [if_pos h2]⟩
  rw [if_neg h2]
  by_cases h3 : k.kind ≠ .heap fam
  · exact ⟨_, by rw [if_pos h3]⟩
  exfalso; rcases h with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- **`memset` is UB where its destination's write `check` is** (`Mem.lean:1807-1810`): a
non-zero length through a pointer with provenance (`IntrAccessOk`'s constant-write and
allocation-end disjuncts). -/
theorem memset_ub {m : Mem} {d : Ptr} {v : PVal 8} {len : Nat} {k : BlockMeta} (hlen : len ≠ 0)
    (hb : d.blk ≠ 0) (hk : m.meta? d.blk = some k) (h : CheckUB k d.off len 1 .write) :
    ∃ why, m.memset (.val d) v len = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hlen (.inl rfl) h
  exact ⟨why, by simp [Mem.memset, hlen, Mem.deref, Bind.bind, Except.bind, hc]⟩

/-- **`memmove` is UB where its destination's write `check` is** (`Mem.lean:1795-1800`). -/
theorem memmove_ub_dst {m : Mem} {d s : Ptr} {len : Nat} {k : BlockMeta} (hlen : len ≠ 0)
    (hb : d.blk ≠ 0) (hk : m.meta? d.blk = some k) (h : CheckUB k d.off len 1 .write) :
    ∃ why, m.memmove (.val d) (.val s) len = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hlen (.inl rfl) h
  exact ⟨why, by simp [Mem.memmove, hlen, Mem.deref, Bind.bind, Except.bind, hc]⟩

/-- **`memmove` is UB where its source's read `check` is**, the destination's `check` passing
(`Mem.lean:1799-1800`). -/
theorem memmove_ub_src {m : Mem} {d s : Ptr} {len : Nat} {kd k : BlockMeta} (hlen : len ≠ 0)
    (hd : m.check d len 1 .write = .ok kd)
    (hb : s.blk ≠ 0) (hk : m.meta? s.blk = some k) (h : CheckUB k s.off len 1 .read) :
    ∃ why, m.memmove (.val d) (.val s) len = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hlen (.inl rfl) h
  exact ⟨why, by simp [Mem.memmove, hlen, Mem.deref, Bind.bind, Except.bind, hd, hc]⟩

/-- **`memcpy` is UB where its destination's write `check` is** (`Mem.lean:1779-1783`; the
destination is checked first). -/
theorem memcpy_ub_dst {m : Mem} {d s : Ptr} {len : Nat} {k : BlockMeta} (hlen : len ≠ 0)
    (hb : d.blk ≠ 0) (hk : m.meta? d.blk = some k) (h : CheckUB k d.off len 1 .write) :
    ∃ why, m.memcpy (.val d) (.val s) len = .error (.ub why) := by
  obtain ⟨why, hc⟩ := check_ub hb hk hlen (.inl rfl) h
  exact ⟨why, by simp [Mem.memcpy, hlen, Mem.deref, Bind.bind, Except.bind, hc]⟩

/-! ## From Vellvm's `Bad` to `CheckUB` (block facts as hypotheses)

The lemmas below go from a Vellvm offset `off = addr - base` into a logged allocation `le` to
`CheckUB` on LLVM2Lean's block `k`, with the pointer's LLVM2Lean offset `BitVec.ofInt 64 off`
(`PtrRel`). The relational facts (block size, alignment) are hypotheses; the prefix lock supplies
them. -/

theorem toNat_ofInt_of_range {off : Int} (hr : 0 ≤ off ∧ off < 2 ^ 64) :
    (BitVec.ofInt 64 off).toNat = off.toNat := by
  rw [BitVec.toNat_ofInt]
  have : off % ((2 ^ 64 : Nat) : Int) = off := Int.emod_eq_of_lt hr.1 (by simpa using hr.2)
  rw [this]

/-- **`BadAllocEnd` gives `check`'s out-of-bounds UB** (`Mem.lean:975`), where LLVM2Lean's block
has Vellvm's logged size (outside `AllocEndVec`, D-0026). -/
theorem checkUB_of_allocEnd {k : BlockMeta} {off : Int} {n a sz : Nat} {acc : Mem.Access}
    (hr : 0 ≤ off ∧ off < 2 ^ 64) (hsz : k.size = sz)
    (hbad : Equiv.Whole.RunHypF3.inAlloc off n sz = false) :
    CheckUB k (BitVec.ofInt 64 off) n a acc := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [toNat_ofInt_of_range hr, hsz]
  simp only [Equiv.Whole.RunHypF3.inAlloc, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad
  omega

/-- **A misalignment LLVM2Lean sees gives `check`'s misaligned UB** (`Mem.lean:976`): the access
alignment `kk` does not divide the offset, or does not divide the block's alignment. -/
theorem checkUB_of_misaligned {k : BlockMeta} {off : Int} {n kk : Nat} {acc : Mem.Access}
    (hr : 0 ≤ off ∧ off < 2 ^ 64)
    (h : ¬ (kk : Int) ∣ off ∨ ¬ kk ∣ k.align) :
    CheckUB k (BitVec.ofInt 64 off) n kk acc := by
  refine Or.inr (Or.inr (Or.inr ?_))
  rintro ⟨_, hka, hoff⟩
  rw [toNat_ofInt_of_range hr] at hoff
  rcases h with h | h
  · apply h
    have : ((off.toNat : Nat) : Int) = off := Int.toNat_of_nonneg hr.1
    rw [← this]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hoff)
  · exact h (Nat.dvd_of_mod_eq_zero hka)

/-- **`BadAlign` outside `BadAlignL` is a misalignment LLVM2Lean sees**, once LLVM2Lean's block
alignment `ka` is an `AlignLCand` of the allocation (the tie lemmas
`blockAlign_eq_alignLCand_global`/`allocaAlign_eq_alignLCand`; where Vellvm's and LLVM2Lean's
alignment agree, `hagree`). -/
theorem misaligned_of_badAlign_not_L {q : mcfg dtyp}
    {F : FTab} {x : VPos} {t du : dtyp}
    {kk : N} {e : exp dtyp}
    {v : dvalue} {addr : Z} {aid : N}
    {le : Equiv.Whole.RunHypF3.LogE} {ka : Nat}
    (hh : headAccess x = some (t, kk, du, e)) (hv : EvalTo F (some du) e x.st v)
    (hp : ptrOf v = some (addr, aid)) (hl : logG q x aid = some le)
    (hbad : ¬ (kk.toNat ∣ le.align.toNat ∧ (kk.toNat : Int) ∣ addr.toInt - le.base.toInt))
    (hnL : ¬ BadAlignL q F x)
    (hka : le.align.toNat = ka ∨ AlignLCand q x aid le ka) :
    ¬ (kk.toNat : Int) ∣ addr.toInt - le.base.toInt ∨ ¬ kk.toNat ∣ ka := by
  by_cases hoff : (kk.toNat : Int) ∣ addr.toInt - le.base.toInt
  · refine Or.inr fun hk => ?_
    rcases hka with hka | hka
    · exact hbad ⟨hka ▸ hk, hoff⟩
    · by_cases hla : kk.toNat ∣ le.align.toNat
      · exact hbad ⟨hla, hoff⟩
      · exact hnL ⟨t, kk, du, e, v, addr, aid, le, ka, hh, hv, hp, hl, hla, hoff, hka, hk⟩
  · exact Or.inl hoff

/-! ## Step level: LLVM2Lean's `load`/`store` instruction ends in UB

`InstrF4Mem.blockStep_load4_err`/`blockStep_store4_err` (F4's access-free state, `accessFree`, so
`checkInstEffect` is skipped) with the memory layer above. -/

section Step
open Equiv.Sim.InstrF4Mem (EvalsTo blockStep_load4_err blockStep_store4_err)
open LLVM2Lean.IR (Env Inst Func Module FnId Label Ret M St Who SemCfg CallTarget Term Opd Ty Val instsB alignOr
  Ptr PPtr)
variable [Who]

/-- **LLVM2Lean's `load` is UB** at a pointer with provenance into a block where `check` is UB. -/
theorem blockStep_load4_ub (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat)
    (q : Ptr) (o : FVM.Orc) (s : St) (k : BlockMeta)
    (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr (.val q)))
    (hst : t.storable = true) (hb : q.blk ≠ 0) (hk : s.mem.meta? q.blk = some k)
    (hn : t.storeSize ≠ 0) (hm : alignOr t a = 1 ∨ q.maskAligns (alignOr t a) = false)
    (h : CheckUB k q.off t.storeSize (alignOr t a) .read) :
    ∃ why, (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run
      o s = .ret [] (.error (.ub why), s) := by
  obtain ⟨why, hu⟩ := loadU_ub hst hb hk hn hm h
  exact ⟨why, blockStep_load4_err cfg m call f fn lb tm ρ rest t p a q o s hA hp _ hu⟩

/-- **LLVM2Lean's `store` is UB** at a pointer with provenance into a block where `check` is UB,
at a storable type and an admitted value. -/
theorem blockStep_store4_ub (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat)
    (q : Ptr) (w : Val) (o : FVM.Orc) (s : St) (k : BlockMeta)
    (hA : s.accessFree = true) (hv : (v.eval ρ : M Val) = pure w)
    (hp : EvalsTo ρ p o s (.ptr (.val q)))
    (hst : t.storable = true) (had : t.admits w = true) (hb : q.blk ≠ 0)
    (hk : s.mem.meta? q.blk = some k)
    (hn : t.storeSize ≠ 0) (hm : alignOr t a = 1 ∨ q.maskAligns (alignOr t a) = false)
    (h : CheckUB k q.off t.storeSize (alignOr t a) .write) :
    ∃ why, (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run
      o s = .ret [] (.error (.ub why), s) := by
  obtain ⟨why, hu⟩ := store_ub hst had hb hk hn hm h
  exact ⟨why, blockStep_store4_err cfg m call f fn lb tm ρ rest t v p a (.val q) w o s hA hv hp
    (Or.inr (Or.inl ⟨q, rfl⟩)) _ hu⟩

end Step

/-! ## `puts`: `readCStr` (`CStr.lean:29-51`, D-0049) -/

/-- **`readCStr`'s byte loop is UB at a bad byte `j`**: every byte from `i` up to `j` loads as a
non-zero `i8`, and byte `j`'s load is UB or gives a value that is not a defined `i8` (poison; the
loop's `| _ =>` arm, `CStr.lean:48-51`, is UB on both its branches). Fuel `0` is UB too. -/
theorem readCStr_go_ub (mem : Mem) (q : Ptr) (left j : Nat)
    (hj : j < left)
    (hpre : ∀ i', i' < j → ∃ b : BitVec 8,
      mem.loadU (.int 8) (.val { q with off := q.off + BitVec.ofNat 64 i' }) 1 = .ok (.int 8 (.val b)) ∧
        b ≠ 0)
    (hbad : (∃ why, mem.loadU (.int 8) (.val { q with off := q.off + BitVec.ofNat 64 j }) 1 =
        .error (.ub why)) ∨
      (∃ v, mem.loadU (.int 8) (.val { q with off := q.off + BitVec.ofNat 64 j }) 1 = .ok v ∧
        ∀ b : BitVec 8, v ≠ .int 8 (.val b))) :
    ∀ fuel i acc, i ≤ j → ∃ why, Mem.readCStr.go mem q left fuel i acc = .error (.ub why) := by
  intro fuel
  induction fuel with
  | zero => intro i acc _; exact ⟨_, by simp [Mem.readCStr.go]; rfl⟩
  | succ fuel ih =>
    intro i acc hij
    have hl : ¬ left ≤ i := by omega
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · obtain ⟨b, hb, hb0⟩ := hpre i hlt
      obtain ⟨why, hw⟩ := ih (i + 1) (acc.push b.toNat.toUInt8) (by omega)
      refine ⟨why, ?_⟩
      simp only [Mem.readCStr.go, hl, if_false, Bind.bind, Except.bind, hb]
      rw [if_neg hb0]; exact hw
    · subst heq
      rcases hbad with ⟨why, hw⟩ | ⟨v, hv, hnv⟩
      · exact ⟨why, by simp [Mem.readCStr.go, hl, hw, Bind.bind, Except.bind]⟩
      · simp only [Mem.readCStr.go, hl, if_false, Bind.bind, Except.bind, hv]
        split <;> exact ⟨_, rfl⟩

end Equiv.Whole.UBFreeF4Converse
