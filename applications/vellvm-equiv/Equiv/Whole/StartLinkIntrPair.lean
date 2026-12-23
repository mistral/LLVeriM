import Equiv.Whole.StartLinkRen
import LLVM2Lean.IR.Sem.State

/-!
# The memory intrinsics' memory core under the address-free `MemRen`

The part of the `.mem` arm's `memcpy`/`memmove`/`memset` case that sees only memories. The arm
becomes a thin wrapper once `StRen`/`Rel` are restated.

`Intrinsic.exec` (LLVM2Lean `IR/Sem/Intrinsic.lean`) ends in the content request
`LHeap.access (.copy move d s n vb)` or `(.memset d v n vb)`, which at `Mem` is
`memWrite (·.memmove d s n)`, `(·.memcpy d s n)` or `(·.memset d v n)` (`Sem/Access.lean`). A
copy is then followed by `maskCopied d s ur`. With `isvolatile` false and no `bulkLimit` (the
start link's `{}`), nothing before it reads an address: `volatileBulk` is `pure ()`,
`checkInlineRanges` matches only `memcpy.inline`, and the capped path is not taken.

* `PNotDead m p`: the pointer's block, if it has one, is not dead. This is S1 (`noDangling4`: an
  accessed block is not dead), read on the unlinked memory.
* `MemRen.hre_of_notDead`: from S1, the reuse verdicts agree (`reused_of_rel_not_dead`).
* `MemRen.memset_pair`, `MemRen.memmove_pair`, `MemRen.memcpy_pair`: the two runs are related.
  Either both fail with the same outcome, or both succeed with `MemRen` on the results (a zero
  length leaves both memories as they are). For `memcpy` the overlap test reads each side's own
  addresses. It is false on both sides from that side's `Mem.Placed`
  (`addrOverlap_false_of_placed`): `Placed mU` comes from `wf_of_reach`, `Placed mL` from
  `linkedWf`. A reused source cannot happen under S1, which covers `hrU`/`hrL`.
* `MemRen.maskCopied_ren`: the poison mask after a copy keeps `MemRen`, with an exception list
  contained in the old one.

The copies read no byte as an integer, so no `NoFrag` premise is needed: `bytesOf` is copied
renamed (`bytesOf_ren`). The only premises are the source cells outside `Z` (`hz`, as in
`memmove_ren`/`memcpy_ren`), S1 and the per-side `Placed`. No new hypothesis, and no address is
paired.
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **S1 at a pointer**: its block, if it has one, is not dead on `m`. -/
def PNotDead (m : Mem) (p : PPtr) : Prop :=
  ∀ q, p = .val q → ∀ k, m.meta? q.blk = some k → k.live ≠ .dead

/-- **The reuse verdicts agree** on a block that is not dead on the unlinked side. -/
theorem MemRen.hre_of_notDead (h : MemRen ren δ extra Z mU mL) {b : BlockId}
    (hnd : ∀ k, mU.meta? b = some k → k.live ≠ .dead) :
    ∀ k kL, mU.meta? b = some k → mL.meta? (ren b) = some kL → mL.reused kL = mU.reused k := by
  intro k kL h1 h2
  rcases h.meta_rel b with ⟨h1', -⟩ | ⟨k', kL', h1', h2', hk⟩
  · rw [h1] at h1'; cases h1'
  · rw [h1] at h1'; cases h1'
    rw [h2] at h2'; cases h2'
    exact reused_of_rel_not_dead hk (hnd k h1)

/-- **`llvm.memset`'s memory step on both sides**, under S1 at the destination. -/
theorem MemRen.memset_pair (h : MemRen ren δ extra Z mU mL) (p : PPtr) (v : PVal 8) (len : Nat)
    (hp : PNotDead mU p) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, p = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memset p v len) (mL.memset (renPPtr ren p) v len) :=
  h.memset_ren p v len (fun q _ _ hq => h.hre_of_notDead (hp q hq) _ _)

/-- **`llvm.memmove`'s memory step on both sides**, under S1 at both operands. -/
theorem MemRen.memmove_pair (h : MemRen ren δ extra Z mU mL) (dst src : PPtr) (len : Nat)
    (hd : PNotDead mU dst) (hs : PNotDead mU src)
    (hz : ∀ q, src = .val q → ∀ i < len, (q.blk, q.off.toNat + i) ∉ Z) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, dst = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memmove dst src len) (mL.memmove (renPPtr ren dst) (renPPtr ren src) len) :=
  h.memmove_ren dst src len
    (fun q _ _ hq => hq.elim (fun e => h.hre_of_notDead (hd q e) _ _)
      (fun e => h.hre_of_notDead (hs q e) _ _)) hz

/-- **`llvm.memcpy`'s memory step on both sides**, under S1 at both operands and each side's
`Mem.Placed` (its address-overlap test reads that side's own addresses). -/
theorem MemRen.memcpy_pair (h : MemRen ren δ extra Z mU mL) (hPU : mU.Placed) (hPL : mL.Placed)
    (dst src : PPtr) (len : Nat) (hd : PNotDead mU dst) (hs : PNotDead mU src)
    (hz : ∀ q, src = .val q → ∀ i < len, (q.blk, q.off.toNat + i) ∉ Z) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, dst = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memcpy dst src len) (mL.memcpy (renPPtr ren dst) (renPPtr ren src) len) := by
  refine h.memcpy_ren dst src len
    (fun q _ _ hq => hq.elim (fun e => h.hre_of_notDead (hd q e) _ _)
      (fun e => h.hre_of_notDead (hs q e) _ _))
    ?_ ?_ (hoU_of_placed hPU dst src len) (h.hoL_of_placed hPL dst src len) hz
  · intro d s kd k _ hsrc _ hk hr
    rw [Mem.reused_of_live_ne (hs s hsrc k hk)] at hr
    cases hr
  · intro d s kdL kL _ hsrc _ hkL hr
    exfalso
    rcases h.meta_rel s.blk with ⟨-, h2⟩ | ⟨k, kL', h1, h2, hk⟩
    · rw [h2] at hkL; cases hkL
    · rw [h2] at hkL; cases hkL
      rw [Mem.reused_of_live_ne (hk.live ▸ hs s hsrc k h1)] at hr
      cases hr

/-- A fold of one-byte poison writes into one block keeps `MemRen`, with a smaller exception list. -/
theorem MemRen.foldl_poison (b : BlockId) :
    ∀ (ys : List Nat) {Z : List (BlockId × Nat)} {mU mL : Mem}, MemRen ren δ extra Z mU mL →
      ∃ Z', (∀ c ∈ Z', c ∈ Z) ∧ MemRen ren δ extra Z'
        (ys.foldl (fun mm y => mm.writeBytes b y [Byte.poison]) mU)
        (ys.foldl (fun mm y => mm.writeBytes (ren b) y [Byte.poison]) mL)
  | [], Z, _, _, h => ⟨Z, fun _ hc => hc, h⟩
  | y :: ys, _, _, _, h => by
    have hw := h.writeBytes b y [Byte.poison]
    simp only [List.map_cons, List.map_nil, renByte_poison] at hw
    obtain ⟨Z', hZ', h'⟩ := MemRen.foldl_poison b ys hw
    exact ⟨Z', fun c hc => zDrop_sub (hZ' c hc), h'⟩

/-- **The poison mask after a copy keeps `MemRen`** (`Mem.maskCopied` on renamed pointers: the
offsets are the same, the destination block renamed). -/
theorem MemRen.maskCopied_ren (h : MemRen ren δ extra Z mU mL) (d s : PPtr) (ur : List Nat) :
    ∃ Z', (∀ c ∈ Z', c ∈ Z) ∧ MemRen ren δ extra Z' (mU.maskCopied d s ur)
      (mL.maskCopied (renPPtr ren d) (renPPtr ren s) ur) := by
  cases d with
  | val d' =>
    cases s with
    | val s' =>
      simp only [renPPtr, Mem.maskCopied, renPtr_off]
      generalize ur.map (fun y => d'.off.toNat + (y - s'.off.toNat)) = ys
      cases ys with
      | nil => exact ⟨Z, fun _ hc => hc, h⟩
      | cons y ys =>
        simp only [Mem.maskUnread, renPtr_blk]
        exact h.foldl_poison d'.blk (y :: ys)
    | noprov => exact ⟨Z, fun _ hc => hc, h⟩
    | poison => exact ⟨Z, fun _ hc => hc, h⟩
  | noprov => cases s <;> exact ⟨Z, fun _ hc => hc, h⟩
  | poison => cases s <;> exact ⟨Z, fun _ hc => hc, h⟩

end Equiv.Whole.StartLinkRen
