import Equiv.Whole.UBFreeOracleIndepBMem
import Equiv.Whole.UBFreeOracleIndepARoute

/-!
# `check_ren` without `AllAlive`

(B)'s `UBFreeOracleIndepB.check_ren` (`UBFreeOracleIndepBMem.lean:48`) says that `Mem.check`
answers the same at two memories equal up to block addresses (`AddrRen`), up to the address of the
record it returns. It assumes `AllAlive m`: every non-null block alive. The one branch of
`Mem.check` (`IR/Memory/Mem.lean:964`) that reads addresses is `reusedRead`, which fires only on a
**dead** block (`Mem.reused`, `Mem.lean:528`). So it is enough that the *accessed* block is not dead:

* `check_ren_notDead`: `check_ren` with `AllAlive m` replaced by "the accessed block, if it exists,
  is not dead".
* `check_ren_vlive`: the same, from `VLive m (.ptr (.val q))`
  (`UBFreeOracleIndepARoute.lean`): the form (A)'s walk (d) uses, where
  the accessed pointer is a value that `InvOwn4` makes live. This is `check_reused_false` at
  both memories.

Rule 6 (`UBFreeOracleIndepARenExamples`): at a memory with a dead block whose addresses an alive
block has taken, a pointer to the alive block is `VLive` though `AllAlive` fails (so the new
lemma applies where `check_ren` does not), and a pointer into the dead block is not `VLive`: there
the conclusion is false, since a renaming that moves the alive block away turns `reusedRead` into
success.
-/

namespace Equiv.Whole.UBFreeOracleIndepARen

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute

set_option autoImplicit false

/-- **`check_ren` at a block that is not dead**: if the block `q` accesses either does not exist
or is not dead, `check` answers the same at renamed memories, up to the record's address. -/
theorem check_ren_notDead {m m' : Mem} (h : AddrRen m m') {q : Ptr}
    (hl : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) (n a : Nat) (acc : Mem.Access) :
    ∃ ad, m'.check q n a acc = (m.check q n a acc).map fun k => { k with addr := ad } := by
  by_cases h0 : q.blk = 0
  · exact ⟨0, by simp [Mem.check, h0, Mem.ub, Except.map]⟩
  rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, ad, h1, h2⟩
  · exact ⟨0, by simp [Mem.check, h0, h1, h2, Mem.ub, Except.map]⟩
  · have hk := hl k h1
    have hr : m.reused k = false := Mem.reused_of_live_ne hk
    have hr' : m'.reused { k with addr := ad } = false := Mem.reused_of_live_ne hk
    refine ⟨ad, ?_⟩
    unfold Mem.check
    simp only [h0, h1, h2, hr, hr', ite_false]
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      have hz : Mem.checkZero ({ k with addr := ad } : BlockMeta).fixed
          ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc =
          Mem.checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc := by
        unfold Mem.checkZero Mem.zeroRefused Mem.zeroRefusal; rfl
      rw [hz]
      cases Mem.checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ q a acc <;> rfl
    · simp only [hn, ite_false]
      simp only [BlockMeta.readOnly, BlockMeta.alignsFor]
      repeat' split
      all_goals first | rfl | simp_all [Mem.ub, Except.map]

/-- **`check_ren` at a live pointer** ((c1)): `check_ren` with `AllAlive m` replaced by
`VLive m (.ptr (.val q))`. -/
theorem check_ren_vlive {m m' : Mem} (h : AddrRen m m') {q : Ptr} (hv : VLive m (.ptr (.val q)))
    (n a : Nat) (acc : Mem.Access) :
    ∃ ad, m'.check q n a acc = (m.check q n a acc).map fun k => { k with addr := ad } := by
  exact check_ren_notDead h (fun k hk => by
    cases hv with
    | ptr _ hl =>
      obtain ⟨k', hk', hl'⟩ := hl
      rw [hk] at hk'
      cases hk'
      exact hl') n a acc

/-! ## Rule 6 (proved): where the new hypothesis is needed and where it is not enough -/

namespace UBFreeOracleIndepARenExamples

/-- A dead stack block at address 16, 8 bytes. -/
def kD : BlockMeta := { size := 8, align := 1, addr := 16, kind := .stack, live := .dead }
/-- An alive stack block at address `a`, 8 bytes. -/
def kA (a : BitVec 64) : BlockMeta := { size := 8, align := 1, addr := a, kind := .stack, live := .alive }

/-- Block 1 is dead; block 2, alive, has taken its addresses (both at 16). -/
def mR : Mem := { blocks := #[BlockMeta.null, kD, kA 16], contents := ∅, frames := [] }
/-- The same memory with block 2 moved to address 32, off block 1's range. -/
def mR' : Mem := { blocks := #[BlockMeta.null, kD, kA 32], contents := ∅, frames := [] }

theorem ren_mR : AddrRen mR mR' := by
  simp [AddrRen, Mem.blind, mR, mR', BlockMeta.blind, kD, kA]

def qD : Ptr := ⟨1, 0, []⟩
def qA : Ptr := ⟨2, 0, []⟩

/-- `check_ren`'s `AllAlive` fails at `mR` (block 1 is dead) ... -/
theorem not_allAlive_mR : ¬ AllAlive mR := by
  intro h
  have := h 1 kD rfl (by decide)
  simp [kD] at this

/-- ... while the pointer to the alive block is `VLive`, so `check_ren_vlive` applies to it. -/
theorem vLive_qA : VLive mR (.ptr (.val qA)) :=
  vLive_of_alive (k := kA 16) rfl rfl

example (n a : Nat) (acc : Mem.Access) :
    ∃ ad, mR'.check qA n a acc = (mR.check qA n a acc).map fun k => { k with addr := ad } :=
  check_ren_vlive ren_mR vLive_qA n a acc

/-- **Mutation**: the pointer into the dead block is not `VLive` ... -/
theorem not_vLive_qD : ¬ VLive mR (.ptr (.val qD)) :=
  not_vLive_dead (k := kD) rfl rfl

/-- ... and there the conclusion fails: a 1-byte read is `reusedRead` at `mR` (block 2 covers
block 1's addresses) and succeeds at the renamed `mR'`. -/
theorem check_qD : mR.check qD 1 1 .read = .error Mem.reusedRead ∧
    mR'.check qD 1 1 .read = .ok kD := by
  constructor <;> rfl

theorem not_check_ren_qD :
    ¬ ∃ ad, mR'.check qD 1 1 .read = (mR.check qD 1 1 .read).map fun k => { k with addr := ad } := by
  rintro ⟨ad, h⟩
  rw [check_qD.1, check_qD.2] at h
  cases h

end UBFreeOracleIndepARenExamples

end Equiv.Whole.UBFreeOracleIndepARen
