import Equiv.Whole.StartLinkRen
import LLVM2Lean.IR.Sem.Libc.Base

/-!
# `free`: the memory core under the address-free `MemRen`

The part of the `.env` arm's `free` case that sees only memories. The `EnvCase (QFn .free)` glue
(StartLinkStepEnvFree) consumes it after the `StRen`/`Rel` restatement. It follows the same split as
StartLinkPutsPair.

`free(p)` (`Libc.freeChecked`) does `deallocArg (← p.fixedR) p`, then `freeGuard` (the C++ checks
read the block's fixed fields and its liveness), then `Mem.free fam p`, then the callback cut.

* `MemRen.free_pair`: both sides free with **the same verdict** (the same error, or both succeed),
  and `MemRen` holds after with **the same `Z`** (`Z' = Z`, so `Z' ⊆ Z`). `keys` is carried through by
  `MemRen.free_ren`.
* `deallocArg_keep`, `deallocArg_null`: at a placed memory (`Mem.Placed`), `deallocArg` keeps a
  pointer at offset 0 of a non-null block, and the null pointer, **on each side by itself**. The two
  addresses are never compared.
* `addrOf_ne_zero_of_placed`: `freeExec_run`'s `hz` (HeapCallExec), per side.
* For any `PPtr` (poison, without provenance) the same holds by `MemRen.free_ren` itself.
* `renPtr_ne_null`, `MemRen.hfam_pair`, `MemRen.fixedOf_pair`, `MemRen.liveOf_pair`, `MemRen.livenessOf_pair`,
  `cxxMismatch_pair`, `cxxUnsettled_pair`, `MemRen.kind_pair`: the guard's reads (`fixedOf`, `liveOf`)
  agree but for the address, which the C++ checks do not read.

No address is paired, and there is no new hypothesis. `Placed` on each side is a named
`Prop` (linkedWf_stmt for the linked side).
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-! ## The free itself -/

/-- **`free` at a pointer under the renaming**: the same verdict, and `MemRen` after, with the same
exception cells `Z` (`MemRen.free_ren` at `.val q`). -/
theorem MemRen.free_pair (h : MemRen ren δ extra Z mU mL) (fam : Fam) (q : Ptr) :
    ExRel (MemRen ren δ extra Z) (mU.free fam (.val q)) (mL.free fam (.val (renPtr ren q))) :=
  h.free_ren fam (.val q)

/-- `free_pair` unfolded: the unlinked free fails exactly when the linked one does, with the same
error; on success the results are related by `MemRen` with the same `Z`. -/
theorem MemRen.free_cases (h : MemRen ren δ extra Z mU mL) (fam : Fam) (q : Ptr) :
    (∃ e, mU.free fam (.val q) = .error e ∧ mL.free fam (.val (renPtr ren q)) = .error e) ∨
    (∃ mU' mL', mU.free fam (.val q) = .ok mU' ∧ mL.free fam (.val (renPtr ren q)) = .ok mL' ∧
      MemRen ren δ extra Z mU' mL') := by
  have hp := h.free_pair fam q
  revert hp
  cases mU.free fam (.val q) with
  | error e =>
    cases mL.free fam (.val (renPtr ren q)) with
    | error e' => intro hp; cases hp; exact .inl ⟨e, rfl, rfl⟩
    | ok _ => intro hp; cases hp
  | ok mU' =>
    cases mL.free fam (.val (renPtr ren q)) with
    | error _ => intro hp; cases hp
    | ok mL' => intro hp; exact .inr ⟨mU', mL', rfl, rfl, hp⟩

/-! ## `deallocArg`, per side -/

/-- **`deallocArg` keeps a block's start** in a placed memory: offset 0 of a non-null block (whose
base address is nonzero, `Placed.base`), or a block that does not exist (`fixedOf = none`). -/
theorem deallocArg_keep {m : Mem} (hP : m.Placed) {q : Ptr} (hb : q.blk ≠ 0) (hoff : q.off = 0) :
    Libc.deallocArg (m.fixedOf q.blk) (.val q) = .val q := by
  unfold Mem.fixedOf
  cases hm : m.meta? q.blk with
  | none => simp [Libc.deallocArg, PPtr.addrF]
  | some k =>
    have hnz := (hP.base q.blk k hm hb).nonnull
    simp only [Option.map_some, Libc.deallocArg, PPtr.addrF, hoff, Option.some.injEq]
    refine ite_eq_right_of_eq_false _ _ (eq_false fun h0 => hnz ?_)
    have h0' : k.addr = 0 := by simpa using h0
    simp [h0']

/-- `deallocArg` keeps the null pointer, whatever the record. -/
theorem deallocArg_null (k : Option Fixed) :
    Libc.deallocArg k (.val Ptr.null) = .val Ptr.null := by
  simp only [Libc.deallocArg]
  split <;> rfl

/-- **`freeExec_run`'s `hz`, per side**: a pointer at offset 0 of a non-null block of a placed memory
is not at the address 0. -/
theorem addrOf_ne_zero_of_placed {m : Mem} (hP : m.Placed) {q : Ptr} (hb : q.blk ≠ 0)
    (hoff : q.off = 0) : m.addrOf q ≠ some 0 := by
  unfold Mem.addrOf
  cases hm : m.meta? q.blk with
  | none => simp
  | some k =>
    have hnz := (hP.base q.blk k hm hb).nonnull
    simp only [Option.map_some, hoff, ne_eq, Option.some.injEq]
    intro h0; apply hnz
    have h0' : k.addr = 0 := by simpa using h0
    simp [h0']

/-! ## The renamed pointer -/

theorem MemRen.renPtr_blk_ne_zero (h : MemRen ren δ extra Z mU mL) {q : Ptr} (hb : q.blk ≠ 0) :
    (renPtr ren q).blk ≠ 0 := by
  rw [renPtr_blk]; exact fun e => hb (h.ren_eq_zero.mp e)

/-- The renamed pointer is null exactly when the pointer is. -/
theorem MemRen.renPtr_eq_null (h : MemRen ren δ extra Z mU mL) (q : Ptr) :
    renPtr ren q = Ptr.null ↔ q = Ptr.null := by
  constructor
  · intro e
    have hb : ren q.blk = 0 := by simpa [Ptr.null] using congrArg Ptr.blk e
    have := h.ren_eq_zero.mp hb
    cases q; simp_all [renPtr, Ptr.null]
  · intro e; subst e; exact renPtr_null h.ren_zero

theorem MemRen.renPtr_ne_null (h : MemRen ren δ extra Z mU mL) {q : Ptr} (hq : q ≠ Ptr.null) :
    renPtr ren q ≠ Ptr.null := fun e => hq ((h.renPtr_eq_null q).mp e)

/-! ## The guard's reads -/

/-- **The fixed fields agree but for the address.** -/
theorem MemRen.fixedOf_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    (mU.fixedOf b = none ∧ mL.fixedOf (ren b) = none) ∨
      ∃ k kL, mU.fixedOf b = some k ∧ mL.fixedOf (ren b) = some kL ∧ kL = { k with addr := kL.addr } := by
  unfold Mem.fixedOf
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
  · rw [h1, h2]
    refine .inr ⟨k.fixed, kL.fixed, rfl, rfl, ?_⟩
    have e := hr.eq
    rw [e]

/-- The block kinds agree (`hfam`-style premises transfer). -/
theorem MemRen.kind_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    (mL.fixedOf (ren b)).map (·.kind) = (mU.fixedOf b).map (·.kind) := by
  rcases h.fixedOf_pair b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, e⟩
  · rw [h1, h2]
  · rw [h1, h2, e]; rfl

/-- `freeExec_run`'s `hfam` transfers from the unlinked block to the renamed one. -/
theorem MemRen.hfam_pair (h : MemRen ren δ extra Z mU mL) {b : BlockId}
    (hf : ∀ k fam, mU.fixedOf b = some k → k.kind = .heap fam → fam = .malloc) :
    ∀ k fam, mL.fixedOf (ren b) = some k → k.kind = .heap fam → fam = .malloc := by
  intro kL fam hL hk
  rcases h.fixedOf_pair b with ⟨_, h2⟩ | ⟨k, kL', h1, h2, e⟩
  · rw [h2] at hL; cases hL
  · rw [h2] at hL; cases hL
    exact hf k fam h1 (by rw [e] at hk; exact hk)

theorem MemRen.liveOf_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    mL.liveOf (ren b) = mU.liveOf b := by
  unfold Mem.liveOf
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp [hr.live]

/-- The liveness record agrees given the reuse premise (`check_rel`'s `hre`). -/
theorem MemRen.livenessOf_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId)
    (hre : ∀ k kL, mU.meta? b = some k → mL.meta? (ren b) = some kL →
      mL.reused kL = mU.reused k) :
    mL.livenessOf (ren b) = mU.livenessOf b := by
  unfold Mem.livenessOf
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    have e := hr.eq
    simp only [Option.map_some, Option.getD_some, hre k kL h1 h2]
    rw [e]

/-- The liveness's `live` field agrees, with no premise (the C++ checks read only it). -/
theorem MemRen.livenessOf_live_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    (mL.livenessOf (ren b)).live = (mU.livenessOf b).live := by
  unfold Mem.livenessOf
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; simp [hr.live]

/-- The C++ checks do not read the block's address, nor anything of the liveness but `live`. -/
theorem cxxMismatch_pair (dc : Decl) (fam : Fam) (size : Option Nat) (k : Fixed) (a : BitVec 64)
    (l l' : Mem.Liveness) (hl : l'.live = l.live) :
    Libc.cxxMismatch dc fam size { k with addr := a } l' = Libc.cxxMismatch dc fam size k l := by
  unfold Libc.cxxMismatch; rw [hl]

theorem cxxUnsettled_pair (dc : Decl) (fam : Fam) (k : Fixed) (a : BitVec 64)
    (l l' : Mem.Liveness) (hl : l'.live = l.live) :
    Libc.cxxUnsettled dc fam { k with addr := a } l' = Libc.cxxUnsettled dc fam k l := by
  unfold Libc.cxxUnsettled; rw [hl]

end Equiv.Whole.StartLinkRen
