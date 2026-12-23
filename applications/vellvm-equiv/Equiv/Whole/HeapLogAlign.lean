import Equiv.Whole.RelocSet
import Equiv.Whole.GlueF4
import Equiv.Whole.RunHypF3Align

/-!
# The log invariant `HeapLogAlign`

The AA layer's log fact for relocated allocations lives next to `AdAA` and
`PlaceInvR`; `LiveF6` and the default instance are unchanged.

* `HeapLogAlign μ x m`: every allocation that `μ` maps to a `.heap .malloc` block of `m` and that is
  logged at `x` is logged with `GlueF4.mallocAlign`. With `HeapLogged` and
  `LogMatch` it gives `RelocSet ⊆ F6FullAA.RelocAid` (`RelocAidLink.relocAid_of_relocSet`).
* Carries, discharged at the AA producers:
  - `HeapLogAlign.step`, the generic one: a larger map, kept fixed fields (`FixedKept`), a larger log
    (`LogExt`), and the alignment of every entry that is new (a new map entry or a new log entry);
  - `HeapLogAlign.of_fixedKept`: the same map and log (`free`, by `RelF6Unnamed.fixedKept_free`;
    `popFrame`, by `GlueF6NullBlk.fixedKept_popFrame`; a store);
  - `HeapLogAlign.malloc`: a `malloc` maps a new id and logs it with `mallocAlign`
    (`GlueF4.logAfterLib`'s entry `⟨base, size, mallocAlign⟩`);
  - `HeapLogAlign.extend_nonmalloc`: an allocation of any other kind (`alloca`'s stack block),
    logged with any alignment.
* Rule 6 (section `examples`): the relocated `malloc` block of `PlaceInvRelocExamples` (Vellvm base
  `24`) logged with `mallocAlign` satisfies `HeapLogAlign` (`heapLogAlign_R`), and logged with
  alignment `16` it does not (`not_heapLogAlign_align16`).
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap)
open LLVM2Lean.IR (Mem BlockMeta BlockId)
open Equiv.Whole.GlueF3 (FixedKept)
open Equiv.Whole.RunHypF3 (VPos LogE LogExt)

set_option autoImplicit false

/-- **The log alignment of `malloc` blocks**: every allocation that `μ` maps to a `.heap .malloc`
block of `m` and that is logged at `x` is logged with `GlueF4.mallocAlign` (`logAfterLib`'s
entry). -/
def HeapLogAlign (μ : MemMap) (x : VPos) (m : Mem) : Prop :=
  ∀ aid b base k le, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.kind = .heap .malloc → x.log aid = some le → le.align = GlueF4.mallocAlign

/-! ## Carries -/

/-- **The generic carry**: a larger map, kept fixed fields, a larger log, and the alignment of
every entry that is new (an id not mapped before, or not logged before). -/
theorem HeapLogAlign.step {μ μ' : MemMap} {x x' : VPos} {m m' : Mem} (h : HeapLogAlign μ x m)
    (hle : μ.Le μ') (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hF : FixedKept m m') (hext : LogExt x.log x'.log)
    (hnew : ∀ aid b base k le, μ'.ι.blockOf aid = some (b, base) → m'.meta? b = some k →
      k.kind = .heap .malloc → x'.log aid = some le →
      (μ.ι.blockOf aid = none ∨ x.log aid = none) → le.align = GlueF4.mallocAlign) :
    HeapLogAlign μ' x' m' := by
  intro aid b base k le hb hk hkind hl
  cases h0 : μ.ι.blockOf aid with
  | none => exact hnew aid b base k le hb hk hkind hl (.inl h0)
  | some e =>
    cases hl0 : x.log aid with
    | none => exact hnew aid b base k le hb hk hkind hl (.inr hl0)
    | some le0 =>
      have he := hle.ι _ _ h0
      rw [hb] at he; cases he
      obtain ⟨k0, hk0⟩ := hmapped aid b base h0
      obtain ⟨k1, hk1, hfx⟩ := hF b k0 hk0
      rw [hk] at hk1; cases hk1
      have hkind0 : k0.kind = .heap .malloc := by
        rw [← hkind]; exact (congrArg LLVM2Lean.IR.Fixed.kind hfx).symm
      have hle0 := hext aid le0 hl0
      rw [hl] at hle0; cases hle0
      exact h aid b base k0 le h0 hk0 hkind0 hl0

/-- **The same map and log, fixed fields kept** (`free`, `popFrame`, a store). -/
theorem HeapLogAlign.of_fixedKept {μ : MemMap} {x x' : VPos} {m m' : Mem} (h : HeapLogAlign μ x m)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hF : FixedKept m m') (hlog : x'.log = x.log) : HeapLogAlign μ x' m' :=
  h.step (MemMap.Le.refl μ) hmapped hF (by rw [hlog]; exact fun _ _ h => h)
    fun _ _ _ _ _ hb _ _ hl hn => by
      rcases hn with hn | hn
      · rw [hn] at hb; cases hb
      · rw [hlog, hn] at hl; cases hl

/-- **`malloc`**: the new id `aid` mapped to block `b` and logged with `mallocAlign`
(`GlueF4.logAfterLib`'s entry `⟨base, size, mallocAlign⟩`). -/
theorem HeapLogAlign.malloc {μ : MemMap} {x x' : VPos} {m m' : Mem} {aid : N} {b : BlockId}
    {base : Z} {n : Nat} {le0 : LogE} (h : HeapLogAlign μ x m) (hfresh : μ.ι.blockOf aid = none)
    (hvo : μ.vo aid = false)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hF : FixedKept m m') (hlog : x'.log = fun a => if a = aid then some le0 else x.log a)
    (hext : LogExt x.log x'.log) (hal : le0.align = GlueF4.mallocAlign) :
    HeapLogAlign (μ.extend aid b base n) x' m' :=
  h.step (MemMap.le_extend hfresh hvo b base n) hmapped hF hext
    fun a _ _ _ le hb _ _ hl hn => by
      by_cases ha : a = aid
      · subst ha; rw [hlog] at hl; simp only [ite_true, Option.some.injEq] at hl; rw [← hl]; exact hal
      · rcases hn with hn | hn
        · simp only [MemMap.extend, ha, ite_false] at hb; rw [hn] at hb; cases hb
        · rw [hlog] at hl; simp only [ha, ite_false] at hl; rw [hn] at hl; cases hl

/-- **An allocation of another kind** (`alloca`'s stack block): the new id `aid` mapped to block `b`,
which is not a `malloc` block, logged with any entry. -/
theorem HeapLogAlign.extend_nonmalloc {μ : MemMap} {x x' : VPos} {m m' : Mem} {aid : N}
    {b : BlockId} {base : Z} {n : Nat} (h : HeapLogAlign μ x m) (hfresh : μ.ι.blockOf aid = none)
    (hvo : μ.vo aid = false)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hF : FixedKept m m') (hkb : ∀ k, m'.meta? b = some k → k.kind ≠ .heap .malloc)
    (hlog : ∀ a, a ≠ aid → x'.log a = x.log a) (hext : LogExt x.log x'.log) :
    HeapLogAlign (μ.extend aid b base n) x' m' :=
  h.step (MemMap.le_extend hfresh hvo b base n) hmapped hF hext
    fun a b' _ k _ hb hk hkind hl hn => by
      by_cases ha : a = aid
      · subst ha
        simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact absurd hkind (hkb k hk)
      · rcases hn with hn | hn
        · simp only [MemMap.extend, ha, ite_false] at hb; rw [hn] at hb; cases hb
        · rw [hlog a ha, hn] at hl; cases hl

/-! ## Rule 6 -/

section examples

open Equiv.Whole.RelF6.PlaceInvRelocExamples (μR relocAddr blockOf_μR)

/-- A `4`-byte alive `malloc` block at LLVM2Lean address `relocAddr`, `16`-aligned. -/
def heapR : Mem :=
  Equiv.Ops.MemF3Examples.mem1
    { Equiv.Ops.MemF3Examples.blk (.heap .malloc) with addr := BitVec.ofInt 64 relocAddr, align := 16 }

/-- The same block as an `alloca`'s stack block. -/
def stackR : Mem :=
  Equiv.Ops.MemF3Examples.mem1
    { Equiv.Ops.MemF3Examples.blk .stack with addr := BitVec.ofInt 64 relocAddr, align := 16 }

/-- Allocation `3` logged at base `24`, `4` bytes, alignment `al`. -/
def logR (al : N) : N → Option LogE :=
  fun a => if a = N.ofNat 3 then some ⟨Z.ofInt 24, 4, al⟩ else none

/-- `x` with log `logR al`. -/
def posR (x : VPos) (al : N) : VPos := { x with log := logR al }

theorem relocSet_heapR : RelocSet μR heapR (N.ofNat 3) :=
  ⟨1, Z.ofInt 24, _, by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl, rfl, rfl, by decide⟩

/-- **Instance**: the relocated block logged with `mallocAlign`. -/
theorem heapLogAlign_R (x : VPos) : HeapLogAlign μR (posR x GlueF4.mallocAlign) heapR := by
  intro aid b base k le hb _ _ hl
  obtain ⟨rfl, -, -⟩ := blockOf_μR hb
  simp only [posR, logR, ite_true, Option.some.injEq] at hl
  rw [← hl]

/-- **Mutation**: the relocated block logged with alignment `16`. -/
theorem not_heapLogAlign_align16 (x : VPos) : ¬ HeapLogAlign μR (posR x 16) heapR := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ ⟨Z.ofInt 24, 4, 16⟩
    (by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl) rfl rfl (by simp [posR, logR])
  revert this; decide

end examples

end Equiv.Whole.RelF6.Reloc
