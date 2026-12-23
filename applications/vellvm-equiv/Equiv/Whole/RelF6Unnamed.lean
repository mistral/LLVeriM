import Equiv.Whole.RelF6Defs
import Equiv.Whole.GlueF3
import Equiv.Whole.GlueF6NullBlk
import LLVM2Lean.IR.CallKept.WfIntrinsic

/-!
# F6 block relations: `UnnamedOk6` across every memory step

`RelF6.UnnamedOk6 q μ st mem` (F6's single text for the `unnamed` side condition `hun`, re-exported
by `GlueF6Step`): every block that `μ` maps and that LLVM2Lean marks `unnamed` is the block of an
`unnamed_addr` constant global or function of `q` (`F6.UnnamedAid`, read at the Vellvm state `st`).
The block relations `AtBlockF6`/`MidBlockF6`/`AtTermF6` carry it next to `GlueF4.ConstGlobals`.
This file has its keep lemmas, so that every step of the relation keeps it; its entry is
`GlueF6Unnamed`.

**Why it is kept.**
* `unnamed` is a field of `Fixed`, so a step that keeps every block's fixed fields
  (`GlueF3.FixedKept`) keeps `unnamedAt` of every old block. Every LLVM2Lean memory operation of F6
  either does that or also appends one block (`alloca`, `malloc`) whose `unnamed` is `false`.
* `UnnamedAid` reads the Vellvm state only through its global environment `st.2.2`, which no F6
  step changes after the entry (`UnnamedOk6.of_genv`).

**Results, per class of step**

| step | lemma |
|---|---|
| any step keeping the fixed fields, map extended, new blocks not `unnamed` | `UnnamedOk6.step` |
| any step keeping the fixed fields, same map | `UnnamedOk6.fixedKept` |
| any step keeping every block's record | `UnnamedOk6.of_meta` |
| Vellvm state change with the same global environment | `UnnamedOk6.of_genv` |
| `alloca` | `unnamedOk6_alloca` |
| `malloc` | `unnamedOk6_malloc` |
| `free` | `unnamedOk6_free` |
| `escape`, `ptrtoint` | `unnamedOk6_escape` |
| `setLive` (lifetime markers) | `unnamedOk6_setLive` |
| `store` / `writeBytes` / `memcpy` / `memmove` | `unnamedOk6_store` / `_writeBytes` / `_memcpy` / `_memmove` |
| `pushFrame` (call) | `unnamedOk6_pushFrame` |
| `popFrame` (return) | `unnamedOk6_popFrame` |

`MemRel.mapped` (from `MemF6.inv.rel`) is the `hmap` premise of the keep lemmas. The fixed-field
lemmas `fixedKept_*` per operation are `GlueF6NullBlk`'s (one copy); this file adds `fixedKept_free`
and `fixedKept_of_blocks`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap VState)
open Equiv.Whole.GlueF3 (FixedKept)
open Equiv.Whole.GlueF6NullBlk (fixedKept_modifyMeta fixedKept_escape fixedKept_setLive
  fixedKept_popFrame fixedKept_alloc fixedKept_alloca fixedKept_malloc)
open Equiv.Whole.F6 (UnnamedAid)
open Equiv.Whole.RelF6 (UnnamedOk6)

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF6Unnamed

/-! ## Keep lemmas -/

/-- **A step keeps `UnnamedOk6`** when it keeps the fixed fields of every block (`hK`), extends the
map (`hle`), keeps the global environment, and no block it newly maps is `unnamed` (`hnew`). The
blocks `μ` maps exist (`hmap`, `MemRel.mapped`). -/
theorem UnnamedOk6.step {q : mcfg dtyp} {μ μ' : MemMap} {st : FusedS} {m m' : Mem}
    (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hle : μ.Le μ') (hK : FixedKept m m')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      m'.unnamedAt b = false) :
    UnnamedOk6 q μ' st m' := by
  intro aid b base hb hu
  cases ho : μ.ι.blockOf aid with
  | none => rw [hnew aid b base ho hb] at hu; cases hu
  | some e =>
    obtain ⟨b0, base0⟩ := e
    have he := hle.ι aid _ ho
    rw [hb] at he
    cases he
    obtain ⟨k, hk⟩ := hmap aid b base ho
    obtain ⟨k', hk', e⟩ := hK b k hk
    have : k'.unnamed = k.unnamed := congrArg Fixed.unnamed e
    refine h aid b base ho ?_
    simp only [Mem.unnamedAt, hk, hk', Option.map_some, Option.getD_some] at hu ⊢
    rw [← this]; exact hu

/-- **`UnnamedOk6` under the same map** (a step that maps no new Vellvm allocation). -/
theorem UnnamedOk6.fixedKept {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m m' : Mem} (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hK : FixedKept m m') : UnnamedOk6 q μ st m' :=
  UnnamedOk6.step h hmap (MemMap.Le.refl μ) hK fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2

/-- **`UnnamedOk6` reads the Vellvm state only through its global environment** (`UnnamedAid`
reads `st.2.2`). -/
theorem UnnamedOk6.of_genv {q : mcfg dtyp} {μ : MemMap} {st st' : FusedS}
    {m : Mem} (h : UnnamedOk6 q μ st m) (he : st'.2.2 = st.2.2) : UnnamedOk6 q μ st' m := by
  intro aid b base hb hu
  obtain ⟨n, gv, c, hs, hl, hp⟩ := h aid b base hb hu
  exact ⟨n, gv, c, hs, he ▸ hl, hp⟩

/-- `UnnamedOk6` depends on `μ` only through `ι`. -/
theorem UnnamedOk6.of_ι {q : mcfg dtyp} {μ μ' : MemMap} {st : FusedS} {m : Mem}
    (h : UnnamedOk6 q μ st m) (hι : μ'.ι = μ.ι) : UnnamedOk6 q μ' st m :=
  fun aid b base hb => h aid b base (hι ▸ hb)

/-- `UnnamedOk6` reads only the blocks' records. -/
theorem UnnamedOk6.of_meta {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m m' : Mem} (h : UnnamedOk6 q μ st m) (hm : ∀ b, m'.meta? b = m.meta? b) :
    UnnamedOk6 q μ st m' := by
  intro aid b base hb hu
  refine h aid b base hb ?_
  simp only [Mem.unnamedAt, hm] at hu ⊢; exact hu

/-! ## Fixed fields per operation

The per-operation `fixedKept_*` lemmas are `GlueF6NullBlk`'s (opened above); this file adds `free`
and the block-array form. -/

theorem fixedKept_free {m m' : Mem} {fam : Fam} {p : PPtr} (h : m.free fam p = .ok m') :
    FixedKept m m' := by
  cases p with
  | poison => cases h
  | noprov a0 r0 s0 =>
    simp only [Mem.free] at h
    split at h
    · cases h; exact FixedKept.refl m
    · cases h
  | val q0 =>
    simp only [Mem.free] at h
    split at h
    · cases h; exact FixedKept.refl m
    · split at h
      · cases h
      · split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        cases h; exact fixedKept_setLive m _ .freed

/-- A step that keeps the block records keeps `FixedKept`. -/
theorem fixedKept_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : FixedKept m m' :=
  fun b k hk => ⟨k, by simp only [Mem.meta?, h]; exact hk, rfl⟩

/-! ## New blocks -/

/-- **`alloca`'s new block is not `unnamed`.** -/
theorem unnamed_alloca_new {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) : m'.unnamedAt p.blk = false := by
  obtain ⟨fr, frs, x, -, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok h
  simp [Mem.unnamedAt, Mem.meta?]

/-- **`malloc`'s new block is not `unnamed`** (a failed `malloc` returns `null` and allocates
nothing). -/
theorem unnamed_malloc_new {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam size align s c = .ok (p, m')) (hp : p ≠ Ptr.null) :
    m'.unnamedAt p.blk = false := by
  obtain ⟨-, -, ⟨a, ha⟩, -⟩ := Mem.malloc_fresh h hp
  simp [Mem.unnamedAt, ha]

/-! ## Per-operation keep lemmas

`hmap` is `MemRel.mapped` at the step's start (`(hM : MemF6 μ σ m).inv.rel.mapped`). For `alloca`
and `malloc`, `hnew` says that the map `μ'` after the step maps a new allocation only to the new
block (the Vellvm allocation the step relates to it). -/

/-- **`alloca`**: `μ'` extends `μ` and maps new allocations only to `p.blk`. -/
theorem unnamedOk6_alloca {q : mcfg dtyp} {μ μ' : MemMap} {st : FusedS}
    {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (ha : m.alloca size align d c = .ok (p, m')) (hle : μ.Le μ')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      b = p.blk) :
    UnnamedOk6 q μ' st m' :=
  UnnamedOk6.step h hmap hle (fixedKept_alloca ha) fun aid b base h1 h2 => by
    rw [hnew aid b base h1 h2]; exact unnamed_alloca_new ha

/-- **`malloc`**: `μ'` extends `μ` and maps new allocations only to `p.blk`, and only
when `malloc` succeeded (`p ≠ null`). -/
theorem unnamedOk6_malloc {q : mcfg dtyp} {μ μ' : MemMap} {st : FusedS}
    {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr} (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (ha : m.malloc fam size align s c = .ok (p, m')) (hle : μ.Le μ')
    (hnew : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      p ≠ Ptr.null ∧ b = p.blk) :
    UnnamedOk6 q μ' st m' :=
  UnnamedOk6.step h hmap hle (fixedKept_malloc ha) fun aid b base h1 h2 => by
    obtain ⟨hp, rfl⟩ := hnew aid b base h1 h2
    exact unnamed_malloc_new ha hp

/-- **`free`**, at the same map. -/
theorem unnamedOk6_free {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {m m' : Mem}
    {fam : Fam} {p : PPtr} (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hf : m.free fam p = .ok m') : UnnamedOk6 q μ st m' :=
  UnnamedOk6.fixedKept h hmap (fixedKept_free hf)

/-- **`escape`** (`ptrtoint`), at the same map. -/
theorem unnamedOk6_escape {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {m : Mem}
    (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (b : BlockId) : UnnamedOk6 q μ st (m.escape b) :=
  UnnamedOk6.fixedKept h hmap (fixedKept_escape m b)

/-- **`setLive`** (lifetime markers), at the same map. -/
theorem unnamedOk6_setLive {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {m : Mem}
    (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (b : BlockId) (l : Live) : UnnamedOk6 q μ st (m.setLive b l) :=
  UnnamedOk6.fixedKept h hmap (fixedKept_setLive m b l)

/-- **`store`**: the block records are unchanged. -/
theorem unnamedOk6_store {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {m m' : Mem}
    {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : UnnamedOk6 q μ st m)
    (hs : m.store t p v a = .ok m') : UnnamedOk6 q μ st m' :=
  UnnamedOk6.of_meta h fun b => by simp only [Mem.meta?, (Mem.store_meta hs).1]

/-- **`writeBytes`**: the block records are unchanged. -/
theorem unnamedOk6_writeBytes {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m : Mem} (h : UnnamedOk6 q μ st m) (b : BlockId) (o : Nat) (bs : List Byte) :
    UnnamedOk6 q μ st (m.writeBytes b o bs) :=
  UnnamedOk6.of_meta h fun b' => Mem.meta?_writeBytes m b o bs b'

/-- **`memcpy`**: the block records are unchanged. -/
theorem unnamedOk6_memcpy {q : mcfg dtyp} {μ : MemMap} {st : FusedS} {m m' : Mem}
    {d s : PPtr} {len : Nat} (h : UnnamedOk6 q μ st m) (hs : m.memcpy d s len = .ok m') :
    UnnamedOk6 q μ st m' :=
  UnnamedOk6.of_meta h fun b => by simp only [Mem.meta?, CallKept.memcpy_blocks hs]

/-- **`memmove`**: the block records are unchanged. -/
theorem unnamedOk6_memmove {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m m' : Mem} {d s : PPtr} {len : Nat} (h : UnnamedOk6 q μ st m)
    (hs : m.memmove d s len = .ok m') : UnnamedOk6 q μ st m' :=
  UnnamedOk6.of_meta h fun b => by simp only [Mem.meta?, CallKept.memmove_blocks hs]

/-- **`pushFrame`** (a call's entry): the block records are unchanged. -/
theorem unnamedOk6_pushFrame {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m : Mem} (h : UnnamedOk6 q μ st m) : UnnamedOk6 q μ st m.pushFrame :=
  UnnamedOk6.of_meta h fun b => Mem.meta?_pushFrame m b

/-- **`popFrame`** (a return), at the same map or one with the same `ι`
(`UnnamedOk6.of_ι`). -/
theorem unnamedOk6_popFrame {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m m' : Mem} (h : UnnamedOk6 q μ st m)
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hp : m.popFrame = .ok m') : UnnamedOk6 q μ st m' :=
  UnnamedOk6.fixedKept h hmap (fixedKept_popFrame hp)

/-- **`popFrame`** without `MemRel.mapped`: the pop changes only `live` (`Mem.meta?_popFrame`), so
every block's `unnamed` flag is the same before and after (the `ConstGlobals` analogue is
`GlueF4.constGlobals_popFrame`). -/
theorem unnamedOk6_pop {q : mcfg dtyp} {μ : MemMap} {st : FusedS}
    {m m' : Mem} (h : UnnamedOk6 q μ st m) (hp : m.popFrame = .ok m') : UnnamedOk6 q μ st m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hp
  intro aid b base hb hu
  refine h aid b base hb ?_
  simp only [Mem.unnamedAt, Mem.meta?_popFrame hf hp, Option.map_map] at hu ⊢
  cases hk : m.meta? b with
  | none => rw [hk] at hu; cases hu
  | some k =>
    rw [hk] at hu
    by_cases hm : b ∈ fr.blks <;> simpa [hm] using hu

end Equiv.Whole.RelF6Unnamed
