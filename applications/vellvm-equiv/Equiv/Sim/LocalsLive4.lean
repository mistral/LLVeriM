import Equiv.Sim.InstrF3Code

/-!
# F4's locals invariant: `LocalsLive4`

F3's `InstrF3.LocalsLive` says every pointer leaf of a local (except `argv`) is a live stack pointer
(`LiveStackPtr`) or has empty provenance. F4 adds two sources of pointers:

* **`malloc`** returns a pointer into a fresh heap block; `getelementptr`, φ and `select` copy and move
  it, and `free` makes its block `freed` while locals may still hold it (a dangling pointer is legal
  until it is used; an access through it is UB on both sides).
* **A global's address** `@g` (`FragmentX.atomX 4`'s `EXP_Ident (ID_Global g)`): Vellvm reads it from
  the global environment (`Runner.gread`), LLVM2Lean evaluates `Const.global g 0` from
  `s.addrs.globals[g]` (`Sem/Operand.lean:505`). Its block is of kind `global` or `const`, alive and
  never hidden; it carries no initialiser padding, because F4's global types are padding-free
  (`FragmentX.globalOk`'s `padFree`, which excludes D-0027).

So a pointer leaf of a local is now `LivePtr4`: a live stack pointer, a **heap pointer** (`HeapPtr`:
a mapped allocation whose block is a heap block of any family, with **no liveness conjunct**), a
**global pointer** (`GlobalPtr`), or a pointer with empty provenance. `LocalsLive4` is `LocalsLive`
with `LivePtr4`. It is weaker than `LocalsLive` (`LocalsLive4.of3`), so every F3 code step lifts.

**Upkeep.** `LocalsLive4.mono` holds across any step that extends `μ`, keeps the frames' blocks in
frames, and keeps every block record (`MetaKeep4`). The exception is a heap block's record, which
may change as long as its kind stays the same: `free` sets `live := .freed` and nothing else. That
covers `load`, `store`, `getelementptr` and pure operations (records kept exactly,
`MetaKeep4.of_eq`), `free` (a heap record's `live` changes), and the memory intrinsics.
`LocalsLive4.add_heap` is the `malloc` result: a fresh heap block at an extended `μ'`.

**Not here.** `free`'s argument needs more than `HeapPtr`: it must be a `malloc` root of the running
activation (offset 0, `NofreeYoung`). That is `HeapRoots.RootsInv`, a separate invariant on the
`mallocRoots` locals. `HeapPtr` is deliberately weaker, because it has
 to hold of every pointer leaf, interior pointers made by `getelementptr` included.

**Globals.** `GlobalsLive4 μ m genv s` relates each LLVM2Lean global `g` of `m` to Vellvm's binding
of its name in `genv`. The two pointers are related by `PtrRel` and the Vellvm one is a `GlobalPtr`.
It is `GlueF4.GlobalsInv` (indexed by LLVM2Lean's globals rather than Vellvm's `m_globals`) plus
the block facts. `initModule` fixes both sides, and the block records of global blocks never change
(`GlobalsLive4.mono`).

Duplication: the opens are `InstrF3`'s.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who)
set_option autoImplicit false

namespace Equiv.Sim.LocalsLive4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Pointers -/

/-- **A heap pointer**: an allocation's pointer (`PtrRel.alloc`) whose LLVM2Lean block is a heap
block (any family), with no initialiser padding. It has no liveness conjunct (module docstring): a
local may hold a pointer to a `freed` block, and an access through it is UB on both sides
(`BlockExcused` does not excuse `freed`). -/
def HeapPtr (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta)
    (fam : LLVM2Lean.IR.Fam),
    p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    k.kind = .heap fam ∧ ∀ o, μ.pad b o = false

/-- **A global pointer**: an allocation's pointer whose LLVM2Lean block is an alive, visible block
of kind `global` or `const` (a `constant` global; a write to it is D-0008, excused by
`BlockExcused`'s read-only disjunct and excluded by RunHypF4's NoConstWrite), with no initialiser
padding (F4's `padFree`, D-0027). -/
def GlobalPtr (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
    ∀ o, μ.pad b o = false

/-- **A pointer F4's locals may hold**: a live stack pointer, a heap pointer, a global pointer, or
a pointer with empty provenance (`null`, or a `getelementptr` off it; LLVM2Lean's null block under
`NoNoprov`). -/
def LivePtr4 (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  LiveStackPtr μ m p ∨ HeapPtr μ m p ∨ GlobalPtr μ m p ∨ p.2 = some []

/-- **F4's locals invariant**: `InstrF3.LocalsLive` with `LivePtr4` for each pointer leaf of a
local other than `ex` (`@main`'s `argv`), and no provenance-free pointer in `ρ`. -/
def LocalsLive4 (μ : MemMap) (m : LLVM2Lean.IR.Mem) (ex : Option local_id) (l : local_env)
    (ρ : Env) : Prop :=
  (∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v → LivePtr4 μ m p) ∧
  NoNoprov ρ

/-! ## From F3 -/

theorem LivePtr4.of3 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LiveStackPtr μ m p ∨ p.2 = some []) : LivePtr4 μ m p :=
  h.elim .inl (fun h => .inr (.inr (.inr h)))

/-- **F3's invariant is F4's**: every F3 code step lifts (`CodeOk4.of3`). -/
theorem LocalsLive4.of3 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive μ m ex l ρ) : LocalsLive4 μ m ex l ρ :=
  ⟨fun x v hx hex p hp => LivePtr4.of3 (h.1 x v hx hex p hp), h.2⟩

/-- **Back to F3** when no leaf is a heap or global pointer: F3's lemmas (`op_sim3`, `alloca_sim3`)
apply to such locals. -/
theorem LocalsLive4.to3 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive4 μ m ex l ρ)
    (hs : ∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v →
      ¬ HeapPtr μ m p ∧ ¬ GlobalPtr μ m p) :
    LocalsLive μ m ex l ρ := by
  refine ⟨fun x v hx hex p hp => ?_, h.2⟩
  have hn := hs x v hx hex p hp
  rcases h.1 x v hx hex p hp with h' | h' | h' | h'
  · exact .inl h'
  · exact absurd h' hn.1
  · exact absurd h' hn.2
  · exact .inr h'

/-! ## Upkeep -/

/-- **The block records a step keeps** (`LocalsLive4.mono`): every record stays the same, except
that a heap block's record may change if its kind does not (`free` sets its `live`). -/
def MetaKeep4 (m m' : LLVM2Lean.IR.Mem) : Prop :=
  ∀ b k, m.meta? b = some k → m'.meta? b = some k ∨
    ∃ (fam : LLVM2Lean.IR.Fam) (k' : LLVM2Lean.IR.BlockMeta),
      k.kind = .heap fam ∧ m'.meta? b = some k' ∧ k'.kind = k.kind

theorem MetaKeep4.of_eq {m m' : LLVM2Lean.IR.Mem}
    (h : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : MetaKeep4 m m' :=
  fun b k hk => .inl (h b k hk)

theorem MetaKeep4.refl (m : LLVM2Lean.IR.Mem) : MetaKeep4 m m := MetaKeep4.of_eq fun _ _ h => h

/-- A non-heap block's record is kept exactly. -/
theorem MetaKeep4.nonheap {m m' : LLVM2Lean.IR.Mem} (h : MetaKeep4 m m') {b : LLVM2Lean.IR.BlockId}
    {k : LLVM2Lean.IR.BlockMeta} (hk : m.meta? b = some k)
    (hn : ∀ fam, k.kind ≠ .heap fam) : m'.meta? b = some k := by
  rcases h b k hk with h' | ⟨fam, -, hf, -, -⟩
  · exact h'
  · exact absurd hf (hn fam)

theorem LivePtr4.mono {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtr4 μ m p) (hle : μ.Le μ') (hmeta : MetaKeep4 m m')
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks) :
    LivePtr4 μ' m' p := by
  rcases h with h | h | h | h
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, ⟨fr, hfr0, hbf⟩, hp⟩ := h
    have hk' := hmeta.nonheap hk (fun fam e => by rw [hs] at e; cases e)
    exact .inl ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hk', hs, hl, hh, hfr fr hfr0 b hbf,
      fun o => hle.pad ▸ hp o⟩
  · obtain ⟨addr, aid, b, base, k, fam, rfl, hb, hk, hs, hp⟩ := h
    rcases hmeta b k hk with h' | ⟨-, k', -, hk', hkk⟩
    · exact .inr (.inl ⟨addr, aid, b, base, k, fam, rfl, hle.ι _ _ hb, h', hs,
        fun o => hle.pad ▸ hp o⟩)
    · exact .inr (.inl ⟨addr, aid, b, base, k', fam, rfl, hle.ι _ _ hb, hk', hkk.trans hs,
        fun o => hle.pad ▸ hp o⟩)
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hp⟩ := h
    have hk' := hmeta.nonheap hk (fun fam e => by rcases hs with hs | hs <;> rw [hs] at e <;> cases e)
    exact .inr (.inr (.inl ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hk', hs, hl, hh,
      fun o => hle.pad ▸ hp o⟩))
  · exact .inr (.inr (.inr h))

/-- **`LocalsLive4` is monotone** (module docstring): under `μ ≤ μ'`, `MetaKeep4` and the frames'
blocks kept in frames. `load`/`store`/`getelementptr` keep it with `μ' = μ` and
`MetaKeep4.of_eq`, `free` with `μ' = μ` and a heap record changed. -/
theorem LocalsLive4.mono {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive4 μ m ex l ρ) (hle : μ.Le μ')
    (hmeta : MetaKeep4 m m')
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks) :
    LocalsLive4 μ' m' ex l ρ :=
  ⟨fun x v hx hex p hp => (h.1 x v hx hex p hp).mono hle hmeta hfr, h.2⟩

/-- **A new local whose pointer leaves are `LivePtr4`** keeps `LocalsLive4`. -/
theorem LocalsLive4.add {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val} (h : LocalsLive4 μ m ex l ρ)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LivePtr4 μ m p)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive4 μ m ex (Maps.add x v l) (ρ.push w) := by
  refine ⟨fun y u hy hey p hp => ?_, fun u hu => ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · exact hw

/-- A step that adds no local, with `ρ` pushed a value with no provenance-free pointer. -/
theorem LocalsLive4.push {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {w : Val} (h : LocalsLive4 μ m ex l ρ)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) : LocalsLive4 μ m ex l (ρ.push w) := by
  refine ⟨h.1, fun u hu => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact h.2 u hu
  · exact hw

/-- **`malloc`'s result** (for `mallocCall_sim4`): after a step that extends `μ` to `μ'`
(mapping the new allocation `aid` to the heap block `b`), keeps the old records (`MetaKeep4`) and
the frames' blocks, the local `x` bound to `(addr, some [aid])` keeps `LocalsLive4`. The block has
no padding: `μ.pad` names only pre-existing global blocks (`MemF3.padG`, `MemMap.PadOf`). -/
theorem LocalsLive4.add_heap {μ μ' : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {w : Val} (h : LocalsLive4 μ m ex l ρ) (hle : μ.Le μ')
    (hmeta : MetaKeep4 m m')
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {addr base : Z} {k : LLVM2Lean.IR.BlockMeta}
    {fam : LLVM2Lean.IR.Fam} (hb : μ'.ι.blockOf aid = some (b, base)) (hk : m'.meta? b = some k)
    (hkind : k.kind = .heap fam) (hpad : ∀ o, μ'.pad b o = false)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) (x : local_id) :
    LocalsLive4 μ' m' ex (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l)
      (ρ.push w) :=
  (h.mono hle hmeta hfr).add (fun _ p hp => by
    rw [ptrIn_vptr hp]
    exact .inr (.inl ⟨addr, aid, b, base, k, fam, rfl, hb, hk, hkind, hpad⟩)) hw

/-- **`MetaKeep4` from `Mem.free`'s shape**: every record stays, with the same
kind, and a non-heap record exactly. -/
theorem MetaKeep4.of_kind {m m' : LLVM2Lean.IR.Mem}
    (h : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k'.kind = k.kind ∧
      ((∀ fam, k.kind ≠ .heap fam) → k' = k)) : MetaKeep4 m m' := by
  intro b k hk
  obtain ⟨k', hk', hkind, hne⟩ := h b k hk
  by_cases hh : ∃ fam, k.kind = .heap fam
  · obtain ⟨fam, hf⟩ := hh
    exact .inr ⟨fam, k', hf, hk', hkind⟩
  · have : k' = k := hne (fun fam e => hh ⟨fam, e⟩)
    subst this; exact .inl hk'

/-- **`malloc`'s result at `MemInv.malloc`'s extension** (the form of `add_heap`): `μ'` is
`μ.extend aid b addr n` with `aid` fresh, so the new pointer is the block `b` from `addr`. -/
theorem LocalsLive4.add_heap_extend {μ : MemMap} {m m' : LLVM2Lean.IR.Mem}
    {ex : Option local_id} {l : local_env} {ρ : Env} {w : Val} (h : LocalsLive4 μ m ex l ρ)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {addr : Z} {n : Nat}
    (hle : μ.Le (μ.extend aid b addr n)) (hmeta : MetaKeep4 m m')
    (hfr : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m'.frames, b ∈ fr'.blks)
    {k : LLVM2Lean.IR.BlockMeta} {fam : LLVM2Lean.IR.Fam} (hk : m'.meta? b = some k)
    (hkind : k.kind = .heap fam) (hpad : ∀ o, μ.pad b o = false)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) (x : local_id) :
    LocalsLive4 (μ.extend aid b addr n) m' ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) (ρ.push w) :=
  h.add_heap hle hmeta hfr (base := addr) (by simp [MemMap.extend]) hk hkind hpad hw x

/-- **`malloc`'s result, straight from `Mem.malloc`** (for
`mallocCall_sim4`): at `MemInv.malloc`'s extension `μ.extend aid q.blk addr n` with `aid` fresh and
`m'` from a successful, non-null `Mem.malloc`, the local `x` bound to `(addr, some [aid])` keeps
`LocalsLive4`. The block record, the old records and the frames come from `Mem.malloc_fresh`; the
padding from `μ.pad` naming only existing blocks (`MemF3.padG`'s shape). -/
theorem LocalsLive4.add_malloc {μ : MemMap} {m m' : LLVM2Lean.IR.Mem}
    {ex : Option local_id} {l : local_env} {ρ : Env} {w : Val} (h : LocalsLive4 μ m ex l ρ)
    {aid : N} (haid : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false) {addr : Z} {n : Nat}
    {fam : LLVM2Lean.IR.Fam} {size al c : Nat} {ok : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.malloc fam size al ok c = .ok (q, m')) (hq : q ≠ LLVM2Lean.IR.Ptr.null)
    (hpadG : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) (x : local_id) :
    LocalsLive4 (μ.extend aid q.blk addr n) m' ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) (ρ.push w) := by
  obtain ⟨-, hfresh, ⟨a, hk⟩, hother, hfr, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hq
  have hmeta : MetaKeep4 m m' := MetaKeep4.of_eq fun b k hb => by
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hb; cases hb
    rw [hother b hne]; exact hb
  refine h.add_heap_extend (MemMap.le_extend haid hvo _ _ _) hmeta
    (fun fr h0 b hb => ⟨fr, hfr ▸ h0, hb⟩) hk rfl (fun o => ?_) hw x
  cases hp : μ.pad q.blk o
  · rfl
  · obtain ⟨k, hk'⟩ := hpadG _ _ hp
    rw [hfresh] at hk'; cases hk'

/-- **`LocalsLive4` across a record change of `Mem.free`'s shape** (for
`freeCall_sim4`): every record stays with the same kind, a non-heap one exactly, and the frames are
kept; `μ` is unchanged. -/
theorem LocalsLive4.mono_kind {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive4 μ m ex l ρ)
    (hk : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k'.kind = k.kind ∧
      ((∀ fam, k.kind ≠ .heap fam) → k' = k))
    (hfr : m'.frames = m.frames) : LocalsLive4 μ m' ex l ρ :=
  h.mono (MemMap.Le.refl μ) (MetaKeep4.of_kind hk) (fun fr h0 b hb => ⟨fr, hfr ▸ h0, hb⟩)

/-- **`Mem.free` keeps `LocalsLive4`**: its record change is `mono_kind`'s (`Mem.free_eq_ok`: it sets
a heap block's `live`; `free null` changes nothing). -/
theorem LocalsLive4.free {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} (h : LocalsLive4 μ m ex l ρ) {fam : LLVM2Lean.IR.Fam}
    {p : LLVM2Lean.IR.Ptr} (hL : m.free fam (.val p) = .ok m') : LocalsLive4 μ m' ex l ρ := by
  by_cases hp : p = LLVM2Lean.IR.Ptr.null
  · subst hp; rw [LLVM2Lean.IR.Mem.free_null] at hL; cases hL; exact h
  obtain ⟨k0, hk0, -, -, hkind0, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hL hp
  refine h.mono_kind (fun b k hb => ?_) rfl
  unfold LLVM2Lean.IR.Mem.setLive
  rw [LLVM2Lean.IR.Mem.meta?_modifyMeta]
  by_cases he : p.blk = b
  · subst he; rw [hk0] at hb; cases hb
    exact ⟨{ k0 with live := .freed }, by simp [hk0], rfl, fun hn => absurd hkind0 (hn fam)⟩
  · simp only [he, ite_false]; exact ⟨k, hb, rfl, fun _ => rfl⟩

/-! ## Globals -/

/-- **The globals are related and their blocks live** at `μ`, LLVM2Lean's module `m` and state `s`,
and Vellvm's global environment `genv` (module docstring): each global `g` of `m` is bound in `genv`,
under its name, to a pointer that is related to `s.addrs.globals[g]` (`ConstRel.global`'s value) and
is a `GlobalPtr`. -/
def GlobalsLive4 (μ : MemMap) (m : Module) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (s : St) : Prop :=
  ∀ (g : LLVM2Lean.IR.GlobalId) (gl : LLVM2Lean.IR.Global), m.globals[g]? = some gl →
    ∃ (pv : Equiv.Bridge.VPtr) (pl : LLVM2Lean.IR.Ptr),
      Maps.lookup (raw_id.Name (string.ofString gl.name)) genv =
        some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      s.addrs.globals[g]? = some pl ∧ Equiv.Bridge.PtrRel μ.ι pv (.val pl) ∧ GlobalPtr μ s.mem pv

/-- `GlobalsLive4` is kept by a step that extends `μ`, keeps the records (`MetaKeep4`: global
blocks are not heap blocks, so theirs exactly) and LLVM2Lean's address table. -/
theorem GlobalsLive4.mono {μ μ' : MemMap} {m : Module}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {s s' : St}
    (h : GlobalsLive4 μ m genv s) (hle : μ.Le μ') (hmeta : MetaKeep4 s.mem s'.mem)
    (ha : s'.addrs.globals = s.addrs.globals) : GlobalsLive4 μ' m genv s' := by
  intro g gl hg
  obtain ⟨pv, pl, hv, hl, hr, hG⟩ := h g gl hg
  refine ⟨pv, pl, hv, ha ▸ hl, ?_, ?_⟩
  · cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hle.ι _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl', hh, hp⟩ := hG
    have hk' := hmeta.nonheap hk (fun fam e => by rcases hs with hs | hs <;> rw [hs] at e <;> cases e)
    exact ⟨addr, aid, b, base, k, rfl, hle.ι _ _ hb, hk', hs, hl', hh, fun o => hle.pad ▸ hp o⟩


/-! ## F4's address operands: a global's address -/

/-- `@g`, a global's address (`FragmentX.atomX 4`'s new atom). -/
def isGlobalD : exp dtyp → Bool
  | EXP_Ident (ID_Global _) => true
  | _ => false

/-- The address operand of an F4 `load`/`store`/`getelementptr`: an F3 atom, or a global's
address. -/
def atomD4 (e : exp dtyp) : Bool := Equiv.Corr.atomD3 e || isGlobalD e

/-- Vellvm's value of an F4 address operand: `InstrF3.atomVal3`, and a global's address read from
the global environment `genv` (`lookup_id (ID_Global g)` = `gread g`). -/
def atomVal4 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) : exp dtyp → Option dvalue
  | EXP_Ident (ID_Global g) => Maps.lookup g genv
  | e => atomVal3 l t e

/-- **`ExcusedRest` through a global's address** (F4): `InstrF3.ExcusedRest`'s three cases with the
address read by `atomVal4`. Its new instances are the accesses through `@g` that `BlockExcused`
excuses: a misaligned one (D-0009), a write to a `constant` (D-0008, RunHypF4's NoConstWrite), one
past the end (D-0026 does not arise, since a global's two sizes agree), and the `GepExcused` `gep`s
off `@g`. -/
def ExcusedRest4 (genv : Vellvm.Semantics.Handlers.Global.global_env) (μ : MemMap)
    (m : LLVM2Lean.IR.Mem) (l : local_env) : (instr_id × instr dtyp) × Equiv.Corr.VMd → Prop
  | ((_, INSTR_Load dt (_, e) anns), _) =>
      ∃ a, atomVal4 l genv (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
          AccessExcused μ m a (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
            (accAlign dt anns) false ∨
          VAlignFails a anns)
  | ((_, INSTR_Store (dt, _) (_, e) anns), _) =>
      ∃ a, atomVal4 l genv (some Equiv.Ops.ptrT) e = some a ∧
        ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
          AccessExcused μ m a (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
            (accAlign dt anns) true ∨
          VAlignFails a anns)
  | ((_, INSTR_Op (OP_GetElementPtr fl dt (_, e) idxs)), _) =>
      ∃ a vs, atomVal4 l genv (some Equiv.Ops.ptrT) e = some a ∧
        idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs ∧ GepExcused μ m fl dt a vs
  | _ => False

end Equiv.Sim.LocalsLive4
