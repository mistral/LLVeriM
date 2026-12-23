import Equiv.Whole.FreeF4Start
/-!
# Two facts about `GlueF4.LiveHeapStart`

* `liveHeapStart_ownEq` / `liveHeapStart_keepsOwn` / `liveHeapStart_store`: a store cannot make
  or break `LiveHeapStart`. `Write_byte` writes the byte back with the owner it read
  (`keepsOwn_write_byte`), so every computation that keeps the heap map and every byte's owner
  (`KeepsOwn`: `write_bytes`, `store`, `memcpy`, `memmove`, `memset`) keeps `LiveHeapStart` at
  every address and allocation. Only `malloc`/`alloca` (fresh allocation) and `free` (unmapping)
  change it: the D-0042 cases.
* `not_liveHeapStart_interior` / `badFree_interior`: under the memory relation, a pointer of
  allocation `aid` whose address is not `aid`'s base (`μ.ι.blockOf aid = some (b, r)`, `addr ≠ r`)
  is not a live heap start. A `free` of it (non-null) is `BadFree`. This holds for an interior
  pointer `addr ∈ (r, r + size)` and for any other non-base address. The proof: a heap key at `addr`
  has a pointer of some allocation `aid'` (`VHeapBytes.nonempty`/`bytes`), based at `addr`
  (`HeapRel.toL`), alive, of positive size (`MemRel.bytesV`), so its byte 0, at `addr`, is
  `aid'`'s (`MemRel.bytesL`). Then `aid' = aid`, so `aid`'s base is `addr`: a contradiction.
  Both sides are UB on such a free (Vellvm: "non-heap allocated address"; LLVM2Lean: "not the start of
  its block"), so this is the both-UB over-approximation.
-/

namespace Equiv.Whole.FreeF4Lemmas

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge Equiv.Ops Equiv.Whole.RunHypF3
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.Interfaces.Memory (memM)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`LiveHeapStart` depends only on the heap map and the bytes' owners.** -/
theorem liveHeapStart_ownEq {s s' : VState} (h : OwnEq s s') (addr : Z) (aid : N) :
    GlueF4.LiveHeapStart s' addr aid ↔ GlueF4.LiveHeapStart s addr aid := by
  have hh : Vellvm.Utils.IntMaps.lookup addr (heapV s') = Vellvm.Utils.IntMaps.lookup addr (heapV s) :=
    congrArg (Vellvm.Utils.IntMaps.lookup addr) h.1
  have ho := h.2 addr
  have key : ∀ (o o' : Option (memory_byte × Option N)), o'.map Prod.snd = o.map Prod.snd →
      ((∃ mb, o' = some (mb, some aid)) ↔ ∃ mb, o = some (mb, some aid)) := by
    intro o o' e
    cases o <;> cases o' <;> simp_all
    rename_i a b
    obtain ⟨ma, ia⟩ := a; obtain ⟨mb, ib⟩ := b
    simp only at e; subst e; simp
  unfold GlueF4.LiveHeapStart
  rw [hh, key _ _ ho]

/-- **A returning `KeepsOwn` computation keeps `LiveHeapStart`.** -/
theorem liveHeapStart_keepsOwn {X : Type} {c : memM X} (hc : KeepsOwn c) {s s' : VState} {x : X}
    (hr : runMemE c s = .raise_ret (s', x)) (addr : Z) (aid : N) :
    GlueF4.LiveHeapStart s' addr aid ↔ GlueF4.LiveHeapStart s addr aid :=
  liveHeapStart_ownEq (hc s s' x hr) addr aid

/-- **A `store` keeps `LiveHeapStart`**: `handle_memoryM (Store …)`
returns through `write_bytes`, which keeps the owners (`keepsOwn_write_bytes`). -/
theorem liveHeapStart_store (s : VState) (dt) (a : Z) (pa : N) (v) {s' : VState} {u : Unit}
    (h : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemoryE.Store dt (vptr (a, some [pa])) v)) s =
      .raise_ret (s', u)) (addr : Z) (aid : N) :
    GlueF4.LiveHeapStart s' addr aid ↔ GlueF4.LiveHeapStart s addr aid := by
  obtain ⟨bs, hw⟩ := runMemE_store_write s dt a pa v h
  exact liveHeapStart_keepsOwn (keepsOwn_write_bytes _ bs) hw addr aid

/-- `memcpy` keeps `LiveHeapStart` (whatever the overlap). -/
theorem liveHeapStart_memcpy (src dst : VPtr) (n : N) (vol : Bool) {s s' : VState} {u}
    (h : runMemE (memcpy src dst n vol) s = .raise_ret (s', u)) (addr : Z) (aid : N) :
    GlueF4.LiveHeapStart s' addr aid ↔ GlueF4.LiveHeapStart s addr aid :=
  liveHeapStart_keepsOwn (keepsOwn_memcpy src dst n vol) h addr aid

/-- `memset` keeps `LiveHeapStart`. -/
theorem liveHeapStart_memset (p : VPtr) (b : memory_byte) (n : N) (vol : Bool)
    {s s' : VState} {u} (h : runMemE (memset p b n vol) s = .raise_ret (s', u)) (addr : Z) (aid : N) :
    GlueF4.LiveHeapStart s' addr aid ↔ GlueF4.LiveHeapStart s addr aid :=
  liveHeapStart_keepsOwn (keepsOwn_memset p b n vol) h addr aid

/-- **An address that is not its allocation's base is no live heap start**
(under the memory relation). -/
theorem not_liveHeapStart_interior {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem}
    (hmem : MemRel μ s m) (hvh : VHeapBytes s) {aid : N} {b : LLVM2Lean.IR.BlockId} {r : Z}
    (hι : μ.ι.blockOf aid = some (b, r)) {addr : Z} (hne : addr ≠ r) :
    ¬ GlueF4.LiveHeapStart s addr aid := by
  rintro ⟨hkey, mb, hrd⟩
  obtain ⟨ps, hl⟩ := Option.isSome_iff_exists.1 hkey
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty addr ps hl)
  obtain ⟨aid', b', k, fam, ha', hι', hk, -, hlive⟩ := hmem.heap.toL addr ps hl p hp
  obtain ⟨aid'', mb', ha'', hrd'⟩ := hvh.bytes addr ps hl p hp
  rw [ha'] at ha''; cases ha''
  -- `aid'`'s size is positive: `p`'s byte is one of its bytes
  have hpos : 0 < μ.size aid' := by
    rcases hmem.bytesV p.1 mb' (some aid') hrd' with ⟨a0, e, hv⟩ | ⟨a0, b0, base0, k0, e, hι0, -, -, hlt, -⟩
    · cases e; rw [hv.2] at hι'; cases hι'
    · cases e; omega
  -- so its byte 0, at its base `addr`, is `aid'`'s
  obtain ⟨mb0, h0⟩ := hmem.bytesL aid' b' addr k 0 hι' hk hlive hpos
  rw [show Z.ofInt (addr.toInt + ((0 : Nat) : Int)) = addr by
    simpa using Equiv.Bridge.Num.Z_ofInt_toInt addr] at h0
  rw [h0] at hrd
  have : aid' = aid := by
    have := congrArg (fun o => o.map (·.2)) hrd
    simp only [Option.map_some, Option.some.injEq] at this
    exact Option.some.inj this
  subst this
  rw [hι] at hι'; cases hι'
  exact hne rfl

/-- **A non-null `free` of a pointer that is not at its allocation's base is `BadFree`**
(`badFree_interior`: e.g. `addr ∈ (r, r + size)` inside a live F4 heap block based at `r`). -/
theorem badFree_interior {F : FTab} {x : VPos} {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hmem : MemRel μ x.st.1 m) (hvh : VHeapBytes x.st.1) {t : Vellvm.Syntax.DynamicTypes.dtyp}
    {e : Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.DynamicTypes.dtyp} {addr : Z} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {r : Z}
    (hf : GlueF4.headFree x = some (t, e))
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hnz : addr.toInt ≠ 0) (hι : μ.ι.blockOf aid = some (b, r)) (hne : addr ≠ r) :
    GlueF4.BadFree F x := by
  refine ⟨t, e, _, addr, hf, hv, ⟨_, rfl, rfl⟩, hnz, ?_⟩
  rintro ⟨aid0, hp, hlive⟩
  have : aid0 = aid := by
    simp only [ptrOf, VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    exact hp.2.symm
  subst this
  exact not_liveHeapStart_interior hmem hvh hι hne hlive

end Equiv.Whole.FreeF4Lemmas
