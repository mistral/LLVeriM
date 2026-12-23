import Equiv.Sim.FreeSim4
import Equiv.Ops.HeapRoots
import Equiv.Sim.HeapCallDecF4

/-!
# `FreeSim4.FreeRoot` at an F4 `free`

`FreeRoot μ σ s l x` (`FreeSim4.lean`) is the run-time premise of `freeCall_sim4'`/`_sim4X`: the
freed local holds `(addr, some [aid])`, the start of an alive `malloc` block of positive size,
young for every `nofree` activation, and Vellvm's heap root at `addr` lists only `aid`.

It comes from two sources:
* **`HeapRoots.RootVal`** at the local (from `RelF4.RootsF4`, the block relations' roots invariant):
  `μ` maps `aid` to the block from `addr`, `0 < addr`, and the block is a
  `.heap .malloc` block with `NofreeYoung` (`HeapRootBlk`).
* **`LiveHeapStart σ addr aid`** (the negation of `GlueF4.BadFree` at the head, i.e. the run
  hypothesis `GlueF4.FreeOk`): Vellvm's heap has a root at `addr` and the byte
  at `addr` belongs to `aid`. This is what makes the block still alive: after a `free` of the same
  root, `FreeOk` rejects the run (`dfree_direct.ll`).

`freeRoot_of_rootVal` derives the remaining conjuncts from `MemInv` (`MemRel.heap.toL`,
`MemRel.bytesV`/`bytesL` and `VHeapBytes`): the root's pointers belong to allocations mapped from
`addr` to alive heap blocks, each of whose first byte is `aid`'s, so every pointer is `aid`'s, its
block is `aid`'s block, alive, and of positive size (a byte at offset `< size`, not a `func`
block).

`LiveHeapStartV` is stated here with `GlueF4.LiveHeapStart`'s body; the two are the same
proposition (`Iff.rfl`).
-/

namespace Equiv.Sim.FreeRootF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Equiv.Bridge (MemMap VState VPtr)
open Equiv.Ops (MemInv heapV)
open Equiv.Ops.HeapSite (RootVal HeapRootBlk RootsInv)
open LLVM2Lean.IR (St Ptr)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The start of a live heap block of allocation `aid`** in Vellvm's state `σ`
(`GlueF4.LiveHeapStart`'s body): a heap root at `addr` whose byte belongs to `aid`. -/
def LiveHeapStartV (σ : VState) (addr : Z) (aid : N) : Prop :=
  (Vellvm.Utils.IntMaps.lookup addr (Memory_stack_heap (state_memory_stack σ))).isSome ∧
    ∃ mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) addr = some (mb, some aid)

/-- **Every pointer of the root at `addr` is `aid`'s, and the block is alive with positive size**:
from `MemInv` and a live heap start of `aid` at `addr` whose allocation `μ` maps to `b` from
`addr`. -/
theorem heapRoot_of_live {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hM : MemInv μ σ m)
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} (hι : μ.ι.blockOf aid = some (b, addr))
    (hlh : LiveHeapStartV σ addr aid) :
    (∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV σ) = some ps →
      ∀ p ∈ ps, Equiv.Bridge.VPtr.aid? p = some aid) ∧
    ∃ k fam, m.meta? b = some k ∧ k.kind = .heap fam ∧ k.live = .alive ∧ 0 < k.size := by
  obtain ⟨hsome, mb0, hb0⟩ := hlh
  -- each pointer `p` of the root: its allocation is mapped from `addr` to an alive heap block, with
  -- a byte at an offset below `μ.size`; so its first byte is its own, hence `aid`'s
  have hp : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV σ) = some ps → ∀ p ∈ ps,
      Equiv.Bridge.VPtr.aid? p = some aid ∧
      ∃ k fam, m.meta? b = some k ∧ k.kind = .heap fam ∧ k.live = .alive ∧ 0 < k.size := by
    intro ps hl p hpm
    obtain ⟨a1, b1, k1, fam1, ha1, hι1, hk1, hkind1, hlive1⟩ := hM.rel.heap.toL addr ps hl p hpm
    obtain ⟨a2, mb, ha2, hbyte⟩ := hM.vheap.bytes addr ps hl p hpm
    rw [ha1] at ha2; cases ha2
    have hnv : ¬ Equiv.Bridge.VOnly μ.ι μ.vo a1 := Equiv.Bridge.VOnly.not_mapped hι1
    obtain ⟨a3, b3, base3, k3, e3, hι3, hk3, hle3, hlt3, hcell3, -, -⟩ :=
      hM.rel.bytesV' p.1 mb a1 hbyte hnv
    cases e3
    rw [hι1] at hι3; cases hι3
    rw [hk1] at hk3; cases hk3
    have hsz : 0 < μ.size a1 := by omega
    obtain ⟨mb1, hb1⟩ := hM.rel.bytesL a1 b1 addr k1 0 hι1 hk1 hlive1 hsz
    rw [show ((addr.toInt + ((0 : Nat) : Int)) : Int) = addr.toInt by simp,
      Equiv.Bridge.Num.Z_ofInt_toInt, hb0] at hb1
    cases hb1
    -- `a1 = aid`: the same block from injectivity
    have hbb : b1 = b := by rw [hι1] at hι; cases hι; rfl
    subst hbb
    refine ⟨ha1, k1, fam1, hk1, hkind1, hlive1, ?_⟩
    have := hcell3 hlive1
    split at this
    · omega
    · rw [hkind1] at this; cases this
  refine ⟨fun ps hl p hpm => (hp ps hl p hpm).1, ?_⟩
  obtain ⟨ps, hl⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil ps (hM.vheap.nonempty addr ps hl)
  exact (hp ps hl p hpm).2

/-- **`FreeRoot` from a root value and a live heap start** (closes `freeRoot_walk4`'s content):
the local `x` holds Vellvm's `(addr, some [aid])`, a `RootVal` with LLVM2Lean's `q`
(`RelF4.RootsF4` at `x`), and `addr` is a live heap start of `aid` (`¬ GlueF4.BadFree`). -/
theorem freeRoot_of_rootVal {μ : MemMap} {σ : VState} {s : St} {l : local_env} {x : local_id}
    (hM : MemInv μ σ s.mem) {addr : Z} {aid : N} {q : Ptr}
    (hlx : Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hrv : RootVal μ s (addr, some [aid]) q) (hlh : LiveHeapStartV σ addr aid) :
    Equiv.Sim.FreeSim4.FreeRoot μ σ s l x := by
  obtain ⟨aid', hv, hι, -, hpos, ⟨k0, hk0, hkind0⟩, hyoung⟩ := hrv
  simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true, true_and] at hv
  subst hv
  obtain ⟨hroot, k, fam, hk, hkind, hlive, hsize⟩ := heapRoot_of_live hM hι hlh
  rw [hk0] at hk; cases hk
  exact ⟨addr, aid, q.blk, k0, hlx, hι, hpos, hk0, hkind0, hlive, hsize, hyoung, hroot⟩

/-- **`FreeRoot` from the roots invariant** (`HeapRoots.RootsInv` over the definition's `malloc`
roots, `RelF4.RootsF4`'s body): the freed local `x` is a root (`FragX.freeOk`), bound to Vellvm's
`(addr, some [aid])` and LLVM2Lean's `q`, with a live heap start at `addr`. -/
theorem freeRoot_of_rootsInv {L : Type} {μ : MemMap} {σ : VState} {s : St} {R : List L}
    {lv : L → Option VPtr} {ll : L → Option Ptr} (hR : RootsInv μ s R lv ll)
    (hM : MemInv μ σ s.mem) {l : local_env} {x : local_id} {i : L} (hi : i ∈ R) {addr : Z}
    {aid : N} {q : Ptr}
    (hlx : Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlv : lv i = some (addr, some [aid])) (hll : ll i = some q) (hlh : LiveHeapStartV σ addr aid) :
    Equiv.Sim.FreeSim4.FreeRoot μ σ s l x :=
  freeRoot_of_rootVal hM hlx (hR i hi _ q hlv hll) hlh

/-! ## The freed local is a `malloc` root (from `InF4D`) -/

open Equiv.Corr (VProg VDef InF4D mallocRootsD f4frD? defOkD4 blockOkD4 instrOkD4 callOkD4
  defNamesD declNamesD globNamesD) in
/-- **`free`'s argument is a local of `mallocRootsD d`**: at a `free` call (`libIntr?`) of a block
of a definition `d` of an F4 program, the call passes one local `y` (`freeArg?`), and `y` is one of
`d`'s `malloc` roots. From `InF4D`'s `freeOkD` (D-0042, `freeArgOkD_of_freeOkD`); `free` is
declared because intrinsics are not definitions (`intr_declared`). -/
theorem freeArg_root_of_inF4D {q : VProg} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : Equiv.Corr.VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free")) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧ y ∈ mallocRootsD d := by
  have hq := hD
  unfold f4frD? at hD
  simp only [Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.1 hD.1.2 d hd
  simp only [defOkD4, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1.1.2 vb hvb
  simp only [blockOkD4, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.1.2 _ him
  simp only [Bool.and_eq_true] at h3
  have hfa := HeapCallDecF4.freeArgOkD_of_freeOkD h1.2 hvb him
  rw [HeapCallDec.libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := HeapCallDecF4.callIntr?_some hli
  have hmem : Name (string.ofString "free") ∈ defNamesD q ++ declNamesD q := by
    have := h3.1
    cases id <;> exact List.contains_iff_mem.1 (Equiv.Corr.callOkD4_parts this).name
  have hdecl := HeapCallDecF4.intr_declared hq hmem hlk
  have hdecl' : (declNamesD q).contains (Equiv.FragX.nm "free") = true := hdecl
  simp only [HeapCallDecF4.freeArgOkD, hdecl', Bool.not_true, Bool.false_or,
    show (Name (string.ofString "free")) = Equiv.FragX.nm "free" from rfl, bne_self_eq_false]
    at hfa
  split at hfa
  · exact ⟨_, rfl, List.contains_iff_mem.1 hfa⟩
  · cases hfa

open Equiv.Corr (VProg VDef InF4D mallocRootsD) in
/-- **`FreeSim4.FreeRoot` at an F4 `free`** (closes `WalkLibF4.freeRoot_walk4` given the roots
invariant and the run-time facts): the freed local `y` is a `malloc` root of `d`
(`freeArg_root_of_inF4D`), so the roots invariant over `mallocRootsD d` (`RelF4.RootsF4`'s body,
with `lv`/`ll` reading Vellvm's/LLVM2Lean's locals, `hlv`) gives a `RootVal` once both sides hold
a pointer in `y` (`hval`); with a live heap start at its address (`¬ GlueF4.BadFree`), `MemInv`
gives `FreeRoot`. `hval` is the run-time premise the walk owes: the value is a non-null,
non-poison pointer with a live heap start (null is a no-op and poison is UB on both sides, which
are not `freeCall_sim4`'s case). -/
theorem freeRoot_walk4_of {q : VProg} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {vb : Equiv.Corr.VBlock} (hvb : vb ∈ d.df_instrs.blks)
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    {μ : MemMap} {σ : VState} {s : St} {l : local_env} {lv : local_id → Option VPtr}
    {ll : local_id → Option Ptr} (hR : RootsInv μ s (mallocRootsD d) lv ll)
    (hM : MemInv μ σ s.mem)
    (hlv : ∀ y v, Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer v)) → lv y = some v)
    (hval : ∀ y, Equiv.Sim.FreeSim4.freeArg? ins = some y → ∃ (addr : Z) (aid : N) (p : Ptr),
      Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) ∧
      ll y = some p ∧ LiveHeapStartV σ addr aid) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧ Equiv.Sim.FreeSim4.FreeRoot μ σ s l y := by
  obtain ⟨y, hy, hroot⟩ := freeArg_root_of_inF4D hD hd hvb him hli
  obtain ⟨addr, aid, p, hlx, hll, hlh⟩ := hval y hy
  exact ⟨y, hy, freeRoot_of_rootsInv hR hM hroot hlx (hlv y _ hlx) hll hlh⟩

end Equiv.Sim.FreeRootF4
