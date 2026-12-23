import Equiv.Whole.RelF6LivePres

/-!
# `LiveAgree` across the memory operations of a function body

`RelF6Defs.LiveAgree ι σ m`: a mapped allocation is live in Vellvm (`F6.VLiveAid`, some byte of the
map carries its id) exactly when its LLVM2Lean block is `alive`. This file proves that each memory
operation of F6's code keeps it, on both sides at once:

* `LiveAgree.of_iff`: the common step (Vellvm's liveness of every allocation and LLVM2Lean's
  `alive` state of every block unchanged);
* `LiveAgree.push`: `Mempush` / `pushFrame` (memory and metadata unchanged);
* `LiveAgree.setRange` / `.write_bytes`: a write (`store`, `memset`, `memcpy`, `memmove`) through a
  pointer of `aid`, which sets bytes of `aid` only (`VHeapBytes.setRange_owners`), against
  `writeBytes` (no metadata change);
* `LiveAgree.extend`: an allocation, where the map gains `aid ↦ (bn, base)` (`MemMap.extend`), the
  new block is alive and Vellvm's new allocation owns a byte; `LiveAgree.allocStack` (`alloca`,
  `VState.allocStack` against `Mem.alloca` with `d = false`) and `LiveAgree.allocHeap` (`malloc`,
  `VState.allocHeap` against a non-null `Mem.malloc`) are its instances;
* `LiveAgree.freeHeap`: `free` of a heap root (`VState.freeHeap` against `setLive _ .freed`): the
  root's pointers cover every byte of the freed allocation (`VHeapBytes.cover`), so it is no longer
  live; every other allocation keeps its bytes (the root's addresses held bytes of the freed one,
  `VHeapBytes.bytes`) and, by injectivity of the map, its block. `LiveAgree.freeHeap_vheap` takes
  these from `VHeapBytes`.

`Mempop` against `popFrame` is `TermStepF6.liveAgree_pop` (from `VFrameCover`, `RelF6FrameCover.lean`).
A load changes neither state. The rule-6 instances and mutations are in `RelF6LiveAgreeExamples`.
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge (PtrMap MemMap VState VPtr framesV)
open Equiv.Ops (memV setRange OwnedAt heapV VHeapBytes)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem BlockId Ptr Fam)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- LLVM2Lean's side of `LiveAgree`: block `b` is alive. -/
abbrev AliveL (m : Mem) (b : BlockId) : Prop := ∃ k, m.meta? b = some k ∧ k.live = .alive

/-- **Common step**: `LiveAgree` passes to `σ'`/`m'` when every allocation's Vellvm liveness and
every block's `alive` state are unchanged. -/
theorem LiveAgree.of_iff {ι : PtrMap} {σ σ' : VState} {m m' : Mem} (h : LiveAgree ι σ m)
    (hV : ∀ aid, F6.VLiveAid σ' aid ↔ F6.VLiveAid σ aid)
    (hL : ∀ b, AliveL m' b ↔ AliveL m b) : LiveAgree ι σ' m' :=
  fun aid b base hb => (hV aid).trans ((h aid b base hb).trans (hL b).symm)

/-- **`Mempush` / `pushFrame`**: neither memory nor metadata changes. -/
theorem LiveAgree.push {ι : PtrMap} {σ : VState} {m : Mem} (h : LiveAgree ι σ m) :
    LiveAgree ι σ.push m.pushFrame :=
  h.of_iff (fun _ => Iff.rfl) (fun b => by simp only [AliveL, Mem.meta?_pushFrame])

/-- Vellvm's liveness only reads each byte's owner. -/
theorem vLiveAid_of_owners {σ σ' : VState}
    (hown : ∀ a, (read_byte_raw_mem (memV σ') a).map Prod.snd = (read_byte_raw_mem (memV σ) a).map Prod.snd)
    (aid : N) : F6.VLiveAid σ' aid ↔ F6.VLiveAid σ aid := by
  have key : ∀ (M M' : @memory ParamsV),
      (∀ a, (read_byte_raw_mem M' a).map Prod.snd = (read_byte_raw_mem M a).map Prod.snd) →
      ∀ a mb, read_byte_raw_mem M' a = some (mb, some aid) →
        ∃ mb', read_byte_raw_mem M a = some (mb', some aid) := by
    intro M M' hM a mb hr
    have e := hM a
    rw [hr] at e
    cases h' : read_byte_raw_mem M a with
    | none => rw [h'] at e; cases e
    | some x =>
      obtain ⟨mb', al⟩ := x
      rw [h'] at e
      simp only [Option.map_some, Option.some.injEq] at e
      subst e; exact ⟨mb', rfl⟩
  constructor
  · rintro ⟨a, mb, hr⟩
    obtain ⟨mb', h'⟩ := key _ _ hown a mb hr
    exact ⟨a, mb', h'⟩
  · rintro ⟨a, mb, hr⟩
    obtain ⟨mb', h'⟩ := key _ _ (fun a => (hown a).symm) a mb hr
    exact ⟨a, mb', h'⟩

/-- **A write through a pointer of `aid`** (`runMemE_write_bytes`'s state) against
`writeBytes`: owners and metadata are unchanged. -/
theorem LiveAgree.setRange {ι : PtrMap} {σ : VState} {m : Mem} (h : LiveAgree ι σ m) (aid : N)
    (a : Z) (bs : List memory_byte)
    (hown : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i)))
    (b : BlockId) (o : Nat) (lbs : List LLVM2Lean.IR.Byte) :
    LiveAgree ι (Equiv.Ops.VState.setMem σ (setRange (memV σ) aid a.toInt bs)) (m.writeBytes b o lbs) :=
  h.of_iff (vLiveAid_of_owners (VHeapBytes.setRange_owners _ _ _ _ hown))
    (fun b => by simp only [AliveL, Mem.meta?_writeBytes])

/-- **`write_bytes` that returns** (`store`, `memset`, `memcpy`/`memmove`'s write), against any
`writeBytes`: under `MemRel`, a returning write set bytes of `aid` only. -/
theorem LiveAgree.write_bytes {μ : MemMap} {σ σ' : VState} {m mR : Mem} (hmem : Equiv.Bridge.MemRel μ σ mR)
    (h : LiveAgree μ.ι σ m) (a : Z) (aid : N) (bs : List memory_byte) {u : Unit}
    (hr : Equiv.Ops.runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u))
    (b : BlockId) (o : Nat) (lbs : List LLVM2Lean.IR.Byte) :
    LiveAgree μ.ι σ' (m.writeBytes b o lbs) := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i))
  · rw [Equiv.Ops.runMemE_write_bytes σ a aid bs hall] at hr
    cases hr
    exact h.setRange aid a bs hall b o lbs
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV σ) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := Equiv.Ops.runMemE_write_bytes_ub σ a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-! ## Allocations -/

/-- **An allocation**: the map gains `aid ↦ (bn, base)` for an unmapped `aid`; no old entry is at
`bn`; every other block keeps its metadata; the new block is alive and the new allocation live;
every other allocation keeps its Vellvm liveness. -/
theorem LiveAgree.extend {μ : MemMap} {σ σ' : VState} {m m' : Mem} {aid : N} {bn : BlockId}
    (h : LiveAgree μ.ι σ m) (base : Z) (n : Nat)
    (hbn : ∀ x b base, μ.ι.blockOf x = some (b, base) → b ≠ bn)
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b) (hnewL : AliveL m' bn)
    (hV : ∀ x, x ≠ aid → (F6.VLiveAid σ' x ↔ F6.VLiveAid σ x)) (hnewV : F6.VLiveAid σ' aid) :
    LiveAgree (μ.extend aid bn base n).ι σ' m' := by
  intro x b base' hb
  by_cases hx : x = aid
  · subst hx
    simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact ⟨fun _ => hnewL, fun _ => hnewV⟩
  · have hb' : μ.ι.blockOf x = some (b, base') := by
      simpa [MemMap.extend, hx] using hb
    have hne := hbn x b base' hb'
    rw [hV x hx, h x b base' hb']
    simp only [hold b hne]

/-- Vellvm's `allocStack`/`allocHeap` memory: the new range holds bytes of `aid`, every other
address is unchanged. -/
theorem vLiveAid_alloc_old {σ σ' : VState} {aid : N} {addr : Z} {bytes : List memory_byte}
    (hin : ∀ j (hj : j < bytes.length), read_byte_raw_mem (memV σ') (Z.ofInt (addr.toInt + j)) =
      some (bytes[j], some aid))
    (hout : ∀ a, (∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j)) →
      read_byte_raw_mem (memV σ') a = read_byte_raw_mem (memV σ) a)
    (hfree : ∀ i < bytes.length, read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + i)) = none)
    (x : N) (hx : x ≠ aid) : F6.VLiveAid σ' x ↔ F6.VLiveAid σ x := by
  constructor
  · rintro ⟨a, mb, hr⟩
    by_cases hr' : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hr'
      have hr2 : read_byte_raw_mem (memV σ') (Z.ofInt (addr.toInt + j)) = some (mb, some x) := hr
      rw [hin j hj] at hr2; cases hr2; exact absurd rfl hx
    · have hr2 : read_byte_raw_mem (memV σ') a = some (mb, some x) := hr
      rw [hout a fun j hj he => hr' ⟨j, hj, he⟩] at hr2
      exact ⟨a, mb, hr2⟩
  · rintro ⟨a, mb, hr⟩
    have hr2 : read_byte_raw_mem (memV σ) a = some (mb, some x) := hr
    refine ⟨a, mb, ?_⟩
    show read_byte_raw_mem (memV σ') a = _
    rw [hout a fun j hj he => by rw [he, hfree j hj] at hr2; cases hr2]
    exact hr2

theorem vLiveAid_alloc_new {σ' : VState} {aid : N} {addr : Z} {bytes : List memory_byte}
    (hin : ∀ j (hj : j < bytes.length), read_byte_raw_mem (memV σ') (Z.ofInt (addr.toInt + j)) =
      some (bytes[j], some aid))
    (hpos : 0 < bytes.length) : F6.VLiveAid σ' aid :=
  ⟨_, _, hin 0 hpos⟩

/-- **`alloca`** (`d = false`: F6 has no `lifetime.start`): Vellvm's `allocStack` of `bytes` (not
empty) at addresses without a byte, LLVM2Lean's `alloca`; the map gains `aid ↦ (q.blk, addr)`.
`hmapped` is `MemRel.mapped`. -/
theorem LiveAgree.allocStack {μ : MemMap} {σ : VState} {m m' : Mem} (h : LiveAgree μ.ι σ m)
    (hmapped : ∀ x b base, μ.ι.blockOf x = some (b, base) → ∃ k, m.meta? b = some k)
    (aid : N) (addr : Z) (bytes : List memory_byte) (hpos : 0 < bytes.length)
    (hfree : ∀ i < bytes.length, read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + i)) = none)
    {size align c : Nat} {q : Ptr} (hA : m.alloca size align false c = .ok (q, m')) (n : Nat) :
    LiveAgree (μ.extend aid q.blk addr n).ι (σ.allocStack aid addr bytes) m' := by
  obtain ⟨-, hfq, ⟨a, hk⟩, -⟩ := Mem.alloca_fresh hA
  have hin := Equiv.Bridge.read_allocStack_in σ aid addr bytes
  refine h.extend addr n (fun x b base hb he => ?_) (fun b hb => Mem.meta?_alloca hA hb)
    ⟨_, hk, rfl⟩
    (vLiveAid_alloc_old hin (Equiv.Bridge.read_allocStack_out σ aid addr bytes) hfree)
    (vLiveAid_alloc_new hin hpos)
  obtain ⟨k, hk'⟩ := hmapped x b base hb
  rw [he, hfq] at hk'; cases hk'

/-- **`malloc`** that returns a block (not null): Vellvm's `allocHeap`, LLVM2Lean's new alive heap
block. -/
theorem LiveAgree.allocHeap {μ : MemMap} {σ : VState} {m m' : Mem} (h : LiveAgree μ.ι σ m)
    (hmapped : ∀ x b base, μ.ι.blockOf x = some (b, base) → ∃ k, m.meta? b = some k)
    (aid : N) (addr : Z) (bytes : List memory_byte) (hpos : 0 < bytes.length)
    (hfree : ∀ i < bytes.length, read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + i)) = none)
    {fam : Fam} {size align c : Nat} {s : Bool} {q : Ptr}
    (hM : m.malloc fam size align s c = .ok (q, m')) (hq : q ≠ Ptr.null) (n : Nat) :
    LiveAgree (μ.extend aid q.blk addr n).ι (σ.allocHeap aid addr bytes) m' := by
  obtain ⟨-, hfq, ⟨a, hk⟩, hold, -⟩ := Mem.malloc_fresh hM hq
  have hin := Equiv.Bridge.read_allocHeap_in σ aid addr bytes
  refine h.extend addr n (fun x b base hb he => ?_) hold ⟨_, hk, rfl⟩
    (vLiveAid_alloc_old hin (Equiv.Bridge.read_allocHeap_out σ aid addr bytes) hfree)
    (vLiveAid_alloc_new hin hpos)
  obtain ⟨k, hk'⟩ := hmapped x b base hb
  rw [he, hfq] at hk'; cases hk'

/-! ## `free` -/

/-- **`free` of a heap root `ps`** (all of allocation `aidF`, mapped to block `bF`): Vellvm deletes
the root's addresses, LLVM2Lean marks `bF` freed. `hbytes`: each root address held a byte of `aidF`;
`hcover`: the root lists every byte of `aidF` (`VHeapBytes.bytes`/`.cover`). -/
theorem LiveAgree.freeHeap {ι : PtrMap} {σ : VState} {m : Mem} (h : LiveAgree ι σ m)
    (hinj : ι.Injective) {aidF : N} {bF : BlockId} {baseF : Z}
    (hι : ι.blockOf aidF = some (bF, baseF)) (r : Z) (ps : List VPtr)
    (hbytes : ∀ p ∈ ps, ∃ mb, read_byte_raw_mem (memV σ) p.1 = some (mb, some aidF))
    (hcover : ∀ a mb, read_byte_raw_mem (memV σ) a = some (mb, some aidF) → ∃ p ∈ ps, p.1 = a) :
    LiveAgree ι (Equiv.Ops.VState.freeHeap σ r ps) (m.setLive bF .freed) := by
  have hM : ∀ a, read_byte_raw_mem (memV (Equiv.Ops.VState.freeHeap σ r ps)) a =
      if ∃ p ∈ ps, p.1 = a then none else read_byte_raw_mem (memV σ) a :=
    fun a => Equiv.Bridge.read_free_frame_memory ps _ a
  intro x b base hb
  by_cases hx : x = aidF
  · subst hx
    rw [hι] at hb; cases hb
    constructor
    · rintro ⟨a, mb, hr⟩
      have hr2 : read_byte_raw_mem (memV (Equiv.Ops.VState.freeHeap σ r ps)) a =
        some (mb, some x) := hr
      rw [hM] at hr2
      split at hr2
      · cases hr2
      · rename_i hn
        exact absurd (hcover a mb hr2) hn
    · rintro ⟨k, hk, hl⟩
      rw [Mem.setLive, Mem.meta?_modifyMeta_self] at hk
      cases hk0 : m.meta? bF with
      | none => rw [hk0] at hk; cases hk
      | some k0 => rw [hk0] at hk; cases hk; cases hl
  · have hbF : b ≠ bF := fun he => hx (hinj.2 x aidF b base baseF hb (he ▸ hι))
    have hL : AliveL (m.setLive bF .freed) b ↔ AliveL m b := by
      simp only [AliveL, Mem.setLive, Mem.meta?_modifyMeta_ne _ _ (Ne.symm hbF)]
    show _ ↔ AliveL _ b
    rw [hL, show AliveL m b ↔ F6.VLiveAid σ x from (h x b base hb).symm]
    constructor
    · rintro ⟨a, mb, hr⟩
      have hr2 : read_byte_raw_mem (memV (Equiv.Ops.VState.freeHeap σ r ps)) a =
        some (mb, some x) := hr
      rw [hM] at hr2
      split at hr2
      · cases hr2
      · exact ⟨a, mb, hr2⟩
    · rintro ⟨a, mb, hr⟩
      have hr2 : read_byte_raw_mem (memV σ) a = some (mb, some x) := hr
      refine ⟨a, mb, ?_⟩
      show read_byte_raw_mem (memV (Equiv.Ops.VState.freeHeap σ r ps)) a = _
      rw [hM]
      split
      · rename_i hin
        obtain ⟨p, hp, rfl⟩ := hin
        obtain ⟨mb', h'⟩ := hbytes p hp
        rw [h'] at hr2; cases hr2; exact absurd rfl hx
      · exact hr2

/-- **`free` of a heap root, from `VHeapBytes`**: the root at `r` lists pointers of `aidF` only
(`free_agree`'s `hroot`). -/
theorem LiveAgree.freeHeap_vheap {ι : PtrMap} {σ : VState} {m : Mem} (h : LiveAgree ι σ m)
    (hinj : ι.Injective) (hvh : VHeapBytes σ) {aidF : N} {bF : BlockId} {baseF : Z}
    (hι : ι.blockOf aidF = some (bF, baseF)) {r : Z} {ps : List VPtr}
    (hl : Vellvm.Utils.IntMaps.lookup r (heapV σ) = some ps)
    (hroot : ∀ p ∈ ps, VPtr.aid? p = some aidF) :
    LiveAgree ι (Equiv.Ops.VState.freeHeap σ r ps) (m.setLive bF .freed) := by
  refine h.freeHeap hinj hι r ps (fun p hp => ?_) (fun a mb hr => ?_)
  · obtain ⟨aid, mb, ha, hrd⟩ := hvh.bytes r ps hl p hp
    rw [hroot p hp] at ha; cases ha
    exact ⟨mb, hrd⟩
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty r ps hl)
    exact hvh.cover r ps hl p hp aidF (hroot p hp) a mb hr

end Equiv.Whole.RelF6
