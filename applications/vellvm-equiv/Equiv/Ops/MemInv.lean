import Equiv.Ops.HeapInv
import Equiv.Ops.MemAgg
import Equiv.Ops.HeapNotDeadF4

/-!
# The bundled memory invariant

`MemInv μ s m` bundles `MemRel` with the side invariants that the memory lemmas carry
separately (`ProvBound`, `VFrameBytes`, `VHeapBytes`, `Mem.Wf`, `HeapNotDead`), and
`GlobalsNotHeap` (Vellvm's globals' frame holds no heap allocation's pointer, which `free` needs). Each memory
event has one lemma here that takes `MemInv` before the event and gives it back after, so the
instruction simulation carries one invariant. Events covered: push, pop, alloca, store, the scalar load, memset (i8 and poison), memcpy,
malloc and free. Each lemma wraps the event's `*_agree` lemma and adds the side invariants.
-/
namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.LLVMEvents (MemPush MemPop Alloca)
open LLVM2Lean.IR (Mem)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Vellvm's globals are not heap allocations**: no pointer of Vellvm's
bottom frame (the globals', `build_global_environment`) shares an allocation id with a pointer of
a heap root. `MemRel.frame_aid_ne_heap` gives this for the frames above the globals'; for the
bottom frame `MemRel` does not fix the blocks' kind, so it is carried here. `free` needs it
(`free_side`): Vellvm's `free_block` deletes the freed root's bytes, which a globals' pointer to
the same id would still point to. -/
def GlobalsNotHeap (s : VState) : Prop :=
  ∀ fs g, framesV (Memory_stack_frame_stack (state_memory_stack s)) = fs ++ [g] →
    ∀ r ps, Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps →
      ∀ p ∈ g, ∀ q ∈ ps, VPtr.aid? p ≠ VPtr.aid? q

/-- The bundled memory invariant between Vellvm's state and LLVM2Lean's memory. -/
structure MemInv (μ : MemMap) (s : VState) (m : Mem) : Prop where
  rel : MemRel μ s m
  prov : ProvBound μ s
  vframes : VFrameBytes s
  vheap : VHeapBytes s
  wf : m.Wf
  heapNotDead : HeapNotDead m
  globs : GlobalsNotHeap s
  /-- Every `byval` copy is a stack block (`HeapNotDeadF4.CopyStack`), which `heapNotDead_step`
  needs for `freeCopy`. -/
  copyStack : CopyStack m

namespace GlobalsNotHeap

/-- **The initial state**: with an empty heap map there is no root (`VHeapBytes.of_heap_empty`). -/
theorem of_heap_empty {s : VState}
    (h : ∀ r, Vellvm.Utils.IntMaps.lookup r (heapV s) = none) : GlobalsNotHeap s :=
  fun _ _ _ r ps hl => by rw [h r] at hl; cases hl

/-- A state with the same frames and the same heap map. -/
theorem of_eq {s s' : VState} (h : GlobalsNotHeap s)
    (hf : Memory_stack_frame_stack (state_memory_stack s') = Memory_stack_frame_stack (state_memory_stack s))
    (hh : heapV s' = heapV s) : GlobalsNotHeap s' := by
  intro fs g hfg r ps hl
  rw [hf] at hfg; rw [hh] at hl
  exact h fs g hfg r ps hl

theorem framesV_ne_nil (fs : @Framestack ParamsV) : framesV fs ≠ [] := by
  cases fs <;> simp [framesV]

/-- Adding a frame on top keeps the bottom frame: `f :: l = fs ++ [g]` with `l ≠ []` gives
`l = fs' ++ [g]`. -/
theorem cons_append_singleton {α} {f g : α} {l fs : List α} (hl : l ≠ [])
    (h : f :: l = fs ++ [g]) : ∃ fs', l = fs' ++ [g] := by
  cases fs with
  | nil => simp at h; exact absurd h.2 hl
  | cons a fs' => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨fs', h.2⟩

theorem push {s : VState} (h : GlobalsNotHeap s) : GlobalsNotHeap s.push := by
  intro fs g hfg r ps hl p hp
  simp only [VState.push, framesV] at hfg
  obtain ⟨fs', hfs'⟩ := cons_append_singleton (framesV_ne_nil _) hfg
  exact h fs' g hfs' r ps hl p hp

theorem pop {s s' : VState} (h : GlobalsNotHeap s) (hp : s.pop = some s') : GlobalsNotHeap s' := by
  unfold VState.pop at hp
  split at hp
  · cases hp
  rename_i fs f hst
  cases hp
  intro fs1 g hfg r ps hl
  exact h (f :: fs1) g (by rw [hst]; simp only [framesV] at hfg ⊢; rw [hfg]; rfl) r ps hl

/-- A stack allocation into the innermost frame `f` above the globals' keeps the bottom frame and
the heap map. -/
theorem allocStack {s : VState} (h : GlobalsNotHeap s) (aid : N) (addr : Z) (bytes)
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) :
    GlobalsNotHeap (s.allocStack aid addr bytes) := by
  intro fs1 g hfg r ps hl
  rw [allocStack_frames s aid addr bytes hst] at hfg
  rw [show heapV (s.allocStack aid addr bytes) = heapV s from allocStack_heap s aid addr bytes] at hl
  obtain ⟨fs', hfs'⟩ := cons_append_singleton (framesV_ne_nil fs) hfg
  exact h (f :: fs') g (by rw [hst]; simp only [framesV]; rw [hfs']; rfl) r ps hl

/-- `free` of the root `addr` deletes it; the frames are unchanged. -/
theorem freeHeap {s : VState} (h : GlobalsNotHeap s) (addr : Z) (blk : List VPtr) :
    GlobalsNotHeap (VState.freeHeap s addr blk) := by
  intro fs g hfg r ps hl
  change Vellvm.Utils.IntMaps.lookup r (Vellvm.Utils.IntMaps.delete addr (heapV s)) = some ps at hl
  rw [lookup_delete] at hl
  split at hl
  · cases hl
  · exact h fs g hfg r ps hl

/-- `malloc` adds a root whose pointers have the id `aid`, which no frame pointer has. -/
theorem allocHeap {s : VState} (h : GlobalsNotHeap s) (aid : N) (addr : Z) (bytes)
    (hnf : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid) :
    GlobalsNotHeap (s.allocHeap aid addr bytes) := by
  obtain ⟨-, hF, hH⟩ := allocHeap_eq s aid addr bytes
  intro fs g hfg r ps hl p hp q hq
  rw [hF] at hfg
  change Vellvm.Utils.IntMaps.lookup r (Memory_stack_heap (state_memory_stack
    (s.allocHeap aid addr bytes))) = some ps at hl
  rw [hH r] at hl
  split at hl
  · cases hl
    rcases List.mem_append.mp hq with hq | hq
    · have hqa : VPtr.aid? q = some aid := by
        simp only [List.mem_reverse, allocPtrs, List.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq; rfl
      rw [hqa]
      exact hnf g (by rw [hfg]; simp) p hp
    · cases hl0 : Vellvm.Utils.IntMaps.lookup r (Memory_stack_heap (state_memory_stack s)) with
      | none => rw [hl0] at hq; cases hq
      | some ps0 => rw [hl0] at hq; exact h fs g hfg r ps0 hl0 p hp q hq
  · exact h fs g hfg r ps hl p hp q hq

/-- The form `free_side` uses: the bottom frame holds no pointer of the root `addr`'s id. -/
theorem not_aid {s : VState} (h : GlobalsNotHeap s) (hvh : VHeapBytes s) (addr : Z) (aid : N)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hl : ∃ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps) :
    ∀ fs g, framesV (Memory_stack_frame_stack (state_memory_stack s)) = fs ++ [g] →
      ∀ p ∈ g, VPtr.aid? p ≠ some aid := by
  intro fs g hfg p hp
  obtain ⟨ps, hl⟩ := hl
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty addr ps hl)
  have := h fs g hfg addr ps hl p hp q hq
  rwa [hroot ps hl q hq] at this

end GlobalsNotHeap

/-- **The checker of `GlobalsNotHeap`**, over the bottom frame and the heap's bindings
(`IM.elements`), for kernel-decided instances (`MemInvExamples`). -/
def globalsNotHeap? (s : VState) : Bool :=
  match (framesV (Memory_stack_frame_stack (state_memory_stack s))).getLast? with
  | none => true
  | some g => (Vellvm.Utils.IntMaps.IM.elements (heapV s)).all fun (_, ps) =>
      g.all fun p => ps.all fun q => !decide (VPtr.aid? p = VPtr.aid? q)

theorem globalsNotHeap?_sound {s : VState} (h : globalsNotHeap? s = true) : GlobalsNotHeap s := by
  intro fs g hfg r ps hl p hp q hq
  unfold globalsNotHeap? at h
  rw [hfg, List.getLast?_concat] at h
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h _ (IM_mem_elements hl) p hp q hq

theorem runMemE_push (s : VState) :
    runMemE (handle_memoryM MemPush) s = .raise_ret (s.push, ()) := by
  rfl

theorem runMemE_pop (s s' : VState) (h : s.pop = some s') :
    runMemE (handle_memoryM MemPop) s = .raise_ret (s', ()) := by
  obtain ⟨⟨M, fs, H⟩, p⟩ := s
  cases fs with
  | Singleton f => simp [VState.pop] at h
  | Snoc fs f =>
    simp [VState.pop] at h; subst h
    rfl

theorem MemInv.push {μ s m} (h : MemInv μ s m) : MemInv μ s.push m.pushFrame :=
  ⟨h.rel.push, h.prov.of_counter (Nat.le_refl _), h.vframes.push,
   ⟨h.vheap.nonempty, h.vheap.bytes, h.vheap.cover⟩, h.wf.pushFrame, h.heapNotDead.pushFrame,
   h.globs.push, h.copyStack.pushFrame⟩

theorem MemInv.pop {μ s m m'} (h : MemInv μ s m) (hL : m.popFrame = .ok m') :
    ∃ s', runMemE (handle_memoryM MemPop) s = .raise_ret (s', ()) ∧ MemInv μ s' m' := by
  obtain ⟨s', hp, hr⟩ := h.rel.pop h.wf h.vframes hL
  refine ⟨s', runMemE_pop s s' hp, hr, h.prov.of_counter ?_, h.vframes.pop hp,
    h.vheap.pop_memRel h.rel h.wf h.vframes hp, h.wf.popFrame hL, h.heapNotDead.popFrame h.wf hL,
    h.globs.pop hp, h.copyStack.popFrame hL⟩
  unfold VState.pop at hp; split at hp <;> cases hp; exact Nat.le_refl _
end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.LLVMEvents (Store)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
theorem runMemE_store_write (s : VState) (dt) (a : Z) (aid : N) (v) {s' : VState} {u : Unit}
    (h : runMemE (handle_memoryM (Store dt (vptr (a, some [aid])) v)) s = .raise_ret (s', u)) :
    ∃ bs, runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u) := by
  simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  revert h
  cases Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none with
  | raise_ret bs => intro h; exact ⟨bs, h⟩
  | _ => intro h; cases h

end Equiv.Ops

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open LLVM2Lean.IR (Mem Outcome)
open Vellvm.Semantics.EOU (EOU)
open Vellvm.Semantics.LLVMEvents (Alloca)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem MemResultRel.Strict.imp {X Y : Type} {R R' : VState × X → Y × Mem → Prop}
    {r : EOU (VState × X)} {x : Except Outcome (Y × Mem)}
    (h : MemResultRel.Strict R r x)
    (hi : ∀ a b, r = .raise_ret a → x = .ok b → R a b → R' a b) : MemResultRel.Strict R' r x := by
  cases h with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b hr => exact .val a b (hi a b rfl rfl hr)

theorem write_bytes_inv {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (a : Z) (aid : N) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) {s' : VState} {u : Unit}
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) (hv : VFrameBytes s) :
    VFrameBytes s' ∧ s'.state_provenance = s.state_provenance := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    exact ⟨hv.setMem_setRange aid a bs hall, rfl⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- A successful `write_bytes` changes neither the frames nor the heap map, so it keeps
`GlobalsNotHeap`. -/
theorem write_bytes_globs {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (a : Z) (aid : N) (bs : List Vellvm.Semantics.MemoryBytes.memory_byte) {s' : VState} {u : Unit}
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) (hg : GlobalsNotHeap s) :
    GlobalsNotHeap s' := by
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    exact hg.of_eq rfl rfl
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- No frame pointer has the next allocation id: a frame pointer's address holds a byte of its
allocation (`VFrameBytes`), which `μ` maps (`MemRel.bytesV`), and `μ` does not map the next id. -/
theorem frames_not_fresh {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (hv : VFrameBytes s) :
    ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) := by
  intro f hf p hp he
  obtain ⟨aid, mb, ha, hb⟩ := hv.bytes f hf p hp
  rw [he] at ha; cases ha
  rcases hmem.bytesV _ _ _ hb with ⟨aid', e1, hv⟩ | ⟨aid', b, base, k, e1, e2, -⟩
  · cases e1; exact hprov.fresh_not_vonly hv
  cases e1
  rw [hprov.fresh] at e2; cases e2

/-- LLVM2Lean has a frame, so Vellvm has one above the globals' (`MemRel.frames`). -/
theorem snoc_of_frames {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hfr : m.frames ≠ []) : ∃ fs f, Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f := by
  obtain ⟨fs, g, h6a, h6b, -⟩ := hmem.frames
  have hfs : fs ≠ [] := by
    rintro rfl
    generalize m.frames = frs at h6b hfr
    cases h6b; exact hfr rfl
  revert h6a
  cases Memory_stack_frame_stack (state_memory_stack s) with
  | Singleton f =>
    intro h; cases fs with
    | nil => exact absurd rfl hfs
    | cons _ _ => simp [framesV] at h
  | Snoc fs' f => intro _; exact ⟨fs', f, rfl⟩

/-- Vellvm's `alloca` keeps `VFrameBytes` when LLVM2Lean has a frame. -/
theorem VFrameBytes.alloca {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (h : VFrameBytes s) (hfr : m.frames ≠ [])
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s', v)) : VFrameBytes s' := by
  rw [AllocaAux.alloca_run dt n align s hv] at hr
  cases hr
  have hnf := frames_not_fresh hmem hprov h
  obtain ⟨fs, f, hst⟩ := snoc_of_frames hmem hfr
  exact VFrameBytes.alloc (s := { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance })
    ⟨h.bytes, h.disj⟩ _ hnf ⟨fs, f, hst⟩ _ _ (fun i _ => AllocaAux.next_key_fresh _ _ i)

/-- Vellvm's `alloca` keeps `GlobalsNotHeap` when LLVM2Lean has a frame: the allocation goes to
the innermost frame, above the globals'. -/
theorem GlobalsNotHeap.alloca {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : GlobalsNotHeap s) (hfr : m.frames ≠ [])
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s', v)) : GlobalsNotHeap s' := by
  rw [AllocaAux.alloca_run dt n align s hv] at hr
  cases hr
  obtain ⟨fs, f, hst⟩ := snoc_of_frames hmem hfr
  have h' : GlobalsNotHeap { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    h.of_eq rfl rfl
  exact h'.allocStack _ _ _ hst

/-- **`alloca` keeps `MemInv`**: `alloca_agree`, with the side invariants carried. -/
theorem MemInv.alloca (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : LLVM2Lean.IR.Ty) (hty : TyRel dt t)
    (hvoid : t ≠ .void) (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' s' m' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)))
      (runMemE (handle_memoryM (Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) := by
  have hv := AllocaAux.dtyp_eqb_void hty hvoid
  refine (alloca_agree μ gs s m h.rel h.wf h.prov hpad dt t hty hvoid hss n align al c hfr hmax
    hoom).imp fun ⟨s', v⟩ ⟨q, m'⟩ hr hL ⟨μ', hle, hrel, hpb, hval⟩ => ⟨μ', hle,
      ⟨hrel, hpb, VFrameBytes.alloca h.rel h.prov h.vframes hfr dt n align hv hr,
       VHeapBytes.alloca h.rel h.prov h.vheap dt n align hv hr, h.wf.alloca hL,
       h.heapNotDead.alloca hL, h.globs.alloca h.rel hfr dt n align hv hr,
       h.copyStack.alloca hL⟩, hval⟩


section StoreLoad
open Vellvm.Semantics.LLVMEvents (Store Load)
open Vellvm.Syntax.DynamicTypes (dtyp)
open LLVM2Lean.IR (Ty Val Byte)

/-- **`store` keeps `MemInv`**: `store_agree`, with the side invariants carried. Vellvm's store
is a `write_bytes` through `aid` (`runMemE_store_write`), which keeps `VFrameBytes`,
`VHeapBytes` and the provenance counter; LLVM2Lean's keeps `Wf` and `HeapNotDead`. -/
theorem MemInv.store (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (hpos : 0 < t.storeSize)
    (v : Vellvm.Semantics.DynamicValues.dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hadm : t.admits w = true)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s)
      ((Mem.store m t (.val (blockPtr b addr base)) w al).map ((), ·)) := by
  refine (store_agree μ s m h.rel dt t hlay hbv hst hpos v w hv hadm addr aid b base hι hoff al
    hacc).imp fun ⟨s', u⟩ ⟨_, m'⟩ hr hL hrel => ?_
  obtain ⟨bs, hw⟩ := runMemE_store_write s dt addr aid v hr
  obtain ⟨hvf, hpr⟩ := write_bytes_inv h.rel addr aid bs hw h.vframes
  have hL' : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m' := by
    revert hL; cases Mem.store m t (.val (blockPtr b addr base)) w al <;> simp [Except.map]
  exact ⟨hrel, h.prov.of_prov hpr, hvf, h.vheap.of_write_bytes h.rel addr aid bs hw,
    h.wf.store hL', h.heapNotDead.store hL', write_bytes_globs h.rel addr aid bs hw h.globs,
    h.copyStack.store hL'⟩

/-- **The scalar `load` keeps `MemInv`**: both states are unchanged (`load_agree_scalar`). -/
theorem MemInv.load_scalar (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double ∨ dtb = .DTYPE_Pointer)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉
      m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) :
    MemResultRel.Strict
      (fun (s', v) (w, m') => MemInv μ s' m' ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) :=
  (load_agree_scalar μ s m h.rel dtb t hty hsc hst hss hpos addr aid b base hι hoff al hacc hnopad
    hnf).imp fun _ _ _ _ ⟨e1, e2, hv⟩ => by subst e1; subst e2; exact ⟨h, hv⟩

end StoreLoad


section MemsetMemcpy
open Vellvm.Semantics.Handlers.Intrinsics

/-- A successful Vellvm `memcpy` is a `write_bytes` through the destination's id. -/
theorem runMemE_memcpy_write {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (da sa : Z) (daid said : N)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) s = .raise_ret (s', u)) :
    ∃ bs, runMemE (write_bytes (da, some [daid]) bs) s = .raise_ret (s', u) := by
  have hM := runMemE_memcpy s da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
  by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
      sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
  · rw [hM.1 hc, runMemE_bind] at hr
    by_cases hall : ∀ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
        OwnedAt (memV s) said (Z.ofInt (sa.toInt + i))
    · obtain ⟨vbs, -, -, hrd⟩ := runMemE_read_bytes s sa said _ hall
      rw [hrd] at hr
      exact ⟨vbs, hr⟩
    · obtain ⟨i, hi, hno⟩ : ∃ i < (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat).toNat,
          ¬ OwnedAt (memV s) said (Z.ofInt (sa.toInt + i)) := by simpa using hall
      obtain ⟨e, he⟩ := runMemE_read_bytes_ub s sa said _
        (fun i _ => hmem.owned_or_not said _) ⟨i, hi, (hmem.owned_or_not said _).resolve_left hno⟩
      rw [he] at hr; cases hr
  · obtain ⟨e, he⟩ := hM.2 hc
    rw [he] at hr; cases hr

theorem except_map_ok {α β ε} {f : α → β} {x : Except ε α} {b : β} (h : x.map f = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- **`memset` of an `i8` keeps `MemInv`** (`memset_agree_prov`). -/
theorem MemInv.memset (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) (.val (Equiv.Bridge.Int.toBV 8 v)) n).map
        ((), ·)) :=
  (memset_agree_prov μ gs s m h.rel h.prov hpad addr aid b base hι hlo hoff v lsz len vsz vol n hn
    hacc).imp fun ⟨s', u⟩ ⟨_, m'⟩ hr hL ⟨hrel, hpb⟩ => by
    obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
    have hw := hr; rw [runMemE_memset_i8] at hw
    exact ⟨hrel, hpb, (write_bytes_inv h.rel _ _ _ hw h.vframes).1,
      h.vheap.memset_i8 h.rel addr aid v lsz len vsz vol hr, h.wf.memset hL',
      h.heapNotDead.memset hL', write_bytes_globs h.rel _ _ _ hw h.globs,
      h.copyStack.memset hL'⟩

/-- **`memset` of `poison` keeps `MemInv`** (`memset_agree_poison_prov`). -/
theorem MemInv.memset_poison (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < n → AccessOk m (blockPtr b addr base) n 1 (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memset m (.val (blockPtr b addr base)) .poison n).map ((), ·)) :=
  (memset_agree_poison_prov μ gs s m h.rel h.prov hpad addr aid b base hι hlo hoff lsz len vsz vol
    n hn hacc).imp fun ⟨s', u⟩ ⟨_, m'⟩ hr hL ⟨hrel, hpb⟩ => by
    obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
    have hw := hr; rw [runMemE_memset_poison] at hw
    exact ⟨hrel, hpb, (write_bytes_inv h.rel _ _ _ hw h.vframes).1,
      h.vheap.memset_poison h.rel addr aid lsz len vsz vol hr, h.wf.memset hL',
      h.heapNotDead.memset hL', write_bytes_globs h.rel _ _ _ hw h.globs,
      h.copyStack.memset hL'⟩

/-- **`memcpy` keeps `MemInv`** (`memcpy_agree_strict_prov`). -/
theorem MemInv.memcpy (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < n → AccessOk m (blockPtr db da dbase) n 1 (μ.size daid) true)
    (hsacc : 0 < n → AccessOk m (blockPtr sb sa sbase) n 1 (μ.size said) false)
    (hnopad : ∀ i < n, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
        .DVALUE_I lsz len, .DVALUE_I vsz vol]) s)
      ((Mem.memcpy m (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) n).map
        ((), ·)) :=
  (memcpy_agree_strict_prov μ gs s m h.rel h.prov hpad h.wf da daid db dbase hdι hdlo hdoff sa said
    sb sbase hsι hslo hsoff lsz len vsz vol n hn hdacc hsacc hnopad).imp
    fun ⟨s', u⟩ ⟨_, m'⟩ hr hL ⟨hrel, hpb⟩ => by
    obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
    obtain ⟨bs, hw⟩ := runMemE_memcpy_write h.rel da sa daid said lsz len vsz vol hr
    exact ⟨hrel, hpb, (write_bytes_inv h.rel _ _ _ hw h.vframes).1,
      h.vheap.memcpy h.rel da sa daid said lsz len vsz vol hr, h.wf.memcpy hL',
      h.heapNotDead.memcpy hL', write_bytes_globs h.rel _ _ _ hw h.globs,
      h.copyStack.memcpy hL'⟩

end MemsetMemcpy


section Malloc

/-- Vellvm's `malloc` keeps `VFrameBytes` and `VHeapBytes`: its bytes go above every used address
(`next_key_with_alignment`), for the fresh id `next_provenance`, which owns no byte. -/
theorem malloc_side {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (hvf : VFrameBytes s) (hvh : VHeapBytes s) (hg : GlobalsNotHeap s)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) {s' : VState} {v}
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] 8) s = .raise_ret (s', v)) :
    VFrameBytes s' ∧ VHeapBytes s' ∧ GlobalsNotHeap s' := by
  rw [handle_malloc_I, runMemE_malloc_bytes] at hr
  cases hr
  have hfree : ∀ (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte), ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s))
        (Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          s.state_memory_stack.Memory_stack_memory 8).toInt + i)) = none := by
    intro bytes i _
    cases hr : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory _ with
    | none => rfl
    | some w =>
      exfalso
      have := (next_key_fresh s.state_memory_stack.Memory_stack_memory 8).2 _ w hr
      rw [Z.toInt_ofInt] at this; omega
  have hvf' : VFrameBytes { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    ⟨hvf.bytes, hvf.disj⟩
  have hvh' : VHeapBytes { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    hvh.of_memory_stack rfl
  refine ⟨hvf'.allocHeap _ _ _ (hfree _), hvh'.allocHeap _ _ _ (hfree _) fun a mb hb => ?_,
    GlobalsNotHeap.allocHeap (hg.of_eq rfl rfl) _ _ _ (frames_not_fresh hmem hprov hvf)⟩
  rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
  · cases e1; exact hprov.fresh_not_vonly hv
  cases e1
  rw [hprov.fresh] at e2; cases e2

/-- **`malloc` keeps `MemInv`** (`malloc_agree`), extending `μ`. -/
theorem MemInv.malloc (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n c : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc)
    (hoom : (Mem.malloc m .malloc n 16 true c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' s' m' ∧
        ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
      (runMemE (handle_malloc [.DVALUE_I sz x] 8) s)
      (Mem.malloc m .malloc n 16 true c) :=
  (malloc_agree μ gs s m h.rel h.wf h.prov hpad sz x n c hn hpos hmax hoom).imp
    fun _ _ hr hL ⟨μ', hle, hrel, hpb, hval⟩ =>
      have hs := malloc_side h.rel h.prov h.vframes h.vheap h.globs sz x hr
      ⟨μ', hle, ⟨hrel, hpb, hs.1, hs.2.1, h.wf.malloc hL, h.heapNotDead.malloc hL, hs.2.2,
        h.copyStack.malloc hL⟩, hval⟩

end Malloc


section Free

/-- Vellvm's `free` keeps `VFrameBytes`, `VHeapBytes` and `GlobalsNotHeap`, when the freed root's
pointers all belong to `aid`. No frame holds `aid`: the frames above the globals' by
`MemRel.frame_aid_ne_heap`, the globals' frame by `GlobalsNotHeap`. -/
theorem free_side {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) (hw : m.Wf)
    (hvf : VFrameBytes s) (hvh : VHeapBytes s) (hg : GlobalsNotHeap s) (addr : Z) (aid : N)
    (hnz : addr.toInt ≠ 0)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    {s' : VState} {u : Unit}
    (hr : runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s = .raise_ret (s', u)) :
    VFrameBytes s' ∧ VHeapBytes s' ∧ GlobalsNotHeap s' := by
  cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
  | none =>
    obtain ⟨e, he⟩ := runMemE_free_none s addr _ hnz hl
    rw [he] at hr; cases hr
  | some ps =>
    rw [runMemE_free_some s addr _ hnz ps hl] at hr
    cases hr
    have hglob := hg.not_aid hvh addr aid hroot ⟨ps, hl⟩
    refine ⟨hvf.freeHeap hvh hl (hroot ps hl) fun f hf p hp => ?_, hvh.freeHeap hmem hl,
      hg.freeHeap addr ps⟩
    obtain ⟨fs, g, hfg, hfs, -⟩ := hmem.frames
    rw [hfg] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil ps (hvh.nonempty addr ps hl)
      have := MemRel.frame_aid_ne_heap hw hfs hmem.heap hl hq f hf p hp
      rwa [hroot ps hl q hq] at this
    · rw [List.mem_singleton] at hf; subst hf
      exact hglob fs f hfg p hp

/-- **`free` keeps `MemInv`** (`free_agree_prov`). That the freed allocation is not in Vellvm's
globals' frame comes from `MemInv.globs` (`GlobalsNotHeap`), established at entry. -/
theorem MemInv.free (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hnz : addr.toInt ≠ 0)
    (hD4 : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV s) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, m.meta? b = some k → k.kind = .heap fam → fam = .malloc) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemInv μ s' m')
      (runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) s)
      ((Mem.free m .malloc (.val (blockPtr b addr base))).map ((), ·)) :=
  (free_agree_prov μ gs s m h.rel h.prov hpad h.vheap addr aid b base hι hoff hnz hD4
    (fun k fam hk hkind => h.heapNotDead b k fam hk hkind) hroot hfam).imp
    fun _ _ hr hL ⟨hrel, hpb⟩ => by
    obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
    have hs := free_side h.rel h.wf h.vframes h.vheap h.globs addr aid hnz hroot hr
    exact ⟨hrel, hpb, hs.1, hs.2.1, h.wf.free hL', h.heapNotDead.free hL', hs.2.2,
      h.copyStack.free hL'⟩

end Free

end Equiv.Ops
