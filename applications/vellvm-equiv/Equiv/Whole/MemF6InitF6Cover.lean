import Equiv.Whole.PtrBytesInitF6

/-!
# `VFrameCover` at `@main`'s entry

`MemF6.vcover` at `@main`'s varargs block. Vellvm's state after `a4`, the globals' allocations and
the initialiser stores has one frame (`Singleton g`) listing every byte (`AllListed`, decided at
`a4` and kept by allocations and stores). Then `Mempush`, the varargs `alloca` (a fresh frame
listing its new block) and its store (`Back`: same frames, every byte has an old byte of the same
owner) keep `VFrameCover` (`vFrameCover_main`).

`VFrameCover.alloc'` and `fresh_no_byte6` repeat `RelF6FrameCover`'s lemmas under this namespace.
-/
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.MemoryBytes
open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Semantics.EOU

namespace Equiv.Whole.MemF6InitF6Cover

/-- `s'` has `s`'s frames, and each byte of `s'` sits where `s` had a byte of the same owner. -/
def Back (s s' : VState) : Prop :=
  Memory_stack_frame_stack (state_memory_stack s') = Memory_stack_frame_stack (state_memory_stack s) ∧
  ∀ z mb o, read_byte_raw_mem (memV s') z = some (mb, o) → ∃ mb', read_byte_raw_mem (memV s) z = some (mb', o)

theorem Back.refl (s : VState) : Back s s := ⟨rfl, fun _ mb _ h => ⟨mb, h⟩⟩

theorem Back.trans {s1 s2 s3 : VState} (h1 : Back s1 s2) (h2 : Back s2 s3) : Back s1 s3 :=
  ⟨h2.1.trans h1.1, fun z mb o h => by
    obtain ⟨mb', h'⟩ := h2.2 z mb o h
    exact h1.2 z mb' o h'⟩

theorem write_byte_back (s : VState) (p : VPtr) (b : memory_byte) {s' : VState} {u : Unit}
    (h : runMemE (Write_byte p b) s = .raise_ret (s', u)) : Back s s' := by
  obtain ⟨a, pr⟩ := p
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some q =>
    obtain ⟨mb, aid⟩ := q
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, hr,
          Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Bind.bind, pure,
          Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
          Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
    split at h
    · simp only [runMemE] at h
      cases h
      refine ⟨rfl, ?_⟩
      intro z mb' o hx
      simp only [memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add'] at hx ⊢
      split at hx
      · rename_i he
        subst he; cases hx; exact ⟨mb, hr⟩
      · exact ⟨_, hx⟩
    · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h

theorem loop_write_back (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (l : List (VPtr × memory_byte)) (s : VState) {s' : VState} {u : Unit},
    runMemE (Vellvm.Utils.ListUtil.loop_monad f l) s = .raise_ret (s', u) → Back s s'
  | [], s, s', u, h => by
    simp [Vellvm.Utils.ListUtil.loop_monad, runMemE] at h
    cases h; exact Back.refl s
  | y :: l, s, s', u, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f y) _) s = _ at h
    rw [runMemE_bind, hf] at h
    cases hw : runMemE (Write_byte y.1 y.2) s with
    | raise_ret p =>
      rw [hw] at h
      obtain ⟨s1, u1⟩ := p
      exact (write_byte_back s y.1 y.2 hw).trans (loop_write_back f hf l s1 h)
    | _ => rw [hw] at h; cases h

theorem write_bytes_back (s : VState) (p : VPtr) (bs : List memory_byte) {s' : VState} {u : Unit}
    (h : runMemE (write_bytes p bs) s = .raise_ret (s', u)) : Back s s' := by
  obtain ⟨a, pr⟩ := p
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq] at h
  change runMemE _ s = _ at h
  rw [Equiv.Ops.zip_acc_eq] at h
  exact loop_write_back _ (fun x => by cases x; rfl) _ s h

theorem store_back (s : VState) (dt) (a v) {s' : VState} {u : Unit}
    (h : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt a v)) s = .raise_ret (s', u)) :
    Back s s' := by
  simp only [handle_memoryM] at h
  split at h
  · simp only [write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
    revert h
    cases Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none with
    | raise_ret bs => intro h; exact write_bytes_back s _ bs h
    | _ => intro h; cases h
  · simp [Vellvm.Semantics.Interfaces.Memory.mub, runMemE] at h

open Equiv.Whole.RelF6

/-- **One frame, listing every byte**: Vellvm's state has a single frame `g`, and every byte of
its memory sits at an address that `g` lists. -/
def AllListed (s : VState) : Prop :=
  ∃ g, Memory_stack_frame_stack (state_memory_stack s) = .Singleton g ∧
    ∀ a mb o, read_byte_raw_mem (memV s) a = some (mb, o) → ∃ p' ∈ g, p'.1 = a

theorem AllListed.vFrameCover {s : VState} (h : AllListed s) : VFrameCover s := by
  obtain ⟨g, hg, hl⟩ := h
  intro f hf p hp aid ha a mb hr
  rw [hg] at hf
  simp only [framesV, List.mem_singleton] at hf
  subst hf
  exact hl a mb _ hr

theorem AllListed.back {s s' : VState} (h : AllListed s) (hb : Back s s') : AllListed s' := by
  obtain ⟨g, hg, hl⟩ := h
  refine ⟨g, hb.1.trans hg, fun a mb o hr => ?_⟩
  obtain ⟨mb', hr'⟩ := hb.2 a mb o hr
  exact hl a mb' o hr'

theorem AllListed.allocStack {s : VState} (h : AllListed s) (aid : N) (addr : Z)
    (bytes : List memory_byte) : AllListed (s.allocStack aid addr bytes) := by
  classical
  obtain ⟨g, hg, hl⟩ := h
  refine ⟨_, allocStack_frames_singleton s aid addr bytes hg, fun a mb o hr => ?_⟩
  by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    exact ⟨_, List.mem_append_left _ (List.mem_reverse.2 (mem_allocPtrs.2 ⟨j, hj, rfl⟩)), rfl⟩
  · rw [read_allocStack_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
    obtain ⟨p', hp', he⟩ := hl a mb o hr
    exact ⟨p', List.mem_append_right _ hp', he⟩

theorem AllListed.allocStacks : ∀ {s : VState} (_ : AllListed s) (ys : List AllocE),
    AllListed (s.allocStacks ys)
  | _, h, [] => h
  | _, h, _ :: ys => AllListed.allocStacks (h.allocStack _ _ _) ys

theorem AllListed.vallocs {s s' : VState} {ys} (h : VAllocs s ys s') (hA : AllListed s) :
    AllListed s' := by
  have he := (VAllocs.spec h).2.2.2.2.2
  obtain ⟨g, hg, hl⟩ := hA.allocStacks ys
  refine ⟨g, by rw [he]; exact hg, fun a mb o hr => hl a mb o ?_⟩
  simpa only [memV, he] using hr

theorem AllListed.stores {σ σ' : VState} {ws} (h : Equiv.Ops.MainEntryF4.VStores σ ws σ')
    (hA : AllListed σ) : AllListed σ' := by
  induction h with
  | nil => exact hA
  | cons dt a aid v hrun _ ih => exact ih (hA.back (store_back _ _ _ _ hrun))

/-- The checker of `AllListed`. -/
def allListed? (s : VState) : Bool :=
  match Memory_stack_frame_stack (state_memory_stack s) with
  | .Singleton g => (Vellvm.Utils.IntMaps.IM.elements (memV s)).all fun x =>
      g.any fun p => decide (@Eq Z p.1 x.1)
  | _ => false

theorem allListed?_sound {s : VState} (h : allListed? s = true) : AllListed s := by
  unfold allListed? at h
  split at h
  · rename_i g hg
    refine ⟨g, hg, fun a mb o hr => ?_⟩
    have := List.all_eq_true.1 h _ (IM_mem_elements hr)
    simpa using this
  · cases h

theorem allListed_a4 : AllListed Equiv.Ops.MemInvVOnlyExamples.a4 :=
  allListed?_sound (by decide +kernel)

theorem VFrameCover.back' {s s' : VState} (h : VFrameCover s) (hb : Back s s') : VFrameCover s' := by
  intro f hf p hp aid ha a mb hr
  rw [hb.1] at hf
  obtain ⟨mb', hr'⟩ := hb.2 a mb _ hr
  exact h f hf p hp aid ha a mb' hr'

theorem VFrameCover.push' {s : VState} (h : VFrameCover s) : VFrameCover s.push := by
  intro f hf p hp
  simp only [VState.push, framesV, List.mem_cons] at hf
  rcases hf with rfl | hf
  · simp at hp
  · exact h f hf p hp


theorem fresh_no_byte6 {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (a : Z) (mb : memory_byte) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a ≠
      some (mb, some (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)) := by
  intro hb
  rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
  · cases e1; exact hprov.fresh_not_vonly hv
  cases e1
  rw [hprov.fresh] at e2; cases e2

theorem VFrameCover.alloc' {s : VState} (h : VFrameCover s) (aid : N)
    (haid : ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f,
      VPtr.aid? p ≠ some aid)
    (hnew : ∀ a mb, read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a ≠
      some (mb, some aid))
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) (addr : Z)
    (bytes : List memory_byte) :
    VFrameCover (s.allocStack aid addr bytes) := by
  classical
  -- A byte of an old allocation `aid' ≠ aid` in the new memory is an old byte.
  have hold : ∀ aid' a mb, aid' ≠ aid →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) a
        = some (mb, some aid') →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid') := by
    intro aid' a mb hne hr
    by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at hr
      cases hr; exact absurd rfl hne
    · rw [read_allocStack_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
      exact hr
  have hframes := allocStack_frames s aid addr bytes hst
  have hf_old : ∀ g ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ g, ∀ aid',
      VPtr.aid? p = some aid' → ∀ a mb,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack (s.allocStack aid addr bytes))) a
        = some (mb, some aid') → ∃ p' ∈ g, p'.1 = a := by
    intro g hg p hp aid' ha a mb hr
    have hne : aid' ≠ aid := fun e => haid g hg p hp (e ▸ ha)
    exact h g hg p hp aid' ha a mb (hold aid' a mb hne hr)
  rw [hst] at hf_old haid
  intro g hg p hp aid' ha a mb hr
  rw [hframes] at hg
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hg
  · rcases List.mem_append.1 hp with hp' | hp'
    · -- `p` is a new pointer, so `aid' = aid`; the byte is a new one, listed by `allocPtrs`.
      obtain ⟨i, hi, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp')
      cases ha
      by_cases hin : ∃ j, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
      · obtain ⟨j, hj, rfl⟩ := hin
        exact ⟨(Z.ofInt (addr.toInt + j), some [aid]),
          List.mem_append_left _ (List.mem_reverse.2 (mem_allocPtrs.2 ⟨j, hj, rfl⟩)), rfl⟩
      · rw [read_allocStack_out s aid addr bytes a fun j hj he => hin ⟨j, hj, he⟩] at hr
        exact absurd hr (hnew a mb)
    · obtain ⟨p', hp'', he⟩ := hf_old f (by simp [framesV]) p hp' aid' ha a mb hr
      exact ⟨p', List.mem_append_right _ hp'', he⟩
  · exact hf_old g (by simp [framesV, hg]) p hp aid' ha a mb hr

/-- **The cover at `@main`'s varargs block**: from `AllListed s` (one frame listing every byte),
through `Mempush`, the varargs `alloca` and its store. -/
theorem vFrameCover_main {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hA : AllListed s)
    (h : MemInv μ s m) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s.push = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    VFrameCover σ2 := by
  have hp := h.push
  have hc1 : VFrameCover s.push := VFrameCover.push' hA.vFrameCover
  obtain ⟨g, hg, -⟩ := hA
  rw [AllocaAux.alloca_run dt n align _ hv] at hr1
  injection hr1 with hr1
  obtain ⟨rfl, -⟩ := Prod.mk.inj hr1
  refine VFrameCover.back' ?_ (store_back _ _ _ _ hr2)
  exact VFrameCover.alloc'
    (s := { state_memory_stack := s.push.state_memory_stack,
            state_provenance := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.push.state_provenance })
    hc1 (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.push.state_provenance)
    (frames_not_fresh hp.rel hp.prov hp.vframes)
    (fresh_no_byte6 hp.rel hp.prov) (fs := .Singleton g) (f := []) (by simp [VState.push, hg]) _ _

end Equiv.Whole.MemF6InitF6Cover
