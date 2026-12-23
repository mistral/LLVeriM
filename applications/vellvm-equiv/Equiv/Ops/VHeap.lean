import Equiv.Ops.MemInv
import Equiv.Ops.MainEntryF4Main

/-!
# Vellvm's heap invariant `VHeapBytes` over every memory event

`VHeapBytes` (`MemHeap.lean`) says that each heap root's pointers cover exactly the bytes of their
allocations. It is `free_agree`'s hypothesis `hvh`. This file shows that it holds at `@main`'s
entry and that every Vellvm memory step that returns keeps it.

* `vheap_step_mem`: any `MemoryE` event run by `handle_memoryM` (`MemPush`, `MemPop`, `Alloca`,
  `Load`, `Store`, `Conv`).
* `vheap_step_intrinsic`: any `IntrinsicE` event run by `handle_intrinsicM`: `llvm.memcpy`,
  `llvm.memmove`, `llvm.memset` (which keep the heap map and every byte's owner, `KeepsOwn`),
  `malloc` and `free`. Any other name is an error.
* `MainEntryF4.vheap_init_F4`: the state at `@main`'s entry, under `interpreter_main_entry_F4`'s
  premises (the heap map is empty).

**For paired steps, not a standalone Vellvm invariant.** The step lemmas take `VHeapSide μ s m`:
`MemRel`, `ProvBound`, `VFrameBytes` and LLVM2Lean's `Mem.Wf`. `malloc` and `alloca` need
`ProvBound` (the fresh allocation id owns no byte yet), and `pop` needs `MemRel`/`Mem.Wf`/
`VFrameBytes` (a frame's allocations are not heap allocations). These mention LLVM2Lean's memory
`m`, so the lemmas apply along the lockstep simulation, where `MemInv μ s m` holds:
`MemInv.vheapSide` gives the side conditions. `VHeapExamples.lean` shows that without
`ProvBound` a `malloc` does break `VHeapBytes`.

The pieces: `KeepsOwn` and its combinators (byte reads and writes, `memset`/`memcpy`/`memmove`,
`convert_impure`), `VHeapBytes.handle_malloc`, `VHeapBytes.handle_free`, `VHeapBytes.alloca_any`,
and `HeapInv.lean`'s `VHeapBytes.pop_memRel`.

Consumers: `free_agree`'s `hvh` (`MemHeap.lean`), and the F4 call-site glue.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.Interfaces.Memory (memM memS_bind)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Two states with the same heap map and the same owner at every address. -/
def OwnEq (s s' : VState) : Prop :=
  heapV s' = heapV s ∧
    ∀ a, (read_byte_raw_mem (memV s') a).map Prod.snd = (read_byte_raw_mem (memV s) a).map Prod.snd

theorem OwnEq.refl (s : VState) : OwnEq s s := ⟨rfl, fun _ => rfl⟩

theorem OwnEq.trans {s s' s'' : VState} (h : OwnEq s s') (h' : OwnEq s' s'') : OwnEq s s'' :=
  ⟨h'.1.trans h.1, fun a => (h'.2 a).trans (h.2 a)⟩

/-- A memory computation that, when it returns, keeps the heap map and every byte's owner. -/
def KeepsOwn {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, runMemE c s = .raise_ret (s', x) → OwnEq s s'

namespace KeepsOwn

theorem pure {X : Type} (x : X) : KeepsOwn (pure x : memM X) := by
  intro s s' y h; cases h; exact OwnEq.refl s

theorem ret {X : Type} (x : X) : KeepsOwn (Vellvm.Semantics.Interfaces.Memory.memS.Mret x : memM X) :=
  pure x

theorem ub {X : Type} (e) : KeepsOwn (Vellvm.Semantics.Interfaces.Memory.memS.Mub e : memM X) := by
  intro s s' y h; cases h

theorem err {X : Type} (e) : KeepsOwn (Vellvm.Semantics.Interfaces.Memory.memS.Merr e : memM X) := by
  intro s s' y h; cases h

theorem oom {X : Type} (e) : KeepsOwn (Vellvm.Semantics.Interfaces.Memory.memS.Moom e : memM X) := by
  intro s s' y h; cases h

theorem bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsOwn c) (hk : ∀ x, KeepsOwn (k x)) :
    KeepsOwn (memS_bind c k) := by
  intro s s' y h
  rw [runMemE_bind] at h
  revert h
  cases e : runMemE c s with
  | raise_ret p =>
    intro h
    exact (hc s p.1 p.2 e).trans (hk p.2 p.1 s' y h)
  | _ => intro h; cases h

theorem bind' {X Y : Type} {c : memM X} {k : X → memM Y} (hc : KeepsOwn c) (hk : ∀ x, KeepsOwn (k x)) :
    KeepsOwn (c >>= k) := bind hc hk

theorem lift {X : Type} (c : Vellvm.Semantics.EOU.EOU X) :
    KeepsOwn (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; exact OwnEq.refl s

theorem get {X : Type} {k : VState → memM X} (hk : ∀ σ, KeepsOwn (k σ)) :
    KeepsOwn (Vellvm.Semantics.Interfaces.Memory.memS.Mget k : memM X) :=
  fun s s' y h => hk s s s' y h

theorem loop {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsOwn (f a)) :
    ∀ l : List A, KeepsOwn (Vellvm.Utils.ListUtil.loop_monad f l)
  | [] => pure ()
  | a :: l => bind (hf a) fun _ => loop hf l

theorem mapAcc {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsOwn (f a)) :
    ∀ (acc : List B) (l : List A), KeepsOwn (Vellvm.Utils.ListUtil.map_monad_acc.loop f acc l)
  | _, [] => pure _
  | acc, a :: l => bind (hf a) fun b => mapAcc hf (b :: acc) l

theorem map {A B : Type} {f : A → memM B} (hf : ∀ a, KeepsOwn (f a)) :
    ∀ l : List A, KeepsOwn (Vellvm.Utils.ListUtil.map_monad f l)
  | [] => pure _
  | a :: l => bind (hf a) fun _ => bind (map hf l) fun _ => pure _

theorem fmap {X Y : Type} {c : memM X} {f : X → Y} (hc : KeepsOwn c) : KeepsOwn (f <$> c) :=
  bind hc fun _ => pure _

end KeepsOwn

/-- `Write_byte` through any pointer: it sets the byte with the owner it had. -/
theorem keepsOwn_write_byte (p : VPtr) (b : memory_byte) : KeepsOwn (Write_byte p b) := by
  intro s s' x h
  simp only [Write_byte, read_byte_raw, set_byte_raw, get_mem, upd_mem, app_mem,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind, Vellvm.Semantics.Interfaces.Memory.state_get_memory] at h
  revert h
  cases hb : read_byte_raw_mem (memV s) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    obtain ⟨mb, al⟩ := y
    intro h
    simp only [memS_bind] at h
    split at h
    · simp only [runMemE] at h
      cases h
      refine ⟨rfl, fun a => ?_⟩
      simp only [memV, read_byte_raw_mem, set_byte_raw_mem, IM_find_add']
      split
      · rename_i e; subst e
        simp only [memV, read_byte_raw_mem] at hb; rw [hb]; rfl
      · rfl
    · cases h

/-- `Read_byte` does not change the state. -/
theorem keepsOwn_read_byte (p : VPtr) : KeepsOwn (Read_byte p) := by
  intro s s' x h
  simp only [Read_byte, read_byte_raw, Vellvm.Semantics.Interfaces.Memory.get,
    Equiv.Sim.memS_bind_eq, Equiv.Sim.memS_pure_eq] at h
  simp only [runMemE, Vellvm.Semantics.Interfaces.Memory.memS_bind] at h
  revert h
  cases read_byte_raw_mem (Memory_stack_memory (Vellvm.Semantics.Interfaces.Memory.state_get_memory s))
    (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int p) with
  | none => intro h; cases h
  | some y =>
    intro h
    simp only [memS_bind] at h
    split at h
    · cases h; exact OwnEq.refl s
    · cases h

theorem keepsOwn_write_bytes (p : VPtr) (bs : List memory_byte) : KeepsOwn (write_bytes p bs) :=
  KeepsOwn.bind' (KeepsOwn.lift _) fun _ =>
    KeepsOwn.loop (fun x => by obtain ⟨q, b⟩ := x; exact keepsOwn_write_byte q b) _

theorem keepsOwn_read_bytes (p : VPtr) (n : N) : KeepsOwn (read_bytes p n) :=
  KeepsOwn.bind' (KeepsOwn.lift _) fun _ => KeepsOwn.mapAcc (fun q => keepsOwn_read_byte q) _ _

theorem keepsOwn_write_dvalue (p : VPtr) (dt) (v) : KeepsOwn (write_dvalue p dt v) :=
  KeepsOwn.bind' (KeepsOwn.lift _) fun _ => keepsOwn_write_bytes _ _

theorem keepsOwn_read_dvalue (dt) (p : VPtr) : KeepsOwn (read_dvalue dt p) :=
  KeepsOwn.bind' (keepsOwn_read_bytes _ _) fun _ => KeepsOwn.lift _

/-- A step of `OwnEq` keeps `VHeapBytes`: it reads only the heap map and the bytes' owners. -/
theorem VHeapBytes.of_ownEq {s s' : VState} (h : VHeapBytes s) (e : OwnEq s s') : VHeapBytes s' := by
  have key : ∀ a aid, (∃ mb, read_byte_raw_mem (memV s') a = some (mb, some aid)) ↔
      ∃ mb, read_byte_raw_mem (memV s) a = some (mb, some aid) := by
    intro a aid
    have e := e.2 a
    constructor
    · rintro ⟨mb, hm⟩
      rw [hm] at e
      cases h' : read_byte_raw_mem (memV s) a with
      | none => rw [h'] at e; cases e
      | some x =>
        obtain ⟨mb', al⟩ := x
        rw [h'] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e; exact ⟨mb', rfl⟩
    · rintro ⟨mb, hm⟩
      rw [hm] at e
      cases h' : read_byte_raw_mem (memV s') a with
      | none => rw [h'] at e; cases e
      | some x =>
        obtain ⟨mb', al⟩ := x
        rw [h'] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e; exact ⟨mb', rfl⟩
  have hh : ∀ r, Vellvm.Utils.IntMaps.lookup r (heapV s') = Vellvm.Utils.IntMaps.lookup r (heapV s) :=
    fun r => by rw [e.1]
  refine ⟨fun r ps hl => h.nonempty r ps ((hh r).symm.trans hl), fun r ps hl p hp => ?_,
    fun r ps hl p hp aid ha a mb hb => ?_⟩
  · obtain ⟨aid, mb, ha, hr⟩ := h.bytes r ps ((hh r).symm.trans hl) p hp
    obtain ⟨mb', h'⟩ := (key _ _).2 ⟨mb, hr⟩
    exact ⟨aid, mb', ha, h'⟩
  · obtain ⟨mb', h'⟩ := (key _ _).1 ⟨mb, hb⟩
    exact h.cover r ps ((hh r).symm.trans hl) p hp aid ha a mb' h'

theorem keepsOwn_memset (p : VPtr) (b : memory_byte) (n : N) (v : Bool) : KeepsOwn (memset p b n v) :=
  keepsOwn_write_bytes _ _

theorem keepsOwn_memcpy (src dst : VPtr) (n : N) (v : Bool) : KeepsOwn (memcpy src dst n v) := by
  unfold memcpy
  split
  · exact KeepsOwn.bind' (keepsOwn_read_bytes _ _) fun _ => keepsOwn_write_bytes _ _
  · exact KeepsOwn.ub _

theorem keepsOwn_memmove (src dst : VPtr) (n : N) (v : Bool) : KeepsOwn (memmove src dst n v) :=
  KeepsOwn.bind' (keepsOwn_read_bytes _ _) fun _ => keepsOwn_write_bytes _ _

/-- Closes `KeepsOwn` goals built from binds, matches and `if`s over the leaf lemmas. -/
macro "keeps_own" : tactic => `(tactic| (
  repeat (first
    | exact KeepsOwn.pure _ | exact KeepsOwn.ub _ | exact KeepsOwn.err _ | exact KeepsOwn.oom _
    | exact KeepsOwn.lift _
    | exact keepsOwn_memcpy _ _ _ _ | exact keepsOwn_memmove _ _ _ _ | exact keepsOwn_memset _ _ _ _
    | exact keepsOwn_write_bytes _ _ | exact keepsOwn_read_bytes _ _
    | exact keepsOwn_read_dvalue _ _ | exact keepsOwn_write_dvalue _ _ _
    | (refine KeepsOwn.fmap ?_)
    | (refine KeepsOwn.map (fun _ => ?_) _)
    | (refine KeepsOwn.bind' ?_ fun _ => ?_)
    | (refine KeepsOwn.bind ?_ fun _ => ?_)
    | split)))

theorem keepsOwn_handle_memtransfer (o : Bool) (args) : KeepsOwn (handle_memtransfer o args) := by
  unfold handle_memtransfer; dsimp only
  cases o <;> keeps_own

theorem keepsOwn_handle_memset (args) : KeepsOwn (handle_memset args) := by
  unfold handle_memset; dsimp only
  keeps_own

theorem keepsOwn_convert_impure_base (c t v t') : KeepsOwn (convert_impure_base c t v t') := by
  unfold convert_impure_base assert_inttoptr_types_ok; keeps_own

theorem keepsOwn_convert_impure (c t v t') : KeepsOwn (convert_impure c t v t') := by
  unfold convert_impure
  repeat (first
    | exact KeepsOwn.pure _ | exact KeepsOwn.err _ | exact KeepsOwn.lift _
    | exact keepsOwn_convert_impure_base _ _ _ _
    | (refine KeepsOwn.fmap ?_)
    | (refine KeepsOwn.map (fun _ => ?_) _)
    | (refine KeepsOwn.bind' ?_ fun _ => ?_)
    | split)

/-! ## The heap and stack events -/

open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)

/-- **`malloc_bytes` keeps `VHeapBytes`** (any bytes, any alignment), as `VHeapBytes.malloc`. -/
theorem VHeapBytes.malloc_bytes {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (h : VHeapBytes s) (bytes : List memory_byte) (al : N)
    {s' : VState} {v : VPtr}
    (hr : runMemE (malloc_bytes bytes al) s = .raise_ret (s', v)) : VHeapBytes s' := by
  rw [runMemE_malloc_bytes] at hr
  cases hr
  have h' : VHeapBytes { s with state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } :=
    ⟨h.nonempty, h.bytes, h.cover⟩
  refine VHeapBytes.allocHeap h' _ _ _ (fun i _ => ?_) (fun a mb hb => ?_)
  · exact AllocaAux.next_key_fresh _ _ i
  · rcases hmem.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
    · cases e1; exact hprov.fresh_not_vonly hv
    · cases e1
      rw [hprov.fresh] at e2; cases e2

/-- **`handle_malloc` keeps `VHeapBytes`**, for every argument list: `i<N>` and `iptr` sizes
allocate (`malloc_bytes`), the rest is an error. -/
theorem VHeapBytes.handle_malloc {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (h : VHeapBytes s) (args : List dvalue_base) (al : N)
    {s' : VState} {v : VPtr}
    (hr : runMemE (Vellvm.Semantics.Implementations.Memory.handle_malloc args al) s = .raise_ret (s', v)) : VHeapBytes s' := by
  unfold Vellvm.Semantics.Implementations.Memory.handle_malloc at hr
  split at hr
  · exact VHeapBytes.malloc_bytes hmem hprov h _ _ hr
  · exact VHeapBytes.malloc_bytes hmem hprov h _ _ hr
  · cases hr

/-- Vellvm's `Free` returns only on a heap root, with `VState.freeHeap`. -/
theorem runMemE_Free_ret (s : VState) (p : VPtr) {s' : VState} {u : Unit}
    (hr : runMemE (Free p) s = .raise_ret (s', u)) :
    ∃ blk, Vellvm.Utils.IntMaps.lookup p.1 (heapV s) = some blk ∧ s' = VState.freeHeap s p.1 blk := by
  obtain ⟨addr, pr⟩ := p
  cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV s) with
  | none =>
    simp only [Free] at hr
    simp [runMemE, get_heap, hl, Vellvm.Semantics.Interfaces.Memory.get, bind, pure,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory] at hr
    cases hr
  | some blk =>
    refine ⟨blk, rfl, ?_⟩
    simp only [Free] at hr
    simp [runMemE, get_heap, hl, app_mem, upd_heap, app_heap, Vellvm.Semantics.Interfaces.Memory.get,
      Vellvm.Semantics.Interfaces.Memory.put, bind, pure, Vellvm.Semantics.Interfaces.Pointer.ptr_to_int,
      Vellvm.Semantics.Interfaces.IPtr.to_Z, Vellvm.Semantics.Interfaces.Memory.state_get_memory] at hr
    exact hr.symm

/-- **`handle_free` keeps `VHeapBytes`**, for every argument list: the null pointer is a no-op,
a heap root is `VHeapBytes.freeHeap`, any other address is UB, the rest is UB or an error. -/
theorem VHeapBytes.handle_free {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : VHeapBytes s) (args : List dvalue_base) {s' : VState} {u : Unit}
    (hr : runMemE (Vellvm.Semantics.Implementations.Memory.handle_free args) s = .raise_ret (s', u)) : VHeapBytes s' := by
  unfold Vellvm.Semantics.Implementations.Memory.handle_free at hr
  split at hr
  · split at hr
    · cases hr; exact h
    · obtain ⟨blk, hl, rfl⟩ := runMemE_Free_ret s _ hr
      exact h.freeHeap hmem hl
  · cases hr
  · cases hr

/-- `MemPop` returns only from a frame pop (`VState.pop`). -/
theorem runMemE_pop_ret (s s' : VState) {u : Unit}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.MemPop)) s = .raise_ret (s', u)) :
    s.pop = some s' := by
  cases hp : s.pop with
  | some s'' => rw [runMemE_pop s s'' hp] at hr; cases hr; rfl
  | none =>
    exfalso
    obtain ⟨⟨M, fs, H⟩, pv⟩ := s
    cases fs with
    | Snoc fs f => simp [VState.pop] at hp
    | Singleton f => revert hr; intro hr; cases hr

/-- **`alloca` keeps `VHeapBytes`**, at every type: the void type is UB, the others are
`VHeapBytes.alloca`. -/
theorem VHeapBytes.alloca_any {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hprov : ProvBound μ s) (h : VHeapBytes s) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N)
    (align : Option N) {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s = .raise_ret (s', v)) :
    VHeapBytes s' := by
  cases hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void)
  · exact VHeapBytes.alloca hmem hprov h dt n align hv hr
  · simp only [handle_memoryM, allocate_dtyp, hv, ite_true, Equiv.Sim.memS_bind_eq] at hr
    cases hr

/-- The converse of `IM_mem_elements`. -/
theorem IM_find_of_mem_elements {α : Type} {mem : Vellvm.Utils.IntMaps.IM.t α} {a : Z} {v : α}
    (h : (a, v) ∈ Vellvm.Utils.IntMaps.IM.elements mem) : Vellvm.Utils.IntMaps.IM.find a mem = some v :=
  (Std.TreeMap.mem_toList_iff_getElem?_eq_some
    (t := (mem : Std.TreeMap Vellvm.Utils.IntMaps.IM.key α Vellvm.Utils.IntMaps.IM.cmp))).mp h

/-- **The checker is complete**: `vHeapBytes? s = false` refutes `VHeapBytes s`
(`VHeapExamples`' mutations). -/
theorem vHeapBytes?_complete {s : VState} (h : VHeapBytes s) : vHeapBytes? s = true := by
  simp only [vHeapBytes?, List.all_eq_true]
  rintro ⟨r, ps⟩ hm
  have hl : Vellvm.Utils.IntMaps.lookup r (heapV s) = some ps := IM_find_of_mem_elements hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  refine ⟨⟨h.nonempty r ps hl, fun p hp => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨aid, mb, ha, hb⟩ := h.bytes r ps hl p hp
    simp only [ha]
    rw [hb]
    simp
  · cases ha : VPtr.aid? p with
    | none => rfl
    | some aid =>
      simp only [List.all_eq_true]
      rintro ⟨a, mb, al⟩ hma
      by_cases hal : al = some aid
      · subst hal
        obtain ⟨p', hp', he⟩ := h.cover r ps hl p hp aid ha a mb (IM_find_of_mem_elements hma)
        simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
        exact .inr ⟨p', hp', he⟩
      · simp [hal]

/-- **The side conditions of the step lemma**: Vellvm's state related to LLVM2Lean's memory
(`MemRel`), the provenance counter above every allocation (`ProvBound`), the frames' bytes
(`VFrameBytes`) and LLVM2Lean's well-formedness. The step lemma is for paired steps: it reads the
LLVM2Lean memory `m` only through these. -/
structure VHeapSide (μ : MemMap) (s : VState) (m : Mem) : Prop where
  rel : MemRel μ s m
  prov : ProvBound μ s
  vframes : VFrameBytes s
  wf : m.Wf

/-- `MemInv` gives the side conditions. -/
theorem MemInv.vheapSide {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m) : VHeapSide μ s m :=
  ⟨h.rel, h.prov, h.vframes, h.wf⟩

/-- **Every Vellvm memory event keeps `VHeapBytes`**: `MemPush`, `MemPop`,
`Alloca`, `Load`, `Store` and `Conv`, on every run that returns (`raise_ret`); runs that end in UB,
an error or OOM have no next state. -/
theorem vheap_step_mem {μ : MemMap} {s : VState} {m : Mem} (hs : VHeapSide μ s m) (h : VHeapBytes s)
    {X : Type} (e : Vellvm.Semantics.LLVMEvents.MemoryE X) {s' : VState} {x : X}
    (hr : runMemE (handle_memoryM e) s = .raise_ret (s', x)) : VHeapBytes s' := by
  cases e with
  | MemPush =>
    rw [runMemE_push] at hr; cases hr
    exact ⟨h.nonempty, h.bytes, h.cover⟩
  | MemPop => exact h.pop_memRel hs.rel hs.wf hs.vframes (runMemE_pop_ret s s' hr)
  | Alloca dt n align => exact VHeapBytes.alloca_any hs.rel hs.prov h dt n align hr
  | Load dt a =>
    have hk : KeepsOwn (handle_memoryM (Vellvm.Semantics.LLVMEvents.Load dt a)) := by
      simp only [handle_memoryM]; keeps_own
    exact h.of_ownEq (hk s s' x hr)
  | Store dt a v =>
    have hk : KeepsOwn (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt a v)) := by
      simp only [handle_memoryM]; keeps_own
    exact h.of_ownEq (hk s s' x hr)
  | Conv c t v t' =>
    exact h.of_ownEq (keepsOwn_convert_impure c t v t' s s' x hr)

/-- A returning bind: its first computation returned, and the continuation from there. -/
theorem runMemE_bind_ret {X Y : Type} {c : memM X} {k : X → memM Y} {s s' : VState} {y : Y}
    (hr : runMemE (memS_bind c k) s = .raise_ret (s', y)) :
    ∃ s₁ x, runMemE c s = .raise_ret (s₁, x) ∧ runMemE (k x) s₁ = .raise_ret (s', y) := by
  rw [runMemE_bind] at hr
  revert hr
  cases e : runMemE c s with
  | raise_ret p => intro hr; exact ⟨p.1, p.2, rfl, hr⟩
  | _ => intro hr; cases hr

/-- **Every Vellvm memory intrinsic keeps `VHeapBytes`**: `memcpy`,
`memmove`, `memset` (`KeepsOwn`), `malloc` and `free`, on every run that returns (`raise_ret`); any
other name is an error. -/
theorem vheap_step_intrinsic {μ : MemMap} {s : VState} {m : Mem} (hs : VHeapSide μ s m)
    (h : VHeapBytes s) {X : Type} (e : Vellvm.Semantics.LLVMEvents.IntrinsicE X) {s' : VState} {x : X}
    (hr : runMemE (handle_intrinsicM e) s = .raise_ret (s', x)) : VHeapBytes s' := by
  cases e with
  | Intrinsic t name args va =>
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq] at hr
  obtain ⟨s₁, args', h1, h2⟩ := runMemE_bind_ret hr
  have e1 : s₁ = s := by
    rw [runMemE_lift] at h1; revert h1
    cases (Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd args)) <;> intro h1 <;> cases h1; rfl
  subst e1
  revert h2
  cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic name with
  | none => intro h2; cases h2
  | some f =>
    cases f <;> intro h2 <;> (try cases h2) <;>
      (obtain ⟨s₂, u, h3, h4⟩ := runMemE_bind_ret h2
       cases h4)
    · exact h.of_ownEq (keepsOwn_handle_memtransfer false _ _ _ _ h3)
    · exact h.of_ownEq (keepsOwn_handle_memtransfer true _ _ _ _ h3)
    · exact h.of_ownEq (keepsOwn_handle_memset _ _ _ _ h3)
    · exact h.handle_malloc hs.rel hs.prov _ _ h3
    · exact h.handle_free hs.rel _ h3

end Equiv.Ops

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Sim.VMainF1

namespace Equiv.Ops.MainEntryF4

/-- **`VHeapBytes` at `@main`'s entry, for F4 modules**: the heap map is
empty after `build_global_environment` and `build_main_args`, so there is no root to check. This
is the heap projection of `interpreter_main_entry_F4`, under its premises. -/
theorem vheap_init_F4 (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hba : mcfg_block_addresses q = [])
  (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
  (hni : ∀ d ∈ q.m_definitions, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
  (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
  (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
  (hgi : ∀ g ∈ q.m_globals, GInit g (ini g).1 (ini g).2)
  (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK)
   ∧ VHeapBytes s0.1 := by
  obtain ⟨F, fv, a, s0, ht, -, -, -, -, -, -, -, -, -, -, hvh, -⟩ :=
    interpreter_main_entry_F4 prog q df hq hba hnd hni hal hv ini hgi hmain hn
  exact ⟨F, fv, a, s0, ht, hvh⟩

end Equiv.Ops.MainEntryF4
