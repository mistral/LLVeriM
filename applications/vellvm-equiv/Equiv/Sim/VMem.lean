import Equiv.Sim.VLaws
import Equiv.Sim.VEval

/-!
# Symbolic execution of Vellvm's memory model

The memory handler runs a `memS` computation (`Interfaces/Memory.lean`) with `memM_interp`
(`Handlers/Memory.lean`). These are its rewriting laws: the monad laws of `memS_bind`, and
`memM_interp` of each constructor and of the two choices (`fresh_prov`, `next_key`).
-/

open ITree Vellvm.Numeric Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

namespace Equiv.Sim

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer

section
variable {S A P X Y : Type}
@[simp] theorem memS_bind_eq (c : memS S A P X) (k : X → memS S A P Y) : (c >>= k) = memS_bind c k := rfl
@[simp] theorem memS_pure_eq (x : X) : (pure x : memS S A P X) = Mret x := rfl
@[simp] theorem memS_map_eq (f : X → Y) (c : memS S A P X) : (f <$> c) = memS_bind c (fun x => Mret (f x)) := rfl
@[simp] theorem memS_bind_Mret (x : X) (k : X → memS S A P Y) : memS_bind (Mret x) k = k x := rfl
@[simp] theorem memS_bind_Mchoose (c) (g) (k : X → memS S A P Y) : memS_bind (Mchoose c g) k = Mchoose c (fun a => memS_bind (g a) k) := rfl
@[simp] theorem memS_bind_Mget (g) (k : X → memS S A P Y) : memS_bind (Mget g) k = Mget (fun σ => memS_bind (g σ) k) := rfl
@[simp] theorem memS_bind_Mput (σ) (g) (k : X → memS S A P Y) : memS_bind (Mput σ g) k = Mput σ (fun _ => memS_bind (g ()) k) := rfl
@[simp] theorem memS_bind_Mub (s) (k : X → memS S A P Y) : memS_bind (Mub s) k = Mub s := rfl
@[simp] theorem memS_bind_Moom (s) (k : X → memS S A P Y) : memS_bind (Moom s) k = Moom s := rfl
@[simp] theorem memS_bind_Merr (s) (k : X → memS S A P Y) : memS_bind (Merr s) k = Merr s := rfl
@[simp] theorem memS_bind_assoc {Z} (c : memS S A P X) (k : X → memS S A P Y) (k' : Y → memS S A P Z) : memS_bind (memS_bind c k) k' = memS_bind c (fun x => memS_bind (k x) k') := by
  induction c with
  | Mget g ih => simp [memS_bind, ih]
  | Mput σ g ih => simp [memS_bind, ih]
  | Mchoose c g ih => simp [memS_bind, ih]
  | _ => rfl
end
section
variable {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {X Y : Type}
theorem memM_interp_Mret (x : X) (σ : state) : memM_interp (E := E) (Mret x) σ = Ret (σ, x) := by
  simp [memM_interp]; rfl
theorem memM_interp_fresh_prov (k : provenance → memM Y) (σ : state) :
    memM_interp (E := E) (memS_bind (fresh_prov ()) k) σ =
      memM_interp (k (next_provenance σ.state_provenance)) { state_memory_stack := σ.state_memory_stack, state_provenance := next_provenance σ.state_provenance } := by
  simp [memM_interp, fresh_prov, Mfresh_prov, memS_bind, fresh_provenance]
theorem memM_interp_Mget (k : state → memM Y) (σ : state) :
    memM_interp (E := E) (Mget k) σ = memM_interp (k σ) σ := by simp [memM_interp]
theorem memM_interp_Mput (σ' : state) (k : Unit → memM Y) (σ : state) :
    memM_interp (E := E) (Mput σ' k) σ = memM_interp (k ()) σ' := by simp [memM_interp]
theorem memM_interp_next_key (sz al : N) (k : Z → memM Y) (σ : state) :
    memM_interp (E := E) (memS_bind (next_key sz al) k) σ =
      memM_interp (k (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory al)) σ := by
  simp [memM_interp, next_key, Mnext_key, memS_bind]
end
section
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
theorem TreeMap_maxKey?_empty {α β : Type} {cmp : α → α → Ordering} : (Std.TreeMap.empty : Std.TreeMap α β cmp).maxKey? = none := by simp
theorem EOU_pure_eq {X : Type} (x : X) : (pure x : Vellvm.Semantics.EOU.EOU X) = Vellvm.Semantics.EOU.raise_ret x := rfl
theorem EOU_bind_ret {X Y : Type} (x : X) (k : X → Vellvm.Semantics.EOU.EOU Y) : (Vellvm.Semantics.EOU.raise_ret x >>= k) = k x := rfl
end

section
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.DynamicValues
variable {E : Type → Type} [FailureE -< E]
/-- The debug hook of the global handler is a no-op. -/
theorem update_globals_ref_eq {T : Type} (e : GlobalE T) (g : global_env) :
    update_globals_ref (E := E) e g = Ret (g, ()) := rfl
/-- The debug global handler is the global handler. -/
theorem handle_global_debug_eq {T : Type} (e : GlobalE T) (g : global_env) :
    handle_global_debug (E := E) e g = handle_global e g := by
  simp only [handle_global_debug, update_globals_ref_eq, stateT_bind_app, stateT_pure_app, ITree.pure_eq, ITree.bind_eq, bind_ret_l]
  exact bind_ret_r _
theorem handle_global_debug_write (k : Vellvm.Syntax.LLVMAst.raw_id) (v : dvalue) (g : global_env) :
  handle_global_debug (E := E) (GlobalWrite k v) g = Ret (Maps.add k v g, ()) := by
  simp only [handle_global_debug, handle_global, update_globals_ref_eq, stateT_bind_app, stateT_pure_app, ITree.pure_eq, ITree.bind_eq, bind_ret_l]
theorem handle_global_debug_read (k : Vellvm.Syntax.LLVMAst.raw_id) (g : global_env) (v : dvalue) (h : Maps.lookup k g = some v) :
  handle_global_debug (E := E) (GlobalRead k) g = Ret (g, v) := by
  simp only [handle_global_debug, handle_global, h, update_globals_ref_eq, stateT_bind_app, stateT_pure_app, ITree.pure_eq, ITree.bind_eq, bind_ret_l]
end

section
open Vellvm.Semantics.Handlers.Local Vellvm.Semantics.DynamicValues
variable {E : Type → Type} [FailureE -< E]
/-- The debug hook of the local handler is a no-op. -/
theorem update_locals_ref_eq {T : Type} (e : LocalE T) (l : local_env) :
    update_locals_ref (E := E) e l = Ret (l, ()) := rfl
/-- The debug local handler is the local handler. -/
theorem handle_local_debug_eq {T : Type} (e : LocalE T) (l : local_env) :
    handle_local_debug (E := E) e l = handle_local e l := by
  simp only [handle_local_debug, update_locals_ref_eq, stateT_bind_app, stateT_pure_app, ITree.pure_eq, ITree.bind_eq, bind_ret_l]
  exact bind_ret_r _
end

end Equiv.Sim

namespace Equiv.Sim
section
open Vellvm.Utils.IntMaps
/-- `IM.find` after `IM.add`: the key comparison is closed and `veval` decides it. -/
theorem IM_find_add {α : Type _} (k k' : Z) (v : α) (m : IM.t α) :
    IM.find k (IM.add k' v m) = if IM.cmp k' k = .eq then some v else IM.find k m := by
  unfold IM.find IM.add
  exact Std.TreeMap.getElem?_insert
theorem IM_find_empty {α : Type _} (k : Z) : IM.find k (IM.empty : IM.t α) = none := by
  unfold IM.find IM.empty; exact Std.TreeMap.getElem?_emptyc
theorem lookup_eq_find {α : Type _} (k : Z) (m : IntMap α) : lookup k m = IM.find k m := rfl
theorem IP_of_list_cons {α : Type _} (k : Z) (v : α) (l : List (IM.key × α)) :
    IP.of_list ((k, v) :: l) = IM.add k v (IP.of_list l) := rfl
theorem IP_of_list_nil {α : Type _} : IP.of_list ([] : List (IM.key × α)) = IM.empty := rfl
end
end Equiv.Sim

namespace Equiv.Sim
theorem TreeMap_getElem?_empty {α β : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp] (k : α) :
    (Std.TreeMap.empty : Std.TreeMap α β cmp)[k]? = none := Std.TreeMap.getElem?_emptyc
/-- `Maps.lookup`/`Maps.add` at `rmap` (local environments, block maps) are `RM.find`/`RM.add`. -/
theorem rmap_lookup_eq {V : Type _} (k : Vellvm.Syntax.LLVMAst.raw_id) (m : Vellvm.Syntax.RawIdMaps.rmap V) :
    Maps.lookup k m = Vellvm.Syntax.RawIdMaps.RM.find k m := rfl
theorem rmap_add_eq {V : Type _} (k : Vellvm.Syntax.LLVMAst.raw_id) (v : V) (m : Vellvm.Syntax.RawIdMaps.rmap V) :
    Maps.add k v m = Vellvm.Syntax.RawIdMaps.RM.add k v m := rfl
end Equiv.Sim

/-! ## `allocate_dtyp` on a state with a frame

`allocate_dtyp_run` is the result of `allocate_dtyp dt n a` (an `alloca` of `n` elements of `dt`,
`dt` not `void`) on a state whose frame stack is non-empty: the block's pointer is
`next_key_with_alignment m a` with the next provenance; the memory, the frame and the provenance
become `allocMem`, `allocPtrs ... ++ f` and `next_provenance p`. `allocBytes`, `allocMem` and
`allocPtrs` are irreducible names, so a large `n` (D-0036's `2^64 - 1`) is never unfolded;
`allocPtrs` is `Classical.choose` of `consecutive_ret` (`get_consecutive_ptrs` never fails).
Use it with `erw` after folding the allocation into an irreducible constant (see `VTactic.lean`,
"How to prove a Vellvm side", and `Equiv/Differences/Vellvm/D0036.lean`). The namespace
`Equiv.Sim.VAlloc` keeps `allocPtrs`/`add_all_to_frame_snoc` apart from `Equiv.Bridge`'s. -/
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Equiv.Sim
namespace Equiv.Sim.VAlloc
section
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Vellvm.Semantics.EOU Vellvm.Semantics.MemoryBytes
theorem loop_ret {α β : Type} (f : α → EOU β) (hf : ∀ a, ∃ b, f a = raise_ret b) :
    ∀ (l : List α) (acc : List β), ∃ r, Vellvm.Utils.ListUtil.map_monad_acc.loop f acc l = raise_ret r := by
  intro l; induction l with
  | nil => intro acc; exact ⟨_, rfl⟩
  | cons a l ih =>
    intro acc; obtain ⟨b, hb⟩ := hf a
    obtain ⟨r, hr⟩ := ih (b :: acc)
    exact ⟨r, by simp only [Vellvm.Utils.ListUtil.map_monad_acc.loop, hb]; exact hr⟩

theorem seq_ret {β : Type} (f : _root_.N → EOU β) (hf : ∀ a, ∃ b, f a = raise_ret b) :
    ∀ (k : Nat) (acc : List β) (cur : _root_.N), ∃ r, Vellvm.Utils.ListUtil.seq_map_monad_acc_go f acc cur k = raise_ret r := by
  intro k; induction k with
  | zero => intro acc cur; exact ⟨_, rfl⟩
  | succ k ih =>
    intro acc cur; obtain ⟨b, hb⟩ := hf cur
    obtain ⟨r, hr⟩ := ih (b :: acc) (_root_.N.succ cur)
    exact ⟨r, by simp only [Vellvm.Utils.ListUtil.seq_map_monad_acc_go, hb]; exact hr⟩

theorem consecutive_ret (p : ptr) (size : _root_.N) : ∃ ptrs, get_consecutive_ptrs p size = raise_ret ptrs := by
  obtain ⟨ixs, hixs⟩ := seq_ret (β := Z) _ (fun a => ⟨_, rfl⟩) (Vellvm.Utils.ListUtil.N_to_nat_safe size) [] 0
  obtain ⟨r, hr⟩ := loop_ret (ptr_byte_offset p) (fun a => ⟨_, rfl⟩) ixs []
  refine ⟨r, ?_⟩
  simp only [get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, Vellvm.Utils.ListUtil.seq_map_monad_acc]
  rw [show (Vellvm.Utils.ListUtil.seq_map_monad_acc_go (Vellvm.Semantics.Interfaces.IPtr.from_Z ∘ Z.of_N) [] 0
      (Vellvm.Utils.ListUtil.N_to_nat_safe size)) = raise_ret ixs from hixs]
  exact hr

theorem add_all_to_frame_snoc (ks : List ptr) : ∀ (m : memory) (s : Framestack) (f : Frame) (h : Heap),
    add_all_to_frame ks (mkMemoryStack m (.Snoc s f) h) = mkMemoryStack m (.Snoc s (ks.reverse ++ f)) h := by
  induction ks with
  | nil => intros; rfl
  | cons k ks ih => intro m s f h; simp only [add_all_to_frame, List.foldl] at ih ⊢; rw [show add_to_frame (mkMemoryStack m (.Snoc s f) h) k = mkMemoryStack m (.Snoc s (k :: f)) h from rfl, ih]; simp


/-- The bytes of an allocation of `n` elements of `dt`. -/
@[irreducible] def allocBytes (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : _root_.N) : List memory_byte :=
  Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt))
/-- The memory after the allocation. -/
@[irreducible] def allocMem (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n a : _root_.N) (m : memory) (p : provenance) : memory :=
  Vellvm.Utils.IntMaps.add_all_index_acc (memory_bytes_to_bytes (provenance_to_allocation_id (next_provenance p)) (allocBytes dt n))
    (next_key_with_alignment m a) m
/-- Its pointers. -/
@[irreducible] noncomputable def allocPtrs (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n a : _root_.N) (m : memory) (p : provenance) : List ptr :=
  Classical.choose (consecutive_ret (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p)))
    (Vellvm.Utils.ListUtil.N.length (allocBytes dt n)))

theorem allocate_dtyp_run {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {Y : Type}
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (hdt : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    (n a : _root_.N) (k : ptr → memM Y) (m : memory) (s : Framestack) (f : Frame) (h : Heap) (p : provenance) :
    memM_interp (E := E) (memS_bind (allocate_dtyp dt n a) k) (mkState (mkMemoryStack m (.Snoc s f) h) p) =
      memM_interp (k (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p))))
        (mkState (mkMemoryStack (allocMem dt n a m p) (.Snoc s ((allocPtrs dt n a m p).reverse ++ f)) h) (next_provenance p)) := by
  have hc := Classical.choose_spec (consecutive_ret (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p)))
    (Vellvm.Utils.ListUtil.N.length (allocBytes dt n)))
  have hb : Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt)) = allocBytes dt n := by
    unfold allocBytes; rfl
  have hm : Vellvm.Utils.IntMaps.add_all_index_acc (memory_bytes_to_bytes (provenance_to_allocation_id (next_provenance p)) (allocBytes dt n))
    (next_key_with_alignment m a) m = allocMem dt n a m p := by unfold allocMem; rfl
  have hp : Classical.choose (consecutive_ret (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p)))
    (Vellvm.Utils.ListUtil.N.length (allocBytes dt n))) = allocPtrs dt n a m p := by unfold allocPtrs; rfl
  rw [hp] at hc
  simp only [allocate_dtyp, hdt, hb, Bool.false_eq_true, ite_false, allocate_bytes]
  simp only [memS_bind_eq, memS_bind_assoc, memM_interp_fresh_prov]
  simp only [allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block, memS_bind_eq, memS_pure_eq, memS_bind_assoc, memS_bind_Mret]
  simp only [memM_interp_next_key, lift, int_to_ptr, Vellvm.Semantics.Interfaces.IPtr.from_Z, EOU_bind_ret, EOU_pure_eq, memS_pure_eq, memS_bind_Mret]
  rw [hc]
  simp only [memS_bind_Mret, add_block_to_stack, add_block, add_ptrs_to_frame, get_mem, upd_mem, app_mem, app_mem_stack,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, memS_bind_eq, memS_pure_eq,
    memS_bind_Mret, memS_bind_Mget, memS_bind_Mput, memM_interp_Mget, memM_interp_Mput, ptr_to_int, state_get_memory]
  rw [add_all_to_frame_snoc, ← hm]; rfl
/-- An array dtyp is never `void`, for any length (no evaluation of `n` or of `dt`). -/
theorem dtyp_eqb_array_void (v : Bool) (n : _root_.N) (dt : Vellvm.Syntax.DynamicTypes.dtyp) :
    Vellvm.Syntax.DynamicTypes.dtyp_eqb (.DTYPE_Array v n dt) (.DTYPE_Base .DTYPE_Void) = false := by
  unfold Vellvm.Syntax.DynamicTypes.dtyp_eqb
  split
  · rename_i h _; cases h
  · rfl

/-- **`allocate_dtyp` on an array dtyp runs symbolically**: `allocate_dtyp_run`
for `DTYPE_Array v sz dt`, for every length `sz`, element type `dt`, count `n` and alignment `a`.
Nothing is unfolded per byte: `allocMem`/`allocPtrs` stay opaque, so an `alloca [2^47 x i8]` is
taken in one step. Use: fold the call into an irreducible constant whose array length is written
as a binary positive (`Npos (xH.xO…)`), not as a decimal `OfNat` literal; `vstep`'s `isDefEq`
times out on matching `OfNat.ofNat 140737488355328` against the program's numeral (see
`Equiv/Differences/D0048.lean`, `bigArr_eq`). -/
theorem allocate_dtyp_array_run {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {Y : Type}
    (v : Bool) (sz : _root_.N) (dt : Vellvm.Syntax.DynamicTypes.dtyp)
    (n a : _root_.N) (k : ptr → memM Y) (m : memory) (s : Framestack) (f : Frame) (h : Heap) (p : provenance) :
    memM_interp (E := E) (memS_bind (allocate_dtyp (.DTYPE_Array v sz dt) n a) k) (mkState (mkMemoryStack m (.Snoc s f) h) p) =
      memM_interp (k (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p))))
        (mkState (mkMemoryStack (allocMem (.DTYPE_Array v sz dt) n a m p)
          (.Snoc s ((allocPtrs (.DTYPE_Array v sz dt) n a m p).reverse ++ f)) h) (next_provenance p)) :=
  allocate_dtyp_run _ (dtyp_eqb_array_void v sz dt) n a k m s f h p
end
end Equiv.Sim.VAlloc
