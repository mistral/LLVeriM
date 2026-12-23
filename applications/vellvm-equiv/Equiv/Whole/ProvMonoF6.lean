import Equiv.Ops.MemInvInitMain

/-!
# Vellvm's provenance counter never decreases

`ProvMono c`: a run of the memory computation `c` that returns ends with a provenance counter
(`state_provenance`) at least the one it started from. Every handler that Vellvm's memory model runs
is `ProvMono`: `provMono_handle_memoryM` (the `MemoryE` events `MemPush`, `MemPop`, `Alloca`,
`Load`, `Store`, `Conv`) and `provMono_handle_intrinsicM` (the `IntrinsicE` events: `llvm.memcpy`,
`llvm.memmove`, `llvm.memset`, `malloc`, `free`; any other name is an error). Only `fresh_prov`
moves the counter (`Cfresh_prov`, to `next_provenance`, one more); everything else keeps it.

`prov_le_of_mem` and `prov_le_of_intr` restate the two at the premises of `Runner.mem` and
`Runner.intr` (`Sim/VInstr.lean`), where the run is `memM_interp (E := MCFGEbot)` returning
`Ret (σ', x)`. They are the per-event facts of `provGe2_reach6`, whose monotonicity along a
`VStep6` arm is built from them.
-/

namespace Equiv.Whole.ProvMonoF6

open Equiv.Ops Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.Interfaces.Memory (memM memS_bind)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A memory computation that does not decrease the provenance counter** on any run that
returns. -/
def ProvMono {X : Type} (c : memM X) : Prop :=
  ∀ s s' x, runMemE c s = .raise_ret (s', x) → s.state_provenance.toNat ≤ s'.state_provenance.toNat

namespace ProvMono

theorem pure {X : Type} (x : X) : ProvMono (Pure.pure x : memM X) := by
  intro s s' y h; cases h; exact Nat.le_refl _

theorem ub {X : Type} (e) : ProvMono (Vellvm.Semantics.Interfaces.Memory.memS.Mub e : memM X) := by
  intro s s' y h; cases h

theorem err {X : Type} (e) : ProvMono (Vellvm.Semantics.Interfaces.Memory.memS.Merr e : memM X) := by
  intro s s' y h; cases h

theorem oom {X : Type} (e) : ProvMono (Vellvm.Semantics.Interfaces.Memory.memS.Moom e : memM X) := by
  intro s s' y h; cases h

theorem mub {X : Type} (e) : ProvMono (Vellvm.Semantics.Interfaces.Memory.mub e : memM X) := ub e

theorem merr {X : Type} (e) : ProvMono (Vellvm.Semantics.Interfaces.Memory.merr e : memM X) := err e

theorem bind {X Y : Type} {c : memM X} {k : X → memM Y} (hc : ProvMono c)
    (hk : ∀ x, ProvMono (k x)) : ProvMono (memS_bind c k) := by
  intro s s' y h
  rw [runMemE_bind] at h
  revert h
  cases e : runMemE c s with
  | raise_ret p => intro h; exact Nat.le_trans (hc s p.1 p.2 e) (hk p.2 p.1 s' y h)
  | _ => intro h; cases h

theorem bind' {X Y : Type} {c : memM X} {k : X → memM Y} (hc : ProvMono c)
    (hk : ∀ x, ProvMono (k x)) : ProvMono (c >>= k) := bind hc hk

theorem lift {X : Type} (c : Vellvm.Semantics.EOU.EOU X) :
    ProvMono (Vellvm.Semantics.Interfaces.Memory.lift c : memM X) := by
  intro s s' y h
  rw [runMemE_lift] at h
  revert h; cases c <;> intro h <;> cases h; exact Nat.le_refl _

theorem get {X : Type} {k : VState → memM X} (hk : ∀ σ, ProvMono (k σ)) :
    ProvMono (Vellvm.Semantics.Interfaces.Memory.memS.Mget k : memM X) :=
  fun s s' y h => hk s s s' y h

theorem loop {A B : Type} {f : A → memM B} (hf : ∀ a, ProvMono (f a)) :
    ∀ l : List A, ProvMono (Vellvm.Utils.ListUtil.loop_monad f l)
  | [] => pure ()
  | a :: l => bind (hf a) fun _ => loop hf l

theorem mapAcc {A B : Type} {f : A → memM B} (hf : ∀ a, ProvMono (f a)) :
    ∀ (acc : List B) (l : List A), ProvMono (Vellvm.Utils.ListUtil.map_monad_acc.loop f acc l)
  | _, [] => pure _
  | acc, a :: l => bind (hf a) fun b => mapAcc hf (b :: acc) l

theorem map {A B : Type} {f : A → memM B} (hf : ∀ a, ProvMono (f a)) :
    ∀ l : List A, ProvMono (Vellvm.Utils.ListUtil.map_monad f l)
  | [] => pure _
  | a :: l => bind (hf a) fun _ => bind (map hf l) fun _ => pure _

theorem get_ : ProvMono (Vellvm.Semantics.Interfaces.Memory.get : memM VState) :=
  get fun _ => pure _

theorem fmap {X Y : Type} {c : memM X} {f : X → Y} (hc : ProvMono c) : ProvMono (f <$> c) :=
  bind hc fun _ => pure _

end ProvMono

/-! ## The state updates and the two choices -/

theorem provMono_app_mem (f) : ProvMono (app_mem f) := by
  intro s s' y h; cases h; exact Nat.le_refl _

theorem provMono_app_heap (f) : ProvMono (app_heap f) := by
  intro s s' y h; cases h; exact Nat.le_refl _

theorem provMono_app_frame_stack (f) : ProvMono (app_frame_stack f) := by
  intro s s' y h; cases h; exact Nat.le_refl _

theorem provMono_app_mem_stack (f) : ProvMono (app_mem_stack f) := by
  intro s s' y h; cases h; exact Nat.le_refl _

theorem provMono_next_key (sz al : N) :
    ProvMono (Vellvm.Semantics.Interfaces.Memory.next_key sz al : memM Z) := by
  intro s s' y h; cases h; exact Nat.le_refl _

/-- `fresh_prov` moves the counter one up (`next_provenance`). -/
theorem provMono_fresh_prov :
    ProvMono (Vellvm.Semantics.Interfaces.Memory.fresh_prov () : memM _) := by
  intro s s' y h; cases h
  exact Nat.le_of_lt (next_provenance_toNat_gt _)


/-! ## The primitives of the memory model -/

theorem provMono_read_byte_raw (msg) (a : Z) : ProvMono (read_byte_raw msg a) := by
  unfold read_byte_raw
  refine ProvMono.bind' ProvMono.get_ fun σ => ?_
  split
  · exact ProvMono.pure _
  · exact ProvMono.ub _

theorem provMono_read_byte (p : VPtr) : ProvMono (Read_byte p) := by
  unfold Read_byte
  refine ProvMono.bind' (provMono_read_byte_raw _ _) fun ⟨b, a⟩ => ?_
  show ProvMono (if _ then _ else _)
  split
  · exact ProvMono.pure _
  · exact ProvMono.ub _


theorem provMono_get_mem : ProvMono (get_mem : memM memory) := by
  unfold get_mem; exact ProvMono.bind' ProvMono.get_ fun _ => ProvMono.pure _

theorem provMono_get_heap : ProvMono (get_heap : memM _) := by
  unfold get_heap; exact ProvMono.bind' ProvMono.get_ fun _ => ProvMono.pure _

theorem provMono_get_framestack : ProvMono (get_framestack : memM _) := by
  unfold get_framestack; exact ProvMono.bind' ProvMono.get_ fun _ => ProvMono.pure _

theorem provMono_get_frame : ProvMono (get_frame : memM _) := by
  unfold get_frame get_frame_stack
  refine ProvMono.bind' (ProvMono.bind' ProvMono.get_ fun _ => ProvMono.pure _) fun fs => ?_
  cases fs <;> exact ProvMono.pure _

theorem provMono_set_byte_raw (a : Z) (b) : ProvMono (set_byte_raw a b) := by
  unfold set_byte_raw upd_mem
  exact ProvMono.bind' provMono_get_mem fun _ => provMono_app_mem _

theorem provMono_write_byte (p : VPtr) (b : memory_byte) : ProvMono (Write_byte p b) := by
  unfold Write_byte
  refine ProvMono.bind' (provMono_read_byte_raw _ _) fun ⟨_, a⟩ => ?_
  show ProvMono (if _ then _ else _)
  split
  · exact provMono_set_byte_raw _ _
  · exact ProvMono.ub _

theorem provMono_get_free_block (sz al : N) (pr) : ProvMono (get_free_block sz al pr) := by
  unfold get_free_block
  exact ProvMono.bind' (provMono_next_key _ _) fun _ => ProvMono.bind' (ProvMono.lift _) fun _ =>
    ProvMono.bind' (ProvMono.lift _) fun _ => ProvMono.pure _

theorem provMono_add_block (aid) (p : VPtr) (ps) (bs : List memory_byte) :
    ProvMono (add_block aid p ps bs) := by
  unfold add_block upd_mem
  exact ProvMono.bind' provMono_get_mem fun _ => provMono_app_mem _

theorem provMono_allocate_bytes_with_pr (bs : List memory_byte) (al : N) (pr) :
    ProvMono (Allocate_bytes_with_pr bs al pr) := by
  unfold Allocate_bytes_with_pr add_block_to_stack add_ptrs_to_frame
  exact ProvMono.bind' (provMono_get_free_block _ _ _) fun ⟨_, _⟩ =>
    ProvMono.bind' (ProvMono.bind' (provMono_add_block _ _ _ _) fun _ => provMono_app_mem_stack _)
      fun _ => ProvMono.pure _

theorem provMono_malloc_bytes_with_pr (bs : List memory_byte) (al : N) (pr) :
    ProvMono (Malloc_bytes_with_pr bs al pr) := by
  unfold Malloc_bytes_with_pr add_block_to_heap add_ptrs_to_heap
  exact ProvMono.bind' (provMono_get_free_block _ _ _) fun ⟨_, _⟩ =>
    ProvMono.bind' (ProvMono.bind' (provMono_add_block _ _ _ _) fun _ => provMono_app_mem_stack _)
      fun _ => ProvMono.pure _

theorem provMono_mempush : ProvMono (Mempush : memM Unit) := by
  unfold Mempush; exact provMono_app_frame_stack _

theorem provMono_mempop : ProvMono (Mempop : memM Unit) := by
  unfold Mempop app_frame_stack_eob upd_frame_stack
  exact ProvMono.bind' provMono_get_frame fun _ =>
    ProvMono.bind' (ProvMono.bind' provMono_get_framestack fun _ =>
      ProvMono.bind' (ProvMono.lift _) fun _ => provMono_app_frame_stack _) fun _ =>
      provMono_app_mem _

theorem provMono_free (p : VPtr) : ProvMono (Free p) := by
  unfold Free upd_heap
  refine ProvMono.bind' provMono_get_heap fun h => ?_
  split
  · exact ProvMono.ub _
  · exact ProvMono.bind' (provMono_app_mem _) fun _ => provMono_app_heap _

/-! ## The operations of `MemoryModel` -/

theorem provMono_read_bytes (p : VPtr) (n : N) : ProvMono (read_bytes p n) :=
  ProvMono.bind' (ProvMono.lift _) fun _ => ProvMono.mapAcc (fun q => provMono_read_byte q) _ _

theorem provMono_write_bytes (p : VPtr) (bs : List memory_byte) : ProvMono (write_bytes p bs) :=
  ProvMono.bind' (ProvMono.lift _) fun _ =>
    ProvMono.loop (fun x => by obtain ⟨q, b⟩ := x; exact provMono_write_byte q b) _

theorem provMono_read_dvalue (dt) (p : VPtr) : ProvMono (read_dvalue dt p) :=
  ProvMono.bind' (provMono_read_bytes _ _) fun _ => ProvMono.lift _

theorem provMono_write_dvalue (p : VPtr) (dt) (v) : ProvMono (write_dvalue p dt v) :=
  ProvMono.bind' (ProvMono.lift _) fun _ => provMono_write_bytes _ _

theorem provMono_allocate_bytes (bs : List memory_byte) (al : N) :
    ProvMono (allocate_bytes bs al) :=
  ProvMono.bind' provMono_fresh_prov fun _ => provMono_allocate_bytes_with_pr _ _ _

theorem provMono_malloc_bytes (bs : List memory_byte) (al : N) :
    ProvMono (malloc_bytes bs al) :=
  ProvMono.bind' provMono_fresh_prov fun _ => provMono_malloc_bytes_with_pr _ _ _

theorem provMono_allocate_dtyp (dt) (n al : N) : ProvMono (allocate_dtyp dt n al) := by
  unfold allocate_dtyp
  split
  · exact ProvMono.ub _
  · exact provMono_allocate_bytes _ _

theorem provMono_convert_impure_base (c t v t') : ProvMono (convert_impure_base c t v t') := by
  unfold convert_impure_base assert_inttoptr_types_ok
  repeat (first
    | exact ProvMono.pure _ | exact ProvMono.ub _ | exact ProvMono.err _ | exact ProvMono.lift _
    | exact ProvMono.mub _ | exact ProvMono.merr _
    | (refine ProvMono.bind' ?_ fun _ => ?_)
    | split)

theorem provMono_convert_impure (c t v t') : ProvMono (convert_impure c t v t') := by
  unfold convert_impure
  repeat (first
    | exact ProvMono.pure _ | exact ProvMono.err _ | exact ProvMono.lift _
    | exact ProvMono.mub _ | exact ProvMono.merr _
    | exact provMono_convert_impure_base _ _ _ _
    | (refine ProvMono.fmap ?_)
    | (refine ProvMono.map (fun _ => ?_) _)
    | (refine ProvMono.bind' ?_ fun _ => ?_)
    | split)

theorem provMono_memcpy (src dst : VPtr) (n : N) (v : Bool) : ProvMono (memcpy src dst n v) := by
  unfold memcpy
  split
  · exact ProvMono.bind' (provMono_read_bytes _ _) fun _ => provMono_write_bytes _ _
  · exact ProvMono.ub _

theorem provMono_memmove (src dst : VPtr) (n : N) (v : Bool) : ProvMono (memmove src dst n v) :=
  ProvMono.bind' (provMono_read_bytes _ _) fun _ => provMono_write_bytes _ _

theorem provMono_memset (p : VPtr) (b : memory_byte) (n : N) (v : Bool) :
    ProvMono (memset p b n v) :=
  provMono_write_bytes _ _

theorem provMono_handle_memtransfer (o : Bool) (args) : ProvMono (handle_memtransfer o args) := by
  have hf : ∀ a b n v, ProvMono ((if o then memmove else memcpy) a b n v) := by
    intro a b n v; cases o
    · exact provMono_memcpy a b n v
    · exact provMono_memmove a b n v
  unfold handle_memtransfer; dsimp only
  repeat (first
    | exact ProvMono.pure _ | exact ProvMono.ub _ | exact ProvMono.err _
    | exact ProvMono.mub _ | exact ProvMono.merr _
    | exact hf _ _ _ _
    | (refine ProvMono.bind' ?_ fun _ => ?_)
    | split)

theorem provMono_handle_memset (args) : ProvMono (handle_memset args) := by
  unfold handle_memset; dsimp only
  repeat (first
    | exact ProvMono.pure _ | exact ProvMono.ub _ | exact ProvMono.err _
    | exact ProvMono.mub _ | exact ProvMono.merr _
    | exact provMono_memset _ _ _ _
    | (refine ProvMono.bind' ?_ fun _ => ?_)
    | split)

theorem provMono_handle_malloc (args) (al : N) : ProvMono (handle_malloc args al) := by
  unfold handle_malloc
  split
  · exact provMono_malloc_bytes _ _
  · exact provMono_malloc_bytes _ _
  · exact ProvMono.err _

theorem provMono_handle_free (args) : ProvMono (handle_free args) := by
  unfold handle_free
  split
  · split
    · exact ProvMono.pure _
    · exact provMono_free _
  · exact ProvMono.ub _
  · exact ProvMono.err _

/-! ## The two handlers -/

/-- **Every Vellvm memory event keeps or raises the provenance counter**: `MemPush`, `MemPop`,
`Alloca` (one `fresh_prov`), `Load`, `Store` and `Conv`. -/
theorem provMono_handle_memoryM {X : Type} (e : Vellvm.Semantics.LLVMEvents.MemoryE X) :
    ProvMono (handle_memoryM e) := by
  cases e with
  | MemPush => exact provMono_mempush
  | MemPop => exact provMono_mempop
  | Alloca t n al =>
    exact ProvMono.bind' (provMono_allocate_dtyp _ _ _) fun _ => ProvMono.pure _
  | Load t a =>
    simp only [handle_memoryM]
    split
    · exact provMono_read_dvalue _ _
    · exact ProvMono.ub _
  | Store t a v =>
    simp only [handle_memoryM]
    split
    · exact provMono_write_dvalue _ _ _
    · exact ProvMono.ub _
  | Conv c t v t' => exact provMono_convert_impure _ _ _ _

/-- **Every Vellvm memory intrinsic keeps or raises the provenance counter**: `llvm.memcpy`,
`llvm.memmove`, `llvm.memset`, `malloc` (one `fresh_prov`) and `free`; any other name is an
error. -/
theorem provMono_handle_intrinsicM {X : Type} (e : Vellvm.Semantics.LLVMEvents.IntrinsicE X) :
    ProvMono (handle_intrinsicM e) := by
  cases e with
  | Intrinsic t name args va =>
  simp only [handle_intrinsicM]
  refine ProvMono.bind' (ProvMono.lift _) fun args' => ?_
  split
  · exact ProvMono.bind' (provMono_handle_memtransfer _ _) fun _ => ProvMono.pure _
  · exact ProvMono.bind' (provMono_handle_memtransfer _ _) fun _ => ProvMono.pure _
  · exact ProvMono.bind' (provMono_handle_memset _) fun _ => ProvMono.pure _
  · exact ProvMono.bind' (provMono_handle_malloc _ _) fun _ => ProvMono.pure _
  · exact ProvMono.bind' (provMono_handle_free _) fun _ => ProvMono.pure _
  · exact ProvMono.err _

/-! ## At the runner's premises -/

/-- **`Runner.mem`'s premise keeps or raises the counter** (`Sim/VInstr.lean`). -/
theorem prov_le_of_mem {X : Type} (e : Vellvm.Semantics.LLVMEvents.MemoryE X) (σ σ' : VState)
    (x : X)
    (h : Vellvm.Semantics.Handlers.Memory.memM_interp (E := Vellvm.Semantics.LLVMEvents.MCFGEbot)
      (handle_memoryM e) σ = ITree.Ret (σ', x)) :
    σ.state_provenance.toNat ≤ σ'.state_provenance.toNat :=
  provMono_handle_memoryM e σ σ' x (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h)

/-- **`Runner.intr`'s premise keeps or raises the counter** (`Sim/VInstr.lean`). -/
theorem prov_le_of_intr (t) (f) (args) (va) (σ σ' : VState) (x)
    (h : Vellvm.Semantics.Handlers.Memory.memM_interp (E := Vellvm.Semantics.LLVMEvents.MCFGEbot)
      (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic t f args va)) σ =
        ITree.Ret (σ', x)) :
    σ.state_provenance.toNat ≤ σ'.state_provenance.toNat :=
  provMono_handle_intrinsicM _ σ σ' x (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h)

end Equiv.Whole.ProvMonoF6
