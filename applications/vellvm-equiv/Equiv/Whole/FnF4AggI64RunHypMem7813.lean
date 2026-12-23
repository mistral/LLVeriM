import Equiv.Whole.FnF4AggI64RunHypPos
import Equiv.Whole.FnF4AggI64RunHypPuts
import Equiv.Whole.WalkLibF4
import Equiv.Whole.FreeF4Lemmas

/-!
# The runs of `@h0`'s `malloc`, `memcpy` and `free` (`mem_step_7/8/13`)

Helpers for `FnF4AggI64RunHypInv.mem_step_7`, `mem_step_8` and `mem_step_13` (`H0Mem`).
They do not mention `H0Inv`, so `FnF4AggI64RunHypInv` imports this file.

* `cpy_run_inv`: every terminating run of `@h0`'s `call @llvm.memcpy(ptr %h6, ptr @g1, i64 8, i1 false)`
  keeps the locals and changes the memory only by `OwnEq` (`keepsOwn_handle_memtransfer`). The
  argument `@g1` is a global, so `runsTo_intrCall` (local atoms only) does not apply; the run is
  inverted as in `WalkLibF4.LibInv.libIntr_run_inv'`.
* `malloc8_step` / `free_h6_step`: the runs of `%h6 = call ptr @malloc(i64 8)` and
  `call void @free(ptr %h6)` (`runsTo_intrCall`).
* `ownEq_read`: owned bytes survive `OwnEq`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypMem7813

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Denotation
open Equiv.Whole Equiv.Whole.FnF4AggI64RunHypPos
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr Equiv.Sim.Call
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- A byte owned by `i` stays owned by `i` across `OwnEq`. -/
theorem ownEq_read {σ σ' : state} (h : Equiv.Ops.OwnEq σ σ') {z : Z} {i : N}
    (ho : ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, some i)) :
    ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ') z = some (mb, some i) := by
  obtain ⟨mb, hm⟩ := ho
  have e := h.2 z
  rw [hm] at e
  cases h' : read_byte_raw_mem (Equiv.Ops.memV σ') z with
  | none => rw [h'] at e; cases e
  | some p => rw [h'] at e; obtain ⟨mb', o⟩ := p; simp at e; subst e; exact ⟨mb', rfl⟩

/-- `handle_intrinsicM` of `llvm.memcpy.p0.p0.i64` keeps the owners and the heap map. -/
theorem memcpy_ownEq (t : dtyp) (args : List (dtyp × dvalue)) (va : Option _) (σ σ' : state)
    (x : exc ⊕ dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t (string% "llvm.memcpy.p0.p0.i64") args va)) σ =
      .raise_ret (σ', x)) : Equiv.Ops.OwnEq σ σ' := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq] at h
  obtain ⟨s₁, args', h1, h2⟩ := Equiv.Ops.runMemE_bind_ret h
  have e1 : s₁ = σ := by
    rw [Equiv.Ops.runMemE_lift] at h1; revert h1
    cases (Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd args)) <;> intro h1 <;> cases h1; rfl
  subst e1
  revert h2
  rw [Equiv.Ops.heap_names_intrinsic.2.2.1]
  intro h2
  obtain ⟨s₂, u, h3, h4⟩ := Equiv.Ops.runMemE_bind_ret h2
  cases h4
  exact Equiv.Ops.keepsOwn_handle_memtransfer false _ _ _ _ h3

open Equiv.Whole.RelF4.LibInv in
/-- **The `memcpy` of `@h0`, inverted**: a terminating run keeps the locals and changes the memory
only by `OwnEq`. -/
theorem cpy_run_inv (F : FTab) (m9 : List (metadata dtyp)) (hm9 : metadata_range m9 = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s s' : FusedS)
    (hrun : RunsTo F (denote_instr ((IVoid 2, iCpy), m9) va) s () s') :
    ∃ σ', Equiv.Ops.OwnEq s.1 σ' ∧ s' = (σ', s.2) := by
  have hfa : ann_fun_attributes ([] : List (annotation dtyp)) = [] := rfl
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq (IVoid 2) _ _ _ [] m9 va .Intr_memcpy
    Equiv.Ops.heap_names_intrinsic.2.2.1 hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := tauTo_bind_ret_inv4 h0
  obtain ⟨hs1, dvs, rfl, -, -⟩ := callArgs_run (mcfg_ctx F) [Name (string% "g1")] msg _
    (by decide +kernel) s s1 vs ha
  rw [hs1] at hk
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) (DTYPE_Base DTYPE_Void) _ _ va .Intr_memcpy
    Equiv.Ops.heap_names_intrinsic.2.2.1 (.inl rfl) _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp := VRun_call_post (VRunner (mcfg_ctx F) Unit) (IVoid 2) (DTYPE_Base DTYPE_Void) [] m9 hfa rfl hm9
    (fun _ => Ret ()) (σ', s.2) v
  simp only [VRunner, VRun_ret] at hp
  have hs := TauTo.ret_ret (TauTo.ret_of hp hk2)
  exact ⟨σ', memcpy_ownEq _ _ _ _ _ _ hr, (Prod.mk.inj hs).1.symm⟩

/-- The `malloc` block's address and id after `malloc(8)` at `s`. -/
abbrev nk8 (s : FusedS) : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8
abbrev np8 (s : FusedS) : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance
abbrev bytes8 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  generate_num_poison_bytes (Z.to_N (Integers.unsigned 64 (Integers.repr 64 8)))
/-- The state after `%x = malloc(8)` at `s`. -/
abbrev malloc8St (s : FusedS) (x : raw_id) : FusedS :=
  callWrite (IId x) (DVALUE_Base (DVALUE_Pointer (nk8 s, some [np8 s])))
    (Equiv.Bridge.VState.allocHeap { s.1 with state_provenance := np8 s } (np8 s) (nk8 s) bytes8, s.2)

theorem bytes8_len : bytes8.length = 8 := by
  unfold bytes8; rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide

/-- `%h6 = call ptr @malloc(i64 8)` runs to `malloc8St`. -/
theorem malloc8_step (F : FTab) (m8 : List (metadata dtyp)) (hm8 : metadata_range m8 = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) :
    RunsTo F (denote_instr ((IId (Name (string% "h6")), iH6), m8) va) s () (malloc8St s (Name (string% "h6"))) :=
  FreeF4Examples.runsTo_intrCall F (IId (Name (string% "h6"))) ptrT (string% "malloc")
    [((i64, dec Decimal.Nil.D8), [])] m8 va .Intr_malloc
    Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm8 s
    [DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))]
    (by simp only [List.mapM_cons, List.mapM_nil, FnF4AggI64RunHypPuts.atom_dec8]; rfl) _ _
    (FreeF4Examples.intr_malloc_run _ _ _ _ _ _)

/-- `call void @free(ptr %h6)` runs, at a heap root. -/
theorem free_h6_step (F : FTab) (m14 : List (metadata dtyp)) (hm14 : metadata_range m14 = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) (addr : Z) (pr)
    (hp : Maps.lookup (Name (string% "h6")) (locals s) = some (DVALUE_Base (DVALUE_Pointer (addr, pr))))
    (h0 : addr.toInt ≠ 0) (blk) (hl : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV s.1) = some blk) :
    RunsTo F (denote_instr ((IVoid 4, iFree), m14) va) s () (Equiv.Ops.VState.freeHeap s.1 addr blk, s.2) :=
  FreeF4Examples.free_stepL F (Name (string% "h6")) 4 m14 hm14 va s addr pr hp h0 blk hl

/-- `malloc(8)` keeps every byte already in memory. -/
theorem read_malloc8_old (s : FusedS) (x : raw_id) (z : Z) (o)
    (h : read_byte_raw_mem (Equiv.Ops.memV s.1) z = some o) :
    read_byte_raw_mem (Equiv.Ops.memV (malloc8St s x).1) z = some o := by
  show read_byte_raw_mem (Memory_stack_memory (state_memory_stack
    (Equiv.Bridge.VState.allocHeap { s.1 with state_provenance := np8 s } (np8 s) (nk8 s) bytes8))) z = _
  rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ z ?_]
  · exact h
  intro j _ he
  have hlt := Equiv.Sim.VMainF1.lt_next_key (Memory_stack_memory (state_memory_stack s.1)) 8 z
    (by show read_byte_raw_mem (Equiv.Ops.memV s.1) z ≠ none; rw [h]; simp)
  have e := congrArg Z.toInt he
  rw [Z.toInt_ofInt] at e
  change z.toInt < (nk8 s).toInt at hlt
  omega

/-- The `malloc(8)` block's bytes are owned by its fresh id. -/
theorem read_malloc8_new (s : FusedS) (x : raw_id) (j : Nat) (hj : j < 8) :
    read_byte_raw_mem (Equiv.Ops.memV (malloc8St s x).1) (Z.ofInt ((nk8 s).toInt + j)) =
      some (bytes8[j]'(by rw [bytes8_len]; exact hj), some (np8 s)) :=
  Equiv.Bridge.read_allocHeap_in _ _ _ _ j (by rw [bytes8_len]; exact hj)

/-- The `malloc(8)` block is a live heap start. -/
theorem live_malloc8 (s : FusedS) (x : raw_id) : LiveHeapStart (malloc8St s x).1 (nk8 s) (np8 s) := by
  refine ⟨?_, ?_⟩
  · show (Vellvm.Utils.IntMaps.lookup (nk8 s) (Memory_stack_heap (state_memory_stack
      (Equiv.Bridge.VState.allocHeap { s.1 with state_provenance := np8 s } (np8 s) (nk8 s) bytes8)))).isSome
    rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2 (nk8 s), if_pos ⟨rfl, by rw [bytes8_len]; omega⟩]
    rfl
  · have := read_malloc8_new s x 0 (by omega)
    rw [FreeF4Examples.toInt_add0] at this
    exact ⟨_, this⟩

end Equiv.Whole.FnF4AggI64RunHypMem7813
