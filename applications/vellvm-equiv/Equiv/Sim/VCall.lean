import Equiv.Sim.VCfg
import Equiv.Fragment
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG
/-!
# Calls, Vellvm side

A call of a function defined in the module, under `interp_mcfg`'s handlers (`Runner`), from any
state:

* `Run_function`: `denote_function df` checks its calling convention and attributes, pushes a memory
  frame and the arguments' local frame, allocates and stores the (empty) varargs block, runs the
  body, then pops both frames. For an F0 prototype (no return or parameter attributes, inert
  function attributes), none of these steps fails: the 0-byte varargs `alloca` and `store` succeed
  on any memory (`alloca_ok`, `store_ok`), and the pop succeeds after the push (`pop_ok`).
* `VRun_call`: an internal call event through a non-null pointer naming `df`: a `CallSpec` for
  `mcfg_ctx fundefs`, which `Runner.call` feeds back to the caller. The caller's local frame is
  restored and the callee's memory frame freed (`retSt`).

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/
namespace Equiv.Sim.VInstr
variable [Pa : Params]
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem apply_attrs_nil {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (msg : string) (t : dtyp) (v : dvalue) :
    (apply_attrs [] msg t v : itree E dvalue) = Ret v := by
  have h1 : value_attr_nonnull [] v = v := by unfold value_attr_nonnull; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option]))
  have h2 : ∀ w, value_attr_align [] w = w := fun w => by unfold value_attr_align; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option]))
  have h3 : ∀ w, value_attr_range [] w = w := fun w => by unfold value_attr_range; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option]))
  simp only [apply_attrs, apply_value_attrs, value_attrs_poison, value_attr_nofpclass, h1, h2, h3,
    assert_attrs_dereferenceable, Vellvm.Utils.ListUtil.find_option,
    List.any_nil, Bool.false_and, Bool.false_eq_true, ite_false, EOU_to_itree, ITree.pure_eq, ITree.bind_eq]
  show ITree.bind (Ret v) (fun v => ITree.bind (Ret ()) fun _ => Ret v) = _
  simp only [bind_ret_l]

theorem apply_args_attrs_nil {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrss : List (List param_attr)) (h : attrss.all List.isEmpty = true) (msg : string) (args : List (dtyp × dvalue)) :
    (apply_args_attrs attrss msg args : itree E _) = Ret args := by
  induction args generalizing attrss with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨t, v⟩ := a
    cases attrss with
    | nil => simp only [apply_args_attrs, apply_attrs_nil, ITree.bind_eq, bind_ret_l, ih [] rfl, ITree.pure_eq]
    | cons a r =>
      simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨rfl, h⟩ := h
      simp only [apply_args_attrs, apply_attrs_nil, ITree.bind_eq, bind_ret_l, ih r h, ITree.pure_eq]

theorem combine_lists_varargs_eq {A B : Type} (xs : List A) (ys : List B) (h : xs.length = ys.length) :
    combine_lists_varargs xs ys = raise_ret (List.zip xs ys, []) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp at h
  | cons x xs ih => cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [combine_lists_varargs, ih ys h]; rfl

/-- The memory after `MemPush`: a new, empty frame on top. -/
def pushMS (ms : Memory_stack) : Memory_stack :=
  mkMemoryStack ms.Memory_stack_memory (.Snoc ms.Memory_stack_frame_stack initial_frame) ms.Memory_stack_heap

/-- The local frame a call pushes for the arguments `args` of `df`. -/
def argFrame (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) : stack_frame :=
  Build_stack_frame
    (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args df) args)))
    none (some (printer_object.printer_get_loc ()))


theorem mem_push_eq : (mem_push : CFGtop Unit) = Vis (memE MemPush) Ret := rfl
theorem mem_pop_eq : (mem_pop : CFGtop Unit) = Vis (memE MemPop) Ret := rfl
theorem stack_push_eq (a : List (raw_id × dvalue)) : (stack_push a : CFGtop Unit) = Vis (stkE (StackPush a)) Ret := rfl
theorem stack_pop_eq : (stack_pop : CFGtop Unit) = Vis (stkE StackPop) Ret := rfl
theorem alloca_eq (t : dtyp) (n : N) (al : Option N) : (alloca t n al : CFGtop dvalue) = Vis (memE (Alloca t n al)) Ret := rfl
theorem store_eq (t : dtyp) (a v : dvalue) : (store t a v : CFGtop Unit) = Vis (memE (Store t a v)) Ret := rfl

section Fn
variable {R O : Type} (r : Runner R O)

theorem Run_vis_mem {X : Type} (e : MemoryE X) (k : X → CFGtop R) (s : FusedS) (σ' : state) (x : X)
    (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
    TauTo (r.run (ITree.bind (Vis (memE e) Ret) k) s) (r.run (k x) (σ', s.2)) := by
  rw [bind_vis]; refine (r.mem e _ s σ' x h).trans (.of_eq ?_); rw [bind_ret_l]

theorem Run_vis_stack {X : Type} (e : StackE X) (k : X → CFGtop R) (s : FusedS) (ls' : stack_frame × stack) (x : X)
    (h : handle_stack (E := MCFGEbot) e s.2.1 = Ret (ls', x)) :
    TauTo (r.run (ITree.bind (Vis (stkE e) Ret) k) s) (r.run (k x) (s.1, (ls', s.2.2))) := by
  rw [bind_vis]; refine (r.stack e _ s ls' x h).trans (.of_eq ?_); rw [bind_ret_l]

end Fn
end Equiv.Sim.VInstr

namespace Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false
def allocaSt (σ : state) : state :=
  mkState σ.state_memory_stack (next_provenance σ.state_provenance)
def allocaPtr (σ : state) : ptr :=
  (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory (Npos xH),
   allocation_id_to_prov (provenance_to_allocation_id (next_provenance σ.state_provenance)))

theorem alloca_ok (σ : state) : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true []) 1 none)) σ =
    Ret (allocaSt σ, DVALUE_Base (DVALUE_Pointer (allocaPtr σ))) := by
  simp (config := {decide := true}) only [handle_memoryM, memS_bind_eq, memS_pure_eq, memS_bind_Mret, memS_bind_assoc,
    allocate_dtyp, allocate_bytes, ite_false, allocate_bytes_with_pr, Allocate_bytes_with_pr, get_free_block,
    memM_interp_fresh_prov, memM_interp_next_key, store_size_dtyp, dtyp_alignment,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment, Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment,
    get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, lift, generate_poison_bytes, generate_num_poison_bytes,
    generate_num_poison_bytes_h, veval, EOU_bind_ret, EOU_pure_eq, add_block_to_stack, add_block, add_ptrs_to_frame, get_mem, upd_mem, app_mem, app_mem_stack,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    memS_bind_Mget, memS_bind_Mput, Vellvm.Semantics.Handlers.Memory.pad_to, Vellvm.Semantics.Handlers.Memory.pad_amount, int_to_ptr,
    Vellvm.Utils.ListUtil.map_monad_acc, Vellvm.Utils.ListUtil.map_monad_acc.loop, ptr_byte_offset, alloc_size_dtyp, pad_to_align,
    memM_interp_Mget, memM_interp_Mput, memM_interp_Mret, add_all_index_acc, state_get_memory, add_all_to_frame, List.foldl, add_to_frame,
    Vellvm.Utils.ListUtil.N.length, Vellvm.Utils.ListUtil.N.length_h, Vellvm.Utils.ListUtil.N_to_nat_safe]
  rfl

theorem store_ok (σ : state) (p : ptr) : memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true []) (DVALUE_Base (DVALUE_Pointer p)) (canonicalize_agg (DTYPE_Struct true []) []))) σ =
    Ret (σ, ()) := by
  simp (config := {decide := true}) only [handle_memoryM, memS_bind_eq, memS_pure_eq, memS_bind_Mret, memS_bind_assoc,
    store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    lift, veval, EOU_bind_ret, EOU_pure_eq, Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put,
    memS_bind_Mget, memS_bind_Mput, memM_interp_Mget, memM_interp_Mput, memM_interp_Mret,
    write_dvalue, write_bytes, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes, Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h,
    Vellvm.Semantics.MemoryBytes.acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes,
    canonicalize_agg, agg_is_poison, dtyp_is_empty, fields_all_poison, dvalue_is_poison, List.all_cons, List.all_nil,
    Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_true, Bool.false_or,
    Vellvm.Utils.ListUtil.seq_map_monad_acc, Vellvm.Utils.ListUtil.seq_map_monad_acc_go,
    Vellvm.Utils.ListUtil.N_to_nat_safe, Vellvm.Utils.ListUtil.N.length, Vellvm.Utils.ListUtil.N.length_h, Vellvm.Utils.ListUtil.zip_acc, Vellvm.Utils.ListUtil.zip_acc_go,
    Vellvm.Semantics.MemoryBytes.accumulate_padding, Vellvm.Semantics.MemoryBytes.accumulate_padding_bytes,
    Vellvm.Utils.ListUtil.map_monad_acc, Vellvm.Utils.ListUtil.map_monad_acc.loop, get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq,
    write_byte, Write_byte, ptr_provenance, access_allowed, List.foldl]
  rfl

theorem push_ok (σ : state) : memM_interp (E := MCFGEbot) (handle_memoryM MemPush) σ =
    Ret (mkState (pushMS σ.state_memory_stack) σ.state_provenance, ()) := by
  simp only [handle_memoryM, mempush, Mempush, app_frame_stack, push_frame_stack, memS_bind_eq, memS_pure_eq,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, memS_bind_Mget, memS_bind_Mput, memS_bind_Mret,
    memM_interp_Mget, memM_interp_Mput, memM_interp_Mret]
  rfl

theorem pop_ok (σ : state) (fs : Framestack) (f : Frame)
    (h : σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs f) :
    memM_interp (E := MCFGEbot) (handle_memoryM MemPop) σ =
    Ret (mkState (mkMemoryStack (free_frame_memory f σ.state_memory_stack.Memory_stack_memory) fs σ.state_memory_stack.Memory_stack_heap)
           σ.state_provenance, ()) := by
  obtain ⟨⟨m, f, hp⟩, p⟩ := σ
  simp only at h; subst h
  simp only [handle_memoryM, mempop, Mempop, get_frame, get_frame_stack, app_frame_stack_eob, get_framestack, pop_frame_stack,
    upd_frame_stack, app_frame_stack, app_mem, lift, state_get_memory,
    memS_bind_eq, memS_pure_eq, memS_bind_assoc, EOU_pure_eq,
    Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, memS_bind_Mget, memS_bind_Mput, memS_bind_Mret,
    memM_interp_Mget, memM_interp_Mput, memM_interp_Mret]

theorem stack_push_ok (env : stack_frame) (stk : stack) (a : List (raw_id × dvalue)) :
    handle_stack (E := MCFGEbot) (StackPush a) (env, stk) =
    Ret ((Build_stack_frame (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty a) none
      (some (printer_object.printer_get_loc ())), env :: stk), ()) := by
  simp only [handle_stack, ITree.pure_eq, ITree.bind_eq, bind_ret_l]

theorem stack_pop_ok (env env' : stack_frame) (stk : stack) :
    handle_stack (E := MCFGEbot) StackPop (env, env' :: stk) = Ret ((env', stk), ()) := by
  simp only [handle_stack, ITree.pure_eq, ITree.bind_eq, bind_ret_l]

/-- The state in which a callee's body starts: a new memory frame, the (empty) varargs block
allocated, the arguments' local frame pushed over the caller's. -/
def callSt (s : FusedS) (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) : FusedS :=
  (allocaSt (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance),
    ((argFrame df args, s.2.1.1 :: s.2.1.2), s.2.2))

/-- The varargs pointer of a call from `s`. With F1's exact signatures the varargs struct is
`DTYPE_Struct true []`, a 0-byte block: it reserves no address, so this pointer equals the next
allocation's (the callee's first `alloca`). That is unobservable without `va_start`, which F1 excludes.
-/
def callVa (s : FusedS) : ptr := allocaPtr (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance)

/-- The state after the callee returned in `s2` with its memory frame `f`: the frame freed and
popped, the caller's local frame restored. -/
def retSt (s s2 : FusedS) (f : Frame) : FusedS :=
  (mkState (mkMemoryStack (free_frame_memory f s2.1.state_memory_stack.Memory_stack_memory)
      s.1.state_memory_stack.Memory_stack_frame_stack s2.1.state_memory_stack.Memory_stack_heap)
    s2.1.state_provenance, (s.2.1, s2.2.2))

/-- The caller's local frame is back after the call. -/
@[simp] theorem locals_retSt (s s2 : FusedS) (f : Frame) : locals (retSt s s2 f) = locals s := rfl
/-- The global environment after the call is the callee's. -/
@[simp] theorem globals_retSt (s s2 : FusedS) (f : Frame) : globals (retSt s s2 f) = globals s2 := rfl

theorem inert_noreturn (fa : List fn_attr) (h : fa.all Equiv.Fragment.inertFnAttr = true) :
    List.any fa fn_attr_is_noreturn = false := by
  induction fa with
  | nil => rfl
  | cons a fa ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.any_cons, ih h.2, Bool.or_false]
    cases a <;> simp_all [Equiv.Fragment.inertFnAttr, fn_attr_is_noreturn]

theorem inert_nocreate (fa : List fn_attr) (h : fa.all Equiv.Fragment.inertFnAttr = true) :
    List.any fa fn_attr_is_nocreateundeforpoison = false := by
  induction fa with
  | nil => rfl
  | cons a fa ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.any_cons, ih h.2, Bool.or_false]
    cases a <;> simp_all [Equiv.Fragment.inertFnAttr, fn_attr_is_nocreateundeforpoison]

theorem check_call_return_ok {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (fa : List fn_attr) (h : fa.all Equiv.Fragment.inertFnAttr = true) (loc : string) (ret_t : dtyp)
    (args : List dvalue) (v : dvalue) :
    (check_call_return fa [] none loc ret_t args (.inr v) : itree E _) = Ret (.inr v) := by
  simp only [check_call_return, check_call_result, inert_noreturn fa h, inert_nocreate fa h, Bool.false_and,
    Bool.false_eq_true, ite_false, EOU_to_itree, ITree.bind_eq, ITree.pure_eq, value_metadata_range,
    apply_attrs_nil]
  show ITree.bind (Ret ()) (fun _ => ITree.bind (Ret v) fun v' => Ret (Sum.inr v')) = _
  simp only [bind_ret_l]

/-- **A call of a defined function**, at any depth (any runner `r`): the call's checks pass, the
frame is pushed, the body (`hbody`) runs from `callSt`, returns `v` in a state `s2` whose memory
frame `f` sits over the caller's and whose local stack is the caller's under the callee's frame;
the frames are popped and the call returns `v` in `retSt s s2 f`.
No OOM is possible on this path (D-0041): under the interpreter's `IPZ` parameters, the only
producers of `raise_oom` are `DynamicValues.lean`:630 and :646, which handle `DTYPE_Iptr`
multiplication and shift overflow, so no frame push, frame pop or varargs alloca reaches one;
`push_ok`, `alloca_ok`, `store_ok` and `pop_ok` prove these steps return `Ret` on every memory. -/
theorem Run_function {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s s2 : FusedS) (v : dvalue) (f : Frame)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = args.length)
    (hbody : ∀ K : exc ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df)
        (some (callVa s)))) K) (callSt s df args)) (r.run (K (.inr v)) s2))
    (hfs : s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
    (hls : s2.2.1.2 = s.2.1.1 :: s.2.1.2)
    (k : exc ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s) (r.run (k (.inr v)) (retSt s s2 f)) := by
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, VRun_EOU_ret, apply_args_attrs_nil _ hpa, bind_ret_l,
    push_call_frame, combine_lists_varargs_eq _ _ hlen, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [List.map_nil, mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ (alloca_ok _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (store_ok _ _)).trans ?_
  simp only [bind_ret_l]
  refine (hbody _).trans ?_
  obtain ⟨σ2, ⟨e2, l2⟩, g2⟩ := s2
  simp only at hls hfs; subst hls
  simp only [pop_call_frame, ITree.bind_eq, bind_bind, stack_pop_eq, mem_pop_eq, hra, check_call_return_ok _ hfa, bind_ret_l]
  refine (Run_vis_stack r _ _ _ _ () (stack_pop_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (pop_ok _ _ _ hfs)).trans (.of_eq ?_)
  rfl
end Equiv.Sim.VInstr

namespace Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- A call through a non-null pointer passes `check_callee`. -/
theorem check_callee_ptr (a : Vellvm.Semantics.Interfaces.Pointer.ptr) (h : Z.eqb (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) = false) :
    check_callee (DVALUE_Base (DVALUE_Pointer a)) = raise_ret () := by
  simp only [check_callee, h]; rfl

/-- **An internal call** under `interp_mcfg`'s handlers: the callee `fv` is a non-null pointer
naming `df` in `fundefs`, and `df`'s body run from `callSt` returns `v` in `s2` (`hbody`). The call
then returns `.inr v` to the caller in `retSt s s2 f`: the caller's local frame is restored and the
callee's memory frame `f` freed. -/
theorem VRun_call (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp) (cc : cconv)
    (fv : dvalue) (args : List (dtyp × dvalue)) (df : definition dtyp (cfg dtyp))
    (s s2 : FusedS) (v : dvalue) (f : Frame)
    (hf : lookup_defn fv fundefs = some (denote_function df))
    (hchk : check_callee fv = raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = args.length)
    (hbody : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
      TauTo (VRun (mcfg_ctx fundefs) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df)))
        (df_instrs df) (some (callVa s)))) K) (callSt s df args)) (VRun (mcfg_ctx fundefs) (K (.inr v)) s2))
    (hfs : s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
    (hls : s2.2.1.2 = s.2.1.1 :: s.2.1.2) :
    CallSpec (mcfg_ctx fundefs) (Call dt cc fv args) s (.inr v) (retSt s s2 f) := by
  intro T k
  show TauTo (VRun _ (ITree.bind (mcfg_ctx fundefs (Call dt cc fv args)) k) s) _
  rw [mcfg_ctx_internal _ _ _ _ _ _ hf, bind_bind, hchk]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  exact (Run_function (VRunner (mcfg_ctx fundefs) T) df cc dt args s s2 v f hcc hra hpa hfa hlen
    (fun K => hbody K) hfs hls k)
end Equiv.Sim.VInstr
