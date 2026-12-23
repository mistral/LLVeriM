import Equiv.Sim.VMain
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Equiv.Sim
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Provenance Vellvm.Utils.IntMaps
/-!
# `@main` with no parameter: its varargs block

Vellvm calls `@main` with `(argc, argv)` (`mainArgs`). For `define i32 @main()`,
`combine_lists_varargs [] args = ([], args)`, so both arguments become varargs: `push_call_frame`
allocates a 12-byte packed `{i32, ptr}` (`mainVaT`) in `@main`'s memory frame and stores them there.

* `va_ok`: from any state whose frame stack is `Snoc fs f`, that alloca and that store succeed,
  without `Tau`, and the frame stack stays `Snoc fs f'`. The state itself stays existential: the
  block's address depends on the memory (`next_key_with_alignment`).
* `store_ok_gen`, `write_loop_ok`: a store succeeds when every target byte exists with the
  allocation id its provenance allows.
* `Run_function_va`, `VRun_call_va`: `Run_function` / `VRun_call` for any argument split
  (`hcomb`) with the varargs alloca and store given as hypotheses; the body starts in `callStV`.
* `obs_main0`: `obs_main` for `df_args = []`: the body must return `v` for any varargs block.

This block occupies addresses that LLVM2Lean does not allocate. Programs whose result
depends on observed addresses are therefore outside the agreement.
-/

namespace Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false
def mainVaT : dtyp := DTYPE_Struct true [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer]

open Vellvm.Semantics.MemoryBytes
theorem rev_loop_acc_8 {A : Type} (f : N → A) (acc : List A) :
    Vellvm.Utils.ListUtil.N.rev_loop_acc f (Npos xH.xO.xO.xO) N0 acc =
      f (Npos xH.xI.xI) :: f (Npos xH.xI.xO) :: f (Npos xH.xO.xI) :: f (Npos xH.xO.xO) :: f (Npos xH.xI) :: f (Npos xH.xO) :: f (Npos xH) :: f N0 :: acc := rfl
theorem rev_loop_acc_0 {A : Type} (f : N → A) (i : N) (acc : List A) :
    Vellvm.Utils.ListUtil.N.rev_loop_acc f N0 i acc = acc := rfl
theorem acc_poison_0 (acc : List Vellvm.Semantics.MemoryBytes.memory_byte) :
    Vellvm.Semantics.MemoryBytes.accumulate_poison_bytes N0 acc = acc := rfl

theorem IM_find_add_of_eq {α : Type _} (k k' : Z) (v : α) (m : IM.t α) (h : k'.toInt = k.toInt) :
    IM.find k (IM.add k' v m) = some v := by
  rw [Equiv.Sim.IM_find_add]; have : k' = k := Z.toInt_inj h
  subst this; simp
theorem IM_find_add_of_ne {α : Type _} (k k' : Z) (v : α) (m : IM.t α) (h : k'.toInt ≠ k.toInt) :
    IM.find k (IM.add k' v m) = IM.find k m := by
  rw [Equiv.Sim.IM_find_add]
  have : IM.cmp k' k ≠ .eq := fun e => h (congrArg Z.toInt (Std.LawfulEqCmp.eq_of_compare e))
  simp [this]

theorem find_add_all_index_lt {α : Type _} (L : List α) (i k : Z) (m : IntMap α) (h : k.toInt < i.toInt) :
    IM.find k (add_all_index_acc L i m) = IM.find k m := by
  induction L generalizing i m with
  | nil => rfl
  | cons v tl ih =>
    show IM.find k (add_all_index_acc tl (Z.add i (Zpos xH)) (IM.add i v m)) = _
    rw [ih _ _ (by rw [Z.toInt_add]; simp; omega), IM_find_add_of_ne _ _ _ _ (by omega)]

theorem find_add_all_index {α : Type _} (L : List α) (i k : Z) (m : IntMap α) (j : Nat) (hj : j < L.length)
    (h : k.toInt = i.toInt + j) : IM.find k (add_all_index_acc L i m) = some L[j] := by
  induction L generalizing i m j with
  | nil => simp at hj
  | cons v tl ih =>
    show IM.find k (add_all_index_acc tl (Z.add i (Zpos xH)) (IM.add i v m)) = _
    cases j with
    | zero =>
      rw [find_add_all_index_lt _ _ _ _ (by rw [Z.toInt_add]; simp; omega), IM_find_add_of_eq _ _ _ _ (by simp at h; omega)]
      rfl
    | succ j =>
      rw [ih _ _ j (by simpa using hj) (by rw [Z.toInt_add]; simp; omega)]
      rfl

theorem map_acc_go_eq {A B : Type _} (f : A → B) (l : List A) (acc : List B) :
    Vellvm.Utils.ListUtil.map_acc_go f l acc = acc.reverse ++ l.map f := by
  induction l generalizing acc with
  | nil => simp [Vellvm.Utils.ListUtil.map_acc_go, List.reverseAux_eq]
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_acc_go, ih]

theorem memory_bytes_to_bytes_eq (aid : allocationId) (bs : List memory_byte) :
    memory_bytes_to_bytes aid bs = bs.map (fun b => (b, aid)) := by
  simp [memory_bytes_to_bytes, Vellvm.Utils.ListUtil.map_acc, map_acc_go_eq]

theorem write_byte_ok {Y : Type} (p : ptr) (mb : memory_byte) (k : Unit → memM Y) (σ : state) (b : memory_byte) (aid : allocationId)
    (hb : IM.find (ptr_to_int p) σ.state_memory_stack.Memory_stack_memory = some (b, aid))
    (hx : access_allowed (ptr_provenance p) aid = true) :
    memM_interp (E := MCFGEbot) (memS_bind (write_byte p mb) k) σ =
    memM_interp (k ()) (mkState (mkMemoryStack (IM.add (ptr_to_int p) (mb, aid) σ.state_memory_stack.Memory_stack_memory)
      σ.state_memory_stack.Memory_stack_frame_stack σ.state_memory_stack.Memory_stack_heap) σ.state_provenance) := by
  simp only [write_byte, Write_byte, read_byte_raw, read_byte_raw_mem, Vellvm.Semantics.Interfaces.Memory.get,
      memS_bind_eq, memS_bind_Mget, memS_bind_assoc, memM_interp_Mget, state_get_memory, hb, memS_pure_eq, memS_bind_Mret, hx,
      ite_true, set_byte_raw, set_byte_raw_mem, get_mem, upd_mem, app_mem, Vellvm.Semantics.Interfaces.Memory.put, memS_bind_Mput,
      memM_interp_Mput]

open Vellvm.Utils.ListUtil in
theorem write_loop_ok (aid : allocationId) (L : List (ptr × memory_byte)) (σ : state)
    (hp : ∀ x ∈ L, access_allowed (ptr_provenance x.1) aid = true)
    (hm : ∀ x ∈ L, ∃ b, IM.find (ptr_to_int x.1) σ.state_memory_stack.Memory_stack_memory = some (b, aid)) :
    ∃ σ', memM_interp (E := MCFGEbot) (loop_monad (fun x => write_byte x.1 x.2) L) σ = Ret (σ', ()) ∧
      σ'.state_memory_stack.Memory_stack_frame_stack = σ.state_memory_stack.Memory_stack_frame_stack := by
  induction L generalizing σ with
  | nil => exact ⟨σ, by simp only [loop_monad, memS_pure_eq, memM_interp_Mret], rfl⟩
  | cons x L ih =>
    obtain ⟨b, hb⟩ := hm x (List.mem_cons_self ..)
    have e : loop_monad (fun x : ptr × memory_byte => write_byte x.1 x.2) (x :: L) =
      memS_bind (write_byte x.1 x.2) (fun _ => loop_monad (fun x : ptr × memory_byte => write_byte x.1 x.2) L) := rfl
    rw [e, write_byte_ok _ _ _ _ _ _ hb (hp x (List.mem_cons_self ..))]
    refine (fun ⟨σ', h1, h2⟩ => ⟨σ', h1, h2⟩ : _ → _) (ih _ ?_ ?_)
    · intro y hy; exact hp y (List.mem_cons_of_mem _ hy)
    · intro y hy
      obtain ⟨b', hb'⟩ := hm y (List.mem_cons_of_mem _ hy)
      simp only [Equiv.Sim.IM_find_add]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨_, hb'⟩

theorem add_all_to_frame_mem (ks : List ptr) (m : memory_stack) :
    (add_all_to_frame ks m).Memory_stack_memory = m.Memory_stack_memory := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    simp only [add_all_to_frame, List.foldl] at ih ⊢
    rw [ih]; obtain ⟨m, s, h⟩ := m; cases s <;> rfl

theorem foldl_mem_eq (f : memory_stack → ptr → memory_stack) (ks : List ptr) (m : memory_stack)
    (hf : ∀ ms k, (f ms k).Memory_stack_memory = ms.Memory_stack_memory) :
    (List.foldl f m ks).Memory_stack_memory = m.Memory_stack_memory := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl]; rw [ih, hf]

theorem alloc_size_B8 : alloc_size_dtyp (DTYPE_Base (DTYPE_B 8)) = Npos xH := by
  simp (config := {decide := true}) only [alloc_size_dtyp, pad_to_align, dtyp_alignment, store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base, Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment,
    Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp]

theorem N0_toNat : N0.toNat = 0 := rfl
theorem N1_toNat : (Npos xH).toNat = 1 := rfl

theorem N_eqb_refl (n : N) : N.eqb n n = true := by
  cases n with
  | N0 => rfl
  | Npos p => show Pos.eqb p p = true; induction p <;> simp_all [Pos.eqb]

theorem find_block {α : Type _} (aid : α) (L : List memory_byte) (base k : Z) (m : IntMap (memory_byte × α))
    (h0 : base.toInt ≤ k.toInt) (h1 : k.toInt < base.toInt + L.length) :
    ∃ b, IM.find k (add_all_index_acc (L.map (fun b => (b, aid))) base m) = some (b, aid) := by
  have hj : (k.toInt - base.toInt).toNat < (L.map (fun b => (b, aid))).length := by simp; omega
  refine ⟨L[(k.toInt - base.toInt).toNat]'(by simpa using hj), ?_⟩
  rw [find_add_all_index _ _ _ _ _ hj (by omega)]
  simp

open Vellvm.Utils.ListUtil in
theorem store_ok_gen (σ : state) (t : dtyp) (p : ptr) (v : dvalue) (bs : List memory_byte) (ptrs : List ptr) (aid : allocationId)
    (hb : dvalue_to_memory_bytes t v none = raise_ret bs)
    (hp : get_consecutive_ptrs p (N.length bs) = raise_ret ptrs)
    (hacc : ∀ x ∈ zip_acc ptrs bs, access_allowed (ptr_provenance x.1) aid = true)
    (hm : ∀ x ∈ zip_acc ptrs bs, ∃ b, IM.find (ptr_to_int x.1) σ.state_memory_stack.Memory_stack_memory = some (b, aid)) :
    ∃ σ', memM_interp (E := MCFGEbot) (handle_memoryM (Store t (DVALUE_Base (DVALUE_Pointer p)) v)) σ = Ret (σ', ()) ∧
      σ'.state_memory_stack.Memory_stack_frame_stack = σ.state_memory_stack.Memory_stack_frame_stack := by
  simp only [handle_memoryM, write_dvalue, write_bytes, hb, hp, lift, memS_bind_eq, memS_pure_eq, memS_bind_Mret]
  exact write_loop_ok aid _ σ hacc hm


theorem mem_zip_acc_go {X Y : Type _} (acc : List (X × Y)) (xs : List X) (ys : List Y) (x : X × Y)
    (h : x ∈ Vellvm.Utils.ListUtil.zip_acc_go acc xs ys) : x ∈ acc ∨ x.1 ∈ xs := by
  induction xs generalizing acc ys with
  | nil => cases ys <;> simp_all [Vellvm.Utils.ListUtil.zip_acc_go, List.reverseAux_eq]
  | cons a xs ih =>
    cases ys with
    | nil => simp_all [Vellvm.Utils.ListUtil.zip_acc_go, List.reverseAux_eq]
    | cons b ys =>
      rcases ih _ _ h with h | h
      · simp at h; rcases h with rfl | h
        · simp
        · exact .inl h
      · simp [h]

theorem N_succ_toNat (n : N) : n.succ.toNat = n.toNat + 1 := by
  cases n <;> simp [N.succ, N.toNat, Pos.toNat_succ] <;> rfl

set_option maxRecDepth 10000 in
theorem va_ok (σ : state) (a : ptr) (fs : Framestack) (f : Frame)
    (hσ : σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs f) : ∃ σ1 va,
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none)) σ = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧ ∃ σ2,
    memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs a))))) σ1 = Ret (σ2, ()) ∧
    ∃ f', σ2.state_memory_stack.Memory_stack_frame_stack = .Snoc fs f' := by
  obtain ⟨⟨m, fsk, hp⟩, pr⟩ := σ
  simp only at hσ; subst hσ
  refine ⟨?σ1, ?va, ?h1, ?h2⟩
  case h1 =>
    simp (config := {decide := true}) only [mainVaT, handle_memoryM, memS_bind_eq, memS_pure_eq, memS_bind_Mret, memS_bind_assoc,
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
    Vellvm.Utils.ListUtil.N.length, Vellvm.Utils.ListUtil.N.length_h, Vellvm.Utils.ListUtil.N_to_nat_safe, Vellvm.Semantics.Interfaces.IPtr.from_Z, IPZ, EOU_bind_ret]
    rfl
  case h2 =>
    refine (fun ⟨σ2, hs, hf⟩ => ⟨σ2, hs, _, hf⟩ : _ → _) (store_ok_gen _ _ _ _ ?bs ?ptrs (provenance_to_allocation_id (next_provenance pr)) ?hb ?hp ?hacc ?hm)
    case hb =>
      simp (config := {decide := true}) only [mainVaT, mainArgs, List.map, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes, canonicalize_agg, agg_is_poison, dtyp_is_empty, fields_all_poison,
      dvalue_is_poison, List.all_cons, List.all_nil, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.or_true, Bool.false_or, ↓reduceIte, acc_memory_bytes_of_dvalue_base, accumulate_padding,
      accumulate_padding_bytes, veval, EOU_bind_ret, EOU_pure_eq, alloc_size_dtyp, pad_to_align, dtyp_alignment,
      Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base, Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment,
      Vellvm.Semantics.Implementations.Sizeof.Dtyp_base_alignment, store_size_dtyp,
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, accumulate_poison_bytes, accumulate_memory_bytes, rev_loop_acc_8]
      rfl
    case hp =>
      simp (config := {decide := true}) only [get_consecutive_ptrs, Vellvm.Semantics.Interfaces.IPtr.intptr_seq, veval, EOU_bind_ret, EOU_pure_eq,
        Vellvm.Utils.ListUtil.seq_map_monad_acc, Vellvm.Utils.ListUtil.seq_map_monad_acc_go, Vellvm.Utils.ListUtil.N_to_nat_safe,
        Vellvm.Utils.ListUtil.N.length, Vellvm.Utils.ListUtil.N.length_h, Function.comp, Vellvm.Semantics.Interfaces.IPtr.from_Z, IPZ,
        Vellvm.Utils.ListUtil.map_monad_acc, Vellvm.Utils.ListUtil.map_monad_acc.loop, ptr_byte_offset, alloc_size_dtyp,
        Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base, Vellvm.Semantics.Interfaces.IPtr.to_Z, List.reverseAux]
      rfl
    case hacc =>
      intro x hx
      rcases mem_zip_acc_go _ _ _ _ hx with h | h
      · simp at h
      repeat' (rcases List.mem_cons.mp h with h | h)
      all_goals try (exact absurd h List.not_mem_nil)
      all_goals rw [h]
      all_goals
        simp [ptr_provenance, access_allowed, allocation_id_to_prov, provenance_to_allocation_id, N_eqb_refl]
    case hm =>
      intro x hx
      rcases mem_zip_acc_go _ _ _ _ hx with h | h
      · simp at h
      rw [foldl_mem_eq _ _ _ (by intro ms k; obtain ⟨m, s, h⟩ := ms; cases s <;> rfl)]
      simp only [memory_bytes_to_bytes_eq]
      repeat' (rcases List.mem_cons.mp h with h | h)
      all_goals try (exact absurd h List.not_mem_nil)
      all_goals rw [h]
      all_goals try clear hx
      all_goals refine find_block _ _ _ _ _ ?_ ?_
      all_goals simp only [ptr_to_int, alloc_size_B8, Vellvm.Semantics.Interfaces.IPtr.to_Z, IPZ, Z.toInt_add, Z.toInt_mul, Z.toInt_of_N, N_succ_toNat, List.length_cons, List.length_nil, List.length_map]
      all_goals try simp only [Z.toInt_add', Z.toInt_mul', Z.toInt_of_N, N_succ_toNat, N0_toNat, N1_toNat]
      all_goals try simp
      all_goals try omega
      all_goals (generalize hL : List.length _ = n; have : n = 12 := by (subst hL; rfl)
                 omega)

/-- The state in which a callee's body starts, for a varargs block allocated and stored as `σ2`. -/
def callStV (s : FusedS) (σ2 : state) (bs : List (local_id × (dtyp × dvalue))) : FusedS :=
  (σ2, ((Build_stack_frame
    (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) bs))
    none (some (printer_object.printer_get_loc ())), s.2.1.1 :: s.2.1.2), s.2.2))

theorem Run_function_va {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s s2 : FusedS) (v : dvalue) (f : Frame)
    (bs : List (local_id × (dtyp × dvalue))) (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hcomb : combine_lists_varargs (df_args df) args = raise_ret (bs, vs))
    (halloca : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hstore : memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()))
    (hbody : ∀ K : exc ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df)
        (some va))) K) (callStV s σ2 bs)) (r.run (K (.inr v)) s2))
    (hfs : s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
    (hls : s2.2.1.2 = s.2.1.1 :: s.2.1.2)
    (k : exc ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s) (r.run (k (.inr v)) (retSt s s2 f)) := by
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, VRun_EOU_ret, apply_args_attrs_nil _ hpa, bind_ret_l,
    push_call_frame, hcomb, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ halloca).trans ?_
  refine (Run_vis_mem r _ _ _ _ () hstore).trans ?_
  simp only [bind_ret_l]
  refine (hbody _).trans ?_
  obtain ⟨σ2', ⟨e2, l2⟩, g2⟩ := s2
  simp only at hls hfs; subst hls
  simp only [pop_call_frame, ITree.bind_eq, bind_bind, stack_pop_eq, mem_pop_eq, hra, check_call_return_ok _ hfa, bind_ret_l]
  refine (Run_vis_stack r _ _ _ _ () (stack_pop_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ () (pop_ok _ _ _ hfs)).trans (.of_eq ?_)
  rfl

/-- An internal call to a function whose varargs block is allocated and stored as `σ2`, `va`. -/
theorem VRun_call_va (fundefs : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp) (cc : cconv)
    (fv : dvalue) (args : List (dtyp × dvalue)) (df : definition dtyp (cfg dtyp))
    (s s2 : FusedS) (v : dvalue) (f : Frame)
    (bs : List (local_id × (dtyp × dvalue))) (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr)
    (hf : lookup_defn fv fundefs = some (denote_function df))
    (hchk : check_callee fv = raise_ret ())
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hcomb : combine_lists_varargs (df_args df) args = raise_ret (bs, vs))
    (halloca : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hstore : memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()))
    (hbody : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
      TauTo (VRun (mcfg_ctx fundefs) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df)))
        (df_instrs df) (some va))) K) (callStV s σ2 bs)) (VRun (mcfg_ctx fundefs) (K (.inr v)) s2))
    (hfs : s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
    (hls : s2.2.1.2 = s.2.1.1 :: s.2.1.2) :
    CallSpec (mcfg_ctx fundefs) (Call dt cc fv args) s (.inr v) (retSt s s2 f) := by
  intro T k
  show TauTo (VRun _ (ITree.bind (mcfg_ctx fundefs (Call dt cc fv args)) k) s) _
  rw [mcfg_ctx_internal _ _ _ _ _ _ hf, bind_bind, hchk]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  exact Run_function_va (VRunner (mcfg_ctx fundefs) T) df cc dt args s s2 v f bs vs σ1 σ2 va hcc hra hpa hfa hcomb
    halloca hstore (fun K => hbody K) hfs hls k

/-- **A whole program whose `@main` takes no parameter.** `@main` is called with `(argc, argv)`,
which then form its varargs block: a 12-byte `{i32, ptr}` allocated in `@main`'s memory frame and
stored. `hbody` must hold for any such block (`σ2`, `va`): the state stays existential. -/
theorem obs_main0 (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = []) (v : dvalue)
    (hbody : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s : FusedS) (σ2 : state) (va : ptr) (f' : Frame),
      (∃ fv, lookup_defn fv F = some (denote_function df)) →
      (∃ f0, s.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s.2.1.2 = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ (s2 : FusedS) (f : Frame),
        (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
          TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df)))
            (df_instrs df) (some va))) K) (callStV s σ2 [])) (VRun (mcfg_ctx F) (K (.inr v)) s2))
        ∧ s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f
        ∧ s2.2.1.2 = s.2.1.1 :: s.2.1.2) :
    ObsV (interpreter [string.ofString "todo"] prog) (.fin {} (.ret v)) := by
  obtain ⟨F, dt, fv, a, s0, h1, hdt, hf, hchk, hfs0, hls0, p, hp, -⟩ :=
    interpreter_main_entry prog q df hq hg hd hdefs hn hba
  subst hdt hp
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) p
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨s2, f, hb, hfs, hls⟩ := hbody F s0 σ2 va f' ⟨fv, hf⟩ hfs0 hls0 hf'
  have hc : CallSpec (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p)) s0 (.inr v) (retSt s0 s2 f) :=
    VRun_call_va F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p) df s0 s2 v f [] (mainArgs p) σ1 σ2 va hf hchk hcc hra hpa hfa
      (by rw [hargs]; rfl) hal hst (fun K => hb K) hfs hls
  rw [ObsV_TauTo h1]
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, ObsV_TauTo (TauTo.bind_left (hc Ret) _), VRun_ret, bind_ret_l]
  simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret, and_self]

/-! ## Divergence of a whole program -/

section Div
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ShowAST
open Vellvm.Utils.StringUtil (Show)

/-- A runner followed by a continuation on its result: `bind (r.run t s) K`. -/
def bindRunner {R O O' : Type} (r : Runner R O) (K : O → MCFGbot O') : Runner R O' where
  run t s := ITree.bind (r.run t s) K
  tau t s := by simp only [r.tau, bind_tau]
  read x k s v h := TauTo.bind_left (r.read x k s v h) K
  write x v k s := TauTo.bind_left (r.write x v k s) K
  gread x k s v h := TauTo.bind_left (r.gread x k s v h) K
  ub m s := by rw [r.ub]; exact bind_void _ _
  ctx := r.ctx
  call c k s y s' h := TauTo.bind_left (r.call c k s y s' h) K
  mem e k s σ' x h := TauTo.bind_left (r.mem e k s σ' x h) K
  intr t f args va fam hf hfam k s σ' x h := TauTo.bind_left (r.intr t f args va fam hf hfam k s σ' x h) K
  stack e k s ls' x h := TauTo.bind_left (r.stack e k s ls' x h) K

/-- **`bindRunner` keeps the memory-UB law** (`VInstr.MemUbLaw`): `raiseUB` absorbs `K`. -/
theorem MemUbLaw.bind {R O O' : Type} {r : Runner R O} (h : MemUbLaw r) (K : O → MCFGbot O') :
    MemUbLaw (bindRunner r K) := by
  intro X e k s msg hm
  exact (TauTo.bind_left (h e k s msg hm) K).trans (.of_eq (bind_void _ _))

/-- **`bindRunner` keeps the intrinsic-UB law** (`VInstr.IntrUbLaw`): `raiseUB` absorbs `K`. -/
theorem IntrUbLaw.bind {R O O' : Type} {r : Runner R O} (h : IntrUbLaw r) (K : O → MCFGbot O') :
    IntrUbLaw (bindRunner r K) := by
  intro t f args va fam hf hfam k s msg hm
  exact (TauTo.bind_left (h t f args va fam hf hfam k s msg hm) K).trans (.of_eq (bind_void _ _))

/-- **Entering a function** with its varargs block allocated and stored: the call reaches the
body's graph in `callStV`, under some continuation `K` (the return path). -/
theorem Run_function_va_enter {R O : Type} (r : Runner R O) (df : definition dtyp (cfg dtyp)) (cc : cconv) (ret_t : dtyp)
    (args : List (dtyp × dvalue)) (s : FusedS)
    (bs : List (local_id × (dtyp × dvalue))) (vs : List (dtyp × dvalue)) (σ1 σ2 : state) (va : ptr)
    (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hcomb : combine_lists_varargs (df_args df) args = raise_ret (bs, vs))
    (halloca : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Struct true (List.map Prod.fst vs)) 1 none))
      (mkState (pushMS s.1.state_memory_stack) s.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hstore : memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst vs))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs)) (List.map Prod.snd vs)))) σ1
      = Ret (σ2, ()))
    (k : exc ⊕ dvalue → CFGtop R) :
    ∃ K : exc ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_function df cc ret_t args) k) s)
        (r.run (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va))) K)
          (callStV s σ2 bs)) := by
  refine ⟨fun rv => ITree.bind (ITree.bind pop_call_frame (fun _ =>
      check_call_return (dc_attrs (df_prototype df)) (dc_param_attrs (df_prototype df)).1 none
        (Vellvm.Syntax.ShowAST.show_raw_id (dc_name (df_prototype df))) ret_t (List.map Prod.snd args) rv)) k, ?_⟩
  rw [denote_function_eq]
  simp only [check_cconv, hcc, ite_true, EOU_pure_eq, bind_bind, VRun_EOU_ret, apply_args_attrs_nil _ hpa, bind_ret_l,
    push_call_frame, hcomb, EOU_to_itree, ITree.bind_eq, ITree.pure_eq]
  simp only [mem_push_eq, stack_push_eq, alloca_eq, store_eq]
  refine (Run_vis_mem r MemPush _ s _ () (push_ok s.1)).trans ?_
  refine (Run_vis_stack r _ _ _ _ () (stack_push_ok _ _ _)).trans ?_
  refine (Run_vis_mem r _ _ _ _ _ halloca).trans ?_
  refine (Run_vis_mem r _ _ _ _ () hstore).trans ?_
  simp only [bind_ret_l, bind_bind]
  exact .refl _

/-- **A whole program that diverges**, for an `@main` with no parameter: if, for any varargs block,
`@main`'s graph runs an infinite sequence of jumping blocks (as in `ObsV_div_of_blocks`, with each
block step holding for every runner), Vellvm observes silent divergence. -/
theorem obs_main0_div (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
    (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hargs : df_args df = [])
    (f s : Nat → block_id) (b : Nat → block dtyp)
    (hf0 : f 0 = init (df_instrs df)) (hs0 : s 0 = init (df_instrs df))
    (hf : ∀ i, f (i + 1) = s i)
    (hb : ∀ i, RM.find (s i) (ocfg_map (blks (df_instrs df))) = some (b i))
    (hbody : ∀ (s0 : FusedS) (va : ptr), ∃ st : Nat → FusedS, st 0 = s0 ∧
      ∀ {R O : Type} (r : Runner R O) (i : Nat) (k : block_id ⊕ dvalue → CFGtop R),
        TauTo (r.run (ITree.bind (denote_block (b i) (f i) (some va)) k) (st i))
          (r.run (k (.inl (s (i + 1)))) (st (i + 1)))) :
    ObsV (interpreter [string.ofString "todo"] prog) (.div fun _ => .ok {}) := by
  obtain ⟨F, dt, fv, a, s0, h1, hdt, hfv, hchk, -, -, p, hp, -⟩ :=
    interpreter_main_entry prog q df hq hg hd hdefs hn hba
  subst hdt hp
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) p
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
  obtain ⟨K, hK⟩ := Run_function_va_enter r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs p) s0 [] (mainArgs p) σ1 σ2 va
    hcc hpa (by rw [hargs]; rfl) hal hst Ret
  obtain ⟨X, hX⟩ : ∃ X, denote_cfg_map (ocfg_map (blks (df_instrs df))) (df_instrs df) (some va) =
      ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va) (init (df_instrs df), init (df_instrs df))) X :=
    ⟨_, denote_cfg_map_eq _ _ _⟩
  rw [hX] at hK
  obtain ⟨st, hst0, hblk⟩ := hbody (callStV s0 σ2 []) va
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs p))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
  have h0 : TauTo (interpreter [string.ofString "todo"] prog) ((excRunner r0 K).run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs df))) (some va)
      (f 0, s 0)) X) (st 0)) := by
    rw [hs0, hf0, hst0]; exact h1.trans hK
  exact ObsV_div_of_blocks (excRunner r0 K) _ _ _ f s b st _ h0 hf hb (fun i k => hblk _ i k)

end Div
end Equiv.Sim.VInstr
