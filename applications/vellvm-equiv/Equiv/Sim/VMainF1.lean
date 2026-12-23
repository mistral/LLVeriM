import Equiv.Sim.VVarargs
import Equiv.Ops.Mem
import Equiv.Sim.RMap
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false

/-!
# `@main`'s entry with several definitions, Vellvm side

The top-level steps of `interpreter` (global reads/writes, the function-address allocas, the address
loop `map_monad address_one_function`), for the multi-definition version of
`VMain.interpreter_main_entry`. Equations only; standard axioms.
-/

namespace Equiv.Sim.VMainF1

universe u v w
theorem bindH_bindH {E : Type → Type} {T : Type u} {U : Type v} {V : Type w} (t : itree E T) (k : T → itree E U)
    (h : U → itree E V) : bindH (bindH t k) h = bindH t (fun x => bindH (k x) h) := by
  refine coinduct_upto (fun a b => ∃ t, a = bindH (bindH t k) h ∧ b = bindH t (fun x => bindH (k x) h)) ?_ ⟨t, rfl, rfl⟩
  rintro a b ⟨t, ha, hb⟩
  rw [ha, hb]
  cases ht : observe t with
  | RetF r => rw [observe_eq_RetF ht, bindH_ret, bindH_ret]; exact eqF.refl (fun _ => .inr rfl) _
  | TauF t' =>
    rw [observe_eq_TauF ht, bindH_tau, bindH_tau, bindH_tau, observe_Tau, observe_Tau]
    exact .tau (.inl ⟨t', rfl, rfl⟩)
  | VisF e g =>
    rw [observe_eq_VisF ht, bindH_vis, bindH_vis, bindH_vis, observe_Vis, observe_Vis]
    exact .vis e (fun x => .inl ⟨g x, rfl, rfl⟩)

theorem top_gread {R : Type} (x : raw_id) (k : dvalue → MCFGtop R) (s : FusedS) (v : dvalue)
   (h : Maps.lookup x s.2.2 = some v) :
   interp_mcfg (ITree.bind (gread x : MCFGtop dvalue) k) s = Tau (Tau (interp_mcfg (k v) s)) := by
  obtain ⟨m, ls, g⟩ := s
  simp only at h
  simp only [interp_mcfg, interp_intrinsics, gread, unfold_trigger, ITree.bind_eq, bind_vis, bind_ret_l, interp_vis, interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv, ITree.pure_eq, bind_bind,
    handle_global_debug_eq, handle_global, h, ITree.stateT_bind_app, ITree.stateT_pure_app]

theorem top_gwrite {R : Type} (x : raw_id) (v : dvalue) (k : Unit → MCFGtop R) (s : FusedS) :
   interp_mcfg (ITree.bind (gwrite x v : MCFGtop Unit) k) s = Tau (Tau (interp_mcfg (k ()) (s.1, s.2.1, Maps.add x v s.2.2))) := by
  obtain ⟨m, ls, g⟩ := s
  simp only [interp_mcfg, interp_intrinsics, gwrite, unfold_trigger, ITree.bind_eq, bind_vis, bind_ret_l, interp_vis, interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv, ITree.pure_eq, bind_bind,
    handle_global_debug_write, ITree.stateT_bind_app, ITree.stateT_pure_app]

theorem top_mem {R X : Type} (e : MemoryE X) (k : X → MCFGtop R) (s : FusedS)
    (σ' : state) (x : X) (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
   interp_mcfg (ITree.bind (trigger e : MCFGtop X) k) s = Tau (Tau (interp_mcfg (k x) (σ', s.2))) := by
  obtain ⟨m, rest⟩ := s
  simp only at h
  simp only [interp_mcfg, interp_intrinsics, unfold_trigger, ITree.bind_eq, bind_vis, bind_ret_l, interp_vis, interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, handle_memory, ITree.pure_eq, bind_bind,
    h, ITree.stateT_bind_app, ITree.stateT_pure_app]

/-- The pointer-sized `alloca` of a function address. -/
theorem alloca_fn (σ : state) :
    let aid := next_provenance σ.state_provenance
    let addr := next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
      (dtyp_alignment (DTYPE_Base DTYPE_Pointer)).preferred_alignment
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca (DTYPE_Base DTYPE_Pointer) 1 none)) σ =
      Ret (Equiv.Bridge.VState.allocStack { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr
          (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes (DTYPE_Base DTYPE_Pointer)))),
        DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
  intro aid addr
  rw [Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl]
  rfl


theorem top_greadH {R : Type} (x : raw_id) (k : dvalue → MCFGtop R) (s : FusedS) (v : dvalue)
   (h : Maps.lookup x s.2.2 = some v) :
   interp_mcfg (bindH (gread x : MCFGtop dvalue) k) s = Tau (Tau (interp_mcfg (k v) s)) := by
  rw [bindH_eq_bind]; exact top_gread x k s v h

theorem bindH_bind {E : Type → Type} {T U : Type u} {V : Type w} (t : itree E T) (k : T → itree E U)
    (h : U → itree E V) : bindH (ITree.bind t k) h = bindH t (fun x => bindH (k x) h) := by
  rw [← bindH_eq_bind, bindH_bindH]

theorem addr_loop {R : Type} (ds : List (definition dtyp (cfg dtyp)))
    (K : List (Z × function_denotation) → MCFGtop R) (s : FusedS)
    (addr : definition dtyp (cfg dtyp) → ptr)
    (h : ∀ d ∈ ds, Maps.lookup (dc_name (df_prototype d)) s.2.2 = some (DVALUE_Base (DVALUE_Pointer (addr d)))) :
    TauTo (interp_mcfg (bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) K) s)
      (interp_mcfg (K (ds.map fun d => (ptr_to_int (addr d), denote_function d))) s) := by
  induction ds generalizing K with
  | nil =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bindH_ret, List.map_nil]
    exact .refl _
  | cons d ds ih =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, bindH_bind, address_one_function, bindH_bindH]
    rw [top_greadH _ _ _ _ (h d (by simp))]
    refine .tau (.tau ?_)
    simp only [ITree.pure_eq, bindH_ret, bindH_bind]
    have := ih (fun bs => K ((ptr_to_int (addr d), denote_function d) :: bs)) (fun d' hd' => h d' (by simp [hd']))
    simpa only [ITree.pure_eq, bindH_ret, List.map_cons] using this


theorem add_all_to_frame_singleton (ks : List ptr) (M f H) :
    add_all_to_frame ks (mkMemoryStack M (.Singleton f) H) =
      mkMemoryStack M (.Singleton (ks.reverse ++ f)) H := by
  revert f
  induction ks with
  | nil => intro f; rfl
  | cons k ks ih =>
    intro f
    show add_all_to_frame ks (mkMemoryStack M (.Singleton (k :: f)) H) = _
    rw [ih]; simp

theorem allocStack_singleton (s : state) (aid addr bytes) {f}
    (h : s.state_memory_stack.Memory_stack_frame_stack = .Singleton f) :
    ∃ f', (Equiv.Bridge.VState.allocStack s aid addr bytes).state_memory_stack.Memory_stack_frame_stack = .Singleton f' := by
  unfold Equiv.Bridge.VState.allocStack
  simp only
  rw [h]
  rw [show ({ Memory_stack_memory := _, Memory_stack_frame_stack := .Singleton f, Memory_stack_heap := _ } :
    Vellvm.Semantics.Implementations.Memory.Memory_stack) = mkMemoryStack _ (.Singleton f) _ from rfl,
    add_all_to_frame_singleton]
  exact ⟨_, rfl⟩

theorem mem_of_find {A : Type} (mem : IM.t A) (k : Z) (h : IM.find k mem ≠ none) :
    ∃ km, IM_greatest_key mem = some km ∧ k.toInt ≤ km.toInt := by
  let T : Std.TreeMap Z A IM.cmp := mem
  have hm : k ∈ T := by
    rw [Std.TreeMap.mem_iff_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?]
    exact Option.isSome_iff_ne_none.2 h
  have hs := Std.TreeMap.isSome_maxKey?_of_mem hm
  have hle := Std.TreeMap.le_maxKey?_of_mem hm rfl
  refine ⟨T.maxKey?.get hs, (Option.some_get hs).symm, ?_⟩
  generalize T.maxKey?.get hs = km at hle
  have e : IM.cmp k km = compareOn Z.toInt k km := by rw [IM.cmp_eq_compareOn]
  rw [e] at hle
  simp only [compareOn] at hle
  rw [Int.isLE_compare] at hle
  exact hle

theorem lt_next_key {A : Type} (mem : IM.t A) (al : N) (k : Z) (h : IM.find k mem ≠ none) :
    k.toInt < (next_key_with_alignment mem al).toInt := by
  obtain ⟨km, hg, hle⟩ := mem_of_find mem k h
  unfold next_key_with_alignment
  rw [hg]
  simp only [Equiv.Bridge.Num.Z_of_N_toInt]
  have h1 := Equiv.Ops.AllocaAux.pad_to_ge al (1 + Z.to_N km)
  have h2 : (1 + Z.to_N km : N).toNat = 1 + km.toInt.toNat := by
    show (N.add _ _).toNat = _
    rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
  omega

theorem next_key_pos {A : Type} (mem : IM.t A) (al : N) :
    0 < (next_key_with_alignment mem al).toInt := by
  unfold next_key_with_alignment
  cases hg : IM_greatest_key mem with
  | none =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    have h1 := Equiv.Ops.AllocaAux.pad_to_ge al 1
    have : (1 : N).toNat = 1 := rfl
    omega
  | some km =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    have h1 := Equiv.Ops.AllocaAux.pad_to_ge al (1 + Z.to_N km)
    have h2 : (1 + Z.to_N km : N).toNat = 1 + km.toInt.toNat := by
      show (N.add _ _).toNat = _
      rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
    omega

/-- Adding a block keeps every key. -/
theorem find_add_all_mono {A : Type} (vs : List A) (i : Z) (M : IM.t A) (a : Z) (h : IM.find a M ≠ none) :
    IM.find a (add_all_index_acc vs i M) ≠ none := by
  by_cases hin : ∃ j < vs.length, a = Z.ofInt (i.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    rw [Equiv.Bridge.find_add_all_index_acc_in _ _ _ _ hj]; simp
  · rw [Equiv.Bridge.find_add_all_index_acc_out _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)]; exact h

theorem find_add_all_first {A : Type} (vs : List A) (i : Z) (M : IM.t A) (hv : vs ≠ []) :
    IM.find i (add_all_index_acc vs i M) ≠ none := by
  have := Equiv.Bridge.find_add_all_index_acc_in vs i M 0 (List.length_pos_iff.2 hv)
  rw [show Z.ofInt (i.toInt + ((0 : Nat) : Int)) = i by simp [Equiv.Bridge.Num.Z_ofInt_toInt]] at this
  rw [this]; simp

theorem fn_bytes_ne :
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes (DTYPE_Base DTYPE_Pointer)))) ≠ [] := by
  simp (config := {decide := true}) only [generate_poison_bytes, generate_num_poison_bytes, generate_num_poison_bytes_h, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    Vellvm.Utils.ListUtil.N_to_nat_safe, Vellvm.Utils.ListUtil.seq_map_acc, Vellvm.Utils.ListUtil.seq_map_acc_go, Vellvm.Utils.ListUtil.repeatN,
    Vellvm.Utils.ListUtil.concat_acc, Vellvm.Utils.ListUtil.concat_acc_go]


/-- The address of a declared function in a global environment. -/
def AddrOf (g : global_env) (x : raw_id) (a : Z) : Prop :=
  ∃ aid, Maps.lookup x g = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))

set_option maxHeartbeats 1000000 in
/-- **`allocate_declarations`**: each (non-intrinsic, distinct) name gets a fresh, nonzero address,
above every key of the initial memory; the memory frame stack stays a single frame. -/
theorem decl_loop {R : Type} (ds : List (declaration dtyp)) (K : Unit → MCFGtop R) (s : FusedS)
    (hfs : ∃ f0, s.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0)
    (hni : ∀ d ∈ ds, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false)
    (hnd : (ds.map dc_name).Nodup)
    (P : state → Prop := fun _ => True) (hP0 : P s.1 := by trivial)
    (hP : ∀ σ : state, P σ → (∃ f0, σ.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) →
      P (Equiv.Bridge.VState.allocStack
          ⟨σ.state_memory_stack, next_provenance σ.state_provenance⟩ (next_provenance σ.state_provenance)
        (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
          (dtyp_alignment (DTYPE_Base DTYPE_Pointer)).preferred_alignment)
        (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes (DTYPE_Base DTYPE_Pointer)))))
      := by intros; trivial) :
    ∃ s' : FusedS, TauTo (interp_mcfg (ITree.bind (Vellvm.Utils.ListUtil.loop_monad allocate_declaration ds) K) s)
        (interp_mcfg (K ()) s') ∧ P s'.1 ∧
      (∃ f, s'.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f) ∧ s'.2.1 = s.2.1 ∧
      (∀ x, x ∉ ds.map dc_name → Maps.lookup x s'.2.2 = Maps.lookup x s.2.2) ∧
      (∀ k, IM.find k s.1.state_memory_stack.Memory_stack_memory ≠ none →
        IM.find k s'.1.state_memory_stack.Memory_stack_memory ≠ none) ∧
      (∀ d ∈ ds, ∃ a, AddrOf s'.2.2 (dc_name d) a ∧ 0 < a.toInt ∧
        IM.find a s'.1.state_memory_stack.Memory_stack_memory ≠ none ∧
        ∀ k, IM.find k s.1.state_memory_stack.Memory_stack_memory ≠ none → k.toInt < a.toInt) ∧
      (∀ d1 ∈ ds, ∀ d2 ∈ ds, ∀ a1 a2, AddrOf s'.2.2 (dc_name d1) a1 → AddrOf s'.2.2 (dc_name d2) a2 →
        a1.toInt = a2.toInt → dc_name d1 = dc_name d2) ∧
      s'.1.state_provenance.toNat = s.1.state_provenance.toNat + ds.length := by
  induction ds generalizing s with
  | nil =>
    refine ⟨s, ?_, hP0, hfs, rfl, fun _ _ => rfl, fun _ h => h, by simp, by simp, rfl⟩
    simp only [Vellvm.Utils.ListUtil.loop_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons d ds ih =>
    obtain ⟨f0, hf0⟩ := hfs
    have hnid := hni d (by simp)
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hdn, hnd⟩ := hnd
    let σ := s.1
    let aid := next_provenance σ.state_provenance
    let addr := next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
      (dtyp_alignment (DTYPE_Base DTYPE_Pointer)).preferred_alignment
    let bytes := Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes (DTYPE_Base DTYPE_Pointer)))
    let σ1 : state := Equiv.Bridge.VState.allocStack { state_memory_stack := σ.state_memory_stack, state_provenance := aid } aid addr bytes
    let s1 : FusedS := (σ1, s.2.1, Maps.add (dc_name d) (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) s.2.2)
    have hmem1 : σ1.state_memory_stack.Memory_stack_memory =
        add_all_index_acc (memory_bytes_to_bytes (some aid) bytes) addr σ.state_memory_stack.Memory_stack_memory :=
      Equiv.Bridge.allocStack_mem _ _ _ _
    have hstep : interp_mcfg (ITree.bind (Vellvm.Utils.ListUtil.loop_monad allocate_declaration (d :: ds)) K) s =
        Tau (Tau (Tau (Tau (interp_mcfg (ITree.bind (Vellvm.Utils.ListUtil.loop_monad allocate_declaration ds) K) s1)))) := by
      simp only [Vellvm.Utils.ListUtil.loop_monad, allocate_declaration, hnid, Bool.false_eq_true, ite_false,
        ITree.bind_eq, bind_bind, alloca]
      rw [top_mem _ _ _ _ _ (alloca_fn s.1)]
      rw [top_gwrite]
    obtain ⟨s', h1, hPs, h2, h3, h4, h5, h6, h7, h8⟩ := ih s1 ⟨_, (allocStack_singleton _ _ _ _ hf0).choose_spec⟩
      (fun d' hd' => hni d' (by simp [hd'])) hnd (hP0 := hP _ hP0 ⟨f0, hf0⟩)
    have hbne : memory_bytes_to_bytes (some aid) bytes ≠ [] := by
      rw [Equiv.Bridge.memory_bytes_to_bytes_eq]; simpa using fn_bytes_ne
    have haddr1 : IM.find addr σ1.state_memory_stack.Memory_stack_memory ≠ none := by
      rw [hmem1]; exact find_add_all_first _ _ _ hbne
    have hmono1 : ∀ k, IM.find k σ.state_memory_stack.Memory_stack_memory ≠ none →
        IM.find k σ1.state_memory_stack.Memory_stack_memory ≠ none := fun k hk => by
      rw [hmem1]; exact find_add_all_mono _ _ _ _ hk
    have hgt : ∀ k, IM.find k σ.state_memory_stack.Memory_stack_memory ≠ none → k.toInt < addr.toInt :=
      fun k hk => lt_next_key _ _ _ hk
    have hdA : AddrOf s'.2.2 (dc_name d) addr := ⟨aid, by rw [h4 _ hdn]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩
    refine ⟨s', ?_, hPs, h2, h3, ?_, fun k hk => h5 k (hmono1 k hk), ?_, ?_, ?_⟩
    · rw [hstep]; exact .tau (.tau (.tau (.tau h1)))
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [h4 _ hx.2]
      exact Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hx.1)
    · intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨addr, hdA, next_key_pos _ _, h5 _ haddr1, hgt⟩
      · obtain ⟨a, ha, hp, hf, hlt⟩ := h6 d' hd'
        exact ⟨a, ha, hp, hf, fun k hk => hlt k (hmono1 k hk)⟩
    · have huniq : ∀ a, AddrOf s'.2.2 (dc_name d) a → a = addr := by
        rintro a ⟨aid', ha⟩
        obtain ⟨_, hb⟩ := hdA
        rw [hb] at ha; cases ha; rfl
      have hfar : ∀ d' ∈ ds, ∀ a, AddrOf s'.2.2 (dc_name d') a → addr.toInt < a.toInt := by
        intro d' hd' a ha
        obtain ⟨a', ha', -, -, hlt⟩ := h6 d' hd'
        obtain ⟨_, hx⟩ := ha; obtain ⟨_, hy⟩ := ha'
        rw [hx] at hy; cases hy
        exact hlt _ haddr1
      intro d1 hd1 d2 hd2 a1 a2 ha1 ha2 he
      rcases List.mem_cons.1 hd1 with e1 | m1 <;> rcases List.mem_cons.1 hd2 with e2 | m2
      · rw [e1, e2]
      · rw [e1] at ha1; have := huniq _ ha1; subst this; have := hfar _ m2 _ ha2; omega
      · rw [e2] at ha2; have := huniq _ ha2; subst this; have := hfar _ m1 _ ha1; omega
      · exact h7 d1 m1 d2 m2 a1 a2 ha1 ha2 he
    · rw [h8, List.length_cons]
      have : s1.1.state_provenance.toNat = s.1.state_provenance.toNat + 1 := by
        change (N.succ _).toNat = _
        rcases s.1.state_provenance with _ | p <;> simp [N.succ, N.toNat, Pos.toNat_succ]
      omega


theorem mem_eq_of_nodup_map {α β : Type _} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, hn, a, ha, b, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 ha with e1 | m1 <;> rcases List.mem_cons.1 hb with e2 | m2
    · rw [e1, e2]
    · rw [e1] at he; exact absurd he.symm (hn.1 b m2)
    · rw [e2] at he; exact absurd he (hn.1 a m1)
    · exact mem_eq_of_nodup_map f l hn.2 a m1 b m2 he

theorem find_of_list_none {α V : Type _} (ds : List α) (key : α → Z) (val : α → V) (k : Z)
    (h : ∀ d ∈ ds, (key d).toInt ≠ k.toInt) :
    IM.find k (IP.of_list (ds.map fun d => (key d, val d))) = none := by
  induction ds with
  | nil => exact IM_find_empty k
  | cons d ds ih =>
    simp only [List.map_cons, IP_of_list_cons]
    rw [IM_find_add_of_ne _ _ _ _ (h d (by simp))]
    exact ih (fun d' hd' => h d' (by simp [hd']))

theorem find_of_list_some {α V : Type _} (ds : List α) (key : α → Z) (val : α → V) (k : Z) (v : V)
    (hex : ∃ d ∈ ds, (key d).toInt = k.toInt) (h : ∀ d ∈ ds, (key d).toInt = k.toInt → val d = v) :
    IM.find k (IP.of_list (ds.map fun d => (key d, val d))) = some v := by
  induction ds with
  | nil => simp at hex
  | cons d ds ih =>
    simp only [List.map_cons, IP_of_list_cons]
    by_cases hd : (key d).toInt = k.toInt
    · rw [IM_find_add_of_eq _ _ _ _ hd, h d (by simp) hd]
    · rw [IM_find_add_of_ne _ _ _ _ hd]
      obtain ⟨d', hd', he⟩ := hex
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact absurd he hd
      · exact ih ⟨d', hd', he⟩ (fun d'' hd'' => h d'' (by simp [hd'']))

/-- The pointer a global environment gives a name (`(0, none)` if none). -/
def addrF (g : global_env) (d : definition dtyp (cfg dtyp)) : ptr :=
  match Maps.lookup (dc_name (df_prototype d)) g with
  | some (DVALUE_Base (DVALUE_Pointer p)) => p
  | _ => null

theorem addrF_of {g : global_env} {d : definition dtyp (cfg dtyp)} {a : Z}
    (h : AddrOf g (dc_name (df_prototype d)) a) :
    Maps.lookup (dc_name (df_prototype d)) g = some (DVALUE_Base (DVALUE_Pointer (addrF g d))) ∧ (addrF g d).1 = a := by
  obtain ⟨aid, h⟩ := h
  unfold addrF; rw [h]; exact ⟨rfl, rfl⟩

theorem top_greadVis {R : Type} (x : raw_id) (k : dvalue → MCFGtop R) (s : FusedS) (v : dvalue)
   (h : Maps.lookup x s.2.2 = some v) :
   interp_mcfg (Vis (subevent (GlobalRead x)) k : MCFGtop R) s = Tau (Tau (interp_mcfg (k v) s)) := by
  have : (Vis (subevent (GlobalRead x)) k : MCFGtop R) = ITree.bind (gread x : MCFGtop dvalue) k := by
    simp only [gread, unfold_trigger, bind_vis, bind_ret_l]
  rw [this]; exact top_gread x k s v h

/-- What `interpreter` runs after the address loop. -/
def mainTail (a : List (dtyp × dvalue)) (defns : List (Z × function_denotation)) : MCFGtop dvalue :=
  Vis (subevent (GlobalRead (Name (string% "main")))) (fun addr =>
    ITree.bind (denote_mcfg (IP.of_list defns) (DTYPE_Base (DTYPE_I 32)) addr a) (fun rv =>
      match rv with
      | Sum.inl exc => raiseLLVM exc
      | Sum.inr x => Ret x))

/-- `"main"` as a Vellvm string. -/
theorem main_str : string.ofString "main" = string% "main" := by
  unfold string.ofString; decide +kernel

/-- Fold `interp_mcfg` over a `bind`. -/
theorem fold_bind {R S : Type} (t : MCFGtop R) (K : R → MCFGtop S) (s : FusedS) :
    ITree.bind (interp_mcfg t s) (fun sx => interp_mcfg (K sx.2) sx.1) = interp_mcfg (ITree.bind t K) s := by
  simp only [interp_mcfg, interp_intrinsics, interp_bind, interp_state_bind]

example (a : ptr) : ptr_to_int a = a.1 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`@main`'s entry, several definitions** (the multi-definition `VMain.interpreter_main_entry`):
with no globals or declarations, distinct non-intrinsic definition names and `@main` among them,
`interpreter` reaches `@main`'s call in `denote_mcfg F` from an entry state `s0` whose global
environment names every definition by a non-null address that `F` maps to its denotation. -/
theorem interpreter_main_entry_F1 (prog : ll_toplevel_entities) (q : mcfg dtyp)
  (ds : List (definition dtyp (cfg dtyp))) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = ds)
  (hba : mcfg_block_addresses q = [])
  (hni : ∀ d ∈ ds, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hnd : (ds.map fun d => dc_name (df_prototype d)).Nodup) (hmain : df ∈ ds)
  (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK)
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ (∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid]))
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ ds, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d)) := by
  generalize hX : interpreter [string.ofString "todo"] prog = X
  vstepE [hq, hg, hd, hdefs, hba, allocate_arg, i8_array_of_string, i8] at hX
  erw [interp_mcfg_fold] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  have hfs : ∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0 := by subst hs; exact ⟨_, rfl⟩
  have hls : s0.2.1.2 = [] := by subst hs; rfl
  have hpa : ∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid]) := by subst ha; exact ⟨_, rfl, _, _, rfl⟩
  clear hs ha
  have hX' : TauTo X (ITree.bind (interp_mcfg (Vellvm.Utils.ListUtil.loop_monad allocate_declaration (List.map df_prototype ds)) s0)
     (fun sx => interp_mcfg (bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) sx.1)) := by
    subst hX
    iterate 8 apply TauTo.tau
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext sx
    unfold interp_mcfg interp_intrinsics mainTail
    congr 2
    apply congrArg
    funext defns
    congr 1
    funext addr
    congr 1
    funext rv
    cases rv <;> rfl
  clear hX
  rw [fold_bind _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a))] at hX'
  have hni' : ∀ d ∈ ds.map df_prototype, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false := by
    intro d hd'; obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd'; exact hni d0 h0
  have hnd' : ((ds.map df_prototype).map dc_name).Nodup := by rw [List.map_map]; exact hnd
  obtain ⟨s', h1, -, ⟨f1, hf1⟩, h2, -, -, h5, h6, -⟩ := decl_loop (R := dvalue) _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) s0 hfs hni' hnd'
  have haddr : ∀ d ∈ ds, ∃ x, AddrOf s'.2.2 (dc_name (df_prototype d)) x ∧ 0 < x.toInt :=
    fun d hd' => by obtain ⟨x, hx, hp, -⟩ := h5 _ (List.mem_map_of_mem hd'); exact ⟨x, hx, hp⟩
  have hlk : ∀ d ∈ ds, Maps.lookup (dc_name (df_prototype d)) s'.2.2 =
      some (DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 d))) ∧ 0 < (addrF s'.2.2 d).1.toInt := by
    intro d hd'; obtain ⟨x, hx, hp⟩ := haddr d hd'
    obtain ⟨e1, e2⟩ := addrF_of hx; exact ⟨e1, e2 ▸ hp⟩
  have h3 := addr_loop ds (mainTail a) s' (addrF s'.2.2) (fun d hd' => (hlk d hd').1)
  let defns := ds.map fun d => (ptr_to_int (addrF s'.2.2 d), denote_function d)
  have hF : ∀ d ∈ ds, Vellvm.Utils.IntMaps.lookup (ptr_to_int (addrF s'.2.2 d)) (IP.of_list defns) = some (denote_function d) := by
    intro d hd'
    refine find_of_list_some ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ _ ⟨d, hd', rfl⟩ ?_
    intro d2 hd2 he
    obtain ⟨x1, hx1, -⟩ := haddr d hd'
    obtain ⟨x2, hx2, -⟩ := haddr d2 hd2
    have e1 := (addrF_of hx1).2; have e2 := (addrF_of hx2).2
    have := h6 _ (List.mem_map_of_mem hd2) _ (List.mem_map_of_mem hd') x2 x1 hx2 hx1
      (by rw [← e1, ← e2]; exact he)
    rw [mem_eq_of_nodup_map _ ds hnd d2 hd2 d hd' this]
  have hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (IP.of_list defns) = none := by
    refine find_of_list_none ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ ?_
    intro d hd' he
    have := (hlk d hd').2
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 d)).toInt = (addrF s'.2.2 d).1.toInt := rfl
    omega
  obtain ⟨hm1, hm2⟩ := hlk df hmain
  rw [hn] at hm1
  rw [main_str] at hm1
  refine ⟨IP.of_list defns, DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 df)), a, s', ?_, ?_, ?_, ⟨f1, hf1⟩, by rw [h2]; exact hls, hpa, hnull, ?_⟩
  · refine hX'.trans (h1.trans (h3.trans ?_))
    unfold mainTail
    rw [top_greadVis _ _ _ _ hm1]
    refine .tau (.tau ?_)
    rw [← fold_bind]
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext p
    rcases p with ⟨s, e | v⟩
    · show _ = interp_mcfg (raiseLLVM e) s
      rfl
    · show _ = interp_mcfg (pure v) s
      rfl
  · exact hF df hmain
  · refine check_callee_ptr _ ?_
    rw [Equiv.Bridge.Num.Z_eqb_toInt]
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 df)).toInt = (addrF s'.2.2 df).1.toInt := rfl
    rw [h0]
    have : (ptr_to_int (addrF s'.2.2 df)).toInt ≠ 0 := by omega
    simpa using this
  · intro d hd'
    exact ⟨_, (hlk d hd').1, hF d hd'⟩
end Equiv.Sim.VMainF1
