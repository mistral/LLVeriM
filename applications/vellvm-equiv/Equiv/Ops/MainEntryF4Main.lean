import Equiv.Ops.MainEntryF4Init
import Equiv.Ops.HeapEntry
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

/-!
# `@main`'s entry for F4 modules

`interpreter_main_entry_F4` is `VMainF1.interpreter_main_entry_F1` for modules with globals and
declarations: `interpreter` reaches `@main`'s call in `denote_mcfg F` from an entry state `s0`,
where `F` maps every definition's and every library function's (`puts`, `putchar`) address to its
denotation, and `s0` satisfies

* the F1 entry facts: one memory frame, an empty local stack, `main`'s arguments `mainArgs p`;
* the heap facts: the heap map is empty, and `VHeapBytes` holds (`HeapEntry`);
* `AInv` over the table of every non-intrinsic declaration and definition (a pointer) and every
  global (its type): each name is bound to a positive, preferred-aligned address with its own
  allocation id, which owns the type's store-size bytes from it, ids are distinct per name, and
  names outside the table are unbound (in particular every intrinsic declaration);
* every global's bytes are its serialised initialiser (`Holds`, as bytes).

Premises: distinct names (`hnd`), no block addresses (`hba`, kept as a hypothesis), non-alias,
non-void globals, and the initialiser premise `GInit` for each global (the `hv` fallback). The
arguments' `alloca`s record into the (only) top frame, as do the globals' and the functions'
(Vellvm allocates them all with `alloca` before `@main`'s frame is pushed).
-/

namespace Equiv.Ops.MainEntryF4

/-- `AidBound` from the memory's bindings (decidable on a concrete memory). -/
theorem aidBound_of_list (σ : Equiv.Bridge.VState)
    (h : ∀ p ∈ Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV σ), ∀ a, p.2.2 = some a → a.toNat ≤ σ.state_provenance.toNat) :
    AidBound σ := by
  intro z mb a hz
  have : ((z, (mb, some a)) : Vellvm.Utils.IntMaps.IM.key × _) ∈
      Std.TreeMap.toList (cmp := Vellvm.Utils.IntMaps.IM.cmp) (Equiv.Ops.memV σ) :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 hz
  exact h _ this a rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem main_args_run : ∃ s1 a, TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
    (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
    (∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid])) ∧ AInv [] s1 := by
  unfold TopRet
  generalize hX : interp_mcfg (build_main_args [string.ofString "todo"] : MCFGtop _) (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) = X
  vstepE [allocate_arg, i8_array_of_string, i8] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  subst hX
  refine ⟨s0, ?a, ?h1, ?h2, ?h3⟩
  case h1 => repeat (first | exact .refl _ | apply TauTo.tau)
  case h2 => exact ⟨_, rfl, _, _, rfl⟩
  case h3 =>
    subst hs
    refine ⟨⟨⟨_, rfl⟩, rfl, rfl⟩, aidBound_of_list _ (by decide +kernel), ?_, ?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro x _; rfl
    · intro p hp; cases hp
    · intro p hp; cases hp


theorem lib_loop {R : Type} (ls : List (function_id × function_denotation))
    (K : List (Z × function_denotation) → MCFGtop R) (s : FusedS) (addr : function_id → ptr)
    (h : ∀ p ∈ ls, Maps.lookup p.1 s.2.2 = some (DVALUE_Base (DVALUE_Pointer (addr p.1)))) :
    TauTo (interp_mcfg (bindH (Vellvm.Utils.ListUtil.map_monad address_one_library_function ls) K) s)
      (interp_mcfg (K (ls.map fun p => (ptr_to_int (addr p.1), p.2))) s) := by
  induction ls generalizing K with
  | nil =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bindH_ret, List.map_nil]
    exact .refl _
  | cons d ds ih =>
    obtain ⟨n, den⟩ := d
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, bindH_bind, address_one_library_function, bindH_bindH]
    rw [top_greadH _ _ _ _ (h (n, den) (by simp))]
    refine .tau (.tau ?_)
    simp only [ITree.pure_eq, bindH_ret]
    have := ih (fun bs => K ((ptr_to_int (addr n), den) :: bs)) (fun d' hd' => h d' (by simp [hd']))
    simpa only [ITree.pure_eq, bindH_ret, List.map_cons] using this

/-- A pointwise relation on `L.zip ys` (of equal lengths) read as an equality of maps. -/
theorem map_eq_of_zip {α β γ : Type _} (f : α → γ) (g : β → γ) :
    ∀ (L : List α) (ys : List β), ys.length = L.length → (∀ p ∈ L.zip ys, g p.2 = f p.1) → ys.map g = L.map f
  | [], [], _, _ => rfl
  | a :: L, y :: ys, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (a, y) (by simp), map_eq_of_zip f g L ys (by simpa using hl) (fun p hp => h p (by simp [hp]))⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The sizes of Vellvm's allocations are the table's store sizes. -/
theorem TabRun.sizes {s : FusedS} {L ys} (h : TabRun s L ys) :
    ys.map (·.2.2) = L.map fun p => (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp p.2).toNat :=
  map_eq_of_zip _ _ L ys h.1 fun p hp => (h.2 p hp).2

/-- The stores' types and values are the globals' types and initial values. -/
theorem StoreTab.vals {s : FusedS} {gs ini ws} (h : StoreTab s gs ini ws) :
    ws.map (fun w => (w.1, w.2.2)) = gs.map fun g => (g.g_typ, (ini g).1) :=
  map_eq_of_zip _ _ gs ws h.1 fun p hp => by
    obtain ⟨h1, -, h3⟩ := h.2 p hp; simp only [h1, h3]

/-- **`build_global_environment`, split into Vellvm's memory runs**.
From `s` (where `AInv []` holds), with `L` the table of every non-intrinsic declaration and
definition (a pointer) and every global (its type), the run goes through `sA`:
* `VAllocs s.1 ys sA`: the `alloca`s, in Vellvm's order (non-intrinsic declarations, definitions,
  then globals), each a run of the memory handler; `ys[i]` is `L[i]`'s allocation (id, address,
  store size), and the name of `L[i]` stays bound to it (`TabRun`);
* `VStores sA ws s'.1`: one store per global, in order, at its type, through the pointer its name is
  bound to, of its initial value (`StoreTab`); each step is `MemInv.init_store`'s run shape;
* at the end, `AInv L s'` and every global's bytes are its serialised initialiser (`Holds`).
The globals frame is the only frame at `sA` (`EntryInv`). -/
theorem build_env_split (q : mcfg dtyp) (hba : mcfg_block_addresses q = []) (s : FusedS)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ q.m_globals, GInit g (ini g).1 (ini g).2) (h : AInv [] s) :
    ∃ sA ys ws s', TopRet (build_global_environment q) s s' () ∧
      VAllocs s.1 ys sA.1 ∧ TabRun sA (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) ys ∧
      EntryInv sA ∧
      VStores sA.1 ws s'.1 ∧ StoreTab sA q.m_globals ini ws ∧ s'.2 = sA.2 ∧
      AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s' ∧
      ∀ g ∈ q.m_globals, Holds s' g (ini g).2 := by
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++ q.m_globals.map (·.g_ident)).Nodup :=
    hnd.sublist (hsub.append (List.Sublist.refl _))
  obtain ⟨s1, r1, h1, ys1, t1, v1⟩ := decls_run _ [] s h (by simpa using hnd2.sublist (List.sublist_append_left _ _))
    (TabRun.nil s) (VAllocs.nil s.1)
  obtain ⟨s2, r2, h2, ys2, t2, v2⟩ := globals_alloc_run q.m_globals _ s1 h1 hal hv (by simpa using hnd2) t1 v1
  obtain ⟨s3, r3, h3, e3, h3c, ws, wt, wv⟩ := globals_init_run q.m_globals _ s2 h2 (by simp)
    hal (hnd2.sublist (List.sublist_append_right _ _)) ini hgi
  refine ⟨s2, ys2, ws, s3, ?_, v2, by simpa using t2, h2.1, wv, wt, e3, by simpa using h3, h3c⟩
  unfold build_global_environment
  rw [hba]
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s1 s1 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () s1
  exact TopRet.seq r1 (TopRet.seq r0 (TopRet.seq r2 r3))

theorem build_env_run (q : mcfg dtyp) (hba : mcfg_block_addresses q = []) (s : FusedS)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hgi : ∀ g ∈ q.m_globals, GInit g (ini g).1 (ini g).2) (h : AInv [] s) :
    ∃ s', TopRet (build_global_environment q) s s' () ∧
      AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s' ∧
      ∀ g ∈ q.m_globals, Holds s' g (ini g).2 := by
  obtain ⟨-, -, -, s', r, -, -, -, -, -, -, h', hc⟩ := build_env_split q hba s hnd hal hv ini hgi h
  exact ⟨s', r, h', hc⟩

/-- The pointer a global-environment name is bound to (`null` if none). -/
def addrG (g : global_env) (x : raw_id) : ptr :=
  match Maps.lookup x g with
  | some (DVALUE_Base (DVALUE_Pointer p)) => p
  | _ => null

theorem Tab.lookup {s : FusedS} {L} (h : Tab s L) {x dt} (hx : (x, dt) ∈ L) :
    Maps.lookup x s.2.2 = some (DVALUE_Base (DVALUE_Pointer (addrG s.2.2 x))) ∧ 0 < (addrG s.2.2 x).1.toInt := by
  obtain ⟨a, aid, hl, hp, -⟩ := h.1 _ hx
  simp only at hl
  unfold addrG; rw [hl]; exact ⟨rfl, hp⟩

/-- Two table names at the same address (each owning at least one byte) are the same name. -/
theorem Tab.addr_inj {s : FusedS} {L} (h : Tab s L) {x1 dt1 x2 dt2} (h1 : (x1, dt1) ∈ L) (h2 : (x2, dt2) ∈ L)
    (hs1 : 0 < SS dt1) (hs2 : 0 < SS dt2) (he : (addrG s.2.2 x1).1.toInt = (addrG s.2.2 x2).1.toInt) : x1 = x2 := by
  obtain ⟨a1, aid1, hl1, -, -, -, ho1⟩ := h.1 _ h1
  obtain ⟨a2, aid2, hl2, -, -, -, ho2⟩ := h.1 _ h2
  simp only at hl1 hl2
  have ea1 : addrG s.2.2 x1 = (a1, some [aid1]) := by unfold addrG; rw [hl1]
  have ea2 : addrG s.2.2 x2 = (a2, some [aid2]) := by unfold addrG; rw [hl2]
  rw [ea1, ea2] at he; simp only at he
  obtain ⟨m1, r1⟩ := ho1 0 hs1
  obtain ⟨m2, r2⟩ := ho2 0 hs2
  rw [he] at r1; rw [r1] at r2; cases r2
  exact h.2.2.1 _ h1 _ h2 a1 a2 aid1 hl1 hl2

theorem SS_ptr : SS (DTYPE_Base DTYPE_Pointer) = 8 := by decide +kernel

theorem of_list_addr {V : Type _} (es : List (raw_id × V)) (addr : raw_id → ptr)
    (hnd : (es.map Prod.fst).Nodup)
    (hinj : ∀ e1 ∈ es, ∀ e2 ∈ es, (addr e1.1).1.toInt = (addr e2.1).1.toInt → e1.1 = e2.1) :
    ∀ e ∈ es, Vellvm.Utils.IntMaps.lookup (ptr_to_int (addr e.1))
      (IP.of_list (es.map fun e => (ptr_to_int (addr e.1), e.2))) = some e.2 := by
  intro e he
  refine find_of_list_some es (fun e => ptr_to_int (addr e.1)) Prod.snd _ _ ⟨e, he, rfl⟩ ?_
  intro d hd hk
  rw [mem_eq_of_nodup_map Prod.fst es hnd d hd e he (hinj d hd e he hk)]

theorem of_list_addr_none {V : Type _} (es : List (raw_id × V)) (addr : raw_id → ptr)
    (hpos : ∀ e ∈ es, 0 < (addr e.1).1.toInt) :
    Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (IP.of_list (es.map fun e => (ptr_to_int (addr e.1), e.2))) = none := by
  refine find_of_list_none es (fun e => ptr_to_int (addr e.1)) Prod.snd _ ?_
  intro d hd he
  have := hpos d hd
  have h0 : (ptr_to_int null).toInt = 0 := rfl
  have h1 : (ptr_to_int (addr d.1)).toInt = (addr d.1).1.toInt := rfl
  omega

/-- The library functions' names are `puts` and `putchar`, neither an intrinsic. -/
theorem library_names (ds : List (declaration dtyp)) :
    ((Vellvm.Semantics.Libraries.library_functions ds).map Prod.fst).Sublist
      [Name (string% "puts"), Name (string% "putchar")] := by
  unfold Vellvm.Semantics.Libraries.library_functions
  exact (List.filter_sublist).map _

theorem library_not_intrinsic (ds : List (declaration dtyp)) :
    ∀ p ∈ Vellvm.Semantics.Libraries.library_functions ds,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic p.1 = false := by
  intro p hp
  have := (library_names ds).subset (List.mem_map_of_mem hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h <;> rw [h] <;> decide +kernel

theorem library_declared (ds : List (declaration dtyp)) :
    ∀ p ∈ Vellvm.Semantics.Libraries.library_functions ds, ∃ d ∈ ds, dc_name d = p.1 := by
  intro p hp
  unfold Vellvm.Semantics.Libraries.library_functions at hp
  obtain ⟨-, h⟩ := List.mem_filter.1 hp
  obtain ⟨n, hn, he⟩ := List.any_eq_true.1 h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
  exact ⟨d, hd, @of_decide_eq_true _ (Vellvm.Syntax.AstLib.RawIDOrd.eq_dec _ _) he⟩

theorem mem_declTab {ds : List (declaration dtyp)} {d} (hd : d ∈ ds)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false) :
    (dc_name d, DTYPE_Base DTYPE_Pointer) ∈ declTab ds :=
  List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simp [hi]⟩, rfl⟩

theorem lookup_intrinsic_none {s : FusedS} {L} (h : Tab s L) {ds : List (declaration dtyp)}
    (hL : ∀ x ∈ L.map Prod.fst, ∀ d ∈ ds, dc_name d = x → Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic x = false) :
    ∀ d ∈ ds, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true → Maps.lookup (dc_name d) s.2.2 = none := by
  intro d hd hi
  refine h.2.1 _ (fun hm => ?_)
  rw [hL _ hm d hd rfl] at hi; cases hi

theorem interpreter_eq (prog : ll_toplevel_entities) (q : mcfg dtyp)
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q) :
  interpreter [string.ofString "todo"] prog = interp_mcfg (ITree.bind (build_main_args [string.ofString "todo"]) (fun args =>
    denote_vellvm (DTYPE_Base (DTYPE_I 32)) (Name (string% "main")) args q)) (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) := by
  unfold interpreter interpreter_param interpreter_gen
  rw [hq]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`@main`'s entry for F4 modules, with the two runs.** `interpreter_main_entry_F4` plus the
`build_main_args` run to some `s1` with result `a` and the `build_global_environment` run from `s1`
to `s0` (consumed by `MemInvInitF4V`'s `VPre` and `main_args_val`). -/
theorem interpreter_main_entry_F4_runs (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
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
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ (∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid]))
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ q.m_definitions, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∀ p ∈ Vellvm.Semantics.Libraries.library_functions q.m_declarations, ∃ fv, Maps.lookup p.1 s0.2.2 = some fv ∧
        lookup_defn fv F = some p.2)
   ∧ (∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
        Maps.lookup (dc_name d) s0.2.2 = none)
   ∧ s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1
   ∧ AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s0
   ∧ (∀ g ∈ q.m_globals, Holds s0 g (ini g).2)
   ∧ ∃ s1, TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
        (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
      TopRet (build_global_environment q) s1 s0 () := by
  obtain ⟨s1, a, ra, hpa, h1⟩ := main_args_run
  obtain ⟨s0, rb, h0, hc⟩ := build_env_run q hba s1 hnd hal hv ini hgi h1
  let L := declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals
  let libs := Vellvm.Semantics.Libraries.library_functions q.m_declarations
  let es : List (raw_id × function_denotation) :=
    q.m_definitions.map (fun d => (dc_name (df_prototype d), denote_function d)) ++ libs
  let ad := addrG s0.2.2
  -- every name in `es` is a pointer-typed table entry
  have hdefL : ∀ d ∈ q.m_definitions, (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro d hd
    exact List.mem_append_left _ (mem_declTab (List.mem_append_right _ (List.mem_map_of_mem hd)) (hni d hd))
  have hlibL : ∀ p ∈ libs, (p.1, DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro p hp
    obtain ⟨d, hd, he⟩ := library_declared _ p hp
    have := mem_declTab (List.mem_append_left (q.m_definitions.map df_prototype) hd)
      (by rw [he]; exact library_not_intrinsic _ p hp)
    rw [he] at this
    exact List.mem_append_left _ this
  have hesL : ∀ e ∈ es, (e.1, DTYPE_Base DTYPE_Pointer) ∈ L := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he; exact hdefL d hd
    · exact hlibL e he
  have hesnd : (es.map Prod.fst).Nodup := by
    have hdn : ((q.m_definitions.map df_prototype).map dc_name).Nodup :=
      (hnd.sublist (List.sublist_append_left _ _)).sublist (by rw [List.map_append]; exact List.sublist_append_right _ _)
    have hln : (libs.map Prod.fst).Nodup :=
      (library_names q.m_declarations).nodup (by decide +kernel)
    simp only [es, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨by simpa [List.map_map, Function.comp_def] using hdn, hln, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hy
    obtain ⟨d', hd', he'⟩ := library_declared _ p hp
    have hnd1 := hnd.sublist (List.sublist_append_left _ _)
    rw [List.map_append] at hnd1
    exact (List.nodup_append.1 hnd1).2.2 _ (List.mem_map_of_mem hd') _
      (List.mem_map.2 ⟨df_prototype d, List.mem_map_of_mem hd, rfl⟩) (by rw [he', hpe]; rfl)
  have hinj : ∀ e1 ∈ es, ∀ e2 ∈ es, (ad e1.1).1.toInt = (ad e2.1).1.toInt → e1.1 = e2.1 :=
    fun e1 h1 e2 h2 he => h0.2.2.addr_inj (hesL e1 h1) (hesL e2 h2) (by rw [SS_ptr]; omega) (by rw [SS_ptr]; omega) he
  let F := IP.of_list (es.map fun e => (ptr_to_int (ad e.1), e.2))
  have hF : ∀ e ∈ es, Vellvm.Utils.IntMaps.lookup (ptr_to_int (ad e.1)) F = some e.2 :=
    of_list_addr es ad hesnd hinj
  have hlk : ∀ e ∈ es, Maps.lookup e.1 s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (ad e.1))) ∧ 0 < (ad e.1).1.toInt :=
    fun e he => h0.2.2.lookup (hesL e he)
  have hmes : (dc_name (df_prototype df), denote_function df) ∈ es :=
    List.mem_append_left _ (List.mem_map_of_mem hmain)
  obtain ⟨hm1, hm2⟩ := hlk _ hmes
  simp only at hm1
  have hm1' := hm1
  rw [hn, main_str] at hm1'
  refine ⟨F, DVALUE_Base (DVALUE_Pointer (ad (dc_name (df_prototype df)))), a, s0, ?_, ?_, ?_,
    h0.1.1, ?_, hpa, ?_, ?_, ?_, ?_, h0.1.2.2, Equiv.Ops.HeapEntry.vHeapBytes_of_heap_eq_empty s0 h0.1.2.2, h0, hc, s1, ra, rb⟩
  · rw [interpreter_eq prog q hq]
    refine (TopRet.bind ra).trans ?_
    unfold denote_vellvm
    refine (TopRet.bind rb).trans ?_
    refine (addr_loop q.m_definitions _ s0 (fun d => ad (dc_name (df_prototype d)))
      (fun d hd => (hlk _ (List.mem_append_left _ (List.mem_map_of_mem hd))).1)).trans ?_
    refine (lib_loop libs _ s0 ad (fun p hp => (hlk p (List.mem_append_right _ hp)).1)).trans ?_
    rw [top_gread _ _ _ _ hm1']
    refine .tau (.tau ?_)
    have eF : (List.map (fun d => (ptr_to_int (ad (dc_name (df_prototype d))), denote_function d)) q.m_definitions ++
        List.map (fun p => (ptr_to_int (ad p.fst), p.snd)) libs) = es.map fun e => (ptr_to_int (ad e.1), e.2) := by
      simp only [es, List.map_append, List.map_map, Function.comp_def]
    rw [eF, hn, main_str, ← fold_bind]
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext p
    rcases p with ⟨s, e | v⟩
    · show _ = interp_mcfg (raiseLLVM e) s
      rfl
    · show _ = interp_mcfg (pure v) s
      rfl
  · exact hF _ hmes
  · refine check_callee_ptr _ ?_
    rw [Equiv.Bridge.Num.Z_eqb_toInt]
    have h0' : (ptr_to_int null).toInt = 0 := rfl
    have h1' : (ptr_to_int (ad (dc_name (df_prototype df)))).toInt = (ad (dc_name (df_prototype df))).1.toInt := rfl
    rw [h0']
    have : (ptr_to_int (ad (dc_name (df_prototype df)))).toInt ≠ 0 := by simp only at hm2; omega
    simpa using this
  · exact h0.1.2.1
  · exact of_list_addr_none es ad (fun e he => (hlk e he).2)
  · intro d hd
    have he : (dc_name (df_prototype d), denote_function d) ∈ es := List.mem_append_left _ (List.mem_map_of_mem hd)
    exact ⟨_, (hlk _ he).1, hF _ he⟩
  · intro p hp
    have he : p ∈ es := List.mem_append_right _ hp
    exact ⟨_, (hlk _ he).1, hF _ he⟩
  · intro d hd hi
    refine h0.2.2.2.1 _ (fun hm => ?_)
    simp only [List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hp
      obtain ⟨-, hf⟩ := List.mem_filter.1 hd'
      simp only at hpe; rw [hpe, hi] at hf; cases hf
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem (List.mem_append_left _ hd)) _
        (List.mem_map_of_mem hg) hpe.symm

set_option maxRecDepth 20000 in
/-- **`@main`'s entry for F4 modules.** -/
theorem interpreter_main_entry_F4 (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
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
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ (∃ p, a = mainArgs p ∧ ∃ x aid, p = (x, some [aid]))
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ q.m_definitions, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∀ p ∈ Vellvm.Semantics.Libraries.library_functions q.m_declarations, ∃ fv, Maps.lookup p.1 s0.2.2 = some fv ∧
        lookup_defn fv F = some p.2)
   ∧ (∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
        Maps.lookup (dc_name d) s0.2.2 = none)
   ∧ s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1
   ∧ AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s0
   ∧ (∀ g ∈ q.m_globals, Holds s0 g (ini g).2) := by
  obtain ⟨F, fv, a, s0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    interpreter_main_entry_F4_runs prog q df hq hba hnd hni hal hv ini hgi hmain hn
  exact ⟨F, fv, a, s0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **Distinct allocation ids** (for name pairing): under `Tab`, the allocations a
`TabRun` assigns to a table with distinct names have distinct ids. -/
theorem TabRun.aids_nodup {s : FusedS} {L : List (raw_id × dtyp)} {ys : List AllocE}
    (ht : ∀ p1 ∈ L, ∀ p2 ∈ L, ∀ a1 a2 aid, Maps.lookup p1.1 s.2.2 = some (Equiv.Ops.vptr (a1, some [aid])) →
      Maps.lookup p2.1 s.2.2 = some (Equiv.Ops.vptr (a2, some [aid])) → p1.1 = p2.1)
    (hr : TabRun s L ys) (hnd : (L.map Prod.fst).Nodup) : (ys.map (·.1)).Nodup := by
  obtain ⟨hl, hr⟩ := hr
  have hget : ∀ i (hi : i < ys.length), Maps.lookup (L[i]'(hl ▸ hi)).1 s.2.2 =
      some (Equiv.Ops.vptr ((ys[i]'hi).2.1, some [(ys[i]'hi).1])) := by
    intro i hi
    have hm : (L[i]'(hl ▸ hi), ys[i]'hi) ∈ L.zip ys := by
      have : (L.zip ys)[i]'(by simp [hl]; omega) = (L[i]'(hl ▸ hi), ys[i]'hi) := by simp
      rw [← this]; exact List.getElem_mem _
    exact (hr _ hm).1
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at he
  have h1 := hget i hi
  have h2 := hget j hj
  rw [he] at h1
  have heq := ht _ (List.getElem_mem _) _ (List.getElem_mem _) _ _ _ h1 h2
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  exact hnd i j (by simp; omega) (by simp; omega) hij (by simpa using heq)

/-- `build_env_split`'s alloca-phase allocations have distinct ids: `Tab`'s id-injectivity at the
end state reads the same environment as `sA` (`s'.2 = sA.2`), and the names are distinct (`hnd`). -/
theorem build_env_aids_nodup (q : mcfg dtyp) {sA s' : FusedS} {ys : List AllocE}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
    (hr : TabRun sA (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) ys)
    (he : s'.2 = sA.2)
    (hA : AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s') :
    (ys.map (·.1)).Nodup := by
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++ q.m_globals.map (·.g_ident)).Nodup :=
    hnd.sublist (hsub.append (List.Sublist.refl _))
  refine hr.aids_nodup ?_ (by simpa [globTab, Function.comp_def] using hnd2)
  rw [← he]; exact hA.2.2.2.2.1

/-- **The store phase reads the alloca phase's pointer**: for a global `g`,
the `(address, aid)` that `StoreTab` records is the allocation `TabRun` assigns to `g`'s entry.
Both are read off the same global environment `sA.2.2`. -/
theorem StoreTab.agrees_tabRun {s : FusedS} {gs : List (global dtyp)} {ini} {ws}
    {L : List (raw_id × dtyp)} {ys : List AllocE}
    (hw : StoreTab s gs ini ws) (hr : TabRun s L ys) {g w py} (hg : (g, w) ∈ gs.zip ws)
    (hp : py ∈ L.zip ys) (hn : py.1.1 = g.g_ident) :
    w.2.1 = (py.2.2.1, py.2.1) := by
  have h1 := (hw.2 _ hg).2.1
  have h2 := (hr.2 _ hp).1
  rw [hn] at h2
  rw [h1] at h2
  simp only [Option.some.injEq, Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq,
    Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_Pointer.injEq] at h2
  obtain ⟨ha, hb⟩ := Prod.mk.inj h2
  exact Prod.ext ha (by simpa using hb)

end Equiv.Ops.MainEntryF4
