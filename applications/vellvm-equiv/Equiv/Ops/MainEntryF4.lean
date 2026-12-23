import Equiv.Ops.HeapEntry
import Equiv.Corr.Lower
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-!
# `@main`'s entry for F4 modules, Vellvm side

The step judgement `TopRet` for top-level trees (the tree, interpreted from a state, returns after
finitely many `Tau`s), its composition laws (`ret`, `seq`, `bind`, `loop`), its memory and global
steps, the invariant `EntryInv` and the declaration step. `MainEntryF4Alloc`, `MainEntryF4Init` and
`MainEntryF4Main` build `interpreter_main_entry_F4` on them.
-/

namespace Equiv.Ops.MainEntryF4
set_option linter.unusedSimpArgs false

/-- **`TopRet t s s' x`**: the top-level tree `t`, interpreted from `s`, returns `x` in `s'` after
finitely many `Tau`s. -/
def TopRet {R : Type} (t : MCFGtop R) (s s' : FusedS) (x : R) : Prop :=
  TauTo (interp_mcfg t s) (Ret (s', x))

theorem TopRet.ret {R : Type} (x : R) (s : FusedS) : TopRet (Ret x) s s x := by
  unfold TopRet interp_mcfg interp_intrinsics
  simp only [interp_ret, interp_state_ret]
  exact .refl _

/-- Sequencing: a step that returns, then the continuation. -/
theorem TopRet.bind {R S : Type} {t : MCFGtop R} {k : R → MCFGtop S} {s s1 : FusedS} {x : R}
    (h : TopRet t s s1 x) : TauTo (interp_mcfg (ITree.bind t k) s) (interp_mcfg (k x) s1) := by
  unfold TopRet at h
  have e : interp_mcfg (ITree.bind t k) s =
      ITree.bind (interp_mcfg t s) (fun sx => interp_mcfg (k sx.2) sx.1) := by
    simp only [interp_mcfg, interp_intrinsics, ITree.interp_bind, ITree.interp_state_bind]
  rw [e]
  refine (TauTo.bind_left h _).trans (.of_eq ?_)
  rw [bind_ret_l]

theorem TopRet.seq {R S : Type} {t : MCFGtop R} {k : R → MCFGtop S} {s s1 s2 : FusedS} {x : R} {y : S}
    (h : TopRet t s s1 x) (h2 : TopRet (k x) s1 s2 y) : TopRet (ITree.bind t k) s s2 y :=
  (h.bind).trans h2

/-- **`loop_monad` by induction**, carrying an invariant `I`: if each element's step returns from
any state satisfying `I` into a state satisfying `I`, so does the loop. -/
theorem TopRet.loop {A B : Type} (f : A → MCFGtop B) (I : FusedS → Prop)
    (hstep : ∀ a s, I s → ∃ s' b, TopRet (f a) s s' b ∧ I s') :
    ∀ (l : List A) (s : FusedS), I s → ∃ s', TopRet (Vellvm.Utils.ListUtil.loop_monad f l) s s' () ∧ I s'
  | [], s, hs => ⟨s, by simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () s, hs⟩
  | a :: l, s, hs => by
    obtain ⟨s1, b, h1, hs1⟩ := hstep a s hs
    obtain ⟨s2, h2, hs2⟩ := TopRet.loop f I hstep l s1 hs1
    exact ⟨s2, by simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.seq h1 h2, hs2⟩

/-- A memory event at the top level, whose handler returns `x` in `σ'`. -/
theorem TopRet.mem {X : Type} (e : MemoryE X) (s : FusedS) (σ' : state) (x : X)
    (h : memM_interp (E := MCFGEbot) (handle_memoryM e) s.1 = Ret (σ', x)) :
    TopRet (trigger e : MCFGtop X) s (σ', s.2) x := by
  obtain ⟨m, rest⟩ := s
  unfold TopRet
  simp only [interp_mcfg, interp_intrinsics, unfold_trigger, interp_vis, interp_state_vis, interp_state_tau,
    interp_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_memory, on_mem, handle_memory,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, interp_ret, interp_state_ret]
  simp only at h
  simp only [h, ITree.pure_eq, ITree.bind_eq, bind_ret_l, ITree.stateT_bind_app, ITree.stateT_pure_app,
    bind_tau, interp_state_ret, interp_ret, interp_state_tau, interp_tau]
  repeat (first | exact .refl _ | apply TauTo.tau)

/-- A global write at the top level. -/
theorem TopRet.gwrite (k : raw_id) (v : dvalue) (s : FusedS) :
    TopRet (gwrite k v : MCFGtop Unit) s (s.1, (s.2.1, Maps.add k v s.2.2)) () := by
  obtain ⟨m, ls, g⟩ := s
  unfold TopRet
  simp only [Vellvm.Semantics.LLVMEvents.gwrite, interp_mcfg, interp_intrinsics, unfold_trigger, interp_vis,
    interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, interp_ret, interp_state_ret,
    handle_global_debug_write, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_tau]
  repeat (first | exact .refl _ | apply TauTo.tau)

/-- A global read of a bound global at the top level. -/
theorem TopRet.gread (k : raw_id) (v : dvalue) (s : FusedS) (h : Maps.lookup k s.2.2 = some v) :
    TopRet (gread k : MCFGtop dvalue) s s v := by
  obtain ⟨m, ls, g⟩ := s
  simp only at h
  unfold TopRet
  simp only [Vellvm.Semantics.LLVMEvents.gread, interp_mcfg, interp_intrinsics, unfold_trigger, interp_vis,
    interp_state_vis, interp_state_tau, interp_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, interp_ret, interp_state_ret,
    handle_global_debug_read _ _ _ h, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_tau]
  repeat (first | exact .refl _ | apply TauTo.tau)

attribute [local instance] lexOrd in
local instance : Std.TransCmp Vellvm.Syntax.RawIdMaps.RM.cmp := Equiv.Corr.Lower.rm_cmp_eq ▸ inferInstance

theorem lookup_add_self (k : raw_id) (v : dvalue) (g : global_env) : Maps.lookup k (Maps.add k v g) = some v := by
  show Std.TreeMap.get? (Std.TreeMap.insert g k v) k = some v
  rw [Std.TreeMap.get?_eq_getElem?]; exact Std.TreeMap.getElem?_insert_self

/-- An `alloca` at the top level: `AllocaAux.alloca_run`'s `allocStack`. -/
theorem TopRet.alloca (dt : dtyp) (n : N) (al : Option N) (s : FusedS)
    (hv : dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false) :
    let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance
    let a := match al with
      | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
      | some a => a
    let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.1.state_memory_stack.Memory_stack_memory a
    TopRet (Vellvm.Semantics.LLVMEvents.alloca dt n al : MCFGtop dvalue) s
      (Equiv.Bridge.VState.allocStack { state_memory_stack := s.1.state_memory_stack, state_provenance := aid } aid addr
        (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt))), s.2)
      (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) := by
  intro aid a addr
  apply TopRet.mem
  rw [memM_interp_eq_runMemE, Equiv.Ops.AllocaAux.alloca_run dt n al s.1 hv]
  rfl

/-- `add_all_to_frame` keeps a single frame single. -/
theorem add_all_to_frame_singleton (ks : List Vellvm.Semantics.Interfaces.Pointer.ptr) (M f H) :
    add_all_to_frame ks (mkMemoryStack M (.Singleton f) H) =
      mkMemoryStack M (.Singleton (ks.reverse ++ f)) H := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    show add_all_to_frame ks (mkMemoryStack M (.Singleton (k :: f)) H) = _
    rw [ih]; simp

/-- **The entry invariant** of the global-environment construction: one memory frame, no local
stack frames pushed, and an empty heap map. -/
def EntryInv (s : FusedS) : Prop :=
  (∃ f0, s.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s.2.1.2 = [] ∧
    s.1.state_memory_stack.Memory_stack_heap = heap_empty

theorem EntryInv.allocStack {s : FusedS} (hs : EntryInv s) (σ : state) (aid addr bytes)
    (hσ : σ.state_memory_stack = s.1.state_memory_stack) :
    EntryInv (Equiv.Bridge.VState.allocStack σ aid addr bytes, s.2) := by
  obtain ⟨⟨f0, hf⟩, hl, hh⟩ := hs
  refine ⟨?_, hl, ?_⟩
  · refine ⟨(Equiv.Bridge.allocPtrs aid addr bytes.length).reverse ++ f0, ?_⟩
    unfold Equiv.Bridge.VState.allocStack
    simp only
    rw [← hσ] at hf
    rw [hf]
    rw [show ({ Memory_stack_memory := _, Memory_stack_frame_stack := .Singleton f0, Memory_stack_heap := _ } :
      Vellvm.Semantics.Implementations.Memory.Memory_stack) = mkMemoryStack _ (.Singleton f0) _ from rfl,
      add_all_to_frame_singleton]
  · show Memory_stack_heap (state_memory_stack (Equiv.Bridge.VState.allocStack σ aid addr bytes)) = _
    rw [Equiv.Bridge.allocStack_heap, hσ, hh]

theorem EntryInv.gwrite {s : FusedS} (hs : EntryInv s) (k v) :
    EntryInv (s.1, (s.2.1, Maps.add k v s.2.2)) := hs

/-- **One declaration**: an intrinsic is skipped; any other declaration gets a pointer-sized block in
the bottom frame and its name bound to the block's address. -/
theorem allocate_declaration_step (d : declaration dtyp) (s : FusedS) (hs : EntryInv s) :
    ∃ s', TopRet (allocate_declaration d) s s' () ∧ EntryInv s' ∧
      (Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false →
        ∃ p, Maps.lookup (dc_name d) s'.2.2 = some (.DVALUE_Base (.DVALUE_Pointer p))) := by
  unfold allocate_declaration
  cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
  · simp only [Bool.false_eq_true, ite_false]
    have ha := TopRet.alloca (DTYPE_Base DTYPE_Pointer) 1 none s rfl
    refine ⟨_, TopRet.seq ha (TopRet.gwrite _ _ _), ?_, ?_⟩
    · exact EntryInv.gwrite (EntryInv.allocStack hs _ _ _ _ rfl) _ _
    · intro _
      exact ⟨_, lookup_add_self _ _ _⟩
  · simp only [ite_true]
    exact ⟨s, TopRet.ret () s, hs, fun h => absurd h (by simp)⟩

/-- A `store` through a pointer of allocation `aid` whose whole range is owned by `aid`, as a run
of the memory handler: `runMemE_write_bytes`'s state. -/
theorem store_run (dt : dtyp) (a : Z) (aid : N) (v : dvalue) (σ : Equiv.Bridge.VState)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hser : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret bs)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (a, some [aid])) v)) σ =
      .raise_ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs), ()) := by
  have e : runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (a, some [aid])) v)) σ =
      runMemE (write_bytes (a, some [aid]) bs) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, hser]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ a aid bs hown]

/-- A `store` at the top level through a pointer of allocation `aid` whose whole range is owned by
`aid` (`store_run`). -/
theorem TopRet.store (dt : dtyp) (a : Z) (aid : N) (v : dvalue) (s : FusedS)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hser : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret bs)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    TopRet (Vellvm.Semantics.LLVMEvents.store dt (Equiv.Ops.vptr (a, some [aid])) v : MCFGtop Unit) s
      (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid a.toInt bs), s.2) () := by
  apply TopRet.mem
  rw [memM_interp_eq_runMemE, store_run dt a aid v s.1 bs hser hown]
  rfl

theorem EntryInv.setMem {s : FusedS} (hs : EntryInv s) (M) : EntryInv (Equiv.Ops.VState.setMem s.1 M, s.2) := hs

/-- **One global's initialiser**, for a non-alias global bound to a pointer of allocation `aid`
whose range is owned by `aid`, and whose initialiser `e` denotes `v` without changing the state
(`hv`; for F4's atoms this is a closed denotation or a global read). -/
theorem initialize_global_step (g : global dtyp) (s : FusedS) (hs : EntryInv s) (hal : g.g_alias = false)
    (a : Z) (aid : N) (hp : Maps.lookup g.g_ident s.2.2 = some (Equiv.Ops.vptr (a, some [aid])))
    (e : exp dtyp) (he : g.g_exp = some e) (v : dvalue) (hv : TopRet (denote_exp (some g.g_typ) e) s s v)
    (bs : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hser : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes g.g_typ v none = .raise_ret bs)
    (hown : ∀ i < bs.length, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    ∃ s', TopRet (initialize_global g) s s' () ∧ EntryInv s' ∧
      s' = (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid a.toInt bs), s.2) := by
  refine ⟨_, ?_, hs.setMem _, rfl⟩
  unfold initialize_global
  simp only [hal, Bool.false_eq_true, ite_false, he]
  exact TopRet.seq (TopRet.gread _ _ s hp) (TopRet.seq hv (TopRet.store _ a aid v s bs hser hown))

/-- **One global's allocation** (non-alias, non-void type): a block of `g_typ`'s poison bytes in the
bottom frame at the next aligned key, with a fresh allocation id, and its name bound to it. -/
theorem allocate_global_step (g : global dtyp) (s : FusedS) (hs : EntryInv s) (hal : g.g_alias = false)
    (hv : dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false) :
    let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance
    let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.1.state_memory_stack.Memory_stack_memory
      (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment g.g_typ).preferred_alignment
    let bytes := Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes g.g_typ))
    let s' : FusedS := (Equiv.Bridge.VState.allocStack
        { state_memory_stack := s.1.state_memory_stack, state_provenance := aid } aid addr bytes,
      (s.2.1, Maps.add g.g_ident (Equiv.Ops.vptr (addr, some [aid])) s.2.2))
    TopRet (allocate_global g) s s' () ∧ EntryInv s' := by
  intro aid addr bytes s'
  refine ⟨?_, EntryInv.gwrite (EntryInv.allocStack hs _ _ _ _ rfl) _ _⟩
  unfold allocate_global
  simp only [hal, Bool.false_eq_true, ite_false]
  exact TopRet.seq (TopRet.alloca g.g_typ 1 none s hv) (TopRet.gwrite _ _ _)

end Equiv.Ops.MainEntryF4
