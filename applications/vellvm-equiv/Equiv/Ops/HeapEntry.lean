import Equiv.Sim.VMain
import Equiv.Ops.HeapInv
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
# Vellvm's heap at `@main`'s entry (heap conjuncts)

`interpreter_main_entry` (`Equiv/Sim/VMain.lean`) runs `TopLevel.interpreter ["todo"]` up to the
call of `@main` for an F0 module (only `@main`, no globals, declarations or block addresses). This
file restates it with the heap facts of the same entry state `s0`, so that the glue and
`memInv_init` share one `s0`:

* `interpreter_main_entry_heap`: every fact of `interpreter_main_entry`, plus
  `s0`'s heap map is `heap_empty` (the global environment and `build_main_args` only `alloca`,
  and the initial memory's heap is empty) and `VHeapBytes s0.1` (`VHeapBytes.of_heap_empty`);
* `heap_empty_lookup`, `vHeapBytes_of_heap_eq_empty`: the step from the first fact to the second.

LLVM2Lean's side at entry, `HeapNotDead`, is `heapNotDead_initModule_run` (`HeapNotDeadInit.lean`).
The instance on a corpus program is `HeapEntryExamples.entry_heap_D0026`.

Programs with globals or declarations need an entry theorem that unfolds a symbolic globals
list; `interpreter_main_entry` does not exist for them yet. The axioms are propext,
Classical.choice and Quot.sound.
-/

namespace Equiv.Ops.HeapEntry
open Equiv.Ops

theorem heap_empty_lookup (r : Z) : Vellvm.Utils.IntMaps.lookup r (heap_empty : @Heap ParamsV) = none := by
  simp [heap_empty, Vellvm.Utils.IntMaps.lookup, IM.find, Vellvm.Utils.IntMaps.empty, Vellvm.Utils.IntMaps.IM.empty,
    Std.TreeMap.get?_eq_getElem?, TreeMap_getElem?_empty]

theorem vHeapBytes_of_heap_eq_empty (s : FusedS) (h : s.1.state_memory_stack.Memory_stack_heap = heap_empty) :
    VHeapBytes s.1 :=
  VHeapBytes.of_heap_empty (fun r => by simp only [heapV, h]; exact heap_empty_lookup r)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`@main`'s entry with the heap facts**: `interpreter_main_entry`'s conclusion, plus the entry
state's heap map is empty and `VHeapBytes` holds there. -/
theorem interpreter_main_entry_heap (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = [df])
  (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = []) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F dt fv a) s0) mainK) ∧ dt = DTYPE_Base (DTYPE_I 32)
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ (∃ p, a = mainArgs p)
   ∧ s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1 := by
  generalize hX : interpreter [string.ofString "todo"] prog = X
  vstepE [hq, hg, hd, hdefs, hba, hn, allocate_arg, i8_array_of_string, i8] at hX
  erw [interp_mcfg_fold] at hX
  generalize hF : (Std.TreeMap.insert _ _ (denote_function df) : Vellvm.Utils.IntMaps.IntMap function_denotation) = F at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  generalize hv : (DVALUE_Base (DVALUE_Pointer _) : dvalue) = fv at hX
  subst hX
  have hh : s0.1.state_memory_stack.Memory_stack_heap = heap_empty := by subst hs; rfl
  refine ⟨F, DTYPE_Base (DTYPE_I 32), fv, a, s0, ?h1, rfl, ?h2, ?h3, ?h4, ?h5, ?h6, hh,
    vHeapBytes_of_heap_eq_empty s0 hh⟩
  case h1 =>
    iterate 16 apply TauTo.tau
    refine tauTo_bind_k _ _ _ _ ?e1 ?e2
    case e1 => rfl
    case e2 =>
      funext p
      rcases p with ⟨s, e | v⟩
      · show _ = interp_mcfg (raiseLLVM e) s
        rfl
      · show _ = interp_mcfg (pure v) s
        rfl
  case h2 =>
    subst hv hF
    show (Std.TreeMap.empty.insert _ _ : Std.TreeMap IM.key function_denotation IM.cmp)[(_ : IM.key)]? = _
    rw [Std.TreeMap.getElem?_insert, TreeMap_getElem?_empty]
    rfl
  case h3 =>
    subst hv
    exact check_callee_ptr _ (by decide)
  case h4 =>
    subst hs
    exact ⟨_, rfl⟩
  case h5 =>
    subst hs
    rfl
  case h6 =>
    subst ha
    exact ⟨_, rfl⟩

end Equiv.Ops.HeapEntry
