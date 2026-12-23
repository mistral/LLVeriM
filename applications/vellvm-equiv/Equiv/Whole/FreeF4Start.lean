import Equiv.Whole.FreeF4Run
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.RunHypF3Ctl
import Equiv.Ops.VHeap
/-!
# `FreeOk` on `free_start.ll`: the instance (rule 6)

`freeOk_fs`: Vellvm's run of `free_start.ll` (`%p = malloc(16); %q = malloc(16); free(%q);
free(%p); ret 0`) has no `BadFree` position. Unconditional: `malloc` and `free` are intrinsics, so
`VStep4`'s `NoIntrHead` already excludes a ghost `VStep.call` at their heads, and the entry pin's
`MemInv μ σ Mem.empty` (`EntryPin` and `EntryPin4` both carry it) leaves Vellvm's heap without
roots at `@main`'s entry (`heap_none_of_inv`). The mutation is `not_freeOk_dfree`
(`FreeF4Run.lean`).
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false
namespace Equiv.Whole.FreeF4Examples
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Interfaces.Memory
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Entry facts -/

/-- **No heap root at an entry pinned by `MemInv … Mem.empty`**: a root has a pointer
(`VHeapBytes.nonempty`), which `HeapRel.toL` maps to a live heap block of LLVM2Lean's memory, and
`Mem.empty` has only the null block (kind `const`). -/
theorem heap_none_of_inv {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState}
    (h : Equiv.Ops.MemInv μ σ LLVM2Lean.IR.Mem.empty) (r : Z) :
    Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV σ) = none := by
  cases hl : Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV σ) with
  | none => rfl
  | some ps =>
    exfalso
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps (h.vheap.nonempty r ps hl)
    obtain ⟨aid, b, k, fam, -, -, hk, hkind, -⟩ := h.rel.heap.toL r ps hl p hp
    simp only [LLVM2Lean.IR.Mem.meta?, LLVM2Lean.IR.Mem.empty] at hk
    rcases b with _ | b
    · simp at hk; subst hk; simp [LLVM2Lean.IR.BlockMeta.null] at hkind
    · simp at hk

theorem heap_none_of_pin {q : mcfg dtyp} {s0 : FusedS}
    (hp : EntryPin q s0 ∨ GlueF4.EntryPin4 q s0) (r : Z) :
    Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV s0.1) = none := by
  rcases hp with ⟨⟨μ, h⟩, -⟩ | ⟨⟨μ, h⟩, -⟩
  · exact heap_none_of_inv h.inv r
  · exact heap_none_of_inv h.inv r

theorem dt_nv (l : List dtyp) : dtyp_eqb (DTYPE_Struct true l) (DTYPE_Base DTYPE_Void) = false := by
  cases l <;> rfl

/-- `@main`'s varargs `alloca` and store keep the entry's heap map. -/
theorem heap_keep_va (s0 : FusedS) (dt : dtyp) (v : dvalue) {σ1 σ2 : state}
    {va : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false)
    (hal : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 none))
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hst : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer va)) v)) σ1 = Ret (σ2, ())) :
    Equiv.Ops.heapV σ2 = Equiv.Ops.heapV s0.1 := by
  have h1 := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at h1
  have h2 := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst
  cases h1
  obtain ⟨bs, hw⟩ := Equiv.Ops.runMemE_store_write _ dt _ _ v h2
  have ho : Equiv.Ops.OwnEq _ σ2 := Equiv.Ops.keepsOwn_write_bytes _ bs _ _ _ hw
  rw [ho.1]
  exact Equiv.Bridge.allocStack_heap _ _ _ _

/-! ## `free_start.ll`'s code -/

def fsDf : definition dtyp (cfg dtyp) := fsV.m_definitions[0]!
def fsB0 : block dtyp := (blks (df_instrs fsDf))[0]!

abbrev freeIL (x : raw_id) (n : int_ast) (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, freeE) [((ptrT, EXP_Ident (ID_Local x)), [])] [] []), m)

set_option maxRecDepth 10000 in
theorem fs_defs : fsV.m_definitions = [fsDf] := by unfold fsDf fsV; rfl
set_option maxRecDepth 10000 in
theorem fs_globs : fsV.m_globals = [] := by unfold fsV; rfl
set_option maxRecDepth 10000 in
theorem fs_facts : RM.find (init (df_instrs fsDf)) (ocfg_map (blks (df_instrs fsDf))) = some fsB0 ∧
    (df_args fsDf).length = 0 := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem fs_code : ∃ m1 m2 m3 m4, fsB0.blk_code =
    [mallocI pId m1, mallocI qId m2, freeIL qId 0 m3, freeIL pId 1 m4] ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧ metadata_range m3 = none ∧
    metadata_range m4 = none := by
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl
set_option maxRecDepth 10000 in
theorem fs_term : ∃ iid dt op md, fsB0.blk_term = ((iid, TERM_Ret (dt, op)), md) := ⟨_, _, _, _, rfl⟩

theorem libIntr_malloc (x : raw_id) (m : List (metadata dtyp)) :
    GlueF4.libIntr? (mallocI x m) = some (string% "malloc") := rfl
theorem libIntr_free (x : raw_id) (n : int_ast) (m : List (metadata dtyp)) :
    GlueF4.libIntr? (freeIL x n m) = some (string% "free") := rfl
theorem headFree_malloc {x : VPos} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = mallocI y m :: c) : GlueF4.headFree x = none := by
  have hF : GlueF4.isFreeExp mallocE = false := by decide +kernel
  simp only [GlueF4.headFree, h, hF]; rfl

/-- A `free(%x)` step, at a heap root. -/
theorem free_stepL (F : FTab) (x : raw_id) (n : int_ast) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) (addr : Z) (pr)
    (hp : Maps.lookup x (locals st) = some (DVALUE_Base (DVALUE_Pointer (addr, pr))))
    (h0 : addr.toInt ≠ 0) (blk) (hl : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV st.1) = some blk) :
    RunsTo F (denote_instr (freeIL x n m) va) st () (Equiv.Ops.VState.freeHeap st.1 addr blk, st.2) :=
  runsTo_intrCall F (IVoid n) (DTYPE_Base DTYPE_Void) (string% "free") [((ptrT, EXP_Ident (ID_Local x)), [])] m va
    .Intr_free Equiv.Ops.heap_names_intrinsic.2.1 (.inr (.inr (.inr (.inr rfl)))) rfl hm st
    [DVALUE_Base (DVALUE_Pointer (addr, pr))]
    (by simp only [List.mapM_cons, List.mapM_nil, atomVal, hp]; rfl) _ _
    (intr_free_run _ _ addr pr va st.1 h0 blk hl)

/-! ## The states of the run -/

abbrev fs1 (st0 : FusedS) : FusedS := mallocSt st0 pId
abbrev fs2 (st0 : FusedS) : FusedS := mallocSt (fs1 st0) qId
abbrev blkQ (st0 : FusedS) : List Equiv.Bridge.VPtr :=
  (Equiv.Bridge.allocPtrs (np (fs1 st0)) (nk (fs1 st0)) bytes16.length).reverse ++
    (Vellvm.Utils.IntMaps.lookup (nk (fs1 st0)) (Equiv.Ops.heapV (fs1 st0).1)).getD []
abbrev fs3 (st0 : FusedS) : FusedS :=
  (Equiv.Ops.VState.freeHeap (fs2 st0).1 (nk (fs1 st0)) (blkQ st0), (fs2 st0).2)
abbrev fs4 (st0 : FusedS) : FusedS :=
  (Equiv.Ops.VState.freeHeap (fs3 st0).1 (nk st0) (blk1 st0), (fs3 st0).2)

def fsSt (st0 : FusedS) : Nat → FusedS
  | 0 => st0
  | 1 => fs1 st0
  | 2 => fs2 st0
  | 3 => fs3 st0
  | _ => fs4 st0

theorem toInt_add0 (z : Z) : Z.ofInt (z.toInt + ((0 : Nat) : Int)) = z := by
  simpa using Equiv.Bridge.Num.Z_ofInt_toInt z

/-- The byte at a fresh block's start after `malloc(16)`. -/
theorem read_malloc0 (st : FusedS) (x : raw_id) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (mallocSt st x).1)) (nk st) =
      some (bytes16[0]'bytes16_pos, some (np st)) := by
  have h0 := Equiv.Bridge.read_allocHeap_in
    { st.1 with state_provenance := np st } (np st) (nk st) bytes16 0 bytes16_pos
  rw [toInt_add0] at h0
  exact h0

/-- `q`'s block lies above `p`'s. -/
theorem nk_lt (st0 : FusedS) : (nk st0).toInt < (nk (fs1 st0)).toInt := by
  refine Equiv.Sim.VMainF1.lt_next_key _ 8 (nk st0) ?_
  have := read_malloc0 st0 pId
  unfold read_byte_raw_mem at this
  rw [this]; simp

theorem nk_ne (st0 : FusedS) : nk (fs1 st0) ≠ nk st0 := fun h => by
  have := nk_lt st0; rw [h] at this; omega

theorem nk_ne0 (st : FusedS) : (nk st).toInt ≠ 0 := Int.ne_of_gt (Equiv.Sim.VMainF1.next_key_pos _ _)

theorem heap_mallocSt (st : FusedS) (x : raw_id) (r : Z) :
    Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV (mallocSt st x).1) =
      if nk st = r then some ((Equiv.Bridge.allocPtrs (np st) (nk st) bytes16.length).reverse ++
        (Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV st.1)).getD [])
      else Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV st.1) := by
  show Vellvm.Utils.IntMaps.lookup r (Memory_stack_heap (state_memory_stack
    (Equiv.Bridge.VState.allocHeap _ (np st) (nk st) bytes16))) = _
  rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2]
  by_cases h : nk st = r
  · rw [if_pos ⟨h, bytes16_pos⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

theorem hlQ (st0 : FusedS) :
    Vellvm.Utils.IntMaps.lookup (nk (fs1 st0)) (Equiv.Ops.heapV (fs2 st0).1) = some (blkQ st0) := by
  rw [heap_mallocSt, if_pos rfl]

theorem hlP (st0 : FusedS) :
    Vellvm.Utils.IntMaps.lookup (nk st0) (Equiv.Ops.heapV (fs3 st0).1) = some (blk1 st0) := by
  show Vellvm.Utils.IntMaps.lookup (nk st0)
    (Vellvm.Utils.IntMaps.delete (nk (fs1 st0)) (Equiv.Ops.heapV (fs2 st0).1)) = _
  rw [Equiv.Ops.lookup_delete, if_neg (nk_ne st0), heap_mallocSt, if_neg (nk_ne st0), heap_mallocSt, if_pos rfl]

theorem hp2 (st0 : FusedS) :
    Maps.lookup pId (locals (fs2 st0)) = some (ptrv (nk st0) (np st0)) := by
  rw [lookup_mallocSt_ne _ qId_ne_pId]; exact RMLaw.lookup_add_eq _ _ _
theorem hq2 (st0 : FusedS) :
    Maps.lookup qId (locals (fs2 st0)) = some (ptrv (nk (fs1 st0)) (np (fs1 st0))) :=
  RMLaw.lookup_add_eq _ _ _

theorem hp3 (st0 : FusedS) :
    Maps.lookup pId (locals (fs3 st0)) = some (ptrv (nk st0) (np st0)) :=
  (congrArg (Maps.lookup pId) (locals_pair _ (fs2 st0))).trans (hp2 st0)

/-- At `free(%q)`, `q` is a live heap start of its own allocation. -/
theorem live_q (st0 : FusedS) : GlueF4.LiveHeapStart (fs2 st0).1 (nk (fs1 st0)) (np (fs1 st0)) :=
  ⟨(by rw [show Memory_stack_heap (state_memory_stack (fs2 st0).1) = Equiv.Ops.heapV (fs2 st0).1 from rfl,
      hlQ]; rfl), _, read_malloc0 (fs1 st0) qId⟩

/-- At `free(%p)`, after `free(%q)`, `p` is a live heap start of its own allocation: `q`'s block
(above `p`'s, `nk_lt`) does not hold `p`'s address, and the entry heap had no root at `q`'s address. -/
theorem read_freeHeap (s : Equiv.Bridge.VState) (addr : Z) (blk : List Equiv.Bridge.VPtr) (a : Z) :
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack (Equiv.Ops.VState.freeHeap s addr blk))) a =
      if ∃ p ∈ blk, p.1 = a then none else read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a :=
  Equiv.Ops.read_free_block_memory _ _ _

theorem live_p (st0 : FusedS) (he : ∀ r, Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV st0.1) = none) :
    GlueF4.LiveHeapStart (fs3 st0).1 (nk st0) (np st0) := by
  refine ⟨?_, bytes16[0]'bytes16_pos, ?_⟩
  · rw [show Memory_stack_heap (state_memory_stack (fs3 st0).1) = Equiv.Ops.heapV (fs3 st0).1 from rfl, hlP]; rfl
  have hlt := nk_lt st0
  have e1 := read_freeHeap (fs2 st0).1 (nk (fs1 st0)) (blkQ st0) (nk st0)
  rw [e1, if_neg]
  · have e2 : Memory_stack_memory (state_memory_stack (fs2 st0).1) =
        Memory_stack_memory (state_memory_stack
          (Equiv.Bridge.VState.allocHeap { (fs1 st0).1 with state_provenance := np (fs1 st0) } (np (fs1 st0))
            (nk (fs1 st0)) bytes16)) := rfl
    rw [e2, Equiv.Bridge.read_allocHeap_out]
    · exact read_malloc0 st0 pId
    · intro j _ h
      have := congrArg Z.toInt h
      rw [Z.toInt_ofInt] at this
      omega
  · rintro ⟨p, hp, hp1⟩
    have hq0 : Vellvm.Utils.IntMaps.lookup (nk (fs1 st0)) (Equiv.Ops.heapV (fs1 st0).1) = none := by
      rw [heap_mallocSt, if_neg (fun h => nk_ne st0 h.symm), he]
    have hp' : p ∈ (Equiv.Bridge.allocPtrs (np (fs1 st0)) (nk (fs1 st0)) bytes16.length).reverse ++
        (Vellvm.Utils.IntMaps.lookup (nk (fs1 st0)) (Equiv.Ops.heapV (fs1 st0).1)).getD [] := hp
    rw [hq0] at hp'
    simp only [Option.getD_none, List.append_nil, List.mem_reverse] at hp'
    obtain ⟨i, -, rfl⟩ := Equiv.Bridge.mem_allocPtrs.1 hp'
    have := congrArg Z.toInt hp1
    simp only [Z.toInt_ofInt] at this
    omega

/-! ## The reachable positions -/

/-- The reachable positions of `free_start.ll`'s run from an entry with frame `fr0` and state `st0`:
the code is `fr0`'s with its first `k` instructions run, in state `fsSt st0 k`. -/
def FPos (fr0 : VFrm) (st0 : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧ ∃ k ≤ 4, x.top.code = fr0.code.drop k ∧ x.top.va = fr0.va ∧
    x.top.term = fr0.term ∧ x.st = fsSt st0 k

theorem fpos_step {F : FTab} {fr0 : VFrm} {st0 : FusedS} {m1 m2 m3 m4 : List (metadata dtyp)}
    (hc0 : fr0.code = [mallocI pId m1, mallocI qId m2, freeIL qId 0 m3, freeIL pId 1 m4])
    (hm1 : metadata_range m1 = none) (hm2 : metadata_range m2 = none)
    (hm3 : metadata_range m3 = none) (hm4 : metadata_range m4 = none)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : FPos fr0 st0 x) (h : GlueF4.VStep4 (lower fsP) F x y) : FPos fr0 st0 y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hk, k, hk4, hc, hva, ht, hs⟩ := hx
  simp only at hk hc hva ht hs
  subst hk hs
  rw [hc0] at hc
  -- the head is an intrinsic call for `k < 4`
  have lib : ∀ (i : VInstrT) (c : code dtyp) (n : string), fr.code = i :: c → GlueF4.libIntr? i = some n →
      ∃ s' log', RunsTo F (denote_instr i fr.va) (fsSt st0 k) () s' ∧
        y = ⟨{ fr with code := c }, [], s', log'⟩ := by
    intro i c n hci hn
    rcases h with hv | ⟨hl, -⟩
    · exact absurd hv (GlueF4.VStep4.not_vstep_intr hci hn)
    · cases hl with
      | intr _ _ _ _ _ s' _ log' _ hc' _ hr _ =>
        rw [hci] at hc'; cases hc'; exact ⟨s', log', hr, rfl⟩
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
        rw [hci] at hc'; cases hc'; rw [hn] at hn'; cases hn'
  have fin : ∀ k' ≤ 4, ∀ (c : code dtyp) (s' : FusedS) (log' : N → Option LogE),
      c = [mallocI pId m1, mallocI qId m2, freeIL qId 0 m3, freeIL pId 1 m4].drop k' →
      s' = fsSt st0 k' → FPos fr0 st0 ⟨{ fr with code := c }, [], s', log'⟩ :=
    fun k' hk' c s' log' e1 e2 => ⟨rfl, k', hk', by rw [hc0]; exact e1, hva, ht, e2⟩
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · obtain ⟨s', log', hr, rfl⟩ := lib _ _ _ hc (libIntr_malloc _ _)
    have := (RunHypF3Reach.RunsTo.det hr (malloc_step F pId m1 hm1 fr.va st0)).2
    exact fin 1 (by omega) _ _ _ rfl this
  · obtain ⟨s', log', hr, rfl⟩ := lib _ _ _ hc (libIntr_malloc _ _)
    have := (RunHypF3Reach.RunsTo.det hr (malloc_step F qId m2 hm2 fr.va (fs1 st0))).2
    exact fin 2 (by omega) _ _ _ rfl this
  · obtain ⟨s', log', hr, rfl⟩ := lib _ _ _ hc (libIntr_free _ _ _)
    have := (RunHypF3Reach.RunsTo.det hr (free_stepL F qId 0 m3 hm3 fr.va (fs2 st0) _ _ (hq2 st0)
      (nk_ne0 _) _ (hlQ st0))).2
    exact fin 3 (by omega) _ _ _ rfl this
  · obtain ⟨s', log', hr, rfl⟩ := lib _ _ _ hc (libIntr_free _ _ _)
    have := (RunHypF3Reach.RunsTo.det hr (free_stepL F pId 1 m4 hm4 fr.va (fs3 st0) _ _ (hp3 st0)
      (nk_ne0 _) _ (hlP st0))).2
    exact fin 4 (by omega) _ _ _ rfl this
  · simp only [List.drop] at hc
    rcases h with ⟨hv, -⟩ | ⟨hl, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans ht0))
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem fpos_steps {F : FTab} {fr0 : VFrm} {st0 : FusedS} {m1 m2 m3 m4 : List (metadata dtyp)}
    (hc0 : fr0.code = [mallocI pId m1, mallocI qId m2, freeIL qId 0 m3, freeIL pId 1 m4])
    (hm1 : metadata_range m1 = none) (hm2 : metadata_range m2 = none)
    (hm3 : metadata_range m3 = none) (hm4 : metadata_range m4 = none)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : FPos fr0 st0 x) (h : GlueF4.VSteps4 (lower fsP) F x y) : FPos fr0 st0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (fpos_step hc0 hm1 hm2 hm3 hm4 ht0 hx h1)

/-- `BadFree` fails at a `free(%x)` head whose local `x` is a live heap start of its own
allocation. -/
theorem not_badFree_live {F : FTab} {x : VPos} {y : raw_id} {n : int_ast} {m : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = freeIL y n m :: c) {a : Z} {aid : N}
    (hy : Maps.lookup y (locals x.st) = some (ptrv a aid)) (hl : GlueF4.LiveHeapStart x.st.1 a aid) :
    ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hh, hev, ⟨a', rfl, rfl⟩, -, hn⟩
  have hF : GlueF4.isFreeExp freeE = true := by decide +kernel
  simp only [GlueF4.headFree, hc, hF, ite_true, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have hev' : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st (ptrv a aid) := by
    intro _ _ r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal, hy])
  have e := RunHypF3Reach.EvalTo.det hev hev'
  cases e
  exact hn ⟨aid, rfl, hl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (rule 6) of `FreeOk`, unconditional: Vellvm's run of `free_start.ll` frees `q` and
then `p`, each the start of its own live heap block. From any `Reach4` position, the reachable
positions are `@main`'s entry with `k ≤ 4` of its instructions run (`fpos_steps`: `malloc`/`free`
heads only take `LibCallStep`s, which `RunsTo.det` fixes, and the end is a `ret`); the two `free`
heads are live heap starts (`live_q`, and `live_p` from the entry heap's emptiness,
`heap_none_of_pin`). -/
theorem freeOk_fs : GlueF4.FreeOk fsP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, he, hs, hp, -, -⟩ := hR
  rw [lower_fs] at he
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, hal, hst, rfl⟩ := he
  rw [fs_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [fs_facts.1] at hfind
  cases hfind
  have hH : ∀ r, Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV (callStV s0 σ2 bs).1) = none := by
    intro r
    show Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV σ2) = none
    rw [heap_keep_va s0 _ _ (dt_nv _) hal hst]
    exact heap_none_of_pin hp.pin r
  obtain ⟨m1, m2, m3, m4, hcode, hm1, hm2, hm3, hm4⟩ := fs_code
  obtain ⟨iid, dt, op, md, hterm⟩ := fs_term
  have hpos := fpos_steps (fr0 := entryFrm fsDf fsB0 (some va)) (st0 := callStV s0 σ2 bs) hcode
    hm1 hm2 hm3 hm4 hterm ⟨rfl, 0, by omega, rfl, rfl, rfl, rfl⟩ hs
  obtain ⟨-, k, hk4, hc, -, -, hst'⟩ := hpos
  simp only [entryFrm] at hc
  rw [hcode] at hc
  obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · obtain ⟨t, e, v, addr, hh, -⟩ := hB
    rw [headFree_malloc hc] at hh; cases hh
  · obtain ⟨t, e, v, addr, hh, -⟩ := hB
    rw [headFree_malloc hc] at hh; cases hh
  · simp only [fsSt] at hst'
    exact not_badFree_live hc (by rw [hst']; exact hq2 _) (by rw [hst']; exact live_q _) hB
  · simp only [fsSt] at hst'
    exact not_badFree_live hc (by rw [hst']; exact hp3 _) (by rw [hst']; exact live_p _ hH) hB
  · obtain ⟨t, e, v, addr, hh, -⟩ := hB
    simp only [List.drop] at hc
    simp only [GlueF4.headFree, hc] at hh; cases hh

end Equiv.Whole.FreeF4Examples
