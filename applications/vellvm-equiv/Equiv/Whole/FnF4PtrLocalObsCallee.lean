import Equiv.Whole.FnF4PtrLocalSiteExamples
import Equiv.Whole.RunHypF3frExamples
import Equiv.Whole.RunHypF3Callee
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Whole.RunHypF3Reach (i32 al4 pId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# `fn_call_ptr_local.ll`: Vellvm's call of `@wr9`

`@wr9(ptr %p)` (`localV.m_definitions[0]`) stores `i32 9` through `%p`, loads it back and returns
it. `wr9_callSpec`: called (through `mcfg_ctx F`, with `fv` naming `wr9Df`) on a pointer
`(addr, some [aid])` into four bytes owned by `aid` with `4 ∣ addr`, it returns `i32 9`
(`CallSpec`). `wr9_callSpec_mem` additionally exposes the callee's final memory: the caller's
memory with the four bytes of `i32 9` written at `addr` (`setRange … aid addr bs9`).
-/

namespace Equiv.Whole.FnF4PtrLocalObsCallee


def wr9Df : definition dtyp (cfg dtyp) := localV.m_definitions[0]'(by rw [Equiv.Whole.FnF4PtrLocalSiteExamples.defs_length]; decide)
def wr9B0 : block dtyp := (blks (df_instrs wr9Df))[0]!
theorem wr9Df_mem : wr9Df ∈ localV.m_definitions := List.getElem_mem _
theorem wr9Df_name' : dc_name (df_prototype wr9Df) = Name (string% "wr9") := rfl
theorem wr9Df_name : dc_name (df_prototype wr9Df) = Name (string.ofString "wr9") := by
  rw [wr9Df_name']; simp only [Equiv.Sim.vstr]
theorem wr9_args : df_args wr9Df = [pId] := rfl
theorem wr9_proto : dc_annotations (df_prototype wr9Df) = [] ∧ dc_param_attrs (df_prototype wr9Df) = ([], [[]]) ∧
    dc_attrs (df_prototype wr9Df) = [] := ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem wr9_facts : init (df_instrs wr9Df) = Anon 0 ∧
    RM.find (Anon 0) (ocfg_map (blks (df_instrs wr9Df))) = some wr9B0 ∧ blk_phis wr9B0 = [] ∧
    ∃ mdS mdL md', Equiv.Corr.loadMdNone mdL = true ∧
    blk_code wr9B0 = [((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS),
      ((IId (Name (string% "x")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdL)] ∧
    blk_term wr9B0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local (Name (string% "x"))))), md') :=
  ⟨rfl, rfl, rfl, _, _, _, rfl, rfl, rfl⟩

open Equiv.Whole.FnF4PtrExamples (vI)

/-- The 4 bytes of Vellvm's `i32 9`. -/
def bs9 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  (List.range 4).map fun j => Equiv.Ops.baseGen (DVALUE_I 32 (Integers.repr 32 9)) (N.ofNat j)

theorem ss4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel

theorem ser9 : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes i32 (vI 9) none = raise_ret bs9 := by
  rw [Equiv.Ops.base_to_bytes, ss4]; rfl

open Vellvm.Semantics.MemoryBytes in
theorem dec9 : memory_bytes_to_dvalue bs9 i32 = raise_ret (vI 9) := by
  have h1 : ((Npos 32).modulo 8).eqb 0 = true := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight (Npos 32)).div 8 = 4 := by decide +kernel
  rw [Equiv.Sim.memory_bytes_to_dvalue_base_eq]
  simp [h1, h2, memory_bytes_to_dvalue_base, absorb_pois,
    Vellvm.Semantics.EOU.catch_pois, Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base,
    memory_bytes_to_int, bs9]
  with_unfolding_all rfl

/-- The memory after `store i32 9` through `(addr, aid)`. -/
def mem9 (σ : state) (addr : Z) (aid : N) : state :=
  Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid addr.toInt bs9)

theorem store9 (σ : state) (addr : Z) (aid : N)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (vI 9))) σ =
      Ret (mem9 σ addr aid, ()) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  have e : Equiv.Ops.runMemE (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (vI 9))) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bs9) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, ser9]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ addr aid bs9 (by intro i hi; exact hown i (by simpa [bs9] using hi))]
  rfl

theorem load9 (σ : state) (addr : Z) (aid : N) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Load i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))))
      (mem9 σ addr aid) = Ret (mem9 σ addr aid, vI 9) := by
  have hrd : ∀ i : Nat, (hi : i < 4) → read_byte_raw_mem (Equiv.Ops.memV (mem9 σ addr aid)) (Z.ofInt (addr.toInt + i)) =
      some (bs9[i]'(by simp [bs9]; exact hi), some aid) := by
    intro i hi
    show read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid addr.toInt bs9) _ = _
    rw [Equiv.Ops.find_setRange, dite_eq_left_of_eq_true (eq_true (by rw [Z.toInt_ofInt]; simp [bs9]; omega))]
    congr 3
    rw [Z.toInt_ofInt]; omega
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (mem9 σ addr aid)) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi; rw [ss4] at hi; exact ⟨_, hrd i hi⟩
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes (mem9 σ addr aid) addr aid _ hown
  have hvbs : vbs = bs9 := by
    apply List.ext_getElem
    · rw [hl, ss4]; rfl
    · intro i h1 h2
      have h := hv i (by rw [← hl]; exact h1)
      rw [hrd i (by rw [hl, ss4] at h1; exact h1)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  show EOU_to_itree (Equiv.Ops.runMemE (handle_memoryM (Load i32 (Equiv.Ops.vptr (addr, some [aid])))) (mem9 σ addr aid)) = _
  rw [Equiv.Ops.load_run, hr, hvbs]
  show EOU_to_itree ((fun v => (mem9 σ addr aid, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bs9 i32) = _
  rw [dec9]; rfl

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev pv (addr : Z) (aid : N) : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
abbrev xId : raw_id := Name (string% "x")

/-- `@wr9`'s entry state. -/
def wS (s : FusedS) (addr : Z) (aid : N) : FusedS := callSt s wr9Df [(ptrT, pv addr aid)]
/-- After the `store`. -/
def wS1 (s : FusedS) (addr : Z) (aid : N) : FusedS := (mem9 (wS s addr aid).1 addr aid, (wS s addr aid).2)
/-- After the `load`. -/
def wS2 (s : FusedS) (addr : Z) (aid : N) : FusedS :=
  withLocals (mem9 (wS s addr aid).1 addr aid, (wS1 s addr aid).2) (Maps.add xId (vI 9) (locals (wS1 s addr aid)))

theorem wS_memV (s : FusedS) (addr : Z) (aid : N) : Equiv.Ops.memV (wS s addr aid).1 = Equiv.Ops.memV s.1 := rfl

theorem lit9 (l : Vellvm.Semantics.Handlers.local_env) :
    atomVal l (some i32) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9))) = some (vI 9) := rfl
theorem store9' (s : FusedS) (addr : Z) (aid : N)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (vI 9))) (wS s addr aid).1 =
      Ret ((wS1 s addr aid).1, ()) := store9 _ addr aid hown
theorem wr9_store (F : FTab) (s : FusedS) (addr : Z) (aid : N) (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid))
    (mdS : List (metadata dtyp)) (va : Option _) : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D9)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS) va)
      (wS s addr aid) () (wS1 s addr aid) :=
    Equiv.Whole.RunHypF3Reach.store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local pId)) [al4] mdS va
      (wS s addr aid) (vI 9) (addr, some [aid]) ((wS1 s addr aid).1) (lit9 _)
      (Equiv.Whole.RunHypF3Callee.callSt_lookup_p wr9_args s ptrT (pv addr aid))
      (Equiv.Whole.RunHypF3Reach.hal4 addr aid hdvd) (store9' s addr aid hown)
theorem load9' (s : FusedS) (addr : Z) (aid : N) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Load i32 (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))))
      (wS1 s addr aid).1 = Ret ((wS1 s addr aid).1, vI 9) := load9 _ addr aid
theorem wr9_load (F : FTab) (s : FusedS) (addr : Z) (aid : N) (hdvd : (4:Int) ∣ addr.toInt)
    (mdL : List (metadata dtyp)) (hmdL : Equiv.Corr.loadMdNone mdL = true) (va : Option _) :
    RunsTo F (denote_instr ((IId xId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdL) va)
      (wS1 s addr aid) () (wS2 s addr aid) :=
  Equiv.Whole.RunHypF3frExamples.load_step F xId i32 ptrT (EXP_Ident (ID_Local pId)) [al4] mdL va
    (wS1 s addr aid) (pv addr aid) (vI 9) ((wS1 s addr aid).1) hmdL
    (Equiv.Whole.RunHypF3Callee.callSt_lookup_p wr9_args s ptrT (pv addr aid))
    (Equiv.Whole.RunHypF3Reach.hal4 addr aid hdvd _) (load9' s addr aid)

theorem wr9_body (F : FTab) (s : FusedS) (addr : Z) (aid : N) (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid))
    {T : Type} (K : exc ⊕ dvalue → CFGtop T) :
    TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs wr9Df)))
        (df_instrs wr9Df) (some (callVa s)))) K) (wS s addr aid)) (VRun (mcfg_ctx F) (K (.inr (vI 9))) (wS2 s addr aid)) := by
  obtain ⟨hinit, hfind, hph, mdS, mdL, md', hmdL, hcode, hterm⟩ := wr9_facts
  have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs wr9Df))) (df_instrs wr9Df)
    (some (callVa s)) (wS s addr aid) (wS2 s addr aid) (vI 9) ?_ Ret
  · simpa [excRunner, VRunner, bind_ret_r] using h
  intro K'
  rw [hinit]
  refine Run_ocfg_ret _ _ _ _ _ wr9B0 hfind _ _ _ ?_ K'
  intro k
  rw [denote_block_eq, bind_bind]
  refine (VRun_phis _ _ _ _ _ [] (by rw [hph]; rfl)).trans ?_
  rw [show withLocals (wS s addr aid) (addAll (locals (wS s addr aid)) []) = wS s addr aid from rfl]
  rw [hcode, denote_code_cons, bind_bind, bind_bind]
  refine (wr9_store F s addr aid hdvd hown mdS _ (excRunner (VRunner (mcfg_ctx F) T) K) rfl _).trans ?_
  rw [denote_code_cons, bind_bind]
  refine (wr9_load F s addr aid hdvd mdL hmdL _ (excRunner (VRunner (mcfg_ctx F) T) K) rfl _).trans ?_
  rw [denote_code_nil, bind_ret_l, hterm]
  exact VRun_term_ret _ _ _ _ _ k _ _ (by simp only [atomVal, wS2, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)

theorem wr9_callSpec_mem (F : FTab) (fv : dvalue)
    (hf : lookup_defn fv F = some (denote_function wr9Df))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (s : FusedS) (addr : Z) (aid : N) (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)) :
    ∃ s2 f, CallSpec (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv
        [(DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
      s (.inr (vI 9)) (retSt s s2 f) ∧
      Equiv.Ops.memV s2.1 = Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid addr.toInt bs9 := by
  obtain ⟨han, hpa, hat⟩ := wr9_proto
  refine ⟨wS2 s addr aid, [], ?_, rfl⟩
  exact VRun_call F i32 CC_Ccc fv _ wr9Df s (wS2 s addr aid) _ _ hf hchk (by rw [han]; rfl) (by rw [hpa])
    (by rw [hpa]; rfl) (by rw [hat]; rfl) rfl
    (fun K => wr9_body F s addr aid hdvd hown K) rfl rfl

theorem wr9_callSpec (F : FTab) (fv : dvalue)
    (hf : lookup_defn fv F = some (denote_function wr9Df))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (s : FusedS) (addr : Z) (aid : N) (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid)) :
    ∃ s2 f, CallSpec (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv
        [(DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
      s (.inr (Equiv.Whole.FnF4PtrExamples.vI 9)) (retSt s s2 f) := by
  obtain ⟨s2, f, h, -⟩ := wr9_callSpec_mem F fv hf hchk s addr aid hdvd hown
  exact ⟨s2, f, h⟩

end Equiv.Whole.FnF4PtrLocalObsCallee
