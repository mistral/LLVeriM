import Equiv.Ops.MemInvInitF4Examples

/-!
# More rule-6 instances of `MemInvInitF4` (argc form, aggregate globals, program mutations)

Programs (Vellvm dumps `*.ll.v.ast` made with the OCaml `vellvm -print-ast`, as for `entry_f4.ll`):

1. **argc instance.** `argc_f4.ll`: `@g = global i32 7`, `define i32 @main(i32 %argc, ptr %argv)`
   returning `g + argc`. `qA`/`mA` are Vellvm's and LLVM2Lean's modules. Every premise of
   `memInv_init_F4_argc` is discharged: `modF4_A`, `hba_A`, and for **every** `VPre qA s0`
   (`genv_A` runs `build_global_environment qA` concretely; Vellvm is deterministic) `@g` sits at
   address 32 (`addrGA_val`), whence `globalsLow_A`. `memInv_init_F4_A` is the instance for every
   oracle and every successful `mainSetupL` run with `argc = 1`; `mainSetup_A_o0` shows such a run
   exists at the zero oracle (kernel evaluation), so `memInv_init_F4_A_o0` holds on an actual run.
2. **main0 instance with an aggregate global.** `two_globals_f4.ll`:
   `@a = global [2 x i32] [i32 1, i32 2]`, `@b = global i8 5`, `i32 @main()`. Aggregate
   initialisers are inside `ModF4` (`atomD2` admits `EXP_Array`/`EXP_Struct` of atoms, `byteTy`
   admits arrays/structs of byte-width integers): `modF4_T`. `genv_T` runs the global environment
   (`@a` at 32, `@b` at 40: `addrA_val`, `addrB_val`), `globalsLow_T`, `vpre_T`,
   `initModule_T_o0`, and `memInv_init_F4_T_o0` gives the conclusion on the zero-oracle run.
3. **Program-level mutations (premise `ModF4` is needed and checked).**
   * `mTswap`: `mT` with its two globals permuted; `Forall2 GlobalRel` fails, so
     `¬ ModF4 qT mTswap` (`not_modF4_swap`).
   * `global_ptr_init.ll`: `@p = global ptr @a`. The globals correspond (`globals_ptr_ok`), but the
     pointer-typed global fails `ModF4.ok` (`byteTy ptr = false`): `not_ok_ptr`, `not_modF4_ptr`.

`#print axioms memInv_init_F4_A_o0` / `memInv_init_F4_T_o0` / `not_modF4_swap` / `not_modF4_ptr`:
propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4Examples2

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Item 1: the argc form -/

def qA : Equiv.Corr.VProg := vellvm_prog% "fixtures/vtests/argc_f4.ll.v.ast"
def mA : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/argc_f4.ll"
def qT : Equiv.Corr.VProg := vellvm_prog% "fixtures/vtests/two_globals_f4.ll.v.ast"
def mT : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/two_globals_f4.ll"

theorem qA_globals : qA.m_globals = [gG] := by unfold qA; with_unfolding_all rfl
theorem hba_A : mcfg_block_addresses qA = [] := by decide +kernel
theorem hba_T : mcfg_block_addresses qT = [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_A : ModF4 qA mA where
  globals := Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by decide +kernel
  nodup := by decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_T : ModF4 qT mT where
  globals := Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by decide +kernel
  nodup := by decide +kernel
  noKernel := by decide +kernel


/-- An actual `mainSetupL` run of the argc program exists at the zero oracle `o0`: it returns
`main`'s function pointer applied to `argc = 1` and an `argv` pointer `pl`. -/
theorem mainSetup_A_o0 : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, _) => decide (v = 1) && decide (fa = {})
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, heq⟩
  · cases h

/-! Vellvm side, argc program -/
def dA : declaration dtyp := (qA.m_definitions[0]!).df_prototype
theorem eD_A : qA.m_declarations ++ qA.m_definitions.map df_prototype = [dA] := by
  unfold dA qA; with_unfolding_all rfl
theorem dA_name : dc_name dA = xMain := by unfold dA qA; with_unfolding_all rfl

def envA (s1 : FusedS) : FusedS := allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gG.g_ident gG.g_typ

set_option maxRecDepth 100000 in
theorem genv_A (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3, TopRet (build_global_environment qA) s1 s3 () ∧ s3.2 = (envA s1).2 := by
  have h2 := h.allocBind xMain MemInvInitF4Examples.ptrT (by simp)
  have h3 := h2.allocBind gG.g_ident gG.g_typ (by decide +kernel)
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run [gG] _ _ h3 (by simp [globTab]) (by decide)
    (by decide +kernel) (fun _ => (v7, bs7)) (fun g hg => ginit_g g (List.mem_singleton.1 hg))
  refine ⟨s3, ?_, e3⟩
  unfold build_global_environment
  rw [hba_A, eD_A, qA_globals]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xMain MemInvInitF4Examples.ptrT) (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gG]) (allocBind s1 xMain MemInvInitF4Examples.ptrT) (envA s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gG _ h2.1 rfl rfl).1 (TopRet.ret () _)
  have rD : TopRet (allocate_declarations [dA]) s1 (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have := decl_step dA s1 (by rw [dA_name]; decide +kernel)
    rw [dA_name] at this
    exact TopRet.seq this (TopRet.ret () _)
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

def addrGA : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
      xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment
theorem addrGA_val : addrGA.toInt = 32 := by
  unfold addrGA allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem lookup_gA (s1 : FusedS) (h4 : s1.1 = MemInvVOnlyExamples.a4) :
    ∃ aid, Maps.lookup gG.g_ident (envA s1).2.2 = some (vptr (addrGA, some [aid])) := by
  have e : (allocBind s1 xMain MemInvInitF4Examples.ptrT).1 =
      (allocBind (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
        xMain MemInvInitF4Examples.ptrT).1 := by
    rw [allocBind_fst s1, h4]
  refine ⟨Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind s1 xMain MemInvInitF4Examples.ptrT).1.state_provenance, ?_⟩
  show Maps.lookup gG.g_ident (Maps.add gG.g_ident (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind s1 xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment, some [_])) _) = _
  rw [lookup_add_self, e]; rfl

theorem globalsLow_A (s0 : FusedS) (hV : VPre qA s0) : GlobalsLow qA s0.2.2 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, r3, e3⟩ := genv_A s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  intro g hg b aid hl
  rw [qA_globals, List.mem_singleton] at hg; subst hg
  obtain ⟨aid', hl'⟩ := lookup_gA s1 h4
  rw [e3, hl'] at hl
  have hb := congrArg Prod.fst (vptr_inj hl)
  simp only at hb; subst hb
  rw [addrGA_val]
  have : MainEntryF4.SS gG.g_typ = 4 := by decide +kernel
  rw [this]; decide

theorem vpre_A : ∃ s0, VPre qA s0 ∧ GlobalsLow qA s0.2.2 := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨s3, r3, -⟩ := genv_A s1 hA
  exact ⟨s3, ⟨s1, a, h1, r3⟩, globalsLow_A s3 ⟨s1, a, h1, r3⟩⟩

theorem memInv_init_F4_A : ∃ s0, VPre qA s0 ∧ ∀ (o : Orc) (pl : Ptr) (sL : St),
    (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL := by
  obtain ⟨s0, hV, hlow⟩ := vpre_A
  exact ⟨s0, hV, fun o pl sL hrun =>
    memInv_init_F4_argc modF4_A hba_A hV hlow 0 "todo" rfl o pl sL hrun⟩

/-- The argc instance on an actual run: a `VPre` state, the zero-oracle `mainSetupL` run, and the
conclusions of `memInv_init_F4_argc` on it. -/
theorem memInv_init_F4_A_o0 : ∃ s0 pl sL μ0, VPre qA s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL := by
  obtain ⟨s0, hV, h⟩ := memInv_init_F4_A
  obtain ⟨pl, sL, hrun⟩ := mainSetup_A_o0
  obtain ⟨μ0, hμ⟩ := h o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, hμ⟩

/-! ## Item 2: two globals, one with an aggregate initialiser -/
def gA : global dtyp := qT.m_globals[0]!
def gB : global dtyp := qT.m_globals[1]!
theorem qT_globals : qT.m_globals = [gA, gB] := by unfold gA gB qT; with_unfolding_all rfl
theorem gA_typ : gA.g_typ = DTYPE_Array false 2 (DTYPE_Base (DTYPE_I 32)) := by unfold gA qT; with_unfolding_all rfl
theorem gB_typ : gB.g_typ = DTYPE_Base (DTYPE_I 8) := by unfold gB qT; with_unfolding_all rfl
theorem gA_exp : gA.g_exp.isSome = true ∧ (match gA.g_exp with | some (EXP_Array _) => true | _ => false) = true := by
  unfold gA qT; with_unfolding_all decide
def dT : declaration dtyp := (qT.m_definitions[0]!).df_prototype
theorem eD_T : qT.m_declarations ++ qT.m_definitions.map df_prototype = [dT] := by
  unfold dT qT; with_unfolding_all rfl
theorem dT_name : dc_name dT = xMain := by unfold dT qT; with_unfolding_all rfl

def envT (s1 : FusedS) : FusedS :=
  allocBind (allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ) gB.g_ident gB.g_typ

set_option maxRecDepth 100000 in
theorem genv_T (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3, TopRet (build_global_environment qT) s1 s3 () ∧ s3.2 = (envT s1).2 := by
  have h2 := h.allocBind xMain MemInvInitF4Examples.ptrT (by simp)
  have h3 := h2.allocBind gA.g_ident gA.g_typ (by decide +kernel)
  have h4 := h3.allocBind gB.g_ident gB.g_typ (by decide +kernel)
  have hgi := GInitF4.ginit_iniOf modF4_T.globals modF4_T.ok
  rw [qT_globals] at hgi
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run [gA, gB] _ _ h4 (by simp [globTab]) (by decide +kernel)
    (by decide +kernel) GInitF4.iniOf hgi
  refine ⟨s3, ?_, e3⟩
  unfold build_global_environment
  rw [hba_T, eD_T, qT_globals]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xMain MemInvInitF4Examples.ptrT) (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gA, gB]) (allocBind s1 xMain MemInvInitF4Examples.ptrT) (envT s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gA _ h2.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.seq (allocate_global_step gB _ h3.1 (by decide +kernel) (by decide +kernel)).1 (TopRet.ret () _))
  have rD : TopRet (allocate_declarations [dT]) s1 (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have := decl_step dT s1 (by rw [dT_name]; decide +kernel)
    rw [dT_name] at this
    exact TopRet.seq this (TopRet.ret () _)
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

def s4 : FusedS := (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
def addrA : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind s4 xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gA.g_typ).preferred_alignment
def addrB : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind s4 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gB.g_typ).preferred_alignment
theorem addrA_val : addrA.toInt = 32 := by
  unfold addrA allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrB_val : addrB.toInt = 40 := by
  unfold addrB allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem envT_fst (s1 : FusedS) (h4 : s1.1 = MemInvVOnlyExamples.a4) :
    (allocBind s1 xMain MemInvInitF4Examples.ptrT).1 = (allocBind s4 xMain MemInvInitF4Examples.ptrT).1 := by
  rw [allocBind_fst s1, h4]; rfl

theorem lookup_gAT (s1 : FusedS) (h4 : s1.1 = MemInvVOnlyExamples.a4) :
    ∃ aid, Maps.lookup gA.g_ident (envT s1).2.2 = some (vptr (addrA, some [aid])) := by
  refine ⟨Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind s1 xMain MemInvInitF4Examples.ptrT).1.state_provenance, ?_⟩
  show Maps.lookup gA.g_ident (Maps.add gB.g_ident _ (Maps.add gA.g_ident (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind s1 xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gA.g_typ).preferred_alignment, some [_])) _)) = _
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide +kernel), lookup_add_self, envT_fst s1 h4]; rfl

theorem lookup_gBT (s1 : FusedS) (h4 : s1.1 = MemInvVOnlyExamples.a4) :
    ∃ aid, Maps.lookup gB.g_ident (envT s1).2.2 = some (vptr (addrB, some [aid])) := by
  have e : (allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ).1 =
      (allocBind (allocBind s4 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ).1 := by
    rw [allocBind_fst (allocBind s1 _ _), envT_fst s1 h4]; rfl
  refine ⟨Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ).1.state_provenance, ?_⟩
  show Maps.lookup gB.g_ident (Maps.add gB.g_ident (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gB.g_typ).preferred_alignment, some [_])) _) = _
  rw [lookup_add_self, e]; rfl

theorem globalsLow_T (s0 : FusedS) (hV : VPre qT s0) : GlobalsLow qT s0.2.2 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, r3, e3⟩ := genv_T s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  intro g hg b aid hl
  rw [qT_globals] at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · obtain ⟨aid', hl'⟩ := lookup_gAT s1 h4
    rw [e3, hl'] at hl
    have hb := congrArg Prod.fst (vptr_inj hl)
    simp only at hb; subst hb
    rw [addrA_val]
    have : MainEntryF4.SS gA.g_typ = 8 := by decide +kernel
    rw [this]; decide
  · obtain ⟨aid', hl'⟩ := lookup_gBT s1 h4
    rw [e3, hl'] at hl
    have hb := congrArg Prod.fst (vptr_inj hl)
    simp only at hb; subst hb
    rw [addrB_val]
    have : MainEntryF4.SS gB.g_typ = 1 := by decide +kernel
    rw [this]; decide

theorem vpre_T : ∃ s0, VPre qT s0 ∧ GlobalsLow qT s0.2.2 := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨s3, r3, -⟩ := genv_T s1 hA
  exact ⟨s3, ⟨s1, a, h1, r3⟩, globalsLow_T s3 ⟨s1, a, h1, r3⟩⟩

theorem initModule_T_o0 : ∃ sL,
    (letI : Who := Who.main; (IR.initModule mT : M Unit)).run o0 St.init = .ret [] (.ok (), sL) := by
  have h : (match (letI : Who := Who.main; (IR.initModule mT : M Unit)).run o0 St.init with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i heq; exact ⟨_, heq⟩
  · cases h

theorem memInv_init_F4_T_o0 : ∃ s0 sL μ0, VPre qT s0 ∧
    (letI : Who := Who.main; (IR.initModule mT : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qT s0.2.2 sL := by
  obtain ⟨s0, hV, hlow⟩ := vpre_T
  obtain ⟨sL, hrun⟩ := initModule_T_o0
  obtain ⟨μ0, h⟩ := memInv_init_F4_main0 modF4_T hba_T hV hlow o0 sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, h⟩

/-! ## Item 3: program-level mutations -/
def mTswap : LLVM2Lean.IR.Module := { mT with globals := #[mT.globals[1]!, mT.globals[0]!] }
theorem mTswap_names : mTswap.globals.toList.map (·.name) = ["b", "a"] := by decide +kernel
theorem not_modF4_swap : ¬ ModF4 qT mTswap := by
  intro h
  have hg := h.globals
  rw [qT_globals] at hg
  have e : mTswap.globals.toList = [mT.globals[1]!, mT.globals[0]!] := rfl
  rw [e] at hg
  cases hg with
  | cons hr _ => exact absurd hr.1 (by decide +kernel)

def qPtr : Equiv.Corr.VProg := vellvm_prog% "fixtures/vtests/global_ptr_init.ll.v.ast"
def mPtr : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/global_ptr_init.ll"
theorem globals_ptr_ok : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel mPtr) qPtr.m_globals mPtr.globals.toList :=
  Equiv.Corr.globals?_sound (by decide +kernel)
theorem not_ok_ptr : ¬ ∀ g ∈ qPtr.m_globals, ((∀ e, g.g_exp = some e → Equiv.Corr.atomD2 e = true) ∧
    Equiv.Ops.LayoutMemTy.byteTy g.g_typ = true) ∨
    ((∀ e, g.g_exp = some e → Equiv.Corr.atomD5 (qPtr.m_globals.map (·.g_ident)) e = true) ∧
    Equiv.Corr.memTyD5 g.g_typ = true) := by decide +kernel
theorem not_modF4_ptr : ¬ ModF4 qPtr mPtr := fun h => not_ok_ptr h.ok

/-! Both programs are in the F4 fragment and outside F3fr. -/
def pA : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/argc_f4.ll.v.ast"
def pT : Equiv.Fragment.Prog := vellvm_ast% "fixtures/vtests/two_globals_f4.ll.v.ast"
theorem inF4_A : Equiv.Fragment.InF4 pA := by decide +kernel
theorem inF4_T : Equiv.Fragment.InF4 pT := by decide +kernel
theorem not3_A : ¬ Equiv.Fragment.InF3fr pA := by decide +kernel
theorem not3_T : ¬ Equiv.Fragment.InF3fr pT := by decide +kernel

end Equiv.Ops.MemInvInitF4Examples2
