import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MemInvInitF4Free
import Equiv.Ops.MainEntryF4Examples
import Equiv.Corr.Sound
import Equiv.Corr.Literal

/-!
# `memInv_init` for F4 on a program (rule-6 instances of `MemInvInitF4`)

Three items, on `entry_f4.ll` (`@g = global i32 7`, the
declarations `putchar` and `llvm.memset.p0.i64`, `i32 @main()`):

1. **Instance.** `mP` is LLVM2Lean's module of the file (`ll_file%`), `qP` Vellvm's converted
   `mcfg` (`conv_P`, `MainEntryF4Examples`). Every premise of `memInv_init_F4_main0` is
   discharged: `modF4_P` (`ModF4 qP mP`: the globals by `Corr.globals?_sound` and kernel
   evaluation of the checker, `ok`/`nodup`/`noKernel` by `decide +kernel`), `hba_P`, and
   `vpre_P`, a state `s0` with `VPre qP s0`. `genv_run` runs `build_global_environment qP`
   concretely from any `AInv []` state: `putchar` and `main` get pointer blocks, the intrinsic is
   skipped, `@g` gets its block (`envAfter`). Since Vellvm's run is deterministic (`TopRet_det`),
   **every** `VPre` state has `@g` at address `addrG = 40` (`addrG_val`, kernel evaluation of
   `next_key_with_alignment` via `nextKey_eq`), whence `globalsLow_P`: `40 + 2·4 < 2^63`.
   `memInv_init_F4_P` is the instance for every oracle and every successful `initModule` run;
   `initModule_P_o0` shows such a run exists (zero oracle, kernel evaluation), so
   `memInv_init_F4_P_o0` gives the conclusion on an actual run.
2. **Control (`GlobalsLow` is not vacuous).** `qBig` has one global of type `[2^62 x i8]`
   (store size `2^62`, `SS_big`); at any address `a ≥ 0` the bound `a + 2·2^62 < 2^63` fails
   (`not_globalsLow_big`), e.g. at address 8 (`not_globalsLow_big0`).
3. **Mutation (a wrong pairing is rejected).** After any successful `initModule mP` run,
   LLVM2Lean's pointer of `@g` is block 1 at offset 0 (`glob0_blk1`, from `GChain.blocks`:
   global `j` gets block `j + 1` of the empty memory, which has one block). So `GlobalsRel`
   pairs `@g`'s Vellvm pointer with block 1 (`globalsRel_P_blk1`), and a pairing claiming block 2
   is refuted (`globalsRel_P_not_blk2`).

`#print axioms memInv_init_F4_P_o0`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4Examples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

def mP : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/entry_f4.ll"

def qP : mcfg dtyp := convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS P))


theorem qP_globals : qP.m_globals = [gG] := by unfold qP; rw [conv_P]; rfl

theorem hba_P : mcfg_block_addresses qP = [] := by
  unfold qP; rw [conv_P]; simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses,
    exp_block_addresses, term_block_addresses, texps_block_addresses]

set_option maxRecDepth 100000 in
theorem modF4_P : ModF4 qP mP where
  globals := by rw [qP_globals]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by
    rw [qP_globals]; intro g hg; rw [List.mem_singleton.1 hg]
    refine .inl ⟨fun e he => ?_, by decide +kernel⟩
    simp only [gG, Option.some.injEq] at he; subst he; decide +kernel
  nodup := by unfold qP; rw [conv_P]; decide +kernel
  noKernel := by decide +kernel

def xPut : raw_id := Name (string.ofString "putchar")
def xMain : raw_id := Name (string.ofString "main")
def ptrT : dtyp := DTYPE_Base DTYPE_Pointer

theorem decl_step (d : declaration dtyp) (s : FusedS)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false) :
    TopRet (allocate_declaration d) s (allocBind s (dc_name d) ptrT) () := by
  unfold allocate_declaration
  simp only [hi, Bool.false_eq_true, ite_false]
  exact TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _)

theorem decl_skip (d : declaration dtyp) (s : FusedS)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true) :
    TopRet (allocate_declaration d) s s () := by
  unfold allocate_declaration
  simp only [hi, ite_true]
  exact TopRet.ret () s

/-- Vellvm's global environment after `build_global_environment`, from any state `s1` with no
names bound. -/
def envAfter (s1 : FusedS) : FusedS :=
  allocBind (allocBind (allocBind s1 xPut ptrT) xMain ptrT) gG.g_ident gG.g_typ

set_option maxRecDepth 100000 in
theorem genv_run (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3, TopRet (build_global_environment qP) s1 s3 () ∧ s3.2 = (envAfter s1).2 := by
  have h1 := h.allocBind xPut ptrT (by simp)
  have h2 := h1.allocBind xMain ptrT (by decide +kernel)
  have h3 := h2.allocBind gG.g_ident gG.g_typ (by decide +kernel)
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run [gG] _ _ h3 (by simp [globTab]) (by decide)
    (by decide +kernel) (fun _ => (v7, bs7)) (fun g hg => ginit_g g (List.mem_singleton.1 hg))
  refine ⟨s3, ?_, e3⟩
  unfold build_global_environment
  rw [hba_P]
  have eD : qP.m_declarations ++ qP.m_definitions.map df_prototype =
      [{ dc_name := xPut, dc_type := ptrT, dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
       dM,
       { dc_name := xMain, dc_type := ptrT, dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] }] := by
    unfold qP; rw [conv_P]; rfl
  rw [eD, qP_globals]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind (allocBind s1 xPut ptrT) xMain ptrT) (allocBind (allocBind s1 xPut ptrT) xMain ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gG]) (allocBind (allocBind s1 xPut ptrT) xMain ptrT) (envAfter s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gG _ h2.1 rfl rfl).1 (TopRet.ret () _)
  have rD : TopRet (allocate_declarations
        [{ dc_name := xPut, dc_type := ptrT, dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] }, dM,
          { dc_name := xMain, dc_type := ptrT, dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] }]) s1 (allocBind (allocBind s1 xPut ptrT) xMain ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (decl_step _ s1 (by decide +kernel))
      (TopRet.seq (decl_skip _ _ (by decide +kernel))
        (TopRet.seq (decl_step _ _ (by decide +kernel)) (TopRet.ret () _)))
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

/-- `@g`'s address, from `a4`: after `putchar`'s and `main`'s pointer blocks. -/
def addrG : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
      xPut ptrT) xMain ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment
theorem addrG_val : addrG.toInt = 40 := by
  unfold addrG allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem allocBind_fst (s : FusedS) (x : raw_id) (dt : dtyp) :
    (allocBind s x dt).1 = (allocBind (s.1, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) x dt).1 := rfl

theorem lookup_g (s1 : FusedS) (h4 : s1.1 = MemInvVOnlyExamples.a4) :
    ∃ aid, Maps.lookup gG.g_ident (envAfter s1).2.2 = some (vptr (addrG, some [aid])) := by
  have e : (allocBind (allocBind s1 xPut ptrT) xMain ptrT).1 =
      (allocBind (allocBind (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
        xPut ptrT) xMain ptrT).1 := by
    rw [allocBind_fst (allocBind s1 xPut ptrT), allocBind_fst s1, h4]; rfl
  refine ⟨Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind (allocBind s1 xPut ptrT) xMain ptrT).1.state_provenance, ?_⟩
  show Maps.lookup gG.g_ident (Maps.add gG.g_ident (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind s1 xPut ptrT) xMain ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment, some [_])) _) = _
  rw [lookup_add_self, e]; rfl

/-- **`GlobalsLow` holds on every `VPre` state of `entry_f4.ll`**: `@g` is at address 40. -/
theorem globalsLow_P (s0 : FusedS) (hV : VPre qP s0) : GlobalsLow qP s0.2.2 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, r3, e3⟩ := genv_run s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  intro g hg b aid hl
  rw [qP_globals, List.mem_singleton] at hg; subst hg
  obtain ⟨aid', hl'⟩ := lookup_g s1 h4
  rw [e3, hl'] at hl
  have hb := congrArg Prod.fst (vptr_inj hl)
  simp only at hb; subst hb
  rw [addrG_val]
  have : MainEntryF4.SS gG.g_typ = 4 := by decide +kernel
  rw [this]; decide

/-- **Vellvm's run to `@main`'s call exists** on `entry_f4.ll`, and every such state satisfies
`GlobalsLow`. -/
theorem vpre_P : ∃ s0, VPre qP s0 ∧ GlobalsLow qP s0.2.2 := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨s3, r3, -⟩ := genv_run s1 hA
  exact ⟨s3, ⟨s1, a, h1, r3⟩, globalsLow_P s3 ⟨s1, a, h1, r3⟩⟩

/-- **The instance**: `memInv_init_F4_main0` on `entry_f4.ll`, for every oracle and every
successful `initModule` run. -/
theorem memInv_init_F4_P : ∃ s0, VPre qP s0 ∧ ∀ (o : Orc) (sL : St),
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨s0, hV, hlow⟩ := vpre_P
  exact ⟨s0, hV, fun o sL hrun => memInv_init_F4_main0 modF4_P hba_P hV hlow o sL hrun⟩

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- **`initModule mP` succeeds** at the zero oracle (by kernel evaluation). -/
theorem initModule_P_o0 : ∃ sL,
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) := by
  have h : (match (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i heq; exact ⟨_, heq⟩
  · cases h

/-- The instance's conclusion holds at an actual run (zero oracle). -/
theorem memInv_init_F4_P_o0 : ∃ s0 sL μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨s0, hV, H⟩ := memInv_init_F4_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨μ0, h⟩ := H o0 sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, h⟩

/-! ## Mutation: `@g` is LLVM2Lean's block 1 -/

theorem glob0_blk1 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ := by
  obtain ⟨ps, mG, mC, hG, -, hps, -⟩ := initModule_run_inv (heval_of modF4_P) hrun
  have hlen : 0 < mP.globals.toList.length := by decide +kernel
  obtain ⟨hp, -, e, -⟩ := (GChain.blocks hG).2.2.2 0 hlen
  rw [← Array.getElem?_toList, hps, List.getElem?_eq_getElem hp, e]
  rfl

/-- `GlobalsRel` pairs `@g` with LLVM2Lean's block 1. -/
theorem globalsRel_P_blk1 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL))
    {μ0 : MemMap} {genv : rmap dvalue} (h : GlobalsRel μ0 qP genv sL) :
    ∃ pv, RM.find gG.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      PtrRel μ0.ι pv (.val ⟨1, 0, []⟩) := by
  obtain ⟨pv, pl, e, hp, hr⟩ := h 0 gG (by rw [qP_globals]; rfl)
  rw [glob0_blk1 o sL hrun] at hp
  cases hp
  exact ⟨pv, e, hr⟩

/-- **Mutation**: a pairing of `@g` with block 2 is rejected. -/
theorem globalsRel_P_not_blk2 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL))
    {μ0 : MemMap} {genv : rmap dvalue} :
    ¬ ∃ pv pl, RM.find gG.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) ∧
      sL.addrs.globals[0]? = some pl ∧ PtrRel μ0.ι pv (.val pl) ∧ pl.blk = 2 := by
  rintro ⟨pv, pl, -, hp, -, hb⟩
  rw [glob0_blk1 o sL hrun] at hp
  cases hp; cases hb

/-! ## Control: `GlobalsLow` can fail -/

/-- A global of type `[2^62 x i8]`. -/
def gBig : global dtyp :=
  { gG with g_typ := DTYPE_Array false (N.ofNat (2 ^ 62)) (DTYPE_Base (DTYPE_I 8)) }

def qBig : mcfg dtyp := { qP with m_globals := [gBig] }

theorem SS_big : MainEntryF4.SS gBig.g_typ = 2 ^ 62 := by decide +kernel

/-- **`GlobalsLow` fails** for `qBig` whenever its global is bound at any address `a ≥ 0`. -/
theorem not_globalsLow_big (genv : rmap dvalue) (a : Z) (aid : N)
    (hl : Maps.lookup gBig.g_ident genv = some (vptr (a, some [aid]))) (ha : 0 ≤ a.toInt) :
    ¬ GlobalsLow qBig genv := by
  intro h
  have := h gBig (List.mem_singleton_self _) a aid hl
  rw [SS_big] at this
  omega

/-- A concrete environment where it fails. -/
theorem not_globalsLow_big0 :
    ¬ GlobalsLow qBig (Maps.add gBig.g_ident (vptr (Z.ofInt 8, some [1])) Maps.empty) :=
  not_globalsLow_big _ _ _ (lookup_add_self _ _ _) (by decide)

/-- **The lock's `accessFree` on the program**: every successful `initModule mP`
run ends on the fast path (`initModule_accessFree`), and one exists (`initModule_P_o0`). -/
theorem accessFree_P : ∃ sL,
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
      sL.accessFree = true := by
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  exact ⟨sL, hrun, initModule_accessFree (heval_of modF4_P) hrun⟩

set_option maxRecDepth 100000 in
/-- **From the interpreter to `memInv_init_F4_main0`** on `entry_f4.ll`:
`interpreter_main_entry_F4_pre` gives the call of `@main` at argv's pointer `(8, some [1])` from a
state `s0` with `VPre qP s0`, and that `s0` is the one `memInv_init_F4_main0` relates to every
successful `initModule` run. -/
theorem entry_memInv_P : ∃ (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation)
    (fv : dvalue) (s0 : FusedS),
    Equiv.Sim.VInstr.TauTo (interpreter [string.ofString "todo"] P)
      (ITree.bind (interp_mcfg (Vellvm.Semantics.Denotation.denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) Equiv.Sim.VInstr.mainK) ∧
    ∀ (o : Orc) (sL : St),
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL := by
  obtain ⟨F, fv, s0, ht, -, -, -, -, hV, -⟩ :=
    interpreter_main_entry_F4_pre P qP _ rfl hba_P
      (by unfold qP; rw [conv_P]; decide +kernel) (by unfold qP; rw [conv_P]; decide +kernel)
      (by unfold qP; rw [conv_P]; decide) (by unfold qP; rw [conv_P]; decide) (fun _ => (v7, bs7))
      (fun g hg => by rw [qP_globals] at hg; exact ginit_g g (List.mem_singleton.1 hg))
      (by unfold qP; rw [conv_P]; exact List.mem_singleton_self _) rfl
  exact ⟨F, fv, s0, ht, fun o sL hrun =>
    memInv_init_F4_main0 modF4_P hba_P hV (globalsLow_P s0 hV) o sL hrun⟩

end Equiv.Ops.MemInvInitF4Examples
