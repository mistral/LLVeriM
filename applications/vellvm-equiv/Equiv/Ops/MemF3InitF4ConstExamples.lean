import Equiv.Ops.MemF3InitF4Const
import Equiv.Ops.MemF3InitF4LiveExamples

/-!
# Rule-6 instances of `MemF3InitF4Const`

1. **Instance, `i32 @main()`** (`entry_f4.ll`, `qP`/`mP`): `memF3_P_const` applies
   `memF3_init_F4_main0_const` on the zero-oracle `initModule` run, with Vellvm's real `@main` push
   and varargs `alloca`/store (as `MemF3InitF4LiveExamples.memF3_P_live`).
2. **Instance, `i32 @main(i32, ptr)`** (`argc_f4.ll`, `qA`/`mA`): `memF3_A_const` applies
   `memF3_init_F4_argc_const` on the zero-oracle `mainSetupL` run.
3. **Mutation.** `ConstBlocksGlobalE` is not trivially true: whenever `μ` maps an aid to a `.const`
   block and `q` has no constant global, it fails (`not_constBlocksGlobal`). `qP`'s `@g` is not
   constant (`qP_no_const`), so `qP` with any `.const` block mapped by `μ` falsifies it
   (`not_constBlocksGlobal_P`).
4. **Instance with a constant global** (`argc_const_f4.ll`, `@c = constant i32 7`, `qC`/`mC`):
   on the zero-oracle `mainSetupL` run `@c` sits in a `.const` block that `μ0` maps
   (`mainSetup_C_o0`), so `memF3_C_const` uses `ConstBlocksGlobalE`'s premise and reaches its
   `∃ g` with `g_constant = true`.
5. **Mutation on that real state.** `qCm` is `qC` with `@c` non-constant: the same `μ0`/memory
   fail `ConstBlocksGlobalE qCm` (`not_constBlocksGlobal_Cm`), so the `g_constant` conjunct is
   not redundant.
-/

namespace Equiv.Ops.MemF3InitF4ConstExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Equiv.Ops.MemInvInitF4Examples2 Equiv.Ops.MemInvInitF4LowExamples Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Examples Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4LiveExamples
open Equiv.Ops.MemF3InitF4Const
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance (`i32 @main()`)** on `entry_f4.ll`'s zero-oracle run. -/
theorem memF3_P_const : ∃ s0 sL σ2 μ0, VPre qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL ∧ GlobalsLiveE μ0 mP s0.2.2 sL ∧
      ConstBlocksGlobalE qP μ0 sL.mem.pushFrame s0.2.2 := by
  obtain ⟨s0, hV, -⟩ := vpre_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨σ1, va, ha, σ2, hst, -⟩ :=
    Equiv.Sim.VInstr.va_ok (VState.push s0.1) (Z.ofInt 8, some [N.ofNat 1]) _ _ rfl
  obtain ⟨μ0, h⟩ := memF3_init_F4_main0_const modF4_P hba_P hV globalsSmall_P noInitPad_P o0 sL
    hrun Equiv.Sim.VInstr.mainVaT 1 none (by decide +kernel) (runMemE_of_memM_interp ha) _
    (runMemE_of_memM_interp hst)
  exact ⟨s0, sL, σ2, μ0, hV, hrun, h⟩

/-- **Instance (`i32 @main(i32, ptr)`)** on `argc_f4.ll`'s zero-oracle run. -/
theorem memF3_A_const : ∃ s0 pl sL μ0, VPre qA s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL ∧
      GlobalsLiveE μ0 mA s0.2.2 sL ∧ (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧
      ConstBlocksGlobalE qA μ0 sL.mem s0.2.2 := by
  obtain ⟨s0, hV, -⟩ := vpre_A
  obtain ⟨pl, sL, hrun⟩ := mainSetup_A_o0
  obtain ⟨μ0, h⟩ :=
    memF3_init_F4_argc_const modF4_A hba_A hV globalsSmall_A noInitPad_A 0 "todo" rfl o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, h⟩

/-- **Mutation (general)**: a `μ`-mapped `.const` block with no constant global in `q`. -/
theorem not_constBlocksGlobal {q : mcfg dtyp} {μ : MemMap} {mem : Mem} {genv}
    (hq : ∀ g ∈ q.m_globals, g.g_constant = false)
    {aid : N} {b : BlockId} {r : Z} {k : BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hc : k.kind = .const) :
    ¬ ConstBlocksGlobalE q μ mem genv := by
  intro h
  obtain ⟨g, -, -, hg, hcon, -⟩ := h aid b r k hb hk hc
  rw [hq g hg] at hcon; cases hcon

/-- `entry_f4.ll`'s `@g` is not constant. -/
theorem qP_no_const : ∀ g ∈ qP.m_globals, g.g_constant = false := by decide +kernel

/-- **Mutation (`entry_f4.ll`)**: a `.const` block mapped by `μ` falsifies it for `qP`. -/
theorem not_constBlocksGlobal_P {μ : MemMap} {mem : Mem} {genv}
    {aid : N} {b : BlockId} {r : Z} {k : BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hc : k.kind = .const) :
    ¬ ConstBlocksGlobalE qP μ mem genv :=
  not_constBlocksGlobal qP_no_const hb hk hc

/-! ## A constant global: `argc_const_f4.ll` (`@c = constant i32 7`, `i32 @main(i32, ptr)`)

The instances above have no constant global, so on them `ConstBlocksGlobalE` holds vacuously.
`argc_const_f4.ll` is `argc_f4.ll` with `@g` replaced by
`@c = constant i32 7`. Its zero-oracle `mainSetupL` run puts `@c` in a
`.const` block (`mainSetup_C_o0`, kernel evaluation), so `memF3_C_const` exercises the premise of
`ConstBlocksGlobalE` and reaches its `∃ g` with `g_constant = true`. `not_constBlocksGlobal_Cm` is
the mutation on that same state: with `@c` marked non-constant (`qCm`) the property fails. -/

def qC : Equiv.Corr.VProg := vellvm_prog% "fixtures/vtests/argc_const_f4.ll.v.ast"
def mC : LLVM2Lean.IR.Module := ll_file% "fixtures/vtests/argc_const_f4.ll"

/-- `@c`, as converted. -/
def gC : global dtyp := qC.m_globals[0]!
theorem qC_globals : qC.m_globals = [gC] := by unfold gC qC; with_unfolding_all rfl
theorem gC_const : gC.g_constant = true := by unfold gC qC; with_unfolding_all rfl
theorem hba_C : mcfg_block_addresses qC = [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_C : ModF4 qC mC where
  globals := Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by decide +kernel
  nodup := by decide +kernel
  noKernel := by decide +kernel

theorem globalsSmall_C : globalsSmall qC = true := by
  unfold globalsSmall lowBound; decide +kernel
theorem noInitPad_C : NoInitPad mC := by unfold NoInitPad; decide +kernel

def dC : declaration dtyp := (qC.m_definitions[0]!).df_prototype
theorem eD_C : qC.m_declarations ++ qC.m_definitions.map df_prototype = [dC] := by
  unfold dC qC; with_unfolding_all rfl
theorem dC_name : dc_name dC = xMain := by unfold dC qC; with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem genv_C (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3, TopRet (build_global_environment qC) s1 s3 () := by
  have h2 := h.allocBind xMain MemInvInitF4Examples.ptrT (by simp)
  have h3 := h2.allocBind gC.g_ident gC.g_typ (by decide +kernel)
  have hgi := GInitF4.ginit_iniOf modF4_C.globals modF4_C.ok
  rw [qC_globals] at hgi
  obtain ⟨s3, r3, -⟩ := globals_init_run [gC] _ _ h3 (by simp [globTab]) (by decide +kernel)
    (by decide +kernel) GInitF4.iniOf hgi
  refine ⟨s3, ?_⟩
  unfold build_global_environment
  rw [hba_C, eD_C, qC_globals]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xMain MemInvInitF4Examples.ptrT) (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gC]) (allocBind s1 xMain MemInvInitF4Examples.ptrT)
      (allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gC.g_ident gC.g_typ) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gC _ h2.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.ret () _)
  have rD : TopRet (allocate_declarations [dC]) s1 (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have := decl_step dC s1 (by rw [dC_name]; decide +kernel)
    rw [dC_name] at this
    exact TopRet.seq this (TopRet.ret () _)
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

/-- Vellvm's run to `@main`'s call exists on `argc_const_f4.ll`. -/
theorem vpre_C : ∃ s0, VPre qC s0 := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨s3, r3⟩ := genv_C s1 hA
  exact ⟨s3, s1, a, h1, r3⟩

/-- **The zero-oracle `mainSetupL` run** of `argc_const_f4.ll` (kernel evaluation): `@c`'s
pointer `pc` is in a non-null `.const` block. -/
theorem mainSetup_C_o0 : ∃ pl sL pc k,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    sL.addrs.globals[0]? = some pc ∧ pc.blk ≠ 0 ∧ sL.mem.meta? pc.blk = some k ∧
    k.kind = .const := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) &&
          (match s.addrs.globals[0]? with
           | some pc => decide (pc.blk ≠ 0) &&
               (match s.mem.meta? pc.blk with | some k => decide (k.kind = .const) | none => false)
           | none => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i pc hpc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hb, h⟩ := h
      split at h
      · rename_i k hk
        simp only [decide_eq_true_eq] at h
        exact ⟨_, _, pc, k, heq, hpc, hb, hk, h⟩
      · cases h
    · cases h
  · cases h

/-- **Instance with a constant global** (`argc_const_f4.ll`, zero-oracle run):
`memF3_init_F4_argc_const` applies, `μ0` maps an aid to `@c`'s `.const` block (the premise of
`ConstBlocksGlobalE` is realised), and the `∃ g` it gives is reached with `g_constant = true`. -/
theorem memF3_C_const : ∃ s0 pl sL μ0, VPre qC s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemF3 μ0 s0.1 sL.mem ∧ GlobalsRel μ0 qC s0.2.2 sL ∧
    ConstBlocksGlobalE qC μ0 sL.mem s0.2.2 ∧
    (∃ aid b r k, μ0.ι.blockOf aid = some (b, r) ∧ sL.mem.meta? b = some k ∧ k.kind = .const) ∧
    (∃ (g : global dtyp) (gv : dvalue) (gaddr : Z) (aid : N),
      g ∈ qC.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident s0.2.2 = some gv ∧
      Equiv.Whole.RunHypF3.ptrOf gv = some (gaddr, aid)) := by
  obtain ⟨s0, hV⟩ := vpre_C
  obtain ⟨pl, sL, pc, k, hrun, hpc, hb0, hk, hkc⟩ := mainSetup_C_o0
  obtain ⟨μ0, hF, -, -, -, -, hR, -, -, -, -, -, -, hK⟩ :=
    memF3_init_F4_argc_const modF4_C hba_C hV globalsSmall_C noInitPad_C 0 "todo" rfl o0 pl sL hrun
  obtain ⟨pv, pl', -, hpl, hrel⟩ := hR 0 gC (by rw [qC_globals]; rfl)
  rw [hpc] at hpl; cases hpl
  have hm : ∃ aid r, μ0.ι.blockOf aid = some (pc.blk, r) := by
    cases hrel with
    | alloc a aid b base h => exact ⟨aid, base, h⟩
    | nullBlock => exact absurd rfl hb0
    | nullBlockWild => exact absurd rfl hb0
  obtain ⟨aid, r, hbo⟩ := hm
  obtain ⟨g, gv, gaddr, hg, hgc, hl, hp⟩ := hK aid pc.blk r k hbo hk hkc
  exact ⟨s0, pl, sL, μ0, hV, hrun, hF, hR, hK, ⟨aid, pc.blk, r, k, hbo, hk, hkc⟩,
    ⟨g, gv, gaddr, aid, hg, hgc, hl, hp⟩⟩

/-- `qC` with `@c` marked non-constant. -/
def qCm : mcfg dtyp := { qC with m_globals := [{ gC with g_constant := false }] }

/-- **Mutation on the real state**: on `memF3_C_const`'s run, `μ0` and memory, `ConstBlocksGlobalE`
fails once `@c` is not constant, so its `g_constant` conjunct is not redundant. -/
theorem not_constBlocksGlobal_Cm : ∃ s0 pl sL μ0, VPre qC s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mC 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    ConstBlocksGlobalE qC μ0 sL.mem s0.2.2 ∧ ¬ ConstBlocksGlobalE qCm μ0 sL.mem s0.2.2 := by
  obtain ⟨s0, pl, sL, μ0, hV, hrun, -, -, hK, ⟨aid, b, r, k, hb, hk, hc⟩, -⟩ := memF3_C_const
  refine ⟨s0, pl, sL, μ0, hV, hrun, hK, not_constBlocksGlobal ?_ hb hk hc⟩
  intro g hg
  simp only [qCm, List.mem_singleton] at hg
  subst hg; rfl

end Equiv.Ops.MemF3InitF4ConstExamples
