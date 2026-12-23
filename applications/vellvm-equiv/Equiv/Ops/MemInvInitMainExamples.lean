import Equiv.Ops.MemInvInitMain
import Equiv.Whole.ExamplesRunF1

/-!
# `memInv_init` on real files

Both entry shapes of `MemInvInitMain`, chained from the real runs of both sides:

* `mainargs_memInv_init` (`stage0/fidelity/mainargs.ll`, `i32 @main(i32 %argc, ptr %argv)`, file
  `"todo"`, H13): Vellvm's `interpreter ["todo"]` reaches `@main`'s call at `s0`
  (`interpreter_main_entry_F3`, with `argv = (8, some [1])`), LLVM2Lean's `mainSetupL` reaches the
  call of function 0 with `[i32 1, ptr pl]` at `s1` (`L.mainSetupL_argc1`), at every oracle, and
  `memInv_init_argc` relates them: `MemInv μ0 s0.1 s1.mem ∧ PtrRel μ0.ι (8, some [1]) (.val pl)`.
* `ret1_memInv_init` (`stage0/fidelity/ret1.ll`, `i32 @main()`): the same with `initModule`
  (`memInv_init_main0`).
* `ret1_memInv_init_pushed` (`ret1.ll`): the lock form of `GlueF3.e1_main0_F3`, after `@main`'s push
  and the real varargs `alloca`/store of `VVarargs.va_ok`, against `s1.mem.pushFrame`
  (`memInv_init_main0_pushed`), with `SizeBound`, `PtrFragCanon` and `VAddrBound`. The ghost set is
  needed there (`MemInvVOnlyExamples.no_vo_fails`).
* Mutation (`tods_fails`): with file `"tods"` instead of `"todo"` the LLVM2Lean string block differs
  from Vellvm's `"todo\0"`: the late pairing's byte hypothesis is false, and `memRel?` rejects the
  states under the pairing that relates the `"todo"` run (`MemInvLateExamples.tods_hrel_fails`,
  `tods_memRel_fails`, on the same allocation sequence with choice `c = 0`). So H13 is needed.
-/

namespace Equiv.Ops.MemInvInitMainExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Bridge Equiv.Ops Equiv.Ops.MemInvInitMain Equiv.Whole.ExamplesRunF1
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim Equiv.Sim.VInstr Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `mainargs.ll`'s only definition, `@main`. -/
def argcDf : definition dtyp (cfg dtyp) := mainargsV.m_definitions[0]!
set_option maxRecDepth 10000 in
theorem mainargs_defs : mainargsV.m_definitions = [argcDf] := by unfold argcDf mainargsV; rfl

/-- Vellvm's entry for `mainargs.ll` (`interpreter_main_entry_F3`'s premises, discharged). -/
theorem mainargs_entry :
    ∃ F fv p s0, TauTo (interpreter [string.ofString "todo"] (link_all [mainargsP] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0) mainK)
      ∧ p = (Z.ofInt 8, some [N.ofNat 1]) ∧ ∃ μ, VEntryF3 μ s0.1 := by
  obtain ⟨F, fv, p, s0, h1, -, -, -, -, hp, -, -, hV, -⟩ :=
    interpreter_main_entry_F3 (link_all [mainargsP] []) mainargsV _ argcDf lower_mainargs rfl rfl mainargs_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  exact ⟨F, fv, p, s0, h1, hp, hV⟩

/-- **`memInv_init` (argc) on `mainargs.ll`**, at every oracle. -/
theorem mainargs_memInv_init (o : Orc) :
    ∃ F fv s0, TauTo (interpreter [string.ofString "todo"] (link_all [mainargsP] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
    ∃ pl s1, (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mainargsM 0 "todo" : M CallTarget).run o St.init) =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      ∃ μ0, MemInv μ0 s0.1 s1.mem ∧ LiveBound.SizeBound μ0 s1.mem ∧ LiveBound.NoCopy s1.mem ∧
        PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
        PtrFragCanon μ0 s0.1 s1.mem ∧ VAddrBound μ0 s0.1 s1.mem ∧ NoStack s1.mem ∧
        NoPad μ0 := by
  obtain ⟨F, fv, p, s0, h1, rfl, μ, hV⟩ := mainargs_entry
  letI : Who := Who.main
  obtain ⟨pl, s1, hrun, -⟩ := Equiv.Sim.L.mainSetupL_argc1 (m := mainargsM) 0 "todo" (by rw [len_todo]; decide) (by decide +kernel)
    (by decide +kernel) o
  exact ⟨F, fv, s0, h1, pl, s1, hrun,
    memInv_init_argc (by decide +kernel) (by decide +kernel) hV 0 "todo" rfl o pl s1 hrun⟩

/-- `ret1.ll`'s only definition, `@main`. -/
def ret1Df : definition dtyp (cfg dtyp) := ret1V.m_definitions[0]!
set_option maxRecDepth 10000 in
theorem ret1_defs : ret1V.m_definitions = [ret1Df] := by unfold ret1Df ret1V; rfl

/-- **`memInv_init` (`i32 @main()`) on `ret1.ll`**, at every oracle. -/
theorem ret1_memInv_init (o : Orc) :
    ∃ F fv s0, TauTo (interpreter [string.ofString "todo"] (link_all [ret1P] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
    ∃ s1, (letI : Who := Who.main; (IR.initModule ret1M : M Unit).run o St.init) = .ret [] (.ok (), s1) ∧
      ∃ μ0, MemInv μ0 s0.1 s1.mem ∧ LiveBound.SizeBound μ0 s1.mem ∧ LiveBound.NoCopy s1.mem ∧
        PtrFragCanon μ0 s0.1 s1.mem ∧ VAddrBound μ0 s0.1 s1.mem ∧ NoStack s1.mem ∧
        NoPad μ0 := by
  obtain ⟨F, fv, p, s0, h1, -, -, -, -, rfl, -, -, ⟨μ, hV⟩, -⟩ :=
    interpreter_main_entry_F3 (link_all [ret1P] []) ret1V _ ret1Df lower_ret1 rfl rfl ret1_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  letI : Who := Who.main
  obtain ⟨_, s1, hrun, -⟩ := Equiv.Sim.L.QT.initModule_of_globals (I := fun _ => True) (m := ret1M)
    (by decide +kernel) (by decide +kernel) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) o St.init trivial
  exact ⟨F, fv, s0, h1, s1, hrun, memInv_init_main0 (by decide +kernel) (by decide +kernel) hV o s1 hrun⟩


section Pushed
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory

/-- **`memInv_init` in `GlueF3.e1_main0_F3`'s lock form on `ret1.ll`** (`memInv_init_main0_pushed`):
Vellvm's `@main` push, the varargs `alloca` and store are the real ones of `VVarargs.va_ok` from
`s0`, LLVM2Lean's memory is `initModule`'s with `@main`'s frame pushed, at every oracle. -/
theorem ret1_memInv_init_pushed (o : Orc) :
    ∃ F fv s0, TauTo (interpreter [string.ofString "todo"] (link_all [ret1P] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
    ∃ σ1 va σ2, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (Vellvm.Semantics.Implementations.Memory.handle_memoryM
          (Vellvm.Semantics.LLVMEvents.Alloca mainVaT 1 none)) (Equiv.Bridge.VState.push s0.1) =
          Ret (σ1, .DVALUE_Base (.DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (Vellvm.Semantics.Implementations.Memory.handle_memoryM
          (Vellvm.Semantics.LLVMEvents.Store mainVaT (.DVALUE_Base (.DVALUE_Pointer va))
            (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs (Z.ofInt 8, some [N.ofNat 1])))))) σ1 =
          Ret (σ2, ()) ∧
    ∃ s1, (letI : Who := Who.main; (IR.initModule ret1M : M Unit).run o St.init) = .ret [] (.ok (), s1) ∧
      ∃ μ0, MemInv μ0 σ2 s1.mem.pushFrame ∧ LiveBound.SizeBound μ0 s1.mem.pushFrame ∧
        PtrFragCanon μ0 σ2 s1.mem.pushFrame ∧ VAddrBound μ0 σ2 s1.mem.pushFrame ∧
        NoStack s1.mem.pushFrame ∧ NoPad μ0 := by
  obtain ⟨F, fv, p, s0, h1, -, -, -, -, rfl, -, -, ⟨μ, hV⟩, -⟩ :=
    interpreter_main_entry_F3 (link_all [ret1P] []) ret1V _ ret1Df lower_ret1 rfl rfl ret1_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  letI : Who := Who.main
  obtain ⟨_, s1, hrun, -⟩ := Equiv.Sim.L.QT.initModule_of_globals (I := fun _ => True) (m := ret1M)
    (by decide +kernel) (by decide +kernel) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) o St.init trivial
  obtain ⟨σ1, va, ha, σ2, hs, -⟩ := va_ok (Equiv.Bridge.VState.push s0.1) (Z.ofInt 8, some [N.ofNat 1]) _ _ rfl
  obtain ⟨μ0, i1, i2, -, i3, i4, i5, i6⟩ := memInv_init_main0_pushed (by decide +kernel) (by decide +kernel) hV o s1 hrun
    mainVaT 1 none (by decide +kernel) (runMemE_of_memM_interp ha) _ (runMemE_of_memM_interp hs)
  exact ⟨F, fv, s0, h1, σ1, va, σ2, ha, hs, s1, hrun, μ0, i1, i2, i3, i4, i5, i6⟩

/-- **The `MemF3`-form entry on `ret1.ll`** (`memF3_init_main0_pushed`):
`RelF3.R_F3_main_entry0`'s `hMF` premise on the real runs of `ret1_memInv_init_pushed`, at every
oracle; `s0` is the state Vellvm's real `interpreter` reaches `@main`'s call with (the exported TauTo). -/
theorem ret1_memF3_init_pushed (o : Orc) :
    ∃ F fv s0, TauTo (interpreter [string.ofString "todo"] (link_all [ret1P] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
    ∃ σ1 va σ2, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (Vellvm.Semantics.Implementations.Memory.handle_memoryM
          (Vellvm.Semantics.LLVMEvents.Alloca mainVaT 1 none)) (Equiv.Bridge.VState.push s0.1) =
          Ret (σ1, .DVALUE_Base (.DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (Vellvm.Semantics.Implementations.Memory.handle_memoryM
          (Vellvm.Semantics.LLVMEvents.Store mainVaT (.DVALUE_Base (.DVALUE_Pointer va))
            (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs (Z.ofInt 8, some [N.ofNat 1])))))) σ1 =
          Ret (σ2, ()) ∧
    ∃ s1, (letI : Who := Who.main; (IR.initModule ret1M : M Unit).run o St.init) = .ret [] (.ok (), s1) ∧
      ∃ μ0, MemF3 μ0 σ2 s1.mem.pushFrame := by
  obtain ⟨F, fv, p, s0, h1, -, -, -, -, rfl, -, -, ⟨μ, hV⟩, -⟩ :=
    interpreter_main_entry_F3 (link_all [ret1P] []) ret1V _ ret1Df lower_ret1 rfl rfl ret1_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  letI : Who := Who.main
  obtain ⟨_, s1, hrun, -⟩ := Equiv.Sim.L.QT.initModule_of_globals (I := fun _ => True) (m := ret1M)
    (by decide +kernel) (by decide +kernel) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) o St.init trivial
  obtain ⟨σ1, va, ha, σ2, hs, -⟩ := va_ok (Equiv.Bridge.VState.push s0.1) (Z.ofInt 8, some [N.ofNat 1]) _ _ rfl
  exact ⟨F, fv, s0, h1, σ1, va, σ2, ha, hs, s1, hrun, memF3_init_main0_pushed (by decide +kernel) (by decide +kernel) hV o s1 hrun
    mainVaT 1 none (by decide +kernel) (runMemE_of_memM_interp ha) _ (runMemE_of_memM_interp hs)⟩
end Pushed

/-- **The `MemF3`-form entry on `mainargs.ll`** (`memF3_init_argc`):
`RelF3.lock_main_argc_F3`'s `MemF3` and `PtrRel` premises on LLVM2Lean's real `mainSetupL` run, at
every oracle; `s0` is Vellvm's real entry state (the exported interpreter TauTo). -/
theorem mainargs_memF3_init (o : Orc) :
    ∃ F fv s0, TauTo (interpreter [string.ofString "todo"] (link_all [mainargsP] []))
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
        (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
    ∃ pl s1, (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mainargsM 0 "todo" : M CallTarget).run o St.init) =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      ∃ μ0, MemF3 μ0 s0.1 s1.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) := by
  obtain ⟨F, fv, p, s0, h1, rfl, μ, hV⟩ := mainargs_entry
  letI : Who := Who.main
  obtain ⟨pl, s1, hrun, -⟩ := Equiv.Sim.L.mainSetupL_argc1 (m := mainargsM) 0 "todo" (by rw [len_todo]; decide) (by decide +kernel)
    (by decide +kernel) o
  exact ⟨F, fv, s0, h1, pl, s1, hrun, memF3_init_argc (by decide +kernel) (by decide +kernel) hV 0 "todo" rfl o pl s1 hrun⟩

open Vellvm.Semantics.Implementations.Memory (read_byte_raw_mem Memory_stack_memory state_memory_stack) in
/-- **Mutation** (H13): another file name breaks the argv string's pairing (byte hypothesis and
`memRel?`, `MemInvLateExamples`). -/
theorem tods_fails :
    (List.range 5).all (fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack MemInvLateExamples.a5))
          (Z.ofInt (16 + o)) with
      | some (mb, _) => byteRel? (MemInvLateExamples.μ1.extend (N.ofNat 2)
          (MemInvLateExamples.r2 "tods").1.blk (Z.ofInt 16) 5).ι mb
          ((MemInvLateExamples.strBytes "tods").getD o Byte.poison)
      | none => true) = false ∧
    memRel? MemInvLateExamples.tab3 MemInvLateExamples.size3 [] [] MemInvLateExamples.a5
      (MemInvLateExamples.m3 "tods") = false :=
  ⟨MemInvLateExamples.tods_hrel_fails, MemInvLateExamples.tods_memRel_fails⟩

end Equiv.Ops.MemInvInitMainExamples
