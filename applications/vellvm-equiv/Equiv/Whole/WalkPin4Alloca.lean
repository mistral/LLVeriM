import Equiv.Whole.WalkPin4Sim
import Equiv.Whole.RelF4WalkPin

/-!
# The pinned `alloca` arm, and the pinned instruction step

`WalkPin4Sim.instr_sim4AP` pins `RelF4.instr_sim4A`'s store, load and operation arms through
`instsRunL_of_run`, which reads the run off `CodeOk4A`'s block-step conjunct. That does not apply to
`alloca`: `InstsRunL`'s `alloca` constructor takes `allocaStep`'s run, not `instRun`'s. This file
pins the `alloca` arm from its own proof and closes the dispatcher:

* `alloca_sim4P`: `RelF4.alloca_sim4` at the walk's configuration `{}` (budget `none`), concluding
  `WalkPin4.CodeSim4AP`. The ok alternative adds `InstsRunL.alloca` at the arm's `allocaStep` run
  (`Equiv.Ops.allocaStep_run`, the charge `LLVMKit.MemOps.charge_ok`, and `Mem.alloca` at the arm's
  `hLc`), at the same post-environment `ρ.push (.ptr (.val q))` and post-state. The excused
  alternative (`MemBoundFails`) has the empty prefix, so its stretch is `InstsRunL.nil`.
* `instr_sim4AP_all`: `RelF4.instr_sim4A` at `{}`, pinned, at every non-call instruction. It is
  `WalkPin4Sim.instr_sim4AP` without its `hna` premise, with `alloca_sim4P` at `alloca`.
* `instrSim4AP_holds : RelF4WalkPin.InstrSim4AP`: the open statement of `RelF4WalkPin`,
  which `walk_step4_instr_pin` takes, is `instr_sim4AP_all`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.WalkPin4Alloca

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Whole.RelF4
open Equiv.Whole.WalkPin4 (CodeSim4AP CodeOk4AP InstsRunL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Sim.InstrF3 in
/-- **`alloca_sim4` with the run** (`InstsRunL.alloca` at the arm's `allocaStep` run). -/
theorem alloca_sim4P {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {x : local_id} {dt : dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md i)
    (hF : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (_hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4AP m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Alloca dt anns), md)] [i] := by
  letI : Who := Who.main
  have hb : (({} : SemCfg)).budget = none := rfl
  unfold CodeSim4AP CodeOk4AP
  -- the instruction
  cases hI with
  | alloca ht hann hcount hal => ?_
  have hok : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := hF
  have hne := Equiv.Corr.numElems_none hok.2
  rw [hne] at hcount
  cases hcount
  rename_i t a
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsz, hpow⟩ := hsh
  obtain ⟨hlay, hst⟩ := layEq_of ht hok.1 hsz
  have hvoid : t ≠ .void := by rintro rfl; simp [LLVM2Lean.IR.Ty.sized] at hsz
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  -- the bound
  by_cases hbad : MemBoundFails σ l ((.IId x, .INSTR_Alloca dt anns), md)
  · exact .inr (.inr ⟨[], [], _, [], [_], μ, l, ρ, σ, s, rfl, rfl, rfl,
      ⟨Equiv.Sim.InstrF4Mem.CodeOk4A.refl hE hM hL hfr, .nil⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      .inl (.inl hbad)⟩)
  have hcnt : allocaCountV l anns = some 1 := by simp [allocaCountV, hne]
  simp only [MemBoundFails, hcnt, Option.some.injEq, exists_eq_left', not_or, Nat.not_lt] at hbad
  obtain ⟨hV, hAl, hKey⟩ := hbad
  have hpos : a ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
  -- LLVM2Lean's alignment is within `PlaceOk.B`
  have hAl' : LLVM2Lean.IR.alignOr t a ≤ Equiv.Ops.PlaceOk.B := by
    simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
    unfold Equiv.Corr.AlignRel at hal
    unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment at hAl
    revert hal hAl
    cases Vellvm.Utils.ListUtil.find_option ann_align anns with
    | some y =>
      intro hal hAl
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
        Vellvm.Semantics.Attributes.denote_int_syntax] at hAl
      simp only [Equiv.Corr.litInt] at hal
      omega
    | none =>
      intro hal hAl
      simp only [List.mem_singleton] at hal
      subst hal
      simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none] at hAl
      rw [hlay.2] at hAl
      have := prefAlign_le t
      have hB : (8 : Nat) ≤ Equiv.Ops.PlaceOk.B := by decide
      omega
  -- the step
  have h1 : N.toNat 1 = 1 := rfl
  rw [h1, Nat.one_mul] at hV
  have hss : Equiv.Ops.StoreSizeAgree dt t := hlay.1
  have hmax : t.allocSize < LLVM2Lean.IR.Mem.maxAlloc := by
    have h2 := Equiv.Ops.LiveBound.allocSize_le_two_mul_storeSize t
    have h3 : Equiv.Ops.LiveBound.BV = 2 ^ 21 := by decide
    unfold Equiv.Ops.StoreSizeAgree at hss
    simp only [LLVM2Lean.IR.Mem.maxAlloc]
    omega
  have hMc := hM.charged (({} : SemCfg).cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)
  have hoom := Equiv.Ops.LiveBound.alloca_ne_oom_of_V μ σ _ hMc.inv.rel hMc.inv.wf hMc.sb hMc.nc dt t hss 1
    false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) (by rw [h1, Nat.one_mul]; exact hV) hAl'
  have hS := Equiv.Ops.LiveBound.MemInv.alloca_sb' μ σ _ hMc.inv hMc.sb dt t ht hvoid hss 1
    (Vellvm.Semantics.Attributes.explicit_alignment anns) (LLVM2Lean.IR.alignOr t a)
    (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) hfr (by rw [h1, Nat.one_mul]; exact hmax)
    (by intro h; apply hoom; revert h; cases LLVM2Lean.IR.Mem.alloca _ _ _ _ _ <;> simp [Except.map])
  rw [h1, Nat.one_mul, Nat.one_mul] at hS
  generalize hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) σ = R at hS
  generalize hLc : LLVM2Lean.IR.Mem.alloca _ t.allocSize (LLVM2Lean.IR.alignOr t a) false _ = L at hS
  cases hS with
  | ub _ _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | oom _ => rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hr; cases hr
  | val a' b hab =>
    obtain ⟨σ', v⟩ := a'
    obtain ⟨q, m2⟩ := b
    obtain ⟨μ', hle, hinv, hsb, hval, aid, addr, haid, hμ', hv'⟩ := hab
    have hE' := Equiv.Sim.Instr.EnvRel.push (Equiv.Sim.IotaMono.EnvRel.mono hle.ptrLe hE) hx
      Equiv.Bridge.TyRel.ptr hval
    have hrun : (allocaStep ({} : SemCfg) ρ (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) false t 32
        (.const (.int 32 1)) a : M Val).run o s =
        .ret [] (.ok (.ptr (.val q)), ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
          (LLVM2Lean.IR.MemInst.charged s.mem (({} : SemCfg).cost.alloca
            (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize))).setMem m2) := by
      have hcount : ((Opd.const (.int 32 1)).eval ρ : M Val).run o s = .ret [] (.ok (.int 32 (.val 1#32)), s) := by
        simp only [Opd.eval_const, Const.eval_int]; rfl
      rw [Equiv.Ops.allocaStep_run ({} : SemCfg) ρ _ t 32 _ a 1#32 o s hcount (by simpa using hmax)]
      have hch : s.mem.charge ({} : SemCfg).budget (({} : SemCfg).cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) (BitVec.toNat (1#32) * t.allocSize)) =
          .ok (LLVM2Lean.IR.MemInst.charged s.mem (({} : SemCfg).cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)) := by
        rw [LLVMKit.MemOps.charge_ok (by intro b h; rw [hb] at h; cases h)]; simp
      dsimp only
      rw [hch]
      have hLc' := hLc
      simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_mul] at hLc' ⊢
      rw [hLc']
    refine .inl ⟨μ', Maps.add x v l, ρ.push (.ptr (.val q)), σ', _, ⟨hle, ?_,
      ⟨hinv, hsb, Equiv.Ops.LiveBound.NoCopy.alloca hMc.nc hLc,
        Equiv.Ops.PtrFragCanon.alloca hMc.inv.rel hMc.canon hle dt 1 _ hv hr hLc,
        hμ' ▸ VAddrBound.alloca hMc.vab hMc.inv.rel.mapped hv hss (hv' ▸ hr) hLc haid (by
          simpa [h1] using hKey),
        MemF3.nofrag_alloca hMc.inv.wf hMc.nofrag hLc, ?_⟩, ?_, ?_,
      fun y t0 an0 md0 a0 aid0 hm hl => ?_, ?_,
      VFrameStep.alloca hv hr, LFrameStep.alloca hLc, ?_, ?_⟩, .alloca hrun .nil⟩
    · simpa [codeSlots, slotOf, Inst.resultTy] using hE'
    · -- `padG`: `μ.pad` is unchanged and the old records stay
      intro b0 o0 hp0
      rw [hμ'] at hp0
      obtain ⟨k0, hk0, hs0⟩ := hMc.padG b0 o0 hp0
      have hne : b0 ≠ q.blk := fun he => by
        rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0; cases hk0
      exact ⟨k0, show m2.meta? b0 = some k0 by rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0, hs0⟩
    · subst hμ' hv'
      exact localsLive4_alloca (m := LLVM2Lean.IR.MemInst.charged s.mem _) hL hle hMc.padG hLc x
    · -- `AllocaNew`: the one new aid is this `alloca`'s
      intro aid0 b0 base0 h0 h0'
      rw [hμ'] at h0'
      by_cases ha : aid0 = aid
      · subst ha
        simp only [MemMap.extend, Option.some.injEq, Prod.mk.injEq] at h0'
        obtain ⟨rfl, rfl⟩ := h0'
        obtain ⟨-, -, ⟨ad, hk⟩, hfr'⟩ := LLVM2Lean.IR.Mem.alloca_fresh hLc
        refine ⟨x, dt, anns, md, _, List.mem_singleton_self _, ?_, hk, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_⟩
        · rw [hv', Equiv.Sim.RMLaw.lookup_add]; simp
        · cases hh : m2.frames.head? with
          | none => simp [hh] at hfr'
          | some fr => exact ⟨fr, by simpa using hh, by simpa [hh] using hfr'⟩
        · rw [hμ']; simp only [MemMap.extend, ite_true]; exact hss.symm
        · show _ ∣ LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]
          have e : ∀ n : Nat, n = a → n ∣ a := fun n h => h ▸ Nat.dvd_refl _
          unfold Equiv.Corr.AlignRel at hal
          unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment
          revert hal
          cases Vellvm.Utils.ListUtil.find_option ann_align anns with
          | some y =>
            intro hal
            simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
              Vellvm.Semantics.Attributes.denote_int_syntax]
            simp only [Equiv.Corr.litInt] at hal
            apply e; omega
          | none =>
            intro hal
            simp only [List.mem_singleton] at hal
            subst hal
            simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none]
            exact declAlign_dvd_prefAlign ht hok.1 hsz
        · show 0 < LLVM2Lean.IR.alignOr t a
          simp only [LLVM2Lean.IR.alignOr, hpos, ite_false]; omega
      · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
    · -- `AllocaFresh`: `x` holds the fresh `aid`, unmapped by `μ` (`MemInv.alloca_sb'`)
      simp only [List.mem_singleton, Prod.mk.injEq, instr_id.IId.injEq] at hm
      obtain ⟨⟨rfl, -⟩, -⟩ := hm
      rw [hv', Equiv.Sim.RMLaw.lookup_add] at hl
      simp only [ite_true, Option.some.injEq, dvalue.DVALUE_Base.injEq,
        dvalue_base.DVALUE_Pointer.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hl
      obtain ⟨-, rfl⟩ := hl
      exact haid
    · -- `CodeKeep`: only `x` is defined; old records stay; the top frame gains the new block
      refine CodeKeep.add (fun b0 k0 hk0 => ?_) (fun fr0 h0 b0 hb0 => ?_)
        (fun hna => absurd rfl (hna dt anns))
      · have hk0' : (LLVM2Lean.IR.MemInst.charged s.mem (({} : SemCfg).cost.alloca (LLVM2Lean.IR.allocaStatic lb (.const (.int 32 1))) t.allocSize)).meta? b0 = some k0 := hk0
        have hne : b0 ≠ q.blk := fun he => by
          rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1] at hk0'; cases hk0'
        show m2.meta? b0 = some k0
        rw [LLVM2Lean.IR.Mem.meta?_alloca hLc hne]; exact hk0'
      · obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hLc
        have hf' : s.mem.frames = fr :: frs := hf
        rw [hf'] at h0; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h0
        subst h0
        exact ⟨_, by rw [hm']; rfl, List.mem_cons_of_mem _ hb0⟩
    · intro T O r va kv st hs1 hs2 _
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_alloca1 r x dt anns md va (fun _ => kv ()) st σ' v hne (by rw [hs1]; exact hr)
      rw [hs2] at this; exact this
    · refine ⟨fun call tm rest => ?_, ?_, ?_, ?_⟩
      · simp only [List.singleton_append]
        exact blockStep_alloca1 ({} : SemCfg) m call f fn lb tm ρ rest o s t a hb hmax q m2 hLc
      · -- `alloca` writes no byte (`byteAt_alloca`); `charged` keeps the contents
        intro b0 o0 q0 j0 as0 h0
        exact (LLVMKit.MemOps.byteAt_alloca hLc b0 o0).symm.trans h0
      · -- the one new aid lands on the fresh block, which reads as poison
        intro aid0 e h0 h0' o0 q0 j0 as0 hf
        rw [hμ'] at h0'
        by_cases ha : aid0 = aid
        · subst ha
          simp only [MemMap.extend, ite_true, Option.some.injEq] at h0'
          subst h0'
          have := LLVMKit.MemOps.byteAt_alloca_self hMc.inv.wf hLc o0
          rw [LLVMKit.MemOps.byteAt_alloca hLc] at this
          have hp0 : s.mem.byteAt q.blk o0 = LLVM2Lean.IR.Byte.poison := this
          simp only at hf
          rw [hp0] at hf
          simp [LLVM2Lean.IR.Byte.poison] at hf
        · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
      · -- the new local's leaf is the new stack block; old locals stay
        obtain ⟨-, -, k, hk, -, -, hks, -⟩ := LLVMKit.MemOps.alloca_new hLc
        intro y u hy hey addr' aid' hu
        rw [hv', Equiv.Sim.RMLaw.lookup_add] at hy
        by_cases hxy : x = y
        · subst hxy
          simp only [ite_true, Option.some.injEq] at hy
          subst hy
          cases hu
          refine .inr (.inr (.inl fun b0 base0 hb0 => ?_))
          rw [hμ'] at hb0
          simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb0
          obtain ⟨rfl, -⟩ := hb0
          exact ⟨k, hk, hks⟩
        · simp only [hxy, ite_false] at hy
          exact .inl ⟨y, u, addr', hy, hey, hu⟩

/-- **`instr_sim4A`, pinned, at every non-call instruction**: `WalkPin4Sim.instr_sim4AP` at store, load
and operations, `alloca_sim4P` at `alloca`. Premises: `RelF4.instr_sim4A`'s at `{}`, plus the block
lookup `hblk` that `instr_sim4AP` takes. -/
theorem instr_sim4AP_all {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} (f : FnId) (fn : Func) (lb : Label) (o : Orc) {b : Block}
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    (hblk : fn.blocks[lb]? = some b)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md i)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m y.2)
    (hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4AP m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [i] := by
  by_cases hna : ∀ dt anns, ins ≠ .INSTR_Alloca dt anns
  · exact Equiv.Whole.WalkPin4Sim.instr_sim4AP f fn lb o genv hblk hE hI hnc hna hF hN hw hL hxa hG
      hgo hP hM hNF hA hVf hfr
  · have hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id := by
      intro x hid hm; subst hid
      simp only [List.filterMap_append, slotOf, List.filterMap_cons, List.filterMap_nil] at hN
      exact (List.nodup_append.1 hN).2.2 x hm x (by simp) rfl
    cases hI with
    | call _ => exact absurd rfl (hnc _ _ _ _ _)
    | alloca ht hann hcount hal =>
      rename_i dt anns _ _ _ _
      have hF' : Equiv.Corr.memTyD dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
        simpa [Equiv.Corr.instrOkD4] using hF
      exact alloca_sim4P f fn lb o genv hE (.alloca ht hann hcount hal) hF' (hx _ rfl) hw hM hL
        hA hVf hfr
    | load => exact absurd hna (by simp)
    | store => exact absurd hna (by simp)
    | op => exact absurd hna (by simp)

/-- **`RelF4WalkPin.InstrSim4AP` holds** (the hypothesis of `walk_step4_instr_pin`). -/
theorem instrSim4AP_holds : Equiv.Whole.RelF4WalkPin.InstrSim4AP := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ f fn lb o _ genv _ _ _ _ hblk hE hI hnc hF hN hw _ hL hxa hG hgo hP hM hNF hA
    hVf hfr
  exact instr_sim4AP_all f fn lb o genv hblk hE hI hnc hF hN hw hL hxa hG hgo hP hM hNF hA hVf hfr

end Equiv.Whole.WalkPin4Alloca
