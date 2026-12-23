import Equiv.Whole.RunHypG8csF6
import Equiv.Whole.LdstReachedF6
import Equiv.Whole.GlueF6Step

/-!
# A reached `wild := true` return on g8_callee_store (rule 6)

At `@put`'s pop on `g8_callee_store.ll` there are 8
wildcard `BYTE_Pointer` cells live in `@main`'s frame. There `LockF6 … false` fails and `… true`
holds, so the `wild := true` resume path (`CallDef6ResumeW true`, the pop lemmas of `TermStepF6`)
is load-bearing. This file is a reached instance of it.

The program is `g8_callee_store.ll` (`fixtures/f6-g8/`; `RunHypG8csF6`'s `csP`, `cs_facts`, `lower_cs`, `modF4_cs`):

```
define void @put(ptr %s, i64 %x) {
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr %s, align 8
  ret void                             ; <- xg, the pop
}
define i32 @main() {
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  %x = ptrtoint ptr %a to i64
  call void @put(ptr %s, i64 %x)
  %q = load ptr, ptr %s, align 8       ; <- x, the resume
  ...
}
```

`g8cs_ret_wild_reached` runs Vellvm's own run (`Reach6`, from `runV csP`) from `@main`'s entry
(`cs_main_entry`) through the two `alloca`s, the `ptrtoint`, the `call` (`@put`'s entry), `@put`'s
`inttoptr` and `store`, up to `@put`'s `ret void` (`xg`), and takes the `ret` step (`VStep6`,
`VStep.ret`) to `@main`'s resumed position `x`. The pop frees `@put`'s memory frame, which is empty
(`@put` has no `alloca`), so `x`'s memory is `xg`'s. The per-step lemmas are the ones
`LdstReachedF6.g7_store_reached` and `RunHypG8csF6` use; no new two-frame reach is written.

`g8cs_ret_wild` then gives, at the pop and at the resume:

* **`true` holds.** `LockF6 μ σ m true` for every `μ` mapping `%s`'s id `said` to `(b, sa)` whose
  other mapped ids own no `BYTE_Pointer` byte, and every well-formed `m` whose block `b` holds `A`'s
  address bits (`lockF6_true_of_cells`, `g7_store_reached`'s proof over any state).
* **`false` fails.** `LockF6 μ σ m` (at `wild := false`) fails for every `μ` mapping `said` and
  every `m` (`not_lockF6_false_of_cell`).
* **`RetMemPtrs6 … false` fails at the pop** for every `μ` with `said` not Vellvm-only and every
  `mem`. `RetMemPtrs6` quantifies over the `ret`'s outcomes. `ret void`'s outcome is `xg`'s own state,
  whose byte at `sa` carries the wildcard leaf `(A, none)`: `MemLeafProv6 false` rejects it, and
  `MemLeafProv6 true` accepts it.

Scope. Only Vellvm's side is reached. The LLVM2Lean memory `m`/`mem` and the map `μ` are
quantified, not reached, as in `LdstReachedF6` and `WildPairsF6JumpReached`. Remaining:
an instantiation of `CallDef6ResumeW true` itself at this pop, which needs a reached `R_F6 … true` and
the LLVM2Lean run; the template is `ReachRF6G7.g7_rf6_reached`: the F6 entry,
`R_F6.toWild`, `reach_driver6`, carried through the call); and `g8_callee_global.ll`'s pops (the callee's and `@main`'s).
Standard axioms only.
-/

namespace Equiv.Whole.CallRetWildReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypG8csF6
open Equiv.Whole.ReachTwoFrameF6 (aId cId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6CoverageCexRun (i64 aidBound_va)
open Equiv.Whole.F6PtrMixRun (locE yId nkS npS szT allocSt storePSt alloca_reach storeP_reach read_allocSt_in
  read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.LdstReachedF6 (aidBound_allocSt baseBytes_len_8)

set_option maxRecDepth 10000 in
/-- The facts of g8_callee_store this file reads besides `cs_facts`: `@put`'s parameters, its
`ret void`, and the call's metadata (no `!range`). -/
theorem rw_facts : df_args csPutDf = [sId, xId] ∧
    (∃ iid mdT, csPutB0.blk_term = ((iid, TERM_Ret_void), mdT)) ∧
    ∃ m1 m2 m3 mdC m5 m6 m7, metadata_range mdC = none ∧ csMainB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), m1),
       ((IId sId, INSTR_Alloca ptrT [al8]), m2),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
       callPut mdC,
       ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m5),
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m6),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m7)] :=
  ⟨by unfold csPutDf csV; rfl, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, by decide, rfl⟩

theorem hni_put : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global putName) : exp dtyp) = none := by decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of g8_callee_store is reached, with `@put` bound in the global environment
and `AidBound` (as `ReachTwoFrameF6.g8_main_entry` with `F6CoverageCexRun.reach6_main0_entry_ab`). -/
theorem cs_main_entry : ∃ F x fv, Reach6 csP F x ∧ x.callers = [] ∧ x.top.code = csMainB0.blk_code ∧
    x.top.term = csMainB0.blk_term ∧ Maps.lookup putName (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function csPutDf) ∧
    Equiv.Ops.MainEntryF4.AidBound x.st.1 := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, hnG, hnM, -⟩ := cs_facts
  have hM := modF4_cs
  have hba : mcfg_block_addresses (lower csP) = [] := by rw [lower_cs]; decide +kernel
  have hmain : csMainDf ∈ (lower csP).m_definitions := by rw [lower_cs, hdf]; simp
  have hgmem : csPutDf ∈ (lower csP).m_definitions := by rw [lower_cs, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, -⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [csP] []) (lower csP) csMainDf rfl hba
      hM.nodup (by rw [lower_cs]; decide +kernel) (by rw [lower_cs, hgl]; decide)
      (by rw [lower_cs, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvg, hfvg, hlkg⟩ := htab_ csPutDf hgmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV csP = interpreter [string.ofString "todo"] (link_all [csP] []) :=
    congrArg (fun a => interpreter [a] (link_all [csP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args csMainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm csMainDf csMainB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower csP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨csMainDf, csMainB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower csP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 csP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, fvg, hR, rfl, rfl, rfl, by rw [← hnG]; exact hfvg, hlkg, aidBound_va _ hAB hal' hst⟩

open Equiv.Whole.GlueF6Step (RetMemPtrs6)
open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6 MemLeafProv6)

/-! ## The lock and `MemPtrsLive6` at the pop -/

/-- **`LockF6 … true` from eight wildcard cells** (the proof of `LdstReachedF6.g7_store_reached`, over
any Vellvm state): if `said`'s `BYTE_Pointer` bytes are exactly the eight `BYTE_Pointer (A, none) j`
at `sa + j`, `A` is in range, `μ` maps `said` to `(b, sa)` and no other mapped id owns a
`BYTE_Pointer` byte, then `LockF6 μ σ m true` holds for every well-formed `m` whose block `b` holds
`A`'s address bits. -/
theorem lockF6_true_of_cells (σ : Equiv.Bridge.VState) (A sa : Z) (said : N)
    (hA : Equiv.Bridge.InRange64 (A, none))
    (hkey : ∀ z p k, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (BYTE_Pointer p k, some said) →
      sa.toInt ≤ z.toInt ∧ z.toInt < sa.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - sa.toInt).toNat)
    (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
    (hμ : μ.ι.blockOf said = some (b, sa))
    (hoth : ∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
      read_byte_raw_mem (Equiv.Ops.memV σ) z ≠ some (BYTE_Pointer p k, some aid))
    (hw : m.Wf)
    (hm : ∀ i : Nat, i < 8 → m.byteAt b i = .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) :
    Equiv.Whole.RelF6.LockF6 μ σ m true := by
  have hsaid : ∀ z p k aid e, read_byte_raw_mem (Equiv.Ops.memV σ) z = some (BYTE_Pointer p k, some aid) →
      μ.ι.blockOf aid = some e → aid = said ∧ e = (b, sa) := by
    intro z p k aid e h he
    by_cases hs : aid = said
    · subst hs; rw [hμ] at he; exact ⟨rfl, (Option.some.inj he).symm⟩
    · exact absurd h (hoth aid e z p k he hs)
  refine ⟨fun z p k aid e h he => ?_, Equiv.Ops.FragsIn.of_wf hw, fun z p k aid b' base kk h he _ _ => ?_⟩
  · obtain ⟨rfl, -⟩ := hsaid z p k aid e h he
    obtain ⟨-, -, rfl, -⟩ := hkey z p k h
    exact hA
  · obtain ⟨rfl, he'⟩ := hsaid z p k aid _ h he
    cases he'
    obtain ⟨h1, h2, rfl, rfl⟩ := hkey z p k h
    refine ⟨fun hn => absurd rfl hn, fun _ => ?_⟩
    rw [Equiv.Bridge.Num.N_toNat_ofNat]
    exact hm _ (by omega)

/-- **`LockF6 … false` fails at a wildcard cell**: a byte `BYTE_Pointer (A, none) 0` owned by a mapped
`said` breaks `PtrBytesOk false`, which asks `p.2 ≠ none`. -/
theorem not_lockF6_false_of_cell (σ : Equiv.Bridge.VState) (A z : Z) (said : N)
    (h0 : read_byte_raw_mem (Equiv.Ops.memV σ) z = some (BYTE_Pointer (A, none) (N.ofNat 0), some said))
    (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e (he : μ.ι.blockOf said = some e) :
    ¬ Equiv.Whole.RelF6.LockF6 μ σ m := fun hL =>
  (hL.1 _ (A, none) _ _ e h0 he).2 rfl

set_option maxRecDepth 100000 in
theorem g8cs_ret_wild_reached : ∃ (F : FTab) (xg x : VPos) (cl : VCaller) (A sa : Z) (said : N),
    Reach6 csP F xg ∧ xg.callers = [cl] ∧ xg.top.code = [] ∧ xg.top.term = csPutB0.blk_term ∧
    RunsTo F (denote_terminator xg.top.term) xg.st (.inr Vellvm.Semantics.Denotation.NONE) xg.st ∧
    VStep6 (lower csP) F xg x ∧ Equiv.Ops.memV x.st.1 = Equiv.Ops.memV xg.st.1 ∧ Reach6 csP F x ∧ x.callers = [] ∧ x.top = cl.frm ∧
    x.top.code = csMainB0.blk_code.drop 4 ∧
    Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV xg.st.1) (Z.ofInt (sa.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some said)) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (sa.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some said)) ∧
    Equiv.Bridge.InRange64 (A, none) ∧
    (∀ z p k, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (BYTE_Pointer p k, some said) →
      sa.toInt ≤ z.toInt ∧ z.toInt < sa.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - sa.toInt).toNat) := by
  obtain ⟨hdf, -, hdecl, hfP, -, -, hnP, -, -, -, -, -, ⟨mdI, mdS, hpc⟩, -⟩ := cs_facts
  obtain ⟨hpargs, ⟨iidT, mdT, hpt⟩, m1, m2, m3, mdC, m5, m6, m7, hmdC, hmc⟩ := rw_facts
  obtain ⟨F, x, fv, hR, hcs, hx, hxt, hfv, hlk, hAB⟩ := cs_main_entry
  have hgmem : csPutDf ∈ (lower csP).m_definitions := by rw [lower_cs, hdf]; simp
  have hdecl' : (lower csP).m_declarations = [] := by rw [lower_cs]; exact hdecl
  rw [hmc] at hx
  have s8 : szT ptrT = 8 := by decide +kernel
  -- the two `alloca`s
  obtain ⟨l1, hR1⟩ := alloca_reach hR aId i32 [al4] 4 m1 _ hx rfl rfl rfl
  obtain ⟨l2, hR2⟩ := alloca_reach hR1 sId ptrT [al8] 8 m2 _ rfl rfl rfl rfl
  have hAB1 := aidBound_allocSt x.st aId i32 4 hAB
  have hg2 : globals (allocSt (allocSt x.st aId i32 4) sId ptrT 8) = globals x.st := rfl
  generalize hst1 : allocSt x.st aId i32 4 = st1 at hR1 hR2 hAB1 hg2
  generalize hst2 : allocSt st1 sId ptrT 8 = st2 at hR2 hg2
  have hla : Maps.lookup aId (locals st2) = some (DVALUE_Base (DVALUE_Pointer (nkS x.st 4, some [npS x.st]))) := by
    rw [← hst2, ← hst1]
    simp only [allocSt, locals_withLocals]
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_eq]
  have hls2 : Maps.lookup sId (locals st2) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    rw [← hst2]; simp only [allocSt, locals_withLocals]; rw [Equiv.Sim.RMLaw.lookup_add_eq]
  -- `%x = ptrtoint ptr %a to i64`
  obtain ⟨i, r3⟩ := ptrtoint_local_step F xId aId m3 x.top.va st2 _ hla
  let s3 := withLocals st2 (Maps.add xId (DVALUE_Base (DVALUE_I 64 i)) (locals st2))
  let cR : code dtyp :=
    [((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m5),
     ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m6),
     ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m7)]
  have hcR : cR = csMainB0.blk_code.drop 4 := by rw [hmc]; rfl
  let x3 : VPos := ⟨{ x.top with code := callPut mdC :: cR }, x.callers, s3, l2⟩
  have hR3 : Reach6 csP F x3 :=
    Reach6.steps hR2 (.step (vstep6_instr (q := lower csP) _ _ _ x.callers st2 s3 l2 l2 rfl rfl r3 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `call void @put(ptr %s, i64 %x)`
  let args : List ((dtyp × exp dtyp) × List param_attr) := [((ptrT, locE sId), []), ((i64, locE xId), [])]
  let dvs : List dvalue := [DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1])), DVALUE_Base (DVALUE_I 64 i)]
  have hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (locals x3.st) (some p.1.1) p.1.2) = some dvs := by
    simp [args, dvs, x3, s3, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
      Equiv.Sim.RMLaw.lookup_add_eq, Equiv.Sim.RMLaw.lookup_add_ne _ _ (show xId ≠ sId by decide), hls2]
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower csP) F x3 (IVoid 0) (DTYPE_Base DTYPE_Void) args [] mdC cR
    csPutDf csPutB0 (string% "put") fv dvs rfl hnP hint_put rfl rfl hdvs
    (by show Maps.lookup putName (globals st2) = _; rw [hg2]; exact hfv) hlk hgmem hfP
  have stc := (⟨.inl ⟨hc.1, fun i c h => by
      injection h with h1; subst h1; exact ⟨hni_put, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower csP) F x3 _)
  let caller : VCaller := ⟨{ x3.top with code := cR }, Equiv.Sim.Call.callPost (IVoid 0) (DTYPE_Base DTYPE_Void) [] mdC, s3⟩
  let fr1 := entryFrm csPutDf csPutB0 (some (callVa s3))
  let sg := callSt s3 csPutDf (Equiv.Sim.Call.callArgs args dvs)
  have hR4 : Reach6 csP F ⟨fr1, caller :: x.callers, sg, l2⟩ := Reach6.steps hR3 (.step stc (.refl _))
  -- `%p = inttoptr i64 %x to ptr` in `@put`
  have hxg : atomVal (locals sg) (some i64) (locE xId) = some (DVALUE_Base (DVALUE_I 64 i)) := by
    show Maps.lookup xId (argFrame csPutDf _).stack_vars = _
    simp [argFrame, hpargs, Equiv.Sim.Call.callArgs, args, dvs, Equiv.Sim.RMLaw.lookup_add_eq,
      Equiv.Sim.RMLaw.lookup_add_ne _ _ (show sId ≠ xId by decide)]
  have hsg : Maps.lookup sId (locals sg) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    show Maps.lookup sId (argFrame csPutDf _).stack_vars = _
    simp [argFrame, hpargs, Equiv.Sim.Call.callArgs, args, dvs, Equiv.Sim.RMLaw.lookup_add_eq]
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let sg1 := withLocals sg (Maps.add pId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals sg))
  have hR5 : Reach6 csP F ⟨{ fr1 with code := _ }, caller :: x.callers, sg1, l2⟩ :=
    Reach6.steps hR4 (.step (vstep6_instr (q := lower csP) fr1 _ _ (caller :: x.callers) sg sg1 l2 l2
      (by show csPutB0.blk_code = _; rw [hpc]) rfl (inttoptr_step F pId (locE xId) mdI fr1.va sg i hxg) rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `store ptr %p, ptr %s` into `@main`'s slot
  have hlp : Maps.lookup pId (locals sg1) = some (DVALUE_Base (DVALUE_Pointer (A, none))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hls : Maps.lookup sId (locals sg1) = some (DVALUE_Base (DVALUE_Pointer (nkS st1 8, some [npS st1]))) := by
    show Maps.lookup sId (Maps.add pId _ (locals sg)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hsg
  have hown : ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV sg1.1)
      (Z.ofInt ((nkS st1 8).toInt + j)) = some (mb, some (npS st1)) := by
    intro j hj
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st2.1) _ = _
    rw [← hst2]; exact read_allocSt_in st1 sId ptrT 8 j (by rw [s8]; exact hj)
  have hR6 := storeP_reach hR5 0 pId sId mdS [] rfl (A, none) _ _ hlp hls
    (Equiv.Whole.RunHypF3frExamples.nk_dvd8 _) hown
  generalize hsg2 : storePSt sg1 (nkS st1 8) (npS st1) (A, none) = sg2 at hR6
  have hs6 : ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV sg2.1) (Z.ofInt ((nkS st1 8).toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some (npS st1)) := by
    intro j hj
    rw [← hsg2, read_setRange_in _ _ _ _ j (by rw [baseBytes_ptr_len]; exact hj), baseBytes_ptr_get]
  -- `ret void` back into `@main`: `@put`'s memory frame is empty, so the pop frees nothing
  let xg : VPos := ⟨{ fr1 with code := [] }, caller :: x.callers, sg2, l2⟩
  have hRg : Reach6 csP F xg := hR6
  have hret : RunsTo F (denote_terminator xg.top.term) sg2 (.inr Vellvm.Semantics.Denotation.NONE) sg2 := by
    intro T O r _ k
    rw [show xg.top.term = csPutB0.blk_term from rfl, hpt, VRun_term_ret_void]
    exact .refl _
  have hfr : sg2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc caller.st.1.state_memory_stack.Memory_stack_frame_stack initial_frame := by
    rw [← hsg2]; rfl
  let s4 := Equiv.Sim.Call.callWrite (IVoid 0) Vellvm.Semantics.Denotation.NONE (retSt s3 sg2 initial_frame)
  have hk : RunsTo F (caller.kV (.inr Vellvm.Semantics.Denotation.NONE)) (retSt caller.st sg2 initial_frame) () s4 := by
    intro T O r _ k
    exact Equiv.Sim.Call.VRun_call_post r (IVoid 0) (DTYPE_Base DTYPE_Void) [] mdC rfl rfl hmdC k
      (retSt s3 sg2 initial_frame) Vellvm.Semantics.Denotation.NONE
  have str : VStep6 (lower csP) F xg ⟨caller.frm, x.callers, s4, l2⟩ := by
    refine ⟨.inl ⟨VStep.ret _ caller x.callers sg2 sg2 s4 l2 Vellvm.Semantics.Denotation.NONE initial_frame rfl hret hfr hk, ?_, ?_⟩, ?_⟩
    · intro i c h; cases h
    · intro i c h; cases h
    · rfl
  have hRx : Reach6 csP F ⟨caller.frm, x.callers, s4, l2⟩ := Reach6.steps hRg (.step str (.refl _))
  refine ⟨F, xg, _, caller, A, nkS st1 8, npS st1, hRg, by simp [xg, hcs], rfl, rfl, hret, str, rfl, hRx, hcs, rfl,
    hcR, ?_, hs6, ?_, ?_, ?_⟩
  · show Maps.lookup sId (locals s3) = _
    show Maps.lookup sId (Maps.add xId _ (locals st2)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]; exact hls2
  · intro j hj
    exact hs6 j hj
  · exact Equiv.Bridge.Int.unsigned_range 64 i
  · intro z p k h
    change read_byte_raw_mem (Equiv.Ops.memV sg2.1) z = _ at h
    rw [← hsg2] at h
    change read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) z = _ at h
    rw [Equiv.Ops.find_setRange] at h
    split at h
    · rename_i hin
      rw [baseBytes_len_8] at hin
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [baseBytes_ptr_get] at h
      injection h.1 with e1 e2
      exact ⟨hin.1, hin.2, e1.symm, e2.symm⟩
    · rename_i hout
      rw [baseBytes_len_8] at hout
      change read_byte_raw_mem (Equiv.Ops.memV st2.1) z = _ at h
      rw [← hst2] at h
      change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _ at h
      rw [Equiv.Ops.MainEntryF4.read_alloc] at h
      split at h
      · rename_i hin
        rw [Equiv.Ops.MainEntryF4.alloc_bytes_len] at hin
        have hlen : (Vellvm.Utils.ListUtil.concat_acc
            (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes ptrT))).length = 8 := by decide +kernel
        have hk : (nkS st1 8).toInt = (Vellvm.Semantics.Handlers.next_key_with_alignment
            st1.fst.state_memory_stack.Memory_stack_memory 8).toInt := rfl
        have hsz : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := s8
        omega
      · have h1 := hAB1 z _ _ h
        have h2 := Equiv.Ops.next_provenance_toNat_gt st1.1.state_provenance
        exact absurd h1 (by simp only [npS] at h2 ⊢; omega)


/-- **A reached `wild := true` return on g8_callee_store**. Vellvm's
run reaches `@put`'s `ret void` (`xg`, one caller frame `cl`, `@main`'s) and steps (`VStep6`, the
`ret` arm) to `@main`'s resumed position `x`, after the `call`. At both, `%s`'s 8 bytes in `@main`'s
frame are `BYTE_Pointer (A, none) j` owned by `%s`'s id `said`: `@put` stored its `inttoptr` result there.
Then, for every `μ`/`m` as in `LdstReachedF6.g7_store_reached`:

* `LockF6 μ σ m true` holds at the pop (`xg`) and at the resume (`x`);
* `LockF6 μ σ m` (at `wild := false`) fails at both, for every `μ` mapping `said` and every `m`;
* `RetMemPtrs6 … false` fails at `xg` for every `μ` with `said` not Vellvm-only and every `mem`: the
  `ret`'s own outcome is `xg`'s state, whose byte at `sa` has the wildcard leaf, which
  `MemLeafProv6 false` rejects, while `MemLeafProv6 true` accepts it. -/
theorem g8cs_ret_wild : ∃ (F : FTab) (xg x : VPos) (cl : VCaller) (A sa : Z) (said : N),
    Reach6 csP F xg ∧ xg.callers = [cl] ∧ xg.top.code = [] ∧ xg.top.term = csPutB0.blk_term ∧
    VStep6 (lower csP) F xg x ∧ Reach6 csP F x ∧ x.callers = [] ∧ x.top = cl.frm ∧
    x.top.code = csMainB0.blk_code.drop 4 ∧
    Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (sa, some [said]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV xg.st.1) (Z.ofInt (sa.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some said)) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (sa.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some said)) ∧
    (∀ (y : VPos), y = xg ∨ y = x →
      ∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (Equiv.Ops.memV y.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ y.st.1 m true) ∧
    (∀ (y : VPos), y = xg ∨ y = x →
      ∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf said = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ y.st.1 m) ∧
    MemLeafProv6 true (A, none) ∧ ¬ MemLeafProv6 false (A, none) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (mem : LLVM2Lean.IR.Mem), ¬ Equiv.Bridge.VOnly μ.ι μ.vo said →
      ¬ RetMemPtrs6 (lower csP) F μ xg mem false) := by
  obtain ⟨F, xg, x, cl, A, sa, said, hRg, hcl, hcg, htg, hret, str, hmem, hRx, hcx, htop, hcode, hls,
    hsg, hsx, hA, hkey⟩ := g8cs_ret_wild_reached
  have hkeyg : ∀ z p k, read_byte_raw_mem (Equiv.Ops.memV xg.st.1) z = some (BYTE_Pointer p k, some said) →
      sa.toInt ≤ z.toInt ∧ z.toInt < sa.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - sa.toInt).toNat := by
    rw [← hmem]; exact hkey
  have hlf : ¬ MemLeafProv6 false (A, none) := by
    rintro (⟨aid, h⟩ | h) <;> cases h
  refine ⟨F, xg, x, cl, A, sa, said, hRg, hcl, hcg, htg, str, hRx, hcx, htop, hcode, hls, hsg, hsx,
    ?_, ?_, .inr (.inr rfl), hlf, ?_⟩
  · rintro y (rfl | rfl)
    · exact lockF6_true_of_cells _ A sa said hA hkeyg
    · exact lockF6_true_of_cells _ A sa said hA hkey
  · rintro y (rfl | rfl)
    · exact not_lockF6_false_of_cell _ A _ said (hsg 0 (by decide))
    · exact not_lockF6_false_of_cell _ A _ said (hsx 0 (by decide))
  · intro μ mem hvo hR
    have hL := hR _ _ hret
    have hb := hL.byte (a := Z.ofInt (sa.toInt + (0 : Nat))) (hsg 0 (by decide))
      (fun k hk => by cases hk; exact hvo)
    exact hlf (hb.1 (A, none) (by simp [Equiv.Whole.MemPtrsF6Defs.mbPtrs]))

end Equiv.Whole.CallRetWildReachedF6
