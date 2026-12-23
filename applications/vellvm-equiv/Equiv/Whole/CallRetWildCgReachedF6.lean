import Equiv.Whole.CallRetWildReachedF6
import Equiv.Whole.RunHypG8cgF6State
import Equiv.Whole.LdstLoadReachedF6

/-!
# A reached `wild := true` return on g8_callee_global (rule 6)

There are 8 wildcard `BYTE_Pointer` cells live at `@put`'s pop on `g8_callee_global.ll`: `@put`
stores the `inttoptr` of `@main`'s `ptrtoint` into the global `@gp`. This file uses
`CallRetWildReachedF6` with `@gp` in place of `@main`'s `%s` slot. The program is
`RunHypG8cgF6`'s `cgP` (`cg_facts`, `lower_cg`):

```
@gp = global ptr null
define void @put(i64 %x) {
  %p = inttoptr i64 %x to ptr
  store ptr %p, ptr @gp, align 8
  ret void                             ; <- xg, the pop
}
define i32 @main() {
  %a = alloca i32, align 4
  %x = ptrtoint ptr %a to i64
  call void @put(i64 %x)
  %q = load ptr, ptr @gp, align 8      ; <- x, the resume
  %y = ptrtoint ptr %q to i64
  %c = icmp eq i64 %y, %x
  br i1 %c, label %yes, label %no
yes: ret i32 7                         ; <- y, @main's own pop (or no: ret i32 9)
}
```

`cg_main_entry` reaches `@main`'s entry (`Reach6 cgP`, from `runV cgP`) with `@gp`'s slot: its
global binding `(ag, some [gaid])` and the 8 bytes from `ag` owned by `gaid`, which owns no other
byte, from `@gp`'s entry in the allocation table (`AInv`'s `Tab`, as in
`RunHypG8cgF6State.reach_gpAt`), carried through the varargs block (`ownPres_va`).
`g8cg_ret_wild_reached` runs the `alloca`, the `ptrtoint`, the call (`@put`'s entry), `@put`'s
`inttoptr` and its `store` to `@gp` (`VRun4_store_ok`, the address read from the globals), up to
`@put`'s `ret void` (`xg`), and takes the `ret` step (`VStep6`, `VStep.ret`) to `@main`'s resumed
position `x` (`drop 3`, the `load` from `@gp`). `@put` has no `alloca`, so the pop frees nothing and
`x`'s memory is `xg`'s. These two positions are also reached instances of `RunHypG8cgF6State`'s
`slotG_put_store`/`slotG_main_load` neighbourhood (the `store`'s position is passed on the way).

`g8cg_ret_wild` then gives, at the pop and at the resume, with `CallRetWildReachedF6`'s lemmas:

* **`true` holds.** `LockF6 μ σ m true` for every `μ` mapping `gaid` to `(b, ag)` whose other mapped
  ids own no `BYTE_Pointer` byte, and every well-formed `m` whose block `b` holds `A`'s address bits
  (`lockF6_true_of_cells`).
* **`false` fails.** `LockF6 μ σ m` (at `wild := false`) fails for every `μ` mapping `gaid`
  (`not_lockF6_false_of_cell`).
* **`RetMemPtrs6 … false` fails at the pop** for every `μ` with `gaid` not Vellvm-only and every
  `mem`: the `ret void`'s outcome is `xg`'s state, whose byte at `ag` carries the wildcard leaf
  `(A, none)`, which `MemLeafProv6 false` rejects and `MemLeafProv6 true` accepts.

`g8cg_main_ret_reached` continues from `x`: the `load` from `@gp` (`vload_run`: it returns
`(A, none)` and keeps the state), the `ptrtoint`, the `icmp`, the `br` and its jump to `%yes` or
`%no` (no `φ`s, no code), whose `ret i32` runs with no state change. `g8cg_main_ret_wild` gives
the same three facts at that last pop (`y`, no caller).

Scope. Only Vellvm's side is reached; `μ`, `m` and `mem` are quantified. An instantiation of
`CallDef6ResumeW true` at these pops remains open. Standard axioms only.
-/

namespace Equiv.Whole.CallRetWildCgReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypG8cgF6
open Equiv.Whole.RunHypG8csF6 (putName putName_ne_main hint_put)
open Equiv.Whole.ReachTwoFrameF6 (aId cId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId vstep6_instr Reach6.steps ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6CoverageCexRun (i64 aidBound_va)
open Equiv.Whole.F6PtrMixRun (locE yId nkS npS allocSt alloca_reach read_allocSt_out
  read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.LdstReachedF6 (aidBound_allocSt baseBytes_len_8)
open Equiv.Whole.CallRetWildReachedF6 (lockF6_true_of_cells not_lockF6_false_of_cell)

set_option maxRecDepth 100000 in
/-- **`@main`'s entry of g8_callee_global is reached** with `@put` bound, `AidBound`, and `@gp`'s
slot: `@gp` is bound to `(ag, some [gaid])`, in range and 8-aligned; `gaid` is issued, owns the 8
bytes from `ag` and no other byte (`AInv`'s table entry for `@gp`, carried through the varargs
block by `ownPres_va`, as in `RunHypG8cgF6State.reach_gpAt`). -/
theorem cg_main_entry : ∃ F x fv ag gaid, Reach6 cgP F x ∧ x.callers = [] ∧ x.top.code = cgMainB0.blk_code ∧
    x.top.term = cgMainB0.blk_term ∧ x.top.bmap = ocfg_map (blks (df_instrs cgMainDf)) ∧
    Maps.lookup putName (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function cgPutDf) ∧
    Equiv.Ops.MainEntryF4.AidBound x.st.1 ∧
    Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    0 ≤ ag.toInt ∧ ag.toInt + 8 ≤ 2 ^ 64 ∧ (8 : Int) ∣ ag.toInt ∧
    gaid.toNat ≤ x.st.1.state_provenance.toNat ∧
    (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + i)) = some (mb, some gaid)) ∧
    (∀ z mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (mb, some gaid) →
      ag.toInt ≤ z.toInt ∧ z.toInt < ag.toInt + 8) := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, hnP, hnM, -⟩ := cg_facts
  have hglob : (lower cgP).m_globals = [cgGp] := by rw [lower_cg, hgl]
  have hdefs : (lower cgP).m_definitions = [cgPutDf, cgMainDf] := by rw [lower_cg, hdf]
  have hba : mcfg_block_addresses (lower cgP) = [] := by rw [lower_cg]; decide +kernel
  have hni : ∀ d ∈ (lower cgP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_cg]; decide +kernel
  have hnd : (((lower cgP).m_declarations ++ (lower cgP).m_definitions.map df_prototype).map dc_name ++
      (lower cgP).m_globals.map (·.g_ident)).Nodup := by rw [lower_cg]; decide +kernel
  have hal : ∀ g ∈ (lower cgP).m_globals, g.g_alias = false := by rw [hglob]; decide +kernel
  have hv : ∀ g ∈ (lower cgP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [hglob]; decide +kernel
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_cg corrP_cg
  have hmain : cgMainDf ∈ (lower cgP).m_definitions := by rw [hdefs]; simp
  have hgmem : cgPutDf ∈ (lower cgP).m_definitions := by rw [hdefs]; simp
  obtain ⟨F, fv, a, s0, h1, hfv, -, -, -, -, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, hTab⟩, s1, ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [cgP] []) (lower cgP) cgMainDf rfl hba hnd
      hni hal hv hgi hmain hnM
  obtain ⟨s1', ra'⟩ := Equiv.Ops.MemInvInitF4.main_args_val
  obtain ⟨rfl, rfl⟩ := Equiv.Ops.MemInvInitF4.TopRet_det ra' ra
  have hV : Equiv.Ops.MemInvInitF4.VPre (lower cgP) s0 := ⟨s1', _, ra, rb⟩
  obtain ⟨fvg, hfvg, hlkg⟩ := htab_ cgPutDf hgmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV cgP = interpreter [string.ofString "todo"] (link_all [cgP] []) :=
    congrArg (fun a => interpreter [a] (link_all [cgP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args cgMainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm cgMainDf cgMainB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower cgP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨cgMainDf, cgMainB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : Equiv.Whole.GlueF4.GenvPin (lower cgP) s0 :=
    Equiv.Whole.EntryF6VEntryPin.genvPin_F6 hnd hal hv hgi hba hV
  have hR : Reach6 cgP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _,
      .inr ⟨Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  -- `@gp`'s table entry
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hV).1.choose_spec.keys
  have hlb := lowBound_cg
  obtain ⟨hid, hty, -, -, -, -⟩ := cgGp_facts
  have hm : (gpId, ptrT) ∈
      Equiv.Ops.MainEntryF4.declTab ((lower cgP).m_declarations ++
        (lower cgP).m_definitions.map df_prototype) ++
      Equiv.Ops.MainEntryF4.globTab (lower cgP).m_globals := by
    rw [hglob]
    refine List.mem_append_right _ ?_
    simp [Equiv.Ops.MainEntryF4.globTab, hid, hty]
  obtain ⟨c', aid', hl', hpos, hali, hprv, how⟩ := hTab.1 _ hm
  have hrng := hTab.2.2.2 _ hm c' aid' hl'
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
    decide +kernel
  rw [hss] at how hrng
  obtain ⟨mb7, hmb7⟩ := how 7 (by decide)
  have hlt := (hK _ _ hmb7).2
  simp only [Z.toInt_ofInt] at hlt
  have hpa : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment.toNat = 8 := by
    decide +kernel
  unfold Equiv.Ops.MainEntryF4.Aligned at hali
  rw [hpa] at hali
  have hdv : 8 ∣ c'.toInt.toNat := by
    rw [← hali]; exact LLVM2Lean.IR.alignTo_dvd _ _ (by decide)
  -- the varargs block: bytes kept, new bytes of provenance `+ 1`
  obtain ⟨hkeep, hnew⟩ := Equiv.Whole.F6Mutations.ownPres_va _ hal' hst
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal'
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst
  injection hva with hva
  rw [← hva] at hS'
  have hp2 := Equiv.Whole.FnF4AggI64RunHypPtr0.store_prov σ1 _ _ _ _ hS'
  have hp1 : σ1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance := by
    rw [← hσ1]; rfl
  have hp : σ2.state_provenance.toNat = s0.1.state_provenance.toNat + 1 := by
    rw [hp2, hp1]; exact Equiv.Bridge.Num.N_succ_toNat _
  refine ⟨F, x0, fvg, c', aid', hR, rfl, rfl, rfl, rfl, by rw [← hnP]; exact hfvg, hlkg,
    aidBound_va _ hAB hal' hst, hl', by omega, by omega, by omega, ?_, ?_, ?_⟩
  · show aid'.toNat ≤ σ2.state_provenance.toNat
    omega
  · intro j hj
    obtain ⟨mb, hmb⟩ := how j hj
    have h2 := hkeep _ _ hmb
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) _ = some (mb, some aid')
    revert h2
    cases read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (c'.toInt + j)) with
    | none => intro h2; cases h2
    | some b => intro h2; obtain ⟨b1, b2⟩ := b; cases h2; exact ⟨b1, rfl⟩
  · intro z mb hz
    change read_byte_raw_mem (Equiv.Ops.memV σ2) z = _ at hz
    cases h0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) z with
    | none =>
      have := hnew z mb aid' hz h0
      omega
    | some b =>
      have h2 := hkeep _ _ h0
      rw [hz] at h2
      obtain ⟨b1, b2⟩ := b
      simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      exact hrng z b1 h0

open Equiv.Whole.GlueF6Step (RetMemPtrs6)
open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6 MemLeafProv6)

set_option maxRecDepth 100000 in
/-- **g8_callee_global's run reaches `@put`'s pop and `@main`'s resume** with `@gp`'s 8 bytes the
cells `BYTE_Pointer (A, none) j` owned by `@gp`'s id `gaid`, which owns no other `BYTE_Pointer`
byte; `xg`'s `ret void` runs with no state change, and the pop keeps the memory. -/
theorem g8cg_ret_wild_reached : ∃ (F : FTab) (xg x : VPos) (cl : VCaller) (A ag : Z) (gaid : N),
    Reach6 cgP F xg ∧ xg.callers = [cl] ∧ xg.top.code = [] ∧ xg.top.term = cgPutB0.blk_term ∧
    RunsTo F (denote_terminator xg.top.term) xg.st (.inr Vellvm.Semantics.Denotation.NONE) xg.st ∧
    VStep6 (lower cgP) F xg x ∧ Equiv.Ops.memV x.st.1 = Equiv.Ops.memV xg.st.1 ∧ Reach6 cgP F x ∧
    x.callers = [] ∧ x.top = cl.frm ∧ x.top.code = cgMainB0.blk_code.drop 3 ∧
    Maps.lookup gpId (globals xg.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV xg.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    Equiv.Bridge.InRange64 (A, none) ∧
    (∀ z p k, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (BYTE_Pointer p k, some gaid) →
      ag.toInt ≤ z.toInt ∧ z.toInt < ag.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - ag.toInt).toNat) ∧
    (8 : Int) ∣ ag.toInt ∧ x.top.bmap = ocfg_map (blks (df_instrs cgMainDf)) ∧ x.top.term = cgMainB0.blk_term ∧
    ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) := by
  obtain ⟨hdf, -, hdecl, hfP, -, -, hnP, -, -, -, -, -, ⟨mdI, mdS, hpc⟩, m1, m2, mdC, m4, m5, m6, hmc⟩ := cg_facts
  obtain ⟨-, -, hmdC⟩ := Equiv.Whole.RunHypG8cgF6State.callPut_md
  obtain ⟨iidT, mdT, hpt⟩ := Equiv.Whole.RunHypG8cgF6State.put_term
  obtain ⟨F, x, fv, ag, gaid, hR, hcs, hx, hxt, hbm, hfv, hlk, hAB, hgp, h0, h8, hdv, hgle, hown0, hrng0⟩ :=
    cg_main_entry
  have hgmem : cgPutDf ∈ (lower cgP).m_definitions := by rw [lower_cg, hdf]; simp
  have hdecl' : (lower cgP).m_declarations = [] := by rw [lower_cg]; exact hdecl
  have hmdC' : metadata_range mdC = none := by
    obtain ⟨md, c, hd, hmd⟩ := Equiv.Whole.RunHypG8cgF6State.callPut_md
    rw [hmc] at hd
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨⟨-, rfl⟩, -⟩ := hd
    exact hmd
  rw [hmc] at hx
  -- `%a = alloca i32`
  obtain ⟨l1, hR1⟩ := alloca_reach hR aId i32 [al4] 4 m1 _ hx rfl rfl rfl
  have hAB1 := aidBound_allocSt x.st aId i32 4 hAB
  have hg1 : globals (allocSt x.st aId i32 4) = globals x.st := rfl
  generalize hst1 : allocSt x.st aId i32 4 = st1 at hR1 hAB1 hg1
  have hla : Maps.lookup aId (locals st1) = some (DVALUE_Base (DVALUE_Pointer (nkS x.st 4, some [npS x.st]))) := by
    rw [← hst1]; simp only [allocSt, locals_withLocals]; rw [Equiv.Sim.RMLaw.lookup_add_eq]
  -- `%x = ptrtoint ptr %a to i64`
  obtain ⟨i, r2⟩ := ptrtoint_local_step F xId aId m2 x.top.va st1 _ hla
  let s3 := withLocals st1 (Maps.add xId (DVALUE_Base (DVALUE_I 64 i)) (locals st1))
  let cR : code dtyp :=
    [((IId qId, INSTR_Load ptrT (ptrT, gpE) [al8]), m4),
     ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m5),
     ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m6)]
  have hcR : cR = cgMainB0.blk_code.drop 3 := by rw [hmc]; rfl
  let x3 : VPos := ⟨{ x.top with code := callPut1 mdC :: cR }, x.callers, s3, l1⟩
  have hR3 : Reach6 cgP F x3 :=
    Reach6.steps hR1 (.step (vstep6_instr (q := lower cgP) _ _ _ x.callers st1 s3 l1 l1 rfl rfl r2 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `call void @put(i64 %x)`
  let args : List ((dtyp × exp dtyp) × List param_attr) := [((i64, locE xId), [])]
  let dvs : List dvalue := [DVALUE_Base (DVALUE_I 64 i)]
  have hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (locals x3.st) (some p.1.1) p.1.2) = some dvs := by
    simp [args, dvs, x3, s3, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
      Equiv.Sim.RMLaw.lookup_add_eq]
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower cgP) F x3 (IVoid 0) (DTYPE_Base DTYPE_Void) args [] mdC cR
    cgPutDf cgPutB0 (string% "put") fv dvs rfl hnP hint_put rfl rfl hdvs
    (by show Maps.lookup putName (globals st1) = _; rw [hg1]; exact hfv) hlk hgmem hfP
  have stc := (⟨.inl ⟨hc.1, fun i c h => by
      injection h with h1; subst h1; exact ⟨hni_put, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower cgP) F x3 _)
  let caller : VCaller := ⟨{ x3.top with code := cR }, Equiv.Sim.Call.callPost (IVoid 0) (DTYPE_Base DTYPE_Void) [] mdC, s3⟩
  let fr1 := entryFrm cgPutDf cgPutB0 (some (callVa s3))
  let sg := callSt s3 cgPutDf (Equiv.Sim.Call.callArgs args dvs)
  have hR4 : Reach6 cgP F ⟨fr1, caller :: x.callers, sg, l1⟩ := Reach6.steps hR3 (.step stc (.refl _))
  -- `%p = inttoptr i64 %x to ptr` in `@put`
  have hxg : atomVal (locals sg) (some i64) (locE xId) = some (DVALUE_Base (DVALUE_I 64 i)) :=
    Equiv.Whole.RunHypG8cgF6State.lookup_callSt_put s3 i64 _
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let sg1 := withLocals sg (Maps.add pId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals sg))
  let c2 : code dtyp := [((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, gpE) [al8]), mdS)]
  have hR5 : Reach6 cgP F ⟨{ fr1 with code := c2 }, caller :: x.callers, sg1, l1⟩ :=
    Reach6.steps hR4 (.step (vstep6_instr (q := lower cgP) fr1 _ _ (caller :: x.callers) sg sg1 l1 l1
      (by show cgPutB0.blk_code = _; rw [hpc]) rfl (inttoptr_step F pId (locE xId) mdI fr1.va sg i hxg) rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `store ptr %p, ptr @gp`
  have hgs1 : Maps.lookup gpId (globals sg1) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) := by
    show Maps.lookup gpId (globals st1) = _; rw [hg1]; exact hgp
  have hmem1 : Equiv.Ops.memV sg1.1 = Equiv.Ops.memV st1.1 := rfl
  have hown : ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV sg1.1)
      (Z.ofInt (ag.toInt + j)) = some (mb, some gaid) := by
    intro j hj
    obtain ⟨mb, hmb⟩ := hown0 j hj
    refine ⟨mb, ?_⟩
    rw [hmem1, ← hst1, read_allocSt_out x.st aId i32 4 _ (Equiv.Whole.F6RunHypInst.lt_nk hmb 4)]
    exact hmb
  let sg2 : FusedS := (Equiv.Ops.VState.setMem sg1.1 (Equiv.Ops.setRange (Equiv.Ops.memV sg1.1) gaid ag.toInt
      (Equiv.Whole.F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer (A, none)))), sg1.2)
  have hsm := Equiv.Whole.F6Mutations.store_base_eq DTYPE_Pointer (DVALUE_Pointer (A, none)) sg1.1 ag gaid
    (by rw [Equiv.Whole.F6Mutations.ss_ptr]; exact hown)
  have rS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, gpE) [al8]), mdS) fr1.va)
      sg1 () sg2 := by
    intro T O r _ k
    exact Equiv.Sim.InstrF4Mem.VRun4_store_ok r 0 ptrT (locE pId) gpE [al8] mdS fr1.va k sg1 _ _ _
      (by simp [sg1, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, Equiv.Sim.RMLaw.lookup_add_eq])
      hgs1 (by intro h; cases h) (Equiv.Whole.F6Mutations.hal8 ag gaid hdv _)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hsm)
  let xg : VPos := ⟨{ fr1 with code := [] }, caller :: x.callers, sg2, l1⟩
  have hRg : Reach6 cgP F xg :=
    Reach6.steps hR5 (.step (vstep6_instr (q := lower cgP) { fr1 with code := c2 } _ [] (caller :: x.callers)
      sg1 sg2 l1 l1 rfl rfl rS rfl ⟨rfl, rfl⟩ rfl) (.refl _))
  have hs6 : ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV sg2.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid) := by
    intro j hj
    rw [read_setRange_in _ _ _ _ j (by rw [baseBytes_ptr_len]; exact hj), baseBytes_ptr_get]
  -- `ret void` back into `@main`: `@put`'s memory frame is empty, so the pop frees nothing
  have hret : RunsTo F (denote_terminator xg.top.term) sg2 (.inr Vellvm.Semantics.Denotation.NONE) sg2 := by
    intro T O r _ k
    rw [show xg.top.term = cgPutB0.blk_term from rfl, hpt, VRun_term_ret_void]
    exact .refl _
  have hfr : sg2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc caller.st.1.state_memory_stack.Memory_stack_frame_stack initial_frame := rfl
  let s4 := Equiv.Sim.Call.callWrite (IVoid 0) Vellvm.Semantics.Denotation.NONE (retSt s3 sg2 initial_frame)
  have hk : RunsTo F (caller.kV (.inr Vellvm.Semantics.Denotation.NONE)) (retSt caller.st sg2 initial_frame) () s4 := by
    intro T O r _ k
    exact Equiv.Sim.Call.VRun_call_post r (IVoid 0) (DTYPE_Base DTYPE_Void) [] mdC rfl rfl hmdC' k
      (retSt s3 sg2 initial_frame) Vellvm.Semantics.Denotation.NONE
  have str : VStep6 (lower cgP) F xg ⟨caller.frm, x.callers, s4, l1⟩ := by
    refine ⟨.inl ⟨VStep.ret _ caller x.callers sg2 sg2 s4 l1 Vellvm.Semantics.Denotation.NONE initial_frame rfl hret hfr hk, ?_, ?_⟩, ?_⟩
    · intro i c h; cases h
    · intro i c h; cases h
    · rfl
  have hRx : Reach6 cgP F ⟨caller.frm, x.callers, s4, l1⟩ := Reach6.steps hRg (.step str (.refl _))
  refine ⟨F, xg, _, caller, A, ag, gaid, hRg, by simp [xg, hcs], rfl, rfl, hret, str, rfl, hRx, hcs, rfl,
    hcR, hgs1, hgs1, hs6, hs6, Equiv.Bridge.Int.unsigned_range 64 i, ?_, hdv, hbm, hxt, i, ?_⟩
  rotate_left
  · show Maps.lookup xId (Maps.add xId _ (locals st1)) = _
    exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  intro z p k h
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
    change read_byte_raw_mem (Equiv.Ops.memV st1.1) z = _ at h
    rw [← hst1] at h
    change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) _ = _ at h
    rw [Equiv.Ops.MainEntryF4.read_alloc] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      have e := h.2
      have h2 := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
      have e' : gaid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
        first | exact e.symm | exact e | (injection e with e; first | exact e.symm | exact e)
      rw [e'] at hgle
      omega
    · exact absurd (hrng0 z _ h) (by omega)

/-- **A reached `wild := true` return on g8_callee_global**.
Vellvm's run reaches `@put`'s `ret void` (`xg`, one caller frame `cl`, `@main`'s) and steps
(`VStep6`, the `ret` arm) to `@main`'s resumed position `x`, the `load` from `@gp` (`drop 3`). At both,
`@gp` is bound to `(ag, some [gaid])` and its 8 bytes are `BYTE_Pointer (A, none) j` owned by `gaid`:
`@put` stored its `inttoptr` result there. Then, for every `μ`/`m` as in `CallRetWildReachedF6.g8cs_ret_wild`:

* `LockF6 μ σ m true` holds at the pop (`xg`) and at the resume (`x`);
* `LockF6 μ σ m` (at `wild := false`) fails at both, for every `μ` mapping `gaid` and every `m`;
* `RetMemPtrs6 … false` fails at `xg` for every `μ` with `gaid` not Vellvm-only and every `mem`:
  the `ret`'s own outcome is `xg`'s state, whose byte at `ag` has the wildcard leaf, which
  `MemLeafProv6 false` rejects, while `MemLeafProv6 true` accepts it. -/
theorem g8cg_ret_wild : ∃ (F : FTab) (xg x : VPos) (cl : VCaller) (A ag : Z) (gaid : N),
    Reach6 cgP F xg ∧ xg.callers = [cl] ∧ xg.top.code = [] ∧ xg.top.term = cgPutB0.blk_term ∧
    VStep6 (lower cgP) F xg x ∧ Reach6 cgP F x ∧ x.callers = [] ∧ x.top = cl.frm ∧
    x.top.code = cgMainB0.blk_code.drop 3 ∧
    Maps.lookup gpId (globals xg.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    Maps.lookup gpId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV xg.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    (∀ (y : VPos), y = xg ∨ y = x →
      ∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf gaid = some (b, ag) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ gaid →
        read_byte_raw_mem (Equiv.Ops.memV y.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ y.st.1 m true) ∧
    (∀ (y : VPos), y = xg ∨ y = x →
      ∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf gaid = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ y.st.1 m) ∧
    MemLeafProv6 true (A, none) ∧ ¬ MemLeafProv6 false (A, none) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (mem : LLVM2Lean.IR.Mem), ¬ Equiv.Bridge.VOnly μ.ι μ.vo gaid →
      ¬ RetMemPtrs6 (lower cgP) F μ xg mem false) := by
  obtain ⟨F, xg, x, cl, A, ag, gaid, hRg, hcl, hcg, htg, hret, str, hmem, hRx, hcx, htop, hcode, hgg, hgx,
    hsg, hsx, hA, hkey, -, -, -, -⟩ := g8cg_ret_wild_reached
  have hkeyg : ∀ z p k, read_byte_raw_mem (Equiv.Ops.memV xg.st.1) z = some (BYTE_Pointer p k, some gaid) →
      ag.toInt ≤ z.toInt ∧ z.toInt < ag.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - ag.toInt).toNat := by
    rw [← hmem]; exact hkey
  have hlf : ¬ MemLeafProv6 false (A, none) := by
    rintro (⟨aid, h⟩ | h) <;> cases h
  refine ⟨F, xg, x, cl, A, ag, gaid, hRg, hcl, hcg, htg, str, hRx, hcx, htop, hcode, hgg, hgx, hsg, hsx,
    ?_, ?_, .inr (.inr rfl), hlf, ?_⟩
  · rintro y (rfl | rfl)
    · exact lockF6_true_of_cells _ A ag gaid hA hkeyg
    · exact lockF6_true_of_cells _ A ag gaid hA hkey
  · rintro y (rfl | rfl)
    · exact not_lockF6_false_of_cell _ A _ gaid (hsg 0 (by decide))
    · exact not_lockF6_false_of_cell _ A _ gaid (hsx 0 (by decide))
  · intro μ mem hvo hR
    have hL := hR _ _ hret
    have hb := hL.byte (a := Z.ofInt (ag.toInt + (0 : Nat))) (hsg 0 (by decide))
      (fun k hk => by cases hk; exact hvo)
    exact hlf (hb.1 (A, none) (by simp [Equiv.Whole.MemPtrsF6Defs.mbPtrs]))

/-! ## `@main`'s own return: the wild cells reach the program's last `ret` -/

set_option maxRecDepth 10000 in
theorem main_tail_facts : (∃ m4 m5 m6, cgMainB0.blk_code.drop 3 =
      [((IId qId, INSTR_Load ptrT (ptrT, gpE) [al8]), m4),
       ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m5),
       ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m6)] ∧
      Equiv.Corr.loadMdNone m4 = true) ∧
    (∃ iid l1 l2 md, cgMainB0.blk_term = ((iid, TERM_Br (DTYPE_Base (DTYPE_I 1), locE cId) l1 l2), md) ∧
      RM.find l1 (ocfg_map (blks (df_instrs cgMainDf))) = some cgYesB ∧
      RM.find l2 (ocfg_map (blks (df_instrs cgMainDf))) = some cgNoB) ∧
    cgYesB.blk_phis = [] ∧ cgNoB.blk_phis = [] ∧ cgYesB.blk_code = [] ∧ cgNoB.blk_code = [] := by
  refine ⟨⟨_, _, _, by unfold cgMainB0 cgMainDf cgV; rfl, by with_unfolding_all rfl⟩,
    ⟨_, _, _, _, by unfold cgMainB0 cgMainDf cgV; rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold cgYesB cgMainDf cgV; rfl
  · unfold cgNoB cgMainDf cgV; rfl
  · unfold cgYesB cgMainDf cgV; rfl
  · unfold cgNoB cgMainDf cgV; rfl
  · unfold cgYesB cgMainDf cgV; rfl
  · unfold cgNoB cgMainDf cgV; rfl

set_option maxRecDepth 10000 in
theorem ret_term_val (l : Vellvm.Semantics.Handlers.local_env) :
    (∃ iid dt e md v, cgYesB.blk_term = ((iid, TERM_Ret (dt, e)), md) ∧ atomVal l (some dt) e = some v) ∧
    (∃ iid dt e md v, cgNoB.blk_term = ((iid, TERM_Ret (dt, e)), md) ∧ atomVal l (some dt) e = some v) :=
  ⟨⟨_, _, _, _, _, by unfold cgYesB cgMainDf cgV; rfl, rfl⟩,
    ⟨_, _, _, _, _, by unfold cgNoB cgMainDf cgV; rfl, rfl⟩⟩

theorem icmp_i64 (j i : Vellvm.Numeric.Integers.bit_int 64) : ∃ c,
    Vellvm.Semantics.Operations.Compare.eval_icmp false .Eq i64 (DVALUE_Base (DVALUE_I 64 j))
      (DVALUE_Base (DVALUE_I 64 i)) = Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 1 c)) := by
  have hE := Equiv.Ops.eval_int_icmp_bits false icmp.Eq 64 j i
  simp only [Vellvm.Semantics.Operations.Compare.eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base]
  split
  · rw [hE]; exact ⟨_, rfl⟩
  · rename_i hne _; exact absurd rfl hne

set_option maxRecDepth 100000 in
/-- **g8_callee_global's run reaches `@main`'s own `ret`** (`%yes` or `%no`, no caller) from the
resume `x` of `g8cg_ret_wild_reached`: the `load` from `@gp` (`vload_run`: it returns `(A, none)`
and keeps the state), `ptrtoint`, `icmp`, the `br` and its jump. Memory is `x`'s throughout, so
`@gp`'s 8 cells are still `BYTE_Pointer (A, none) j` owned by `gaid`, and the `ret` runs to a value
with no state change. -/
theorem g8cg_main_ret_reached : ∃ (F : FTab) (y : VPos) (A ag : Z) (gaid : N),
    Reach6 cgP F y ∧ y.callers = [] ∧ y.top.code = [] ∧
    (y.top.term = cgYesB.blk_term ∨ y.top.term = cgNoB.blk_term) ∧
    (∃ v, RunsTo F (denote_terminator y.top.term) y.st (.inr v) y.st) ∧
    Maps.lookup gpId (globals y.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV y.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    Equiv.Bridge.InRange64 (A, none) ∧
    (∀ z p k, read_byte_raw_mem (Equiv.Ops.memV y.st.1) z = some (BYTE_Pointer p k, some gaid) →
      ag.toInt ≤ z.toInt ∧ z.toInt < ag.toInt + 8 ∧ p = (A, none) ∧
        k = N.ofNat (z.toInt - ag.toInt).toNat) := by
  obtain ⟨F, xg, x, cl, A, ag, gaid, -, -, -, -, -, -, -, hRx, hcx, -, hcode, -, hgx, -, hsx, hA, hkey,
    hdv, hbm, hxt, i, hxi⟩ := g8cg_ret_wild_reached
  obtain ⟨⟨m4, m5, m6, hd3, hmd4⟩, ⟨iidB, l1, l2, mdB, htB, hf1, hf2⟩, hpy, hpn, hcy, hcn⟩ := main_tail_facts
  rw [hd3] at hcode
  -- `%q = load ptr, ptr @gp`
  have hld := Equiv.Whole.LdstLoadReachedF6.vload_run x.st.1 ag gaid (A, none) hsx
  let s1 := withLocals (x.st.1, x.st.2) (Maps.add qId (DVALUE_Base (DVALUE_Pointer (A, none))) (locals x.st))
  have rL : RunsTo F (denote_instr ((IId qId, INSTR_Load ptrT (ptrT, gpE) [al8]), m4) x.top.va) x.st () s1 := by
    intro T O r _ k
    exact Equiv.Sim.InstrF4Mem.VRun4_load_ok r qId ptrT ptrT gpE [al8] m4 x.top.va k x.st _ _ _ hmd4
      (show Maps.lookup gpId (globals x.st) = _ from hgx) (Equiv.Whole.F6Mutations.hal8 ag gaid hdv _)
      (by rw [Equiv.Ops.memM_interp_eq_runMemE, hld]; rfl)
  have hR1 : Reach6 cgP F ⟨{ x.top with code := _ }, x.callers, s1, x.log⟩ :=
    Reach6.steps hRx (.step (vstep6_instr (q := lower cgP) x.top _ _ x.callers x.st s1 x.log x.log hcode rfl rL rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%y = ptrtoint ptr %q to i64`
  obtain ⟨j, r2⟩ := ptrtoint_local_step F yId qId m5 x.top.va s1 (A, none)
    (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  let s2 := withLocals s1 (Maps.add yId (DVALUE_Base (DVALUE_I 64 j)) (locals s1))
  have hR2 : Reach6 cgP F ⟨{ x.top with code := _ }, x.callers, s2, x.log⟩ :=
    Reach6.steps hR1 (.step (vstep6_instr (q := lower cgP) _ _ _ x.callers s1 s2 x.log x.log rfl rfl r2 rfl
      ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `%c = icmp eq i64 %y, %x`
  obtain ⟨c, hc⟩ := icmp_i64 j i
  have hy : Maps.lookup yId (locals s2) = some (DVALUE_Base (DVALUE_I 64 j)) := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hx : Maps.lookup xId (locals s2) = some (DVALUE_Base (DVALUE_I 64 i)) := by
    show Maps.lookup xId (Maps.add yId _ (Maps.add qId _ (locals x.st))) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide), Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hxi
  have hop : opVal (locals s2) (OP_ICmp false .Eq i64 (locE yId) (locE xId)) =
      some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 1 c))) := by
    simp only [opVal, atomVal, hy, hx]
    rw [← hc]; rfl
  let s3 := withLocals s2 (Maps.add cId (DVALUE_Base (DVALUE_I 1 c)) (locals s2))
  have hR3 : Reach6 cgP F ⟨{ x.top with code := [] }, x.callers, s3, x.log⟩ :=
    Reach6.steps hR2 (.step (vstep6_instr (q := lower cgP) _ _ _ x.callers s2 s3 x.log x.log rfl rfl
      (Equiv.Whole.RunHypF3Flags23.op_run F cId _ m6 x.top.va s2 _ hop) rfl ⟨rfl, rfl⟩ rfl) (.refl _))
  -- `br i1 %c, label %yes, label %no`
  let tgt := if Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one then l1 else l2
  have hbr : RunsTo F (denote_terminator x.top.term) s3 (.inl tgt) s3 := by
    intro T O r _ k
    rw [hxt, htB]
    exact Equiv.Sim.VInstr.VRun_term_br r iidB _ _ l1 l2 mdB k s3 c (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  have hfb : ∃ b, RM.find tgt x.top.bmap = some b ∧ (b = cgYesB ∨ b = cgNoB) := by
    rw [hbm]; dsimp only [tgt]; split
    · exact ⟨_, hf1, .inl rfl⟩
    · exact ⟨_, hf2, .inr rfl⟩
  obtain ⟨b, hfind, hb⟩ := hfb
  have hphi : b.blk_phis = [] := by rcases hb with rfl | rfl <;> assumption
  have hcb : b.blk_code = [] := by rcases hb with rfl | rfl <;> assumption
  have rP : RunsTo F (denote_phis x.top.cur b.blk_phis) s3 () (withLocals s3 (addAll (locals s3) [])) := by
    intro T O r _ k
    exact Equiv.Sim.TermF4.VRun_phis4 r _ _ k s3 [] (by rw [hphi]; rfl)
  let y : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, b.blk_code, b.blk_term⟩, x.callers,
    withLocals s3 (addAll (locals s3) []), x.log⟩
  have stj : VStep6 (lower cgP) F ⟨{ x.top with code := [] }, x.callers, s3, x.log⟩ y := by
    refine ⟨.inl ⟨VStep.jump { x.top with code := [] } x.callers s3 s3 _ x.log tgt b rfl hbr hfind rP, ?_, ?_⟩, rfl⟩
    · intro i c h; cases h
    · intro i c h; cases h
  have hRy : Reach6 cgP F y := Reach6.steps hR3 (.step stj (.refl _))
  have hterm : y.top.term = cgYesB.blk_term ∨ y.top.term = cgNoB.blk_term := by
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨F, y, A, ag, gaid, hRy, hcx, hcb, hterm, ?_, hgx, hsx, hA, hkey⟩
  obtain ⟨⟨iy, dy, ey, mdy, vy, hty, hvy⟩, ⟨iN, dN, eN, mdN, vN, htN, hvN⟩⟩ := ret_term_val (locals y.st)
  rcases hterm with h | h
  · refine ⟨vy, ?_⟩
    intro T O r _ k
    rw [h, hty]; exact Equiv.Sim.VInstr.VRun_term_ret r _ _ _ _ k _ _ hvy
  · refine ⟨vN, ?_⟩
    intro T O r _ k
    rw [h, htN]; exact Equiv.Sim.VInstr.VRun_term_ret r _ _ _ _ k _ _ hvN

/-- **A reached `wild := true` return at `@main`'s own `ret`** on g8_callee_global (the
program's last pop, no caller): `@gp`'s 8 cells are still `BYTE_Pointer (A, none) j` owned by
`gaid`. For every `μ`/`m` as in `g8cg_ret_wild`, `LockF6 μ σ m true` holds there and `LockF6 μ σ m`
(at `wild := false`) fails. `RetMemPtrs6 … false` fails for every `μ` with `gaid` not Vellvm-only
and every `mem`, and `MemLeafProv6` rejects the wildcard leaf at `false` and accepts it at `true`. -/
theorem g8cg_main_ret_wild : ∃ (F : FTab) (y : VPos) (A ag : Z) (gaid : N),
    Reach6 cgP F y ∧ y.callers = [] ∧ y.top.code = [] ∧
    (y.top.term = cgYesB.blk_term ∨ y.top.term = cgNoB.blk_term) ∧
    Maps.lookup gpId (globals y.st) = some (DVALUE_Base (DVALUE_Pointer (ag, some [gaid]))) ∧
    (∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV y.st.1) (Z.ofInt (ag.toInt + j)) =
      some (BYTE_Pointer (A, none) (N.ofNat j), some gaid)) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId),
      μ.ι.blockOf gaid = some (b, ag) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ gaid →
        read_byte_raw_mem (Equiv.Ops.memV y.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      Equiv.Whole.RelF6.LockF6 μ y.st.1 m true) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) e, μ.ι.blockOf gaid = some e →
      ¬ Equiv.Whole.RelF6.LockF6 μ y.st.1 m) ∧
    MemLeafProv6 true (A, none) ∧ ¬ MemLeafProv6 false (A, none) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (mem : LLVM2Lean.IR.Mem), ¬ Equiv.Bridge.VOnly μ.ι μ.vo gaid →
      ¬ RetMemPtrs6 (lower cgP) F μ y mem false) := by
  obtain ⟨F, y, A, ag, gaid, hR, hc, hcode, hterm, ⟨v, hret⟩, hg, hs, hA, hkey⟩ := g8cg_main_ret_reached
  have hlf : ¬ MemLeafProv6 false (A, none) := by
    rintro (⟨aid, h⟩ | h) <;> cases h
  refine ⟨F, y, A, ag, gaid, hR, hc, hcode, hterm, hg, hs,
    fun μ m b hμ hoth hw hm => lockF6_true_of_cells _ A ag gaid hA hkey μ m b hμ hoth hw hm,
    fun μ m e he => not_lockF6_false_of_cell _ A _ gaid (hs 0 (by decide)) μ m e he,
    .inr (.inr rfl), hlf, ?_⟩
  intro μ mem hvo hRM
  have hL := hRM _ _ hret
  have hb := hL.byte (a := Z.ofInt (ag.toInt + (0 : Nat))) (hs 0 (by decide))
    (fun k hk => by cases hk; exact hvo)
  exact hlf (hb.1 (A, none) (by simp [Equiv.Whole.MemPtrsF6Defs.mbPtrs]))

end Equiv.Whole.CallRetWildCgReachedF6
