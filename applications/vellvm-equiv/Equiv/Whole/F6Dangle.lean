import Equiv.Whole.F6Mutations
import Equiv.Whole.RelF3Lock
import Equiv.Whole.FnF4AggI64RunHypPtr0

namespace Equiv.Whole.F6Dangle
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.GlueF4 (GenvPin)
open Equiv.Whole.RunHypF3Reach (xId ptrT c42 i32 al4 nk_dvd4 hal4 alloca_step store_step alloca_al)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# rule 6: the NoDanglingObs mutation `dangle_stack.ll`

Clause 5 (`NoDanglingObs`) has a proved mutation where the two semantics disagree.
`dangle_stack.ll` is that program (D-0001): `@f` returns the address of
its own `alloca`, and `@main` loads through it after the return. Vellvm's `ret` frees `@f`'s frame,
so the load is UB. LLVM2Lean keeps the block and reads poison.

- `ds_entry`: `@main`'s entry is reached (`Reach6`), with `@f` bound in the global environment
  and `AidBound` on the state (every live byte's allocation id is at most the provenance counter).
- `dangle_stack_reach_bad`: the `call @f`, the `alloca`/`store` in `@f` and the `ret` are `VStep6`
  steps. At the `load` that follows, `%p` evaluates to `@f`'s pointer `(addr, aid)`, and
  `¬ VLiveAid aid` holds. `@f`'s four bytes are removed by `free_frame_memory`, and every other
  byte is older, so its id is at most the counter before the call, which is below `aid`.
- `not_noDanglingObs_dangle_stack : ¬ NoDanglingObs dangle_stackP`.

All proofs use only the three standard axioms (propext, Classical.choice, Quot.sound).
`dangle_load.ll` (UB on both sides, the `free` step through `FreeOk`) is still deferred
(`F6Mutations`' module doc).
-/

set_option maxRecDepth 100000 in
theorem modF4_ds : Equiv.Ops.MemInvInitF4.ModF4 (lower dangle_stackP) dangle_stackM where
  globals := by rw [lower_dangle_stack]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_dangle_stack]; decide +kernel
  nodup := by rw [lower_dangle_stack]; decide +kernel
  noKernel := by decide +kernel

def dsF : definition dtyp (cfg dtyp) := dangle_stackV.m_definitions[0]!
def dsM : definition dtyp (cfg dtyp) := dangle_stackV.m_definitions[1]!
def dsFB0 : block dtyp := (blks (df_instrs dsF))[0]!
def dsMB0 : block dtyp := (blks (df_instrs dsM))[0]!
abbrev pId : raw_id := Name (string% "p")
abbrev vId : raw_id := Name (string% "v")

set_option maxRecDepth 10000 in
theorem ds_facts : dangle_stackV.m_definitions = [dsF, dsM] ∧ dangle_stackV.m_globals = [] ∧
    dangle_stackV.m_declarations = [] ∧
    RM.find (init (df_instrs dsF)) (ocfg_map (blks (df_instrs dsF))) = some dsFB0 ∧
    RM.find (init (df_instrs dsM)) (ocfg_map (blks (df_instrs dsM))) = some dsMB0 ∧
    df_args dsM = [] ∧ dc_name (df_prototype dsF) = Name (string% "f") ∧
    dc_name (df_prototype dsM) = Name (string.ofString "main") ∧
    (∃ mdA mdS mdT, dsFB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS)] ∧
      dsFB0.blk_term = ((IVoid 1, TERM_Ret (ptrT, EXP_Ident (ID_Local xId))), mdT)) ∧
    ∃ mdC mdL, metadata_range mdC = none ∧ dsMB0.blk_code =
      [((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "f")))) [] [] []), mdC),
       ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local pId)) [al4]), mdL)] :=
  ⟨by unfold dsF dsM dangle_stackV; rfl, rfl, rfl, rfl, rfl, by unfold dsM dangle_stackV; rfl,
    by unfold dsF dangle_stackV; rfl, by rw [Equiv.Sim.VMainF1.main_str]; unfold dsM dangle_stackV; rfl,
    ⟨_, _, _, rfl, rfl⟩, _, _, by decide, rfl⟩


theorem hint_f : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "f") = none := by decide +kernel

theorem hni_f : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel

set_option maxRecDepth 100000 in
theorem ds_entry : ∃ F x fv, Reach6 dangle_stackP F x ∧ x.top.code = dsMB0.blk_code ∧
    Maps.lookup (Name (string% "f")) (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function dsF) ∧
    Equiv.Ops.MainEntryF4.AidBound x.st.1 := by
  obtain ⟨hdf, hgl, hdecl, hfF, hfM, hargs, hnF, hnM, -, -⟩ := ds_facts
  have hM := modF4_ds
  have hba : mcfg_block_addresses (lower dangle_stackP) = [] := by rw [lower_dangle_stack]; decide +kernel
  have hmain : dsM ∈ (lower dangle_stackP).m_definitions := by rw [lower_dangle_stack, hdf]; simp
  have hfmem : dsF ∈ (lower dangle_stackP).m_definitions := by rw [lower_dangle_stack, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, -⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [dangle_stackP] []) (lower dangle_stackP) dsM rfl hba
      hM.nodup (by rw [lower_dangle_stack]; decide +kernel) (by rw [lower_dangle_stack, hgl]; decide)
      (by rw [lower_dangle_stack, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvf, hfvf, hlkf⟩ := htab_ dsF hfmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV dangle_stackP = interpreter [string.ofString "todo"] (link_all [dangle_stackP] []) :=
    congrArg (fun a => interpreter [a] (link_all [dangle_stackP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args dsM) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm dsM dsMB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower dangle_stackP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨dsM, dsMB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower dangle_stackP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 dangle_stackP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  refine ⟨F, x0, fvf, hR, rfl, by rw [← hnF]; exact hfvf, hlkf, ?_⟩
  -- `AidBound σ2`: the varargs block's bytes carry `s0.prov + 1`, which is `σ2`'s provenance
  obtain ⟨hkeep, hnew⟩ := ownPres_va _ hal' hst
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal'
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst
  injection hva with hva
  rw [← hva] at hS'
  have hp2 := Equiv.Whole.FnF4AggI64RunHypPtr0.store_prov σ1 _ _ _ _ hS'
  have hp1 : σ1.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance := by
    rw [← hσ1]; rfl
  have hp : σ2.state_provenance.toNat = s0.1.state_provenance.toNat + 1 := by
    rw [hp2, hp1]; exact Equiv.Bridge.Num.N_succ_toNat _
  intro z mb a hz
  change read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some a) at hz
  show a.toNat ≤ σ2.state_provenance.toNat
  rw [hp]
  cases h0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) z with
  | none => have := hnew z mb a hz h0; omega
  | some b =>
    have h2 := hkeep z b h0
    rw [hz] at h2
    obtain ⟨b1, b2⟩ := b
    simp only [Option.map_some, Option.some.injEq] at h2
    subst h2
    have := hAB z b1 a h0; omega

/-- `RunHypF3Reach.store_base` with the stored state explicit: `F6Mutations.store_base_eq` with
the bytes left abstract (`F6Mutations.baseBytes`). -/
theorem store_base_eq (dtb : dtyp_base) (dv : dvalue_base) (σ : state) (a : Z) (aid : N)
    (hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    ∃ bs : List Vellvm.Semantics.MemoryBytes.memory_byte,
      bs.length = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Base dtb)
        (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ =
        Ret (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs), ()) :=
  ⟨F6Mutations.baseBytes dtb dv, by simp only [F6Mutations.baseBytes, List.length_map, List.length_range],
    F6Mutations.store_base_eq dtb dv σ a aid hown⟩

set_option maxRecDepth 100000 in
/-- **dangle_stack.ll reaches a dangling load**. -/
theorem dangle_stack_reach_bad : ∃ F x, Reach6 dangle_stackP F x ∧ BadDangling F x := by
  obtain ⟨hdf, -, hdecl, hfF, -, -, hnF, -, ⟨mdA, mdS, mdT, hcF, htF⟩, ⟨mdC, mdL, hmdC, hcM⟩⟩ := ds_facts
  obtain ⟨F, x, fv, hR, hx, hfv, hlk, hAB⟩ := ds_entry
  have hfmem : dsF ∈ (lower dangle_stackP).m_definitions := by rw [lower_dangle_stack, hdf]; simp
  have hdecl' : (lower dangle_stackP).m_declarations = [] := by rw [lower_dangle_stack]; exact hdecl
  let cL : code dtyp := [((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local pId)) [al4]), mdL)]
  have hcode : x.top.code = ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "f")))) [] [] []), mdC) :: cL := by
    rw [hx, hcM]
  -- the call of `@f`
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower dangle_stackP) F x (IId pId) ptrT [] [] mdC cL dsF dsFB0
    (string% "f") fv [] hcode hnF hint_f rfl rfl rfl hfv hlk hfmem hfF
  have hni : GlueF4.libIntr? ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "f")))) [] [] []), mdC) = none := by
    exact hni_f
  have st0 := (⟨.inl ⟨hc.1, fun i c h => by
      rw [hcode] at h; injection h with h1; subst h1; exact ⟨hni, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower dangle_stackP) F x _)
  let caller : VCaller := ⟨{ x.top with code := cL }, Equiv.Sim.Call.callPost (IId pId) ptrT [] mdC, x.st⟩
  let fr1 := entryFrm dsF dsFB0 (some (callVa x.st))
  let s := callSt x.st dsF (Equiv.Sim.Call.callArgs [] [])
  -- the alloca of `%x`
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) fr1.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA fr1.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  let cS : code dtyp := [((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS)]
  have st1 := vstep6_instr (q := lower dangle_stackP) fr1 _ cS (caller :: x.callers) s s1 x.log log1
    (by show dsFB0.blk_code = _; rw [hcF]) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the store of 42
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨bs, hbs, hst⟩ := store_base_eq (DTYPE_I 32) dv42 σ1 addr aid hown
  let σ2 := Equiv.Ops.VState.setMem σ1 (Equiv.Ops.setRange (Equiv.Ops.memV σ1) aid addr.toInt bs)
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) fr1.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS fr1.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower dangle_stackP) { fr1 with code := cS } _ [] (caller :: x.callers) s1 (σ2, s1.2)
    log1 log1 rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  -- the `ret ptr %x` back into `@main`, which frees `@f`'s frame
  let bytes := Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))
  have hL : bytes.length = 4 := by
    show bytes.length = 4
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len]; decide +kernel
  let fm : Vellvm.Semantics.Implementations.Memory.Frame := (Equiv.Bridge.allocPtrs aid addr bytes.length).reverse ++ []
  let s2 : FusedS := (σ2, s1.2)
  have hfr : s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc caller.st.1.state_memory_stack.Memory_stack_frame_stack fm := by
    show σ1.state_memory_stack.Memory_stack_frame_stack = _
    rw [← hσ1]
    exact congrArg Vellvm.Semantics.Implementations.Memory.Memory_stack_frame_stack
      (Equiv.Bridge.add_all_to_frame_snoc (Equiv.Bridge.allocPtrs aid addr bytes.length) _
        x.st.1.state_memory_stack.Memory_stack_frame_stack initial_frame _)
  let s3 := Equiv.Sim.Call.callWrite (IId pId) pv (retSt x.st s2 fm)
  have hret : RunsTo F (denote_terminator dsFB0.blk_term) s2 (.inr pv) s2 := by
    intro T O r _ k
    rw [htF]
    exact VRun_term_ret r _ _ _ _ k s2 pv hlp
  have hk : RunsTo F (caller.kV (.inr pv)) (retSt caller.st s2 fm) () s3 := by
    intro T O r _ k
    exact Equiv.Sim.Call.VRun_call_post r (IId pId) ptrT [] mdC rfl rfl hmdC k (retSt x.st s2 fm) pv
  have st3 : VStep6 (lower dangle_stackP) F ⟨{ { fr1 with code := cS } with code := [] }, caller :: x.callers, s2, log1⟩
      ⟨caller.frm, x.callers, s3, log1⟩ := by
    refine ⟨.inl ⟨VStep.ret _ caller x.callers s2 s2 s3 log1 pv fm rfl hret hfr hk, ?_, ?_⟩, rfl⟩
    · intro i c h; cases h
    · intro i c h; cases h
  have hR3 : Reach6 dangle_stackP F ⟨caller.frm, x.callers, s3, log1⟩ :=
    Reach6.steps hR (.step st0 (.step st1 (.step st2 (.step st3 (.refl _)))))
  refine ⟨F, _, hR3, (ptrT, EXP_Ident (ID_Local pId)), pv, addr, aid, ?_, ?_, rfl, ?_⟩
  · simp [headAccessOps, headAccess, GlueF4.headMemIntr, caller, cL]
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  · -- `aid`'s bytes are gone: `@f`'s frame is freed, and no older byte carries `aid`
    have hin : ∀ z : Z, addr.toInt ≤ z.toInt → z.toInt < addr.toInt + 4 → ∃ q ∈ fm, q.1 = z := by
      intro z h1 h2
      refine ⟨(Z.ofInt (addr.toInt + ((z.toInt - addr.toInt).toNat : Nat)), some [aid]), ?_, ?_⟩
      · simp only [fm, List.append_nil, List.mem_reverse]
        rw [Equiv.Bridge.mem_allocPtrs]
        exact ⟨(z.toInt - addr.toInt).toNat, by rw [hL]; omega, rfl⟩
      · apply Z.toInt_inj; rw [Z.toInt_ofInt]; omega
    have hpa : aid.toNat = x.st.1.state_provenance.toNat + 2 := by
      rw [← haid]
      show (N.succ (N.succ x.st.1.state_provenance)).toNat = _
      rw [Equiv.Bridge.Num.N_succ_toNat, Equiv.Bridge.Num.N_succ_toNat]
    rintro ⟨z, mb, h⟩
    change read_byte_raw_mem (free_frame_memory fm (Equiv.Ops.setRange (Equiv.Ops.memV σ1) aid addr.toInt bs)) z =
      some (mb, some aid) at h
    rw [Equiv.Bridge.read_free_frame_memory] at h
    split at h
    · cases h
    rename_i hnf
    rw [Equiv.Ops.find_setRange] at h
    split at h
    · rename_i hr
      exact hnf (hin z hr.1 (by
        rw [hbs] at hr
        have : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by
          decide +kernel
        omega))
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc] at h
    split at h
    · rename_i hr
      exact hnf (hin z hr.1 (by rw [hL] at hr; omega))
    have := hAB z mb aid h
    omega

/-- **NoDanglingObs fails on dangle_stack.ll** (clause 5's mutation). -/
theorem not_noDanglingObs_dangle_stack : ¬ NoDanglingObs dangle_stackP := fun h =>
  let ⟨F, x, hR, hB⟩ := dangle_stack_reach_bad
  h F x hR hB

end Equiv.Whole.F6Dangle
