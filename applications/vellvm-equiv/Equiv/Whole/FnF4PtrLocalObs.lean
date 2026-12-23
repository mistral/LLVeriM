import Equiv.Whole.FnF4PtrLocalObsCallee
import Equiv.Whole.FnF4PtrLocalProofExamples
import Equiv.Whole.FnF4PtrLocalUBFree

/-!
# Vellvm's observation at the closed pointer call site

`fn_call_ptr_local.ll`: `@main`'s `call @wr9(ptr %p)`, `%p` into `@main`'s own `alloca` block.

* `main_steps_st`: `SiteExamples.main_steps` (same steps, same proof) with the call state exposed:
  `%p = (addr, some [aid])`, `4 ∣ addr`, and `aid` owns the four bytes at `addr`.
* `ptrCallSite_local_wr9_st`: the sibling of `SiteExamples.ptrCallSite_local_wr9` that pins the call:
  `PtrCallSite … i32 fv [(ptr, %p)] st1 …` with `st1` the call position's state, `fv` the address of
  `@wr9` (`wr9Df`, through `Reach4`'s `FunTable` pin), `check_callee fv` passing. The arguments are
  pinned by `VNormRunner.vstep_call_real` (the lock's `CallPrem` against the real one of
  `CallF4.VRun_call_to_event4`, the walk being one call long by `realCallPrem_reach4`).
* `obsV_local_wr9`: Vellvm's call from `st1` (`runVCallAt`) observes `.ret (i32 9)`
  (`ObsCallee.wr9_callSpec`).
* `conclusion_local_obs`: `equiv_F4_call_ptr_local_stmt` (hypothesis `H`) at this site, with
  `UBFreeL` discharged (`ubfreeL_local`): Vellvm's
  observation is `.ret 9` and LLVM2Lean's call agrees with it.
* Mutation (premises kept, conclusion mutated 9 → 7): Vellvm's call does not observe `.ret 7`
  (`not_obsV_local_7`), and no `CallRet μ` relates Vellvm's `9` to `@wr7`'s `7` (`not_callRet_9_7`),
  so the conclusion with LLVM2Lean's result replaced by `7` is false at the same site
  (`not_conclusion_local_7`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.FnF4PtrLocalObs

open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues
open ITree Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos VStep FTab)
open Equiv.Whole.GlueF4 (Bad4 NoLibHead Reach4)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt InstrStep DoneL)
open Equiv.Whole.PrefixLockL4 (Lk)
open Equiv.Whole.FnF4PtrLocalExamples Equiv.Whole.FnF4PtrLocalSiteExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.RunHypF3Reach (i32 al4 pId)
open Equiv.Sim Equiv.Whole.RunHypF3
open Equiv.Whole.RunHypF3Reach (alloca_al nk_dvd4 alloca_step store_base store_step hal4)
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
open Equiv.Whole.GlueF4 (withLogG)

/-- **`SiteExamples.main_steps` with the call state exposed**: the same two real `InstrStep`s (the
same proof), and at the `call @wr9(ptr %p)` position `%p` is `(addr, some [aid])`, `4 ∣ addr`, and the
four bytes at `addr` are owned by `aid` (the `alloca`'s block, kept by the `store`). -/
theorem main_steps_st (F : FTab) (s0 : FusedS) (σ2 : state) (va : ptr)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) 82) :
    ∃ x1 x2 mdC rest, ∃ (addr : Z) (aid : N), InstrStep localV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      ¬ Bad4 localV F (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      InstrStep localV F x1 x2 ∧ ¬ Bad4 localV F x1 ∧
      x1.st.2.2 = (mainPos0 mainDef mainB0 s0 σ2 va).st.2.2 ∧ x2.st.2.2 = x1.st.2.2 ∧
      x2.top.code = ((IId rId, callW9), mdC) :: rest ∧
      Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) ∧
      (4:Int) ∣ addr.toInt ∧
      ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x2.st.1) (Z.ofInt (addr.toInt + i)) =
        some (mb, some aid) := by
  obtain ⟨mdA, mdS, mdC, rest, hcode⟩ := main_code
  let x0 := mainPos0 mainDef mainB0 s0 σ2 va
  have hc0 : x0.top.code = ((IId pId, INSTR_Alloca i32 [al4]), mdA) :: ((IVoid 0, st5), mdS) ::
      ((IId rId, callW9), mdC) :: rest := hcode
  let s := x0.st
  have hs1 : s.1 = σ2 := rfl
  -- the alloca
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by decide) hK 4
  rw [← hs1, haddr] at hnk
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x0.log a
  have hrunA : RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    alloca_step F pId i32 [al4] mdA (some va) rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := localV) (F := F) x0.top _ _ [] s s1 x0.log log1 hc0 rfl hrunA
    ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the store
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i32)
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))) = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ3, hst⟩ := store_base (DTYPE_I 32) dv5 σ1 addr aid hown
  have hown3 : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ3) (Z.ofInt (addr.toInt + i)) =
      some (mb, some aid) := by
    intro i hi
    have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Base (DTYPE_I 32))
        (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) (DVALUE_Base dv5))) := by
      simp only [handle_memoryM]; keeps_own
    have he := (hk σ1 σ3 () (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)).2 (Z.ofInt (addr.toInt + i))
    have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    obtain ⟨mb, hmb⟩ := hown i (by rw [hss]; exact hi)
    rw [hmb] at he
    cases h : read_byte_raw_mem (Equiv.Ops.memV σ3) (Z.ofInt (addr.toInt + i)) with
    | none => rw [h] at he; cases he
    | some b =>
      obtain ⟨b1, b2⟩ := b
      rw [h] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨b1, rfl⟩
  have hrunS : RunsTo F (denote_instr ((IVoid 0, st5), mdS) (some va)) s1 () (σ3, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local pId)) [al4] mdS (some va) s1 _
      (addr, some [aid]) σ3 hv5 hlp (hal4 addr aid hdvd) hst
  let fr1 : VFrm := { x0.top with code := ((IVoid 0, st5), mdS) :: ((IId rId, callW9), mdC) :: rest }
  have st2 := VStep.instr (q := localV) (F := F) fr1 _ _ [] s1 (σ3, s1.2) log1 log1 rfl rfl hrunS rfl
  let x1 : VPos := ⟨fr1, [], s1, log1⟩
  have hc1 : x1.top.code = ((IVoid 0, st5), mdS) :: ((IId rId, callW9), mdC) :: rest := rfl
  have hn0 : NoLibHead localV x0 :=
    NoLibHead.of_noIntr decls_nil (fun i c h => by rw [hc0] at h; cases h; rfl)
  have hn1 : NoLibHead localV x1 :=
    NoLibHead.of_noIntr decls_nil (fun i c h => by rw [hc1] at h; cases h; rfl)
  refine ⟨x1, _, mdC, rest, addr, aid, ⟨st1, hn0, _, _, hc0, rfl⟩, ?_, ⟨st2, hn1, _, _, hc1, rfl⟩, ?_, rfl, rfl, rfl,
    hlp, hdvd, hown3⟩
  · rintro (hB | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
    · refine Equiv.Whole.FnF4AggI64RunHypBad.alloca_kb (y := withLogG localV x0) (B := 82) hc0 rfl hK (by decide)
        ?_ ?_ ?_ hB <;> decide +kernel
    · unfold Equiv.Whole.GlueF4.headStore at h; rw [hc0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headMalloc at h; rw [hc0] at h; cases h
    · rw [hc0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headMemIntr at h; rw [hc0] at h; cases h
    · unfold Equiv.Whole.GlueF4.headFree at h; rw [hc0] at h; cases h
  · rintro (hB | ⟨_, _, _, _, _, _, _, _, g, -, -, -, hg, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩)
    · have hA : headAccess (withLogG localV x1) = some (i32, accAlign i32 [al4], ptrT, EXP_Ident (ID_Local pId)) := by
        unfold headAccess; rw [show (withLogG localV x1).top.code = _ from hc1]
      have hlog : x1.log aid = some le := ite_eq_left_iff.2 (fun h => absurd rfl h)
      have hac : (accAlign i32 [al4]).toNat = 4 := by decide +kernel
      have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      have hda : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
      have hsz : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
      have h4 : ((4 : N).toNat : Int) = 4 := rfl
      rw [h4] at hnk
      refine Equiv.Whole.FnF4AggI64RunHypBad.acc_ok (y := withLogG localV x1) 0 hA hlp
        (Equiv.Whole.FnF4AggI64RunHypBad.logG_of hlog) (by omega) (by omega) ?_ (Int.le_refl _) ?_ ?_ ?_ hB
      · rw [hss]; omega
      · show (0:Int) + _ ≤ ((1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat : Int)
        rw [hss, hsz]; decide
      · show _ ∣ (declAlign i32 [al4]).toNat
        rw [hac, hda]; exact Nat.dvd_refl 4
      · rw [hac]; decide
    · rw [globals_nil] at hg; cases hg
    · unfold Equiv.Whole.GlueF4.headMalloc at h; rw [hc1] at h; cases h
    · rw [hc1] at h; cases h
    · unfold Equiv.Whole.GlueF4.headMemIntr at h; rw [hc1] at h; cases h
    · unfold Equiv.Whole.GlueF4.headFree at h; rw [hc1] at h; cases h

open Equiv.Whole.PrefixLockInstrLeg (lk_instr)
open Equiv.Whole.FnF4 (fnIdx PtrCall)
open Equiv.Whole.FnF4PtrLocal (PtrCallSite runVCallAt equiv_F4_call_ptr_local_stmt)
open Equiv.Whole.FnF4PtrLocalObsCallee (wr9Df wr9Df_mem wr9_callSpec)
open Equiv.Whole.FnF4PtrExamples (vI)

/-- `@main`'s `%p`: the pointer `(addr, some [aid])`. -/
abbrev pvA (addr : Z) (aid : N) : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))

/-- **The closed `PtrCallSite` instance, call pinned** (sibling of
`SiteExamples.ptrCallSite_local_wr9`, same proof up to `PtrCallSite`'s assembly, which mirrors
`FnF4PtrLocalSite.ptrCallSite_of_R` but keeps `ptrCallSite_facts`' `st1 = x.st`): the call is
`Call i32 _ fv [(ptr, %p)]` from the call position's own state, `fv` is `@wr9`'s address, and `%p`'s
four bytes are owned by its allocation id and aligned to 4. -/
theorem ptrCallSite_local_wr9_st :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      lookup_defn fv F = some (denote_function wr9Df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      (4:Int) ∣ addr.toInt ∧
      ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st1.1) (Z.ofInt (addr.toInt + i)) =
        some (mb, some aid) := by
  obtain ⟨F, s0, σ2, va, hR0, hz0, hK⟩ := local_reach4_lk_main0 FVM.Orc.zero
  obtain ⟨x1, x2, mdC, rest, addr, aid, hs1, hnb0, hs2, hnb1, hg1, hg2, hc2, hlp, hdvd, hown⟩ :=
    main_steps_st F s0 σ2 va hK
  have hd : InF4D localV := lower_local ▸ Equiv.Corr.lower_F4 _ inF4_local
  have hL : InF4L localM := Equiv.Corr.inF4L_of_corrP (lower_local ▸ hd) inF4_local scalarParams_local corrP_local
  have hAS : Equiv.Whole.UBFreeF4Converse4.AllocSzOk localV :=
    lower_local ▸ Equiv.Whole.UBFreeF4Converse4.allocSzOk_lower inF4_local allocEndVec_local
  have hW := Equiv.Whole.PrefixLockWalk1Wire.walkStep4X1Os_wired
  have hCv := Equiv.Whole.UBFreeF4Converse4.converse4
  have hz1 := (lk_instr hW hCv _ localW _ F _ FVM.Orc.zero 2 _ corrWith_local hd hL hAS hLO0 hz0 hs1
    (fun hb => absurd hb hnb0)).resolve_left not_doneL
  have hz2 := (lk_instr hW hCv _ localW _ F _ FVM.Orc.zero 2 _ corrWith_local hd hL hAS hLO0 hz1 hs2
    (fun hb => absurd hb hnb1)).resolve_left not_doneL
  have hR1 : Reach4 localP F x1 :=
    Equiv.Whole.UBFreePrefixLockProofF4.reach4_step hR0 (by rw [lower_local]; exact ⟨.inl ⟨hs1.1, hs1.2.1⟩, hg1⟩)
  have hR2 : Reach4 localP F x2 :=
    Equiv.Whole.UBFreePrefixLockProofF4.reach4_step hR1 (by rw [lower_local]; exact ⟨.inl ⟨hs2.1, hs2.2.1⟩, hg2⟩)
  obtain ⟨μ, cv, cl, evs, K, hRX, -⟩ := hz2
  have hC : CorrWith localW (Equiv.Corr.lower localP) localM := lower_local ▸ corrWith_local
  have hP : ∀ (g : FnId) (fn : Func), localM.funcs[g]? = some fn →
      Name (string% "wr9") = Name (string.ofString fn.name) → PtrCall fn := by
    intro g fn hg hn
    have hi := Equiv.Whole.FnF4PtrLocalSite.fnIdx_of_get hC hg
    injection hn with hn
    have hn' := Equiv.Corr.ofString_inj ((show string.ofString "wr9" = string% "wr9" by decide +kernel).trans hn)
    rw [← hn', fnIdx_local_wr9] at hi
    injection hi with hi; subst hi
    obtain ⟨fn', h', hp, -⟩ := ptrCall_local_wr9
    rw [hg] at h'; injection h' with h'; subst h'; exact hp
  obtain ⟨cc, fv, a, kV, st1, dfg, g, fn, vs, tys, s1, kL, hCP, hst1, hlk, hdm, hn, hf', hidx, hg, hty, hcl,
    hMF, hA, hAL⟩ := Equiv.Whole.FnF4PtrLocalSite.ptrCallSite_facts _ localW localM F _ FVM.Orc.zero hC
      (by rw [lower_local]; exact hd) hL (by rw [lower_local]; exact hRX) _ _ _ _ _ _ _ _ hc2 (by decide +kernel)
      (by rw [lower_local]; decide +kernel)
  -- `@wr9`'s address, from `Reach4`'s entry pin (`FunTable`)
  have hR2' := hR2
  obtain ⟨fv0, a0, s00, x00, -, he0, hss0, -, -, -, hpin⟩ := hR2'
  have hgenv : x2.st.2.2 = s00.2.2 := hss0.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he0)
  have hFT := hpin.2.1
  rw [lower_local] at hFT
  obtain ⟨fw, hfw, hlw⟩ := hFT.2 wr9Df wr9Df_mem
  have hfw' : Maps.lookup (Name (string% "wr9")) (globals x2.st) = some fw := by
    show RM.find _ x2.st.2.2 = _
    rw [hgenv]; exact hfw
  -- the real `CallPrem` at the call
  have hreal : Equiv.Whole.VNormRunner.CallPrem F (denote_instr ((IId rId, callW9), mdC) x2.top.va) x2.st i32
      (anns_cconv ([] : List (annotation dtyp))) fw (Equiv.Sim.Call.callArgs [((ptrT, EXP_Ident (ID_Local pId)), [])] [pvA addr aid])
      (Equiv.Sim.Call.callPost (IId rId) i32 [] mdC) x2.st := by
    intro T O r _ k
    exact Equiv.Sim.CallF4.VRun_call_to_event4 r (IId rId) i32 (string% "wr9") _ [] mdC x2.top.va
      (by decide +kernel) rfl rfl k x2.st [pvA addr aid] fw
      (by simp only [List.mapM_cons, List.mapM_nil]; rw [show Equiv.Sim.LocalsLive4.atomVal4 (locals x2.st)
          (globals x2.st) (some ptrT) (EXP_Ident (ID_Local pId)) = Maps.lookup pId (locals x2.st) from rfl, hlp]; rfl)
      hfw'
  have hi : Equiv.Whole.RunHypF3.isCall ((IId rId, callW9), mdC) = true := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hwalk, -⟩ :=
    Equiv.Whole.PrefixLockRealCallPrem.realCallPrem_reach4
      (Equiv.Whole.FnF4PtrLocalProofExamples.setting_local) hR2 hc2 hi hCP
  obtain ⟨-, -, hfv, ha, -⟩ := Equiv.Whole.VNormRunner.vstep_call_real hCP hreal hwalk
  subst hfv; subst ha; subst hst1
  have hchk := Equiv.Whole.CallGlue.check_callee_of_lookup hlw hFT.1
  refine ⟨F, x2, μ, fv, x2.st, g, fn, vs, tys, s1, addr, aid, ⟨hR2, _, cv, cl, _, rest, cc, kV, dfg, fn.name, kL,
    by rw [lower_local]; exact hRX, hc2, rfl, hCP, hlk, hdm, hn, hidx, hg, hP g fn hg hf', hty, hcl, hMF, hA,
    Equiv.Whole.FnF4PtrLocalSite.ptrArgsPinned_of_argsLive hAL, hAL⟩, hlw, hchk, hdvd, hown⟩

open Equiv.Whole.UBFreeF4 (Kept UBFreeL)
open Equiv.Whole.FnF4 (CallRet)
open Equiv.Whole.GlueF1 (callL)

/-- **Vellvm's call of `@wr9` from a state where `%p`'s four bytes are owned** observes `.ret 9`. -/
theorem obsV_wr9 (F : FTab) (fv : dvalue) (st1 : FusedS) (addr : Z) (aid : N)
    (hf : lookup_defn fv F = some (denote_function wr9Df))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st1.1) (Z.ofInt (addr.toInt + i)) =
      some (mb, some aid)) :
    Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 9))) := by
  obtain ⟨s2, f, hc⟩ := wr9_callSpec F fv hf hchk st1 addr aid hdvd hown
  unfold runVCallAt
  have he : interp_mcfg (denote_mcfg F i32 fv [(ptrT, pvA addr aid)]) st1 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call i32 CC_Ccc fv [(ptrT, pvA addr aid)])) Ret) st1 := by
    rw [bind_ret_r]; rfl
  rw [he, ObsV_TauTo (TauTo.bind_left (hc Ret) _), VRun_ret, bind_ret_l]
  simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
    interp_ret, interp_state_ret, ObsV_Ret, and_self]

/-- **Vellvm's observation at the closed pointer call site** (rule 6, Vellvm side): at the call
position of `@main`'s `call @wr9(ptr %p)` (`ptrCallSite_local_wr9_st`), Vellvm's call from `st1`
observes `.ret (i32 9)`. -/
theorem obsV_local_wr9 :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 9))) := by
  obtain ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, hf, hchk, hdvd, hown⟩ := ptrCallSite_local_wr9_st
  exact ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, obsV_wr9 F fv st1 addr aid hf hchk hdvd hown⟩

/-- **Rule 6, conclusion instance with Vellvm's observation pinned**: given the theorem `H` and
`Kept`, at the closed pointer call site, LLVM2Lean's call agrees with Vellvm's observation `.ret 9`
(`UBFreeL` is `ubfreeL_local`). -/
theorem conclusion_local_obs (H : equiv_F4_call_ptr_local_stmt) (hK : Kept localP) :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 9))) ∧
      Equiv.Agree (CallRet μ i32) (.fin {} (.ret (vI 9))) (Equiv.ObsL (callL localM FVM.Orc.zero g vs tys s1)) := by
  obtain ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, hf, hchk, hdvd, hown⟩ := ptrCallSite_local_wr9_st
  have hO := obsV_wr9 F fv st1 addr aid hf hchk hdvd hown
  obtain ⟨oV, hV, hA⟩ := H _ _ _ _ _ _ _ (Equiv.Whole.FnF4PtrLocalProofExamples.legCtx_local hK)
    Equiv.Whole.FnF4PtrLocalUBFree.ubfreeL_local F x μ i32 fv _ st1 g fn vs tys s1 h
  rw [Equiv.ObsV.unique hV hO] at hA
  exact ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, hO, hA⟩

/-! ## Mutation that keeps every premise true (rule 6, conclusion-level)

The object mutated is the **returned value in the conclusion**, `9` → `7` (what `@wr7` of
`fn_call_ptr_local_mut.ll` returns). The program, the call site (`ptrCallSite_local_wr9_st`), the
arguments and both runs are unchanged, so every premise of `equiv_F4_call_ptr_local_stmt` still holds.
The mutated conclusion is false on both sides: Vellvm's call does not observe `.ret 7`
(`not_obsV_local_7`), and LLVM2Lean returning `7` agrees with Vellvm's `.ret 9` under no extension of
the call-time map (`not_agree_local_7`, from `not_callRet_9_7`). -/

/-- At the closed site, Vellvm's call does not observe `.ret 7` (its only observation is `.ret 9`). -/
theorem not_obsV_local_7 (F : FTab) (fv : dvalue) (st1 : FusedS) (addr : Z) (aid : N)
    (hf : lookup_defn fv F = some (denote_function wr9Df))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ())
    (hdvd : (4:Int) ∣ addr.toInt)
    (hown : ∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st1.1) (Z.ofInt (addr.toInt + i)) =
      some (mb, some aid)) :
    ¬ Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 7))) := by
  intro h
  have e := Equiv.ObsV.unique h (obsV_wr9 F fv st1 addr aid hf hchk hdvd hown)
  injection e with _ e2; injection e2 with e3
  have := congrArg (fun v : dvalue => match v with
    | DVALUE_Base (DVALUE_I _ x) => Vellvm.Numeric.Integers.unsigned _ x | _ => 0) e3
  revert this; decide +kernel

/-- Vellvm's `.ret 9` and an LLVM2Lean run that returns `7` do not agree at any call-time map. -/
theorem not_agree_local_7 (μ : Equiv.Bridge.MemMap) (o : Equiv.Out) :
    ¬ Equiv.Agree (CallRet μ i32) (.fin {} (.ret (vI 9))) (.fin o (.ret (.int 32 (.val 7#32)))) := by
  intro h
  exact not_callRet_9_7 μ h.2

/-- **Mutated conclusion, premises unchanged**: at the closed pointer call site (the same `PtrCallSite`
premise), the conclusion of `equiv_F4_call_ptr_local_stmt` with LLVM2Lean's observation replaced by the
mutated `.ret 7` (any output `o`) is false: Vellvm's only observation is `.ret 9`, and `9` and `7` are
related at no extension of `μ`. Vellvm's side does not observe `.ret 7` either.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem not_conclusion_local_7 :
    ∃ F x μ fv st1 g fn vs tys s1, ∃ (addr : Z) (aid : N),
      PtrCallSite localP localM localW FVM.Orc.zero F x μ i32 fv [(ptrT, pvA addr aid)] st1 g fn vs tys s1 ∧
      (∀ o : Equiv.Out, ¬ ∃ oV, Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) oV ∧
        Equiv.Agree (CallRet μ i32) oV (.fin o (.ret (.int 32 (.val 7#32))))) ∧
      ¬ Equiv.ObsV (runVCallAt F i32 fv [(ptrT, pvA addr aid)] st1) (.fin {} (.ret (vI 7))) := by
  obtain ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, hf, hchk, hdvd, hown⟩ := ptrCallSite_local_wr9_st
  refine ⟨F, x, μ, fv, st1, g, fn, vs, tys, s1, addr, aid, h, ?_,
    not_obsV_local_7 F fv st1 addr aid hf hchk hdvd hown⟩
  rintro o ⟨oV, hV, hA⟩
  rw [Equiv.ObsV.unique hV (obsV_wr9 F fv st1 addr aid hf hchk hdvd hown)] at hA
  exact not_agree_local_7 μ o hA

end Equiv.Whole.FnF4PtrLocalObs
