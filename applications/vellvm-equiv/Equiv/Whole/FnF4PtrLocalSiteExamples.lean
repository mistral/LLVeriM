import Equiv.Whole.FnF4PtrLocalSite
import Equiv.Whole.FnF4PtrLocalExamples
import Equiv.Whole.PrefixLockCallLegExamples
import Equiv.Whole.PrefixLockWalk1Examples
import Equiv.Whole.FnF4AggI64RunHypBad

/-!
# Closed `PtrCallSite` instance

The statements `equiv_F4_call_ptr_local(_mem)_stmt` quantify over `PtrCallSite` positions. This file
shows the premise is met by a real, closed position: `@main`'s `call @wr9(ptr %p)` in
`data/fn-call/fn_call_ptr_local.ll`, where `%p` points into the caller's own `alloca` block.

* `local_reach4_lk_main0`: at `@main`'s entry (`PrefixLockCallLegExamples.lk_reach4_main0_real`),
  `Reach4`, the lock `Lk`, and a key bound for Vellvm's memory after the varargs `alloca`/`store`
  (`entry_keys`, from `VPre`).
* `main_steps`: the real `VStep`s over `%p = alloca i32` and `store i32 5, ptr %p` (`InstrStep`s,
  no library head), and neither head is `Bad4` (the `alloca` is within the address budget, the
  `store` is in bounds and aligned in `%p`'s logged block, and the module has no constant global).
* `ptrCallSite_local_wr9`: two `lk_instr` legs (`walkStep4X1Os_wired`, `converse4`; `DoneL` is
  refuted at `Orc.zero` by `run_local_main_zero`, which returns 18) carry `Lk` to the call position,
  and `FnF4PtrLocalSite.ptrCallSite_of_R` gives `PtrCallSite localP localM localW Orc.zero …` there.

The mutation side is in `FnF4PtrLocalExamples` (`@wr7`, `not_callRet_9_7`).
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.FnF4PtrLocalSiteExamples

open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L inferWits corrWith? corrWith?_sound)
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
open Equiv.Whole.FnF4PtrLocalExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

def localW : List FnWit :=
  match inferWits localV localM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_local : CorrWith localW localV localM :=
  corrWith?_sound (by
    have h : (corrWith? localW localV localM).toBool = true := by decide +kernel
    revert h; cases corrWith? localW localV localM <;> simp [Except.toBool])

theorem allocEndVec_local : UBFreeF4.AllocEndVec localP := by
  unfold UBFreeF4.AllocEndVec; decide +kernel

theorem defs_length : localV.m_definitions.length = 3 := by decide +kernel
theorem funcs_size : localM.funcs.size = 3 := by decide +kernel
def mainDef : VDef := localV.m_definitions[2]'(by rw [defs_length]; decide)
def mainFn : Func := localM.funcs[2]'(by rw [funcs_size]; decide)
def mainB0 : block dtyp := (blks (df_instrs mainDef))[0]!
theorem mainDef_get : localV.m_definitions[2]? = some mainDef := List.getElem?_eq_getElem _
theorem mainFn_get : localM.funcs[2]? = some mainFn := Array.getElem?_eq_getElem _


theorem mainB0_find : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some mainB0 :=
  rfl

open Equiv.Ops.MemInvInitF4 (KeysBelow lowBound) in
/-- **`@main`'s entry state keys** at `fn_call_ptr_local.ll`: below `lowBound + 1 + 12 = 82` after the
varargs `alloca`/`store` of `mainVaT`. -/
theorem entry_keys {s0 : FusedS} {σ1 σ2 : state} {va pa : ptr}
    (hV : Equiv.Ops.MemInvInitF4.VPre localV s0)
    (hal : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hst : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ())) :
    KeysBelow (Equiv.Ops.memV σ2) 82 := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_local corrP_local
  rw [lower_local] at hM
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM (by decide +kernel) hV
  have hlb : lowBound localV = 69 := by decide +kernel
  rw [hlb] at hK
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store mainVaT (DVALUE_Base (DVALUE_Pointer va))
      (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hK0 : KeysBelow (Equiv.Ops.memV (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance)) 69 := hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le (by decide) hK0
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment mainVaT).preferred_alignment
  have hal1 : ((Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment mainVaT).preferred_alignment).toNat = 1 := by
    decide +kernel
  have hlen := Equiv.Ops.MainEntryF4.alloc_bytes_len mainVaT
  have hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp mainVaT).toNat = 12 := by decide +kernel
  rw [hal1] at hn
  intro z b hz
  have h1 := hown z
  rw [hz] at h1
  obtain ⟨b1, hb1⟩ : ∃ b1, read_byte_raw_mem (Equiv.Ops.memV σ1) z = some b1 := by
    cases h : read_byte_raw_mem (Equiv.Ops.memV σ1) z <;> simp_all
  rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc] at hb1
  dsimp only at hb1 hn
  split at hb1
  · rename_i hh
    have h2 := hh.2; rw [hlen, hss] at h2
    have := hn.1; have := hn.2; have := hh.1
    simp only [Equiv.Ops.memV] at *
    omega
  · have := hK0 z b1 hb1; omega

theorem local_reach4_lk_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr),
      Reach4 localP F (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      Lk localV localW localM F s0.2.2 o 2 (pure []) (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) 82 := by
  have h := PrefixLockCallLegExamples.lk_reach4_main0_real localP localM inF4_local scalarParams_local corrP_local localW
    (lower_local ▸ corrWith_local) mainDef 2 mainFn (by rw [lower_local]; exact mainDef_get)
    (by rw [lower_local]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_local]; decide +kernel) (by decide +kernel) (by rw [lower_local]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) _ mainB0_find (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_local] at h
  obtain ⟨F, -, pa, s0, σ1, σ2, va, -, -, hal, hst, hV, hR4, hLk⟩ := h
  exact ⟨F, s0, σ2, va, hR4, hLk, entry_keys hV hal hst⟩

open Equiv.Whole.RunHypF3Reach (i32 al4 pId)
abbrev rId : raw_id := Name (string% "r")
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev st5 : instr dtyp := INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
  (ptrT, EXP_Ident (ID_Local pId)) [al4]
abbrev callW9 : instr dtyp := INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "wr9"))))
  [((ptrT, EXP_Ident (ID_Local pId)), [])] [] []

set_option maxRecDepth 10000 in
theorem main_code : ∃ mdA mdS mdC rest, blk_code mainB0 =
    ((IId pId, INSTR_Alloca i32 [al4]), mdA) :: ((IVoid 0, st5), mdS) :: ((IId rId, callW9), mdC) :: rest :=
  ⟨_, _, _, _, rfl⟩

theorem decls_nil : localV.m_declarations = [] := by decide +kernel
theorem globals_nil : localV.m_globals = [] := by decide +kernel

theorem hLO0 : ∀ n, FVM.Orc.zero.int n ≠ 1 := by intro n h; simp [FVM.Orc.zero] at h

theorem not_doneL : ¬ DoneL localM 2 (pure []) FVM.Orc.zero := by
  rintro ⟨evs, why, s, h⟩
  rw [Equiv.Whole.Glue.runL_nil] at h
  obtain ⟨evs', st, h'⟩ := run_local_main_zero
  rw [h'] at h
  simp at h

open Equiv.Sim Equiv.Whole.RunHypF3
open Equiv.Whole.RunHypF3Reach (alloca_al nk_dvd4 alloca_step store_base store_step hal4)
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
open Equiv.Whole.GlueF4 (withLogG)

/-- **Two real `InstrStep`s from `@main`'s entry** of `fn_call_ptr_local.ll` (`%p = alloca i32`,
`store i32 5, ptr %p`), neither at a `Bad4` head, to the `call @wr9(ptr %p)` position. -/
theorem main_steps (F : FTab) (s0 : FusedS) (σ2 : state) (va : ptr)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) 82) :
    ∃ x1 x2 mdC rest, InstrStep localV F (mainPos0 mainDef mainB0 s0 σ2 va) x1 ∧
      ¬ Bad4 localV F (mainPos0 mainDef mainB0 s0 σ2 va) ∧
      InstrStep localV F x1 x2 ∧ ¬ Bad4 localV F x1 ∧
      x1.st.2.2 = (mainPos0 mainDef mainB0 s0 σ2 va).st.2.2 ∧ x2.st.2.2 = x1.st.2.2 ∧
      x2.top.code = ((IId rId, callW9), mdC) :: rest := by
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
  refine ⟨x1, _, mdC, rest, ⟨st1, hn0, _, _, hc0, rfl⟩, ?_, ⟨st2, hn1, _, _, hc1, rfl⟩, ?_, rfl, rfl, rfl⟩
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

/-- **The closed `PtrCallSite` instance**: on `fn_call_ptr_local.ll`, at
LLVM2Lean's zero oracle, the position of `@main`'s `call @wr9(ptr %p)`, reached by Vellvm's real run
(entry, `alloca`, `store`), is a pointer call site: the lock `R_F4X` holds there at some `μ`, and the
call-time states and arguments (`%p`, the caller's `alloca` block) are related at `μ`. -/
theorem ptrCallSite_local_wr9 :
    ∃ F x μ dt fv a st1 g fn vs tys s1,
      FnF4PtrLocal.PtrCallSite localP localM localW FVM.Orc.zero F x μ dt fv a st1 g fn vs tys s1 := by
  obtain ⟨F, s0, σ2, va, hR0, hz0, hK⟩ := local_reach4_lk_main0 FVM.Orc.zero
  obtain ⟨x1, x2, mdC, rest, hs1, hnb0, hs2, hnb1, hg1, hg2, hc2⟩ := main_steps F s0 σ2 va hK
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
  obtain ⟨fv, a, st1, g, fn, vs, tys, s1, h⟩ := Equiv.Whole.FnF4PtrLocalSite.ptrCallSite_of_R localP localW localM F _
    FVM.Orc.zero hC (by rw [lower_local]; exact hd) hL hR2 (by rw [lower_local]; exact hRX) _ _ _ _ _ _ _ _ hc2 (by decide +kernel)
    (by rw [lower_local]; decide +kernel) hP
  exact ⟨F, x2, μ, _, fv, a, st1, g, fn, vs, tys, s1, h⟩

end Equiv.Whole.FnF4PtrLocalSiteExamples
