import Equiv.Whole.RunHypF3frExamples
import Equiv.Whole.GlueF4fr

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.VFreeze Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3fr
open Equiv.Whole.RunHypF3Reach (i32 al4 al8 pId)
open Equiv.Examples.P3dF3 (F3_uninit_loadP F3_uninit_loadV lower_F3_uninit_load)
open Equiv.Whole.RunHypF3frExamples

/-!
# F4fr's run machine crosses a `freeze`; F4's does not (rule 6)

`GlueF4fr.VStep4Fr` is `GlueF4.VStep4` over `F1fr.Good` runners (`RunHypF3fr`).
This file is the rule-6 pair on `data/p3d-programs/F3/uninit_load.ll`
(`%p = alloca i32, align 8; %x = load i32, ptr %p; %f = freeze i32 %x; …`), reusing
`RunHypF3frExamples`' setup.

* **F4's machine is stuck at the `freeze`** (`freeze_not_vstep4`): from the position before
  `%f = freeze i32 %x` (with `%x` poison), no `VStep4` exists. The instruction step needs `RunsTo`
  over every runner with call handler `mcfg_ctx F` (`not_runsTo_frz`), a call or jump does not
  apply to a `freeze` head, and neither library-call step applies (`libIntr?` is `none`; under
  `VRunner` the `freeze` returns, so it emits no `IO_stdout`).
* **F4fr's machine crosses it** (`freeze_vstep4Fr`): the same position has a `VStep4Fr` to the
  state where `%f = 0` (Vellvm's `default_dvalue_of_dtyp`, what every `Good` runner answers).
* **On the real run** (`uninit_reach4Fr_after`): `Reach4Fr` holds at the position after the
  `freeze`, from `interpreter ["todo"]`'s own `@main` entry, with `EntryPinF4`'s F3 arm and an
  empty `GenvPin`.
-/

namespace Equiv.Whole.MachineF4frExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

theorem frz_noLibHead (q : mcfg dtyp) (fr0 : VFrm) (mdF : List (metadata dtyp)) (iA : VInstrT)
    (cs : List VCaller) (s : FusedS) (log : N → Option LogE) :
    GlueF4.NoLibHead q ⟨{ fr0 with code := [frzI mdF, iA] }, cs, s, log⟩ := by
  intro i c hc
  simp only [List.cons.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  exact ⟨rfl, rfl⟩

/-- **F4fr's machine crosses the `freeze`** of a poison `%x`. -/
theorem freeze_vstep4Fr (q : mcfg dtyp) (F : FTab) (fr0 : VFrm) (mdF : List (metadata dtyp))
    (iA : VInstrT) (s : FusedS) (log : N → Option LogE) :
    GlueF4fr.VStep4Fr q F ⟨{ fr0 with code := [frzI mdF, iA] }, [], S2 s, log⟩
      ⟨{ fr0 with code := [iA] }, [], S3 s, log⟩ :=
  ⟨.inl ⟨.instr _ _ _ [] (S2 s) (S3 s) log log rfl rfl
      (fun r hr k => run_freeze_poison r 32 _ (fun k s => hr.2 _ k s _ (InstrFr.default_int 32)) fId xId mdF _ k (S2 s)
        (RMLaw.lookup_add_eq _ _ _)) rfl,
    frz_noLibHead q fr0 mdF iA [] (S2 s) log⟩, rfl⟩

/-- **F4's machine is stuck at the `freeze`** of a poison `%x`: no `VStep4` leaves it. -/
theorem freeze_not_vstep4 (q : mcfg dtyp) (F : FTab) (fr0 : VFrm) (mdF : List (metadata dtyp))
    (iA : VInstrT) (s : FusedS) (log : N → Option LogE) (y : VPos) :
    ¬ GlueF4.VStep4 q F ⟨{ fr0 with code := [frzI mdF, iA] }, [], S2 s, log⟩ y := by
  rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
  · cases h with
    | instr fr i c cs st st' log log' hc hi hr hl =>
      simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact not_runsTo_frz F s st' mdF _ hr
    | call fr i c cs st s1 log dt cc fv args kV dfg b0 hc hi =>
      simp only [List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      simp [isCall] at hi
    | jump fr cs st st' st'' log tgt b hc => simp at hc
  · cases h with
    | intr fr i c cs st st' log log' n hc hn hr hl =>
      simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hn
    | io fr i c cs st s1 s' log dt cc fv args kV ld bs hc hr hn hl hld =>
      simp only [List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨h1, k', h2, -⟩ := hr (VRunner (mcfg_ctx F) Unit) rfl
        (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
      have hv := h1.trans h2
      simp only [bind_ret_r, VRunner] at hv
      exact Equiv.Whole.GlueExamples.TauTo_ret_vis (runF_V F s mdF _) hv

/-- **`Reach4Fr` passes the `freeze`** on `uninit_load.ll`'s real run (`interpreter ["todo"]`). -/
theorem uninit_reach4Fr_after :
    ∃ F x, GlueF4fr.Reach4Fr F3_uninit_loadP F x ∧ x.top.code = ub0.blk_code.drop 3 := by
  have hrv : runV F3_uninit_loadP = interpreter [string.ofString "todo"] (link_all [F3_uninit_loadP] []) :=
    congrArg (fun a => interpreter [a] (link_all [F3_uninit_loadP] [])) (by decide +kernel)
  obtain ⟨F, fv, pa, s0, h1, hfv, -, -, -, -, -, -, hVE, hprov⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [F3_uninit_loadP] []) F3_uninit_loadV [uDf] uDf
      lower_F3_uninit_load rfl rfl u_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  have hpin : EntryPin (lower F3_uninit_loadP) s0 :=
    lower_F3_uninit_load ▸ entryPin_of_entry rfl rfl hVE (by rw [u_defs]; exact hprov)
  have hglob : (lower F3_uninit_loadP).m_globals = [] := by rw [lower_F3_uninit_load]; decide +kernel
  obtain ⟨hfind, hargs, mdA, mdL, mdF, iA, hcode, hmd, -⟩ := ufacts
  have hcomb : combine_lists_varargs (df_args uDf) (mainArgs pa) = raise_ret ([], mainArgs pa) := by
    rw [hargs]; rfl
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  obtain ⟨σv1, va, hva1, σv2, hva2, -⟩ := Equiv.Sim.VInstr.va_ok σp pa _ _ rfl
  let s := callStV s0 σv2 []
  have hx0 : VMainEntry F3_uninit_loadV F fv (mainArgs pa) s0 ⟨entryFrm uDf ub0 (some va), [], s, fun _ => none⟩ :=
    ⟨uDf, ub0, [], mainArgs pa, σv1, σv2, va, by rw [u_defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl,
      hfv, hfind, hcomb, hva1, hva2, rfl⟩
  let fr0 := entryFrm uDf ub0 (some va)
  let log1 : N → Option LogE := fun a => if a = aidA s then
    some ⟨addrA s, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al8]⟩ else none
  have st1 : GlueF4fr.VStep4Fr F3_uninit_loadV F ⟨fr0, [], s, fun _ => none⟩
      ⟨{ fr0 with code := [loadI mdL, frzI mdF, iA] }, [], S1 s, log1⟩ :=
    ⟨.inl ⟨.instr fr0 _ _ [] s (S1 s) _ log1 (by show ub0.blk_code = _; rw [hcode]) rfl (runsTo_fr (RunHypF3frExamples.runA F s mdA _))
      ⟨1, pvA s, addrA s, aidA s, rfl, RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩,
      fun i c hc => by
        have hc' : ub0.blk_code = i :: c := hc
        rw [hcode, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        exact ⟨rfl, rfl⟩⟩, rfl⟩
  have st2 : GlueF4fr.VStep4Fr F3_uninit_loadV F ⟨{ fr0 with code := [loadI mdL, frzI mdF, iA] }, [], S1 s, log1⟩
      ⟨{ fr0 with code := [frzI mdF, iA] }, [], S2 s, log1⟩ :=
    ⟨.inl ⟨.instr _ _ _ [] (S1 s) (S2 s) log1 log1 rfl rfl (runsTo_fr (RunHypF3frExamples.runL F s mdL _ hmd)) rfl,
      fun i c hc => by
        simp only [List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        exact ⟨rfl, rfl⟩⟩, rfl⟩
  have st3 := freeze_vstep4Fr F3_uninit_loadV F fr0 mdF iA s log1
  refine ⟨F, ⟨{ fr0 with code := [iA] }, [], S3 s, log1⟩,
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_F3_uninit_load ▸ hx0,
      lower_F3_uninit_load ▸ .step st1 (.step st2 (.step st3 (.refl _))),
      .inl ⟨hpin, hglob⟩, GlueF4.genvPin_nil hglob _, ⟨_, rfl⟩⟩, ?_⟩
  show [iA] = ub0.blk_code.drop 3
  rw [hcode]; rfl

end Equiv.Whole.MachineF4frExamples
