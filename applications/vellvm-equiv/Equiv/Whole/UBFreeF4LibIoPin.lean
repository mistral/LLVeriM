import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.PrefixLockRealCallPrem
import Equiv.Whole.PrefixLockCodeSuffix
import Equiv.Whole.VNormOutRunner
import Equiv.Whole.UBFreePrefixLockCallRet

/-!
# hio part B, runner side: `libIo_pin`

Interface: statement on the n5spec side, with `VPOCtx` replaced by its components.

`GlueF4.LibCallStep.io` quantifies over runners with `r.ctx = mcfg_ctx F` and `LibCallLaw r`.
`libIo_pin` evaluates that premise at two runners:

* `ORunner` (`VNormOutRunner.libCallLaw_ORunner`): `ghost_on_walk_O` puts a call node with the
  premise's data and state on the walk of the head; at an F4 `call` instruction, `call_unique` and
  `callInstr_callNode` make it the instruction's own call node, with continuation `callPost` and
  state `x.st`. A non-call head has no call node (`NF.instr`, `no_call_of_nfin0`).
* `VRunner` (`libCallLaw_VRunner`): the premise is an output run of the head to `Ret (x'.st, ())`;
  `reach_tauTo` and `tauTo_cmp` move it to the real call node.

The consumer is `libIo_head` (part B), which then needs no runner argument.
-/

namespace Equiv.Whole.UBFreeF4LibIoPin

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr Vellvm.Semantics.Attributes
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT isCall)
open Equiv.Whole.GlueF4 (LibCallStep libIntr? OutTo)
open Equiv.Whole.VNormRunner

set_option autoImplicit false

/-- An `NF` tree has no call event. -/
theorem nfin0_of_NF {X : Type} {t : CFGtop X} (h : Equiv.Whole.PrefixLockLocalsTree.NF t) :
    Equiv.Whole.NWalkCall.NFin 0 t := by
  induction h with
  | ret r => exact .ret 0 r
  | tau _ ih => exact .tau ih
  | vis e k _ _ ih => exact Equiv.Whole.NWalkCall.NFin.vis_inr e k ih

/-- An output run to a `Ret` passes every `TauTo` descendant of its start. -/
theorem OutTo.of_tauTo_ret {X : Type} {t b : MCFGbot X} {w : Equiv.Out} {r : X} (hb : TauTo t b)
    (h : OutTo t w (Ret r)) : OutTo b w (Ret r) := by
  induction hb with
  | refl => exact h
  | tau _ ih => exact ih (Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv h)

/-- **The io pin.** A `puts`/`putchar` step (`LibCallStep.io`; `hni` excludes `intr`) at a top frame
whose code is a suffix of a block (`FrmSuffix`) of an F4 definition (`hbm`) is the run of the head
instruction's own call node: `Call dt cc fv args` with continuation `callPost id dt anns md`, from
`x.st`, an output run to `Ret (x'.st, ())`. `fv` is bound to `puts`/`putchar` in `F`. -/
theorem libIo_pin {q : mcfg dtyp} {F : FTab} {x x' : VPos}
    (hD : Equiv.Corr.InF4D q) (hsuf : Equiv.Whole.PrefixLockCodeSuffix.FrmSuffix x.top)
    (hbm : ∃ d ∈ q.m_definitions, x.top.bmap = ocfg_map (blks (df_instrs d)))
    (hS : LibCallStep F x x')
    (hni : ∀ i c, x.top.code = i :: c → libIntr? i = none) :
    ∃ (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue)) (ld : function_denotation) (w : Equiv.Out),
      ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧ metadata_range md = none ∧
      lookup_defn fv F = some ld ∧
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
      OutTo (VRun (mcfg_ctx F) (Vis (.inl1 (Call dt cc fv args)) (Equiv.Sim.Call.callPost id dt anns md)) x.st)
        w (Ret (x'.st, ())) := by
  cases hS with
  | intr fr i c cs s s' log log' n hc hi _ _ =>
    have := hni i c hc; rw [hi] at this; cases this
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hli hlk hld =>
    simp only at hsuf hbm hni ⊢
    -- the head is an instruction of a block of an F4 definition
    obtain ⟨b, pre, hfind, hbc⟩ := hsuf
    obtain ⟨d, hd, hbm'⟩ := hbm
    rw [hbm'] at hfind
    have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
    have hi : i ∈ b.blk_code := by rw [hbc, hc]; simp
    -- the premise at `ORunner`: the ghost call node
    have hO : ∀ w, TauTo (Equiv.Whole.VNormOutRunner.orun (mcfg_ctx F) w (denote_instr i fr.va) s)
        (Equiv.Whole.VNormOutRunner.orun (mcfg_ctx F) w (Vis (.inl1 (Call dt cc fv args)) kV) s1) := by
      intro w
      have h := (hrun (Equiv.Whole.VNormOutRunner.ORunner (mcfg_ctx F) w (R := Unit)) rfl
        (Equiv.Whole.VNormOutRunner.libCallLaw_ORunner _ _) Ret).1
      simp only [bind_ret_r] at h
      exact h
    -- the premise at `VRunner`: an output run of the head
    obtain ⟨h1, k', h2, h3⟩ := hrun (VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [VRunner, VRun_ret, bind_ret_r] at h1 h2 h3
    obtain ⟨w, hV⟩ : ∃ w, OutTo (VRun (mcfg_ctx F) (denote_instr i fr.va) s) w (Ret (s', ())) :=
      ⟨_, Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))⟩
    cases hnc : isCall i
    · have h0 := nfin0_of_NF (Equiv.Whole.PrefixLockLocalsStep.NF.instr i fr.va hnc)
      obtain ⟨qn, hr, hcd, -⟩ := Equiv.Whole.VNormOutRunner.ghost_on_walk_O (mcfg_ctx F)
        (wfin_of_walkLe _ (Equiv.Whole.NWalkCall.walkLe_of_nfin (subtreeStep_NStep _) h0 s)) hO
      exact (Equiv.Whole.CallPremState.no_call_of_nfin0 _ h0 hr (callData_isCall hcd)).elim
    have hic := hnc
    obtain ⟨⟨id, ins⟩, md⟩ := i
    have hok4 := Equiv.Corr.defOkD4_of_f4frD hD hd
    simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok4
    have hbk := hok4.1.1.2 b hb
    simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbk
    have hmd := Equiv.Whole.RelF4.LibInv.metadata_range_posOnly md (hbk.1.2 _ hi).2
    cases ins with
    | INSTR_Call fn as anns obs =>
      have hok := Equiv.Corr.callOkD4_of_f4frD hD hd hb hi ⟨fn, as, anns, obs, rfl⟩
      have hNW : NWalkOneCall F (denote_instr ((id, INSTR_Call fn as anns obs), md) fr.va) s :=
        Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
          (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hic hok _ _
      obtain ⟨qn, hr, hcd, -⟩ := Equiv.Whole.VNormOutRunner.ghost_on_walk_O (mcfg_ctx F)
        (wfin_of_walkLe _ hNW) hO
      unfold Equiv.Corr.callOkD4 at hok
      split at hok
      · rename_i dt0 f args0 anns0 obs0 heq
        cases heq
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, rfl⟩, hargs⟩, hanns0⟩, -⟩, -⟩, -⟩, -⟩ := hok
        have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
          rw [List.all_eq_true] at hanns0 ⊢
          intro a ha; have h1 := hanns0 a ha
          cases a <;> first | rfl | (simp at h1) | skip
          all_goals (rename_i t; cases t <;> first | rfl | exact h1)
        have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
        have hra : (ann_ret_attributes anns).isEmpty = true := by
          rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
        obtain ⟨c', hrc, hc2, fv', vs, -, hc1⟩ := Equiv.Whole.PrefixLockRealCallPrem.callInstr_callNode
          (mcfg_ctx F) _ id dt0 f as anns md fr.va s hargs hfa qn hr (callData_isCall hcd)
        have := call_unique (mcfg_ctx F) hNW hr hrc (callData_isCall hcd) (by rw [hc1]; exact ⟨_, _, _, rfl⟩)
        subst this
        rw [hc1, callData_vis] at hcd
        simp only [callDataE, Option.some.injEq, Prod.mk.injEq] at hcd
        obtain ⟨-, -, rfl, -⟩ := hcd
        refine ⟨id, dt0, anns, md, anns_cconv anns, _, vs, ld, w, hfa, hra, hmd, hlk, hld, ?_⟩
        have hT := Equiv.Whole.PrefixLockRealCallPrem.reach_tauTo (VRunner (mcfg_ctx F) Unit) rfl Ret hrc
        simp only [VRunner, bind_ret_r, hc1, hc2] at hT
        exact OutTo.of_tauTo_ret hT hV
      · cases hok
    | _ => simp [isCall] at hic

end Equiv.Whole.UBFreeF4LibIoPin
