import Equiv.Whole.CallPremData
import Equiv.Whole.PrefixLockLocalsStep
import Equiv.Whole.VNormOutRunner
import Equiv.Whole.LibHeadOKClose

/-!
# The call-target pin

In the lookup form,
at a `Reach4` position, the callee `fv` of a `LibCallStep.io` step at the head `i` is
either a declared `puts`/`putchar` (`libIO? = true`), or `lookup_defn` sees it as the genv value of
a definition's name.

* **Non-call head**: the head's denotation is an `NF` tree
  (`PrefixLockLocalsStep.NF.instr`), so it has no call node (`nfin0_of_NF`); `ghost_on_walk_O`
  puts the ghost's call
  node on the walk, a contradiction.
* **Call head**: `callOkD4` makes it a direct call `@f` with F4 arguments; `ghost_on_walk_O` and
  `call_unique` identify the ghost's call node with the real one (`callInstr_callData`), so
  `fv = genv(@f)`. `@f` is a definition (right disjunct) or a declaration, hence a library name
  (`declOkD`); `hli` excludes the intrinsics, which leaves `puts`/`putchar` (`libIO? = true`).

`libHeadOK_of_reach4` closes with `LibHeadOKClose.libHeadOK_of_pin`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.LibIOTargetPin

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT isCall)
open Equiv.Whole.GlueF4 (Reach4 LibCallStep LibHeadOK libIO? libIntr?)
open Equiv.Whole.VNormRunner
open Equiv.Whole.NWalkCall (NFin)
open Equiv.Whole.PrefixLockLocalsTree Equiv.Whole.PrefixLockLocalsExp Vellvm.Semantics.Attributes

set_option autoImplicit false

section InstrNF

/-! A non-call instruction's denotation is an `NF` tree: `NF.instr` in
`PrefixLockLocalsStep`. -/

/-- An `NF` tree has no call event. -/
theorem nfin0_of_NF {X : Type} {t : CFGtop X} (h : NF t) : NFin 0 t := by
  induction h with
  | ret r => exact .ret 0 r
  | tau _ ih => exact .tau ih
  | vis e k _ _ ih => exact Equiv.Whole.NWalkCall.NFin.vis_inr e k ih

end InstrNF

/-- The library names of F4 that are not intrinsics are `puts` and `putchar`. -/
theorem libDecl_not_intr : ∀ f ∈ Equiv.FragX.libDecls.map (·.1),
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (EXP_Ident (ID_Global f) : exp dtyp) = none →
    f = Equiv.FragX.nm "puts" ∨ f = Equiv.FragX.nm "putchar" := by
  decide +kernel

set_option linter.unusedVariables false in
/-- **The call-target pin** (lookup form). `hc` is part of the text; the proof does not need it. -/
theorem libIO_target_pin {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) {i : VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c)
    (hli : libIntr? i = none) {dt : dtyp} {cc : cconv} {fv : dvalue}
    {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit} {s1 : FusedS}
    (hprem : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      LibCallLaw r → ∀ k : Unit → CFGtop T,
      TauTo (r.run (ITree.bind (denote_instr i x.top.va) k) x.st)
        (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)) :
    libIO? (Equiv.Corr.lower p) i = true ∨
    ∃ dg ∈ (Equiv.Corr.lower p).m_definitions, ∃ gv,
      Maps.lookup (dc_name (df_prototype dg)) x.st.2.2 = some gv ∧
      lookup_defn fv F = lookup_defn gv F := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hO : ∀ w, TauTo (Equiv.Whole.VNormOutRunner.orun (mcfg_ctx F) w (denote_instr i x.top.va) x.st)
      (Equiv.Whole.VNormOutRunner.orun (mcfg_ctx F) w (Vis (.inl1 (Call dt cc fv args)) kV) s1) := by
    intro w
    have h := hprem (Equiv.Whole.VNormOutRunner.ORunner (mcfg_ctx F) w (R := Unit)) rfl
      (Equiv.Whole.VNormOutRunner.libCallLaw_ORunner _ _) Ret
    simp only [bind_ret_r] at h
    exact h
  cases hnc : isCall i
  · have h0 := nfin0_of_NF (Equiv.Whole.PrefixLockLocalsStep.NF.instr i x.top.va hnc)
    obtain ⟨q, hr, hcd, -⟩ := Equiv.Whole.VNormOutRunner.ghost_on_walk_O (mcfg_ctx F)
      (wfin_of_walkLe _ (Equiv.Whole.NWalkCall.walkLe_of_nfin (subtreeStep_NStep _) h0 x.st)) hO
    exact (Equiv.Whole.CallPremState.no_call_of_nfin0 _ h0 hr (callData_isCall hcd)).elim
  have hic := hnc
  obtain ⟨d, hdm, vb, hvb, hiv⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hcode
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs =>
    have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩
    have hNW : NWalkOneCall F (denote_instr ((id, INSTR_Call fn as anns obs), md) x.top.va) x.st :=
      Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
        (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD d) hic hok _ _
    obtain ⟨q, hr, hcd, -⟩ := Equiv.Whole.VNormOutRunner.ghost_on_walk_O (mcfg_ctx F)
      (wfin_of_walkLe _ hNW) hO
    unfold Equiv.Corr.callOkD4 at hok
    split at hok
    · rename_i dt0 f args0 anns0 obs0 heq
      cases heq
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnm, -⟩, rfl⟩, hargs⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
      obtain ⟨c', fv', dvs, hrc, hcd', -, -, hfv⟩ := Equiv.Whole.CallPremData.callInstr_callData
        (mcfg_ctx F) _ id dt0 f as anns md x.top.va x.st hargs q hr (callData_isCall hcd)
      have := call_unique (mcfg_ctx F) hNW hr hrc (callData_isCall hcd) (callData_isCall hcd')
      subst this
      rw [hcd] at hcd'
      simp only [Option.some.injEq, Prod.mk.injEq] at hcd'
      obtain ⟨-, -, rfl, -⟩ := hcd'
      rcases List.mem_append.1 (List.contains_iff_mem.1 hnm) with hf | hf
      · obtain ⟨dg, hdg, rfl⟩ := List.mem_map.1 hf
        exact .inr ⟨dg, hdg, fv, hfv, rfl⟩
      · obtain ⟨vd, hvd, rfl⟩ := List.mem_map.1 hf
        have hok : Equiv.Corr.declOkD vd = true :=
          List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvd
        simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
        have hli' : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
            (EXP_Ident (ID_Global vd.dc_name) : exp dtyp) = none := hli
        left
        rcases libDecl_not_intr _ (List.contains_iff_mem.1 hok.1.1.1.1.1) hli' with hn | hn <;>
        · simp only [libIO?, hn, Equiv.FragX.nm, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
            decide_eq_true_eq]
          refine ⟨by decide +kernel, vd, hvd, hn⟩
    · cases hok
  | _ => simp [isCall] at hic

/-- **(2b) at `Reach4`**: no `LibCallStep` out of a `Reach4` position is dropped by `VStep4`'s
`LibHeadOK` guard. -/
theorem libHeadOK_of_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x y : VPos}
    (hx : Reach4 p F x) (hl : LibCallStep F x y) : LibHeadOK (Equiv.Corr.lower p) x :=
  Equiv.Whole.LibHeadOKClose.libHeadOK_of_pin hx
    (fun _ _ _ _ _ _ _ _ hc' hli hprem _ => libIO_target_pin hp hc hx hc' hli hprem) hl

end Equiv.Whole.LibIOTargetPin
