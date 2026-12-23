import Equiv.Whole.FreeRootF6

/-!
# the local-root arm of F6's `free` site

`freeLocal_root6`: at a `free` head whose argument is a local `y` (`FreeSim4.freeCallOk`) holding
a non-poison, non-null value, `y` is a `FreeSim4.FreeRoot`, the premise of
`HeapF6Sites.freeCall_sim6`. Both cases of F6's fragment clause
`(6 ≤ k && noNofreeDef p) || freeOk env.libs d` (`FragX.defX`) are covered:

* some definition is `nofree`: `FreeRootF6.freeRoot6_of_freeOk` (a `malloc` root local, `RootsF4`);
* no definition is `nofree`: the local holds a pointer (`freeArg_ptr6`, from `EnvRel` and the call's
  well-formedness), `¬ GlueF4.BadFree` gives its live heap start, and
  `FreeRootF6.freeRoot_of_heapStart6` with `hNY_of_noNofreeDef` gives `FreeRoot`.

A null-valued local is the null arm's (a no-op on both sides), a poison local
`FreePoison.freeCall_poison4X`'s.

At full F6 `freeLocal_root6` takes `MemF6 … wild` and, in place of
`NoNoprov ρ`, the slot-wise `FreeRootF6.ArgNoNoprov`: F6a gives it by `ArgNoNoprov.of_noNoprov`, and
at `wild := true` `argNoNoprov_wild` derives it from `WildPairsF6.WildPairs6` and `¬ BadFree`.

**Status:** proved. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Handlers.Local (local_env)
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeLocalF6

open Equiv.Whole.RelF4 (maskSc lvF4 llF4)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Corr (InstRel)
open Equiv.Fragment (Prog InF6)

/-- **`free`'s local argument holds a pointer** (`FreeRootF6.freeRoot6_of_freeOk`'s slot argument):
the call's `ptr` operand is a local of `EnvRel`'s scope with a `ValRel` value at `ptr`, no
`noprov` (`NoNoprov`), so a non-poison value is a `DVALUE_Pointer`. -/
theorem freeArg_ptr6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {Γ : Ctx} {ρ : Env} {l : local_env} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {cc : LLVM2Lean.IR.Call} (hok : Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true)
    (hE : EnvRel μ.ι (maskSc dead sc) Γ l ρ)
    (hI : InstRel m (maskSc dead sc) id ins md (.call cc))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call cc) = .ok ())
    (hNN : FreeRootF6.ArgNoNoprov (maskSc dead sc) ρ ins)
    {y : local_id} (hy : Equiv.Sim.FreeSim4.freeArg? ins = some y)
    (hnp : Maps.lookup y l ≠ some (DVALUE_Base DVALUE_Poison)) :
    ∃ p, Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer p)) := by
  obtain ⟨n0, fname, y', anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy
  subst hy
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, ccc⟩ := cc
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hI with
  | call hC =>
  obtain ⟨fs, hfe0, -, -, -, hA, -⟩ := hC
  cases hfe0
  simp only at hA
  cases hA with
  | @cons _ _ _ _ a _ as _ _ hta hO _ =>
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv⟩ := hE.2.2 lvl y' hsc
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  have hck := hops (a.val, a.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht0 : t = .ptr 0 := by
    cases hq : (t == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  have hdt := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht ht0
  have hnn : Equiv.Whole.RelF3.valNoprov w = false := hNN y' lvl w rfl hsc hρ
  obtain ⟨p, q0, rfl, rfl⟩ := Equiv.Whole.RelF4.freeArgPtr_walk4 hv hdt hnn
    (fun h => hnp (h ▸ hl))
  exact ⟨p, hl⟩

/-- **`free`'s argument slot holds no `noprov` at `wild := true`** (`FreeRootF6.ArgNoNoprov`, which
F6a reads off `NoNoprov`): the slot's value is a `ValRel` pointer (the call's well-formedness, as in
`freeArg_ptr6`). `PtrRel.noprovNil` is excluded by the slot's `WildPairsF6.WildPair` (provenance
`some []` against a `.noprov`), and `PtrRel.noprovWild`, Vellvm's `(a, none)`, by `hnz` at `a = 0`
(the null arm's operand) and by `¬ GlueF4.BadFree` at `a ≠ 0`, since `ptrOf (a, none) = none`. A
poison local is `hnp`'s. -/
theorem argNoNoprov_wild {F : FTab} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope}
    {dead : List local_id} {Γ : Ctx} {ρ : Env} {x : VPos} {c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} {cc : LLVM2Lean.IR.Call}
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hok : Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true)
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hE : WildPairsF6.EnvRel6 true μ.ι (maskSc dead sc) Γ (locals x.st) ρ)
    (hI : InstRel m (maskSc dead sc) id ins md (.call cc))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call cc) = .ok ())
    (hbf : ¬ GlueF4.BadFree F x) {y : local_id}
    (hy : Equiv.Sim.FreeSim4.freeArg? ins = some y)
    (hnp : Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison))
    (hnz : ∀ a, Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a)) →
      a.1.toInt ≠ 0) :
    FreeRootF6.ArgNoNoprov (maskSc dead sc) ρ ins := by
  intro y1 lvl1 w1 hy1 hsc1 hρ1
  rw [hy] at hy1; cases hy1
  obtain ⟨n0, fname, y', anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
  simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy
  subst hy
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, ccc⟩ := cc
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  cases hI with
  | call hC =>
  obtain ⟨fs, hfe0, -, -, -, hA, -⟩ := hC
  cases hfe0
  simp only at hA
  cases hA with
  | @cons _ _ _ _ a _ as _ _ hta hO _ =>
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv⟩ := hE.1.2.2 lvl y' hsc
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  have hck := hops (a.val, a.ty) (by
    simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
  rw [hav, hat] at hck
  simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
  have ht0 : t = .ptr 0 := by
    cases hq : (t == LLVM2Lean.IR.Ty.ptr 0)
    · simp [hq] at hck
    · exact beq_iff_eq.1 hq
  have hdt := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht ht0
  subst hdt
  -- `y'` holds a pointer (its slot `lvl` is at `ptr`, and it is not poison)
  obtain ⟨⟨a0, pr⟩, rfl⟩ : ∃ p, dv = DVALUE_Base (DVALUE_Pointer p) := by
    cases hv with
    | ptr p q _ => exact ⟨p, rfl⟩
    | poison => exact absurd hl hnp
  -- the slot `lvl1` relates the same value
  obtain ⟨dv1, w1', t1, hl1, hρ1', -, dt1, -, hv1⟩ := hE.1.2.2 lvl1 y' hsc1
  rw [hl] at hl1; cases hl1
  rw [hρ1] at hρ1'; cases hρ1'
  have hwp := hE.2 lvl1 y' _ _ hsc1 hl hρ1
  cases hv1 with
  | ptr _ q hpq =>
    cases hpq with
    | alloc => rfl
    | nullBlock => rfl
    | nullBlockWild => rfl
    | noprovNil _ _ _ =>
      exact absurd (hwp.2 ⟨_, _, _, _, rfl⟩) (by simp)
    | noprovWild _ _ _ =>
      exfalso
      have hfe : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name fname))) = true := by
        simp only [GlueF4.libIntr?] at hli
        simp only [GlueF4.isFreeExp, hli, Equiv.Whole.RelF4.string_eqb_refl']
      have hhf : GlueF4.headFree x =
          some (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y')) := by
        simp only [GlueF4.headFree, hcode, hfe, ite_true]
      have hev : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer))
          (EXP_Ident (ID_Local y')) x.st (DVALUE_Base (DVALUE_Pointer (a0, none))) :=
        Equiv.Whole.RelF4.evalTo_atom2
          (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
      refine hbf ⟨_, _, _, a0, hhf, hev, ⟨_, rfl, rfl⟩, hnz _ hl, ?_⟩
      rintro ⟨aid, hpo, -⟩
      simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?] at hpo

/-- **The local-root arm of `free`, F6**: a non-poison, non-null local argument of a `free` head
that is not `BadFree` is a `FreeRoot` (module docstring). -/
theorem freeLocal_root6 {ws : List FnWit} {F : FTab} {p : Prog} {m : Module}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : InF6 p)
    (hdecl : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "free") = true)
    {d : VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {vb : VBlock}
    (hvb : vb ∈ d.df_instrs.blks) {id : instr_id}
    {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hok : Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true)
    {μ : MemMap} {sc : Equiv.Corr.Scope} {dead : List local_id} {Γ : Ctx} {ρ : Env}
    {s : St} {x : VPos} {c : code dtyp} {cc : LLVM2Lean.IR.Call}
    (hcode : x.top.code = ((id, ins), md) :: c) (hN : (sc.filterMap _root_.id).Nodup)
    (hE : EnvRel μ.ι (maskSc dead sc) Γ (locals x.st) ρ)
    (hI : InstRel m (maskSc dead sc) id ins md (.call cc))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call cc) = .ok ())
    (hNN : FreeRootF6.ArgNoNoprov (maskSc dead sc) ρ ins) {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hMF : Equiv.Whole.RelF6.MemF6 μ x.st.1 s.mem wild Ad) (hAc : Equiv.Whole.RelF6.ActsF6 m s)
    (hR : Equiv.Ops.HeapSite.RootsInv μ s (Equiv.Corr.mallocRootsD d) (lvF4 (locals x.st))
      (llF4 sc ρ))
    (hbf : ¬ GlueF4.BadFree F x) {y : local_id}
    (hy : Equiv.Sim.FreeSim4.freeArg? ins = some y)
    (hnp : Maps.lookup y (locals x.st) ≠ some (DVALUE_Base DVALUE_Poison))
    (hnz : ∀ a, Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a)) →
      a.1.toInt ≠ 0) :
    Equiv.Sim.FreeSim4.FreeRoot μ x.st.1 s (locals x.st) y := by
  cases hn : Equiv.FragX.noNofreeDef p
  · obtain ⟨y', hy', hr⟩ := FreeRootF6.freeRoot6_of_freeOk hp hn hdecl hd hvb him hli hok hcode hN
      hE hI hw hNN hMF.inv hR hbf (fun y'' hy'' => by rw [hy] at hy''; cases hy''; exact hnp)
    rw [hy] at hy'; cases hy'
    exact hr
  · obtain ⟨⟨addr, pr⟩, hl⟩ := freeArg_ptr6 hok hE hI hw hNN hy hnp
    obtain ⟨n0, fname, y', anns, pa, rfl, rfl, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hok
    simp only [Equiv.Sim.FreeSim4.freeArg?, Option.some.injEq] at hy
    subst hy
    have hfe : GlueF4.isFreeExp (EXP_Ident (ID_Global (Name fname))) = true := by
      simp only [GlueF4.libIntr?] at hli
      simp only [GlueF4.isFreeExp, hli, Equiv.Whole.RelF4.string_eqb_refl']
    have hhf : GlueF4.headFree x =
        some (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local y')) := by
      simp only [GlueF4.headFree, hcode, hfe, ite_true]
    have hev : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base DTYPE_Pointer))
        (EXP_Ident (ID_Local y')) x.st (DVALUE_Base (DVALUE_Pointer (addr, pr))) :=
      Equiv.Whole.RelF4.evalTo_atom2
        (by simpa [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hl)
    have hlh : ∃ aid, Equiv.Whole.RunHypF3.ptrOf (DVALUE_Base (DVALUE_Pointer (addr, pr))) =
        some (addr, aid) ∧ GlueF4.LiveHeapStart x.st.1 addr aid := by
      refine Classical.byContradiction fun hno => ?_
      exact hbf ⟨_, _, _, addr, hhf, hev, ⟨_, rfl, rfl⟩, hnz _ hl, hno⟩
    obtain ⟨aid, hpo, hlh⟩ := hlh
    have hpr : pr = some [aid] := by
      rcases pr with _ | ⟨_ | ⟨a0, _ | _⟩⟩ <;>
        simp_all [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?]
    subst hpr
    exact FreeRootF6.freeRoot_of_heapStart6 hMF (FreeRootF6.hNY_of_noNofreeDef hC hn hAc) hlh hl

end Equiv.Whole.FreeLocalF6
