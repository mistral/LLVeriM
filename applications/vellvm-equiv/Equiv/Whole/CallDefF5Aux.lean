import Equiv.Whole.GlueF5Step
import Equiv.Whole.InF5Facts
import Equiv.Whole.RelF4Lock
import Equiv.Sim.TermF5Edge
import Equiv.Sim.CallF5
import Equiv.Sim.MemF5Helpers

/-!
# Auxiliary lemmas of `call_step5_def_gen`

`WalkCallF5.call_step5_def_gen` is `RelF4.call_step4_def_gen` over F5's machine. F4's proof reads
F4's call facts through a few auxiliary lemmas stated at F4's atoms (`tatomD4`, `atomVal4`,
`ArgSrc4`) or F4's LLVM2Lean types (`tyL2`, `scalarTyL`). This file restates them at F5's
(`tatomD5`, `atomVal5`, `CallF5.ArgSrc5`, `retTyL5`, `scalarTyL5`); each is F4's lemma with that
substitution, and its proof is F4's plus the floating-point cases.

| F5 lemma | F4 original |
|---|---|
| `argLive5_of_src` | `RelF4.argLive4_of_src` |
| `argLogG5_of_src` | `RelF4.argLogG_of_src` |
| `noFrag4_callEntry5` (with `argBlockOk_of_opd5`, `argsBlockOk_of_args5`) | `NoFrag4Boundary.noFrag4_callEntry4` |
| `plainV_of_ret5` | `RelF3.plainV_of_ret3` |
| `plain_of_ret5` | `RelF3.plain_of_ret3` |
| `scalar_shape5` | `RelF3.scalar_shape` |
| `forall2_evalTo_args5` (with `evalTo_atom5`) | `PrefixLockGenCallStep.forall2_evalTo_args4` |
| `noLibHead_call_def5` | `RelF4.noLibHead_call_def` |
| `R_F5_callee_entry5` | `RelF4.R_F4_callee_entry` (at `R_F5 … Rq`, any `Rq`) |

`ptrOrigin_atomVal5` is where an F5 atom's pointer leaves come from.

Statements are internal helpers of `call_step5_def_gen`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemF3)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF5 (S5 OracleFrom)
open Equiv.Whole.GlueF5Step (R_F5)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkCallF5

section PtrOrigin5
open Equiv.Corr (mentionsD mentionsDL atomD5 atomD5L)
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)
open Equiv.Whole.RelF3 (dvPtrs dvAids)

mutual
/-- **Where a pointer leaf of an F5 atom's value comes from** (`RelF3.ptrOrigin_atomT3` at F5):
`null`'s (or a `zeroinitializer`'s), the genv pointer of a global `@g` named in the atom (in `gl`,
by `atomD5`), or a local the atom mentions. A floating-point literal has no pointer leaf. -/
theorem ptrOrigin_atomVal5 {gl : List global_id} (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (t : Option dtyp) (e : exp dtyp) (v : dvalue)
    (ha : atomD5 gl e = true) (h : atomVal5 l genv t e = some v) :
    ∀ p ∈ dvPtrs v, p.2 = some [] ∨
      (∃ g gv, g ∈ gl ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  cases e with
  | EXP_Struct es =>
    rw [atomVal5.eq_1, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Array es =>
    rw [atomVal5.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Vector es =>
    rw [atomVal5.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Cstring es =>
    rw [atomVal5.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    simp only [dvPtrs] at hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p hp with
      h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Float f =>
    cases t with
    | none => simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] at h
    | some dt =>
      rw [atomVal5.eq_5] at h
      intro p hp
      split at h
      · rename_i w hw
        cases h
        unfold denote_float_syntax_as_float at hw
        split at hw <;> (try split at hw) <;> cases hw <;> simp [dvPtrs] at hp
      all_goals cases h
  | EXP_Null =>
    intro p hp
    rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
    simp only [Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at h
    subst h
    simp only [dvPtrs, List.mem_singleton] at hp
    subst hp; exact .inl rfl
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [atomVal5.eq_6] at h
      have hg : g ∈ gl := by simpa [atomD5] using ha
      exact fun p hp => .inr (.inl ⟨g, v, hg, h, hp⟩)
    | ID_Local y =>
      intro p hp
      rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
      rcases Equiv.Whole.RelF3.ptrOrigin_atomVal2 l t _ v (by simpa [Equiv.Sim.InstrF3.atomVal3] using h)
        (fun fs => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩) p hp with h | h
      · exact .inl h
      · exact .inr (.inr h)
  | _ =>
    intro p hp
    rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
    rcases Equiv.Whole.RelF3.ptrOrigin_atomVal2 l t _ v (by simpa [Equiv.Sim.InstrF3.atomVal3] using h)
      (fun fs => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩) p hp with h | h
    · exact .inl h
    · exact .inr (.inr h)
/-- `ptrOrigin_atomVal5` on the fields of an aggregate literal. -/
theorem ptrOrigin_atomVal5L {gl : List global_id} (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (es : List (dtyp × exp dtyp))
    (vs : List dvalue) (ha : atomD5L gl es = true) (h : atomVal5L l genv es = some vs) :
    ∀ p ∈ dvPtrs.dvPtrsL vs, p.2 = some [] ∨
      (∃ g gv, g ∈ gl ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsDL y es = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  match es, ha, h with
  | [], _, h =>
    simp only [atomVal5L, Option.some.injEq] at h; subst h
    intro p hp; simp [dvPtrs.dvPtrsL] at hp
  | (t, e) :: es, ha, h =>
    simp only [atomD5L, Bool.and_eq_true] at ha
    rw [atomVal5L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      intro p hp
      simp only [dvPtrs.dvPtrsL, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases ptrOrigin_atomVal5 l genv (some t) e v ha.1.2 hv p hp with h | h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩)
      · rcases ptrOrigin_atomVal5L l genv es vs' ha.2 hvs p hp with h | h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩)
    · cases h
end

end PtrOrigin5

/-! ## Arguments -/

section Args
open Equiv.Whole.RelF4 (LiveF4 GlobalConstAid HeapAid LocalsInLogG)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.OpdF5 (atomVal5)

/-- **One argument's liveness, F5** (`RelF4.argLive4_of_src` at `CallF5.ArgSrc5`): an argument whose
source is a caller's local (not `argv`), an address (`AddrCase4`) or a pointer-free constant has the
liveness `ArgsLiveF4` asks of it, from the caller's `LiveF4`. -/
theorem argLive5_of_src {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (hLv : LiveF4 μ ex x ρ mem) {l : Vellvm.Semantics.Handlers.local_env} (hl : locals x.st = l)
    {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hS : Equiv.Sim.CallF5.ArgSrc5 μ mem l ρ dt e dv w) (hV : ValRel μ.ι dt dv w)
    (hxa : Equiv.Sim.InstrF3.NotArgv ex e) :
    (∀ p ∈ dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
    ∀ aid ∈ dvAids dv,
      (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
      (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
      ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
        (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false) := by
  subst hl
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -, -⟩ := hLv
  rcases hS with ⟨i, he, hi, hw⟩ | hc | ⟨-, hp, hn⟩
  · have hex : ex ≠ some i := fun h => hxa i h he
    exact ⟨h0 i dv hi, h4 w hw, fun aid ha => ⟨hAO i dv hi hex aid ha, h1 i dv hi aid ha⟩⟩
  · obtain ⟨q, rfl, hc, hgp⟩ := hc
    unfold Equiv.Sim.InstrF4Mem.AddrCase4 at hc
    rcases hc with ⟨hd, hq⟩ | ⟨addr, hd, hq⟩ | ⟨addr, aid, b, base, hd, hb, hq, -⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs], rfl, by simp [RelF3.dvAids]⟩
    · subst_vars
      exact ⟨by simp [RelF3.dvPtrs], rfl, by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]⟩
    · subst_vars
      refine ⟨by simp [RelF3.dvPtrs], rfl, fun aid' ha => ?_⟩
      have : aid' = aid := by
        simpa [RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?] using ha
      subst this
      -- an address argument with an allocation's provenance is `@g` (`ArgSrc5`'s global clause)
      obtain ⟨a0, aid0, b0, base0, k, heq, hb0, hk, hgc, hlive, hhid, hpad⟩ := hgp addr aid' rfl
      simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨fun _ => ⟨b0, base0, k, hb0, hk, hlive, hhid, hpad⟩, .inl ⟨b0, base0, k, hb0, hk, hgc⟩⟩
  · -- a pointer-free constant: no pointer leaf, so no aid
    refine ⟨by simp [hp], hn, fun aid ha => ?_⟩
    rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by simp [hp])] at ha
    cases ha

/-- **A call argument's aids are in `logG`, F5** (`RelF4.argLogG_of_src` at `atomVal5`/`ArgSrc5`):
an argument with source `ArgSrc5` (a caller's local other than `argv`, an address, or a pointer-free
constant) or `@g` carries only aids of the caller's `logG`. -/
theorem argLogG5_of_src {μ : MemMap} {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {mem : Mem} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {dv : dvalue} {w : Val}
    (hLG : LocalsInLogG q x ex) (hglx : globals x.st = genv)
    (hgp : ∀ g, e = EXP_Ident (ID_Global g) →
      g ∈ Equiv.Corr.globNamesD q ∧ ∃ pv, Maps.lookup g genv = some (DVALUE_Base (DVALUE_Pointer pv)))
    (hxm : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hv : atomVal5 (locals x.st) genv (some dt) e = some dv)
    (hS : Equiv.Sim.CallF5.ArgSrc5 μ mem (locals x.st) ρ dt e dv w) (hV : ValRel μ.ι dt dv w) :
    ∀ aid ∈ dvAids dv, (GlueF4.logG q x aid).isSome = true := by
  intro aid ha
  by_cases hg : ∃ g, e = EXP_Ident (ID_Global g)
  · obtain ⟨g, rfl⟩ := hg
    obtain ⟨hgm, pv, hlk⟩ := hgp g rfl
    rw [atomVal5.eq_6, hlk] at hv
    cases hv
    exact Equiv.Whole.RelF4.logG_global hgm (by rw [hglx]; exact hlk) ha
  · rcases hS with ⟨i, he, hi, -⟩ | ⟨q', rfl, hc, -⟩ | ⟨-, hp, -⟩
    · exact hLG i dv hi (fun h => by have := hxm i h; subst he; simp [Equiv.Corr.mentionsD] at this) aid ha
    · rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid', b, base, rfl, -, -, -⟩
      · simp [dvAids] at ha
      · simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha
      · -- a pointer value of a non-global F5 atom is its F3 value (aggregates and floats are not pointers)
        have hv3 : Equiv.Sim.InstrF3.atomVal3 (locals x.st) (some dt) e =
            some (Equiv.Ops.vptr (addr, some [aid'])) := by
          cases e with
          | EXP_Struct es =>
            rw [atomVal5.eq_1, Option.map_eq_some_iff] at hv
            obtain ⟨vs, -, h⟩ := hv
            unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all [Equiv.Ops.vptr]
          | EXP_Array es =>
            rw [atomVal5.eq_2, Option.map_eq_some_iff] at hv
            obtain ⟨vs, -, h⟩ := hv
            unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all [Equiv.Ops.vptr]
          | EXP_Vector es =>
            rw [atomVal5.eq_3, Option.map_eq_some_iff] at hv
            obtain ⟨vs, -, h⟩ := hv
            unfold canonicalize_agg at h; split at h <;> (try split at h) <;> simp_all [Equiv.Ops.vptr]
          | EXP_Cstring es =>
            rw [atomVal5.eq_4, Option.map_eq_some_iff] at hv
            obtain ⟨vs, -, h⟩ := hv
            cases h
          | EXP_Float f =>
            rw [atomVal5.eq_5] at hv
            split at hv
            · rename_i w hw
              cases hv
              unfold denote_float_syntax_as_float at hw
              split at hw <;> (try split at hw) <;> cases hw
            all_goals cases hv
          | EXP_Ident i =>
            cases i with
            | ID_Global g => exact absurd ⟨g, rfl⟩ hg
            | ID_Local y =>
              rwa [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)
                (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
                (by intro _ _ _ h; cases h)] at hv
          | _ =>
            rwa [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h)
              (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
              (by intro _ _ _ h; cases h)] at hv
        obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
        rcases Equiv.Whole.RelF4.ptrOrigin_atomVal3_ptr _ _ _ _ hv3 p hp with h | ⟨y, v', hy, hl, hp'⟩
        · rw [hpa] at h; cases h
        · refine hLG y v' hl (fun hey => ?_) aid
            (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
          rw [hxm y hey] at hy; cases hy
    · rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by simp [hp])] at ha
      cases ha

end Args

/-! ## `NoFrag4` at the callee's entry -/

section NoFrag5
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Bridge (TyRel)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Whole.NoFrag4Call (ArgBlockOk noFrag4_callSt)
open Vellvm.Semantics.Handlers.Local (local_env)

/-- **One argument of an F5 call points only into fragment-free blocks**
(`NoFrag4Boundary.argBlockOk_of_opd` at `tatomD5`/`atomVal5`). -/
theorem argBlockOk_of_opd5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l)
    {dt : dtyp} {e : exp dtyp} {t : LLVM2Lean.IR.Ty} {p : Opd}
    (hty : TyRel dt t) (hO : Equiv.Corr.OpdRel m sc dt e p)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e) (hxa : NotArgv ex e) (hc : Opd.check m Γ p t = .ok ())
    {dv : dvalue} (hv : atomVal5 l genv (some dt) e = some dv) :
    ∀ addr aid, PtrIn (addr, some [aid]) dv → ArgBlockOk μ s aid := by
  intro addr aid hp
  cases hO with
  | loc hx =>
    rename_i y lvl
    have hy : Maps.lookup y l = some dv := by
      simpa [atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hv
    exact Equiv.Whole.NoFrag4Call.argBlockOk_of_local hN hy (fun h => hxa y h rfl) hp
  | const hK =>
    rename_i c
    by_cases hpt : dt = .DTYPE_Base .DTYPE_Pointer
    · subst hpt
      cases hty
      letI : Who := Who.main
      have hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e (.const c) := .const hK
      obtain ⟨a, w, ha, -, hcase, hnf⟩ :=
        Equiv.Sim.InstrF4Mem.addr_opd4 ⟨fun _ => 0, fun _ => 0⟩ hE hO
          (Equiv.Sim.CallF4.atomD4_of_ptrOpd hO) hL hxa hG hgo hc
      have ha5 := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 ha
      rw [hv] at ha5; cases ha5
      rcases hcase with ⟨rfl, -⟩ | ⟨a0, rfl, -⟩ | ⟨a0, aid0, b0, base0, rfl, hb0, -, -⟩
      · cases hp
      · cases Equiv.Sim.InstrF3.ptrIn_vptr hp
      · exact fun b base hb o q j as hf => hnf addr aid b base
          (congrArg Equiv.Ops.vptr (Equiv.Sim.InstrF3.ptrIn_vptr hp)).symm hb hN o q j as hf
    · exfalso
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hF
      simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hpo
      rcases hpo with (hpd | hloc) | ⟨hpf, -⟩
      · apply hpt; revert hpd; cases dt <;> simp [Equiv.Corr.ptrD]
      · cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
      · letI : Who := Who.main
        obtain ⟨dv', w, h1, -, hrel⟩ := Equiv.Sim.OpdF5.const_sim5 (H := LLVM2Lean.IR.Mem)
          (ι := μ.ι) (l := l) (genv := genv) hK hF.2 hF.1 hpf
        rw [h1] at hv; cases hv
        obtain ⟨t0, ht0, -⟩ := Equiv.Bridge.ValRel.hasTy hrel
        obtain ⟨hnp, -⟩ := Equiv.Sim.InstrF3.noPtr_of_valRel hrel ht0
          (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht0 hpf)
        exact hnp _ hp

/-- `argBlockOk_of_opd5` over a call's arguments (`NoFrag4Boundary.argsBlockOk_of_args` at F5). -/
theorem argsBlockOk_of_args5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg} {dvs : List dvalue},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ p ∈ args, NotArgv ex p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs →
    ∀ a ∈ Equiv.Sim.Call.callArgs args dvs, ∀ addr aid, PtrIn (addr, some [aid]) a.2 →
      ArgBlockOk μ s aid
  | _, _, _, dvs, .nil, _, _, _, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; simp [Equiv.Sim.Call.callArgs]
  | _, _, _, dvs, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hxa,
      hc, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨dv, hv, dvs', hvs, rfl⟩ := hm
    have ih := argsBlockOk_of_args5 hE hL hG hN hr (by simpa using hF')
      (fun p h => hgo p (List.mem_cons_of_mem _ h)) (fun p h => hxa p (List.mem_cons_of_mem _ h))
      (fun a' h => hc a' (by simp [h])) hvs
    intro x hx
    simp only [Equiv.Sim.Call.callArgs, List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact argBlockOk_of_opd5 hE hL hG hN hty ho hd hk (hgo _ List.mem_cons_self)
        (hxa _ List.mem_cons_self) (hc a (by simp)) hv
    · exact ih x hx

/-- **`NoFrag4` at an F5 callee's entry** (`NoFrag4Boundary.noFrag4_callEntry4` at
`tatomD5`/`atomVal5`): `R_F5_callee_entry5`'s `hNF`. -/
theorem noFrag4_callEntry5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l)
    {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {as : List LLVM2Lean.IR.Arg} {dvs : List dvalue}
    (hA : Equiv.Corr.ArgsRel m sc cps args as)
    (hF : args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true)
    (hgo : ∀ p ∈ args, GlobalOpd m p.1.2) (hxa : ∀ p ∈ args, NotArgv ex p.1.2)
    (hc : ∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ())
    (hm : args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs)
    (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (dfg : VDef) :
    NoFrag4 μ s (Equiv.Corr.argvOf dfg) (locals (callSt st1 dfg (Equiv.Sim.Call.callArgs args dvs))) :=
  noFrag4_callSt hN st1 dfg _ (argsBlockOk_of_args5 hE hL hG hN hA hF hgo hxa hc hm)

end NoFrag5

/-! ## Return values and scalar parameters -/

section Ret5
open Equiv.Bridge (TyRel)
open Equiv.Whole.RelF3 (dvPtrs dvAids valNoprov)

mutual
/-- `retTyL5` at a related Vellvm type: an F5 register type (`tyD5`) without a pointer
(`ptrFreeD`). -/
theorem tyD5_ptrFree_of_ret5 : ∀ {dt : dtyp} {t : Ty}, TyRel dt t → Equiv.Corr.retTyL5 t = true →
    Equiv.Corr.tyD5 dt = true ∧ Equiv.Corr.ptrFreeD dt = true
  | _, _, .int _, _ => by simp [Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
  | _, _, .fp v f hf, hr => by
      cases v <;> simp [Equiv.Bridge.fpTy?] at hf <;> subst hf <;>
        simp_all [Equiv.Corr.retTyL5, Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
  | _, _, .vec _ _ _ h, hr => by
      cases h <;> simp_all [Equiv.Corr.retTyL5, Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
  | _, _, .arr _ _ _ h, hr => by
      simp only [Equiv.Corr.retTyL5] at hr
      simp only [Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
      exact tyD5_ptrFree_of_ret5 h hr
  | _, _, .struct p _ _ h, hr => by
      cases p
      · simp only [Equiv.Corr.retTyL5] at hr
        simp only [Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
        exact tyD5L_ptrFreeL_of_ret5L h hr
      · simp [Equiv.Corr.retTyL5] at hr
  | _, _, .byte _, hr | _, _, .ptr, hr | _, _, .void, hr => by simp [Equiv.Corr.retTyL5] at hr
theorem tyD5L_ptrFreeL_of_ret5L : ∀ {dts : List dtyp} {ts : List Ty}, Equiv.Bridge.TyRelList dts ts →
    Equiv.Corr.retTyL5L ts = true → Equiv.Corr.tyD5L dts = true ∧ Equiv.Corr.ptrFreeDL dts = true
  | _, _, .nil, _ => by simp [Equiv.Corr.tyD5L, Equiv.Corr.ptrFreeDL]
  | _, _, .cons h hs, hr => by
      simp only [Equiv.Corr.retTyL5L, Bool.and_eq_true] at hr
      have h1 := tyD5_ptrFree_of_ret5 h hr.1
      have h2 := tyD5L_ptrFreeL_of_ret5L hs hr.2
      simp [Equiv.Corr.tyD5L, Equiv.Corr.ptrFreeDL, h1.1, h1.2, h2.1, h2.2]
end

mutual
/-- `RelF3.plain_of_tyD2` at `ptrFreeD`: a value of a pointer-free type has no pointer leaf on
Vellvm's side and no provenance-free pointer on LLVM2Lean's (`float`/`double` included). -/
theorem plain_of_ptrFree5 {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val}, ValRel ι dt v w →
    Equiv.Corr.ptrFreeD dt = true → dvPtrs v = [] ∧ valNoprov w = false
  | _, _, _, .int _ _, _ => by simp [dvPtrs, valNoprov]
  | _, _, _, .float _, _ => by simp [dvPtrs, valNoprov]
  | _, _, _, .double _, _ => by simp [dvPtrs, valNoprov]
  | _, _, _, .ptr _ _ _, h | _, _, _, .none, h => by simp [Equiv.Corr.ptrFreeD] at h
  | _, _, _, .poison _ t _, _ => ⟨by simp [dvPtrs], Equiv.Whole.RelF3.valNoprov_poisonFill t⟩
  | _, _, _, .struct _ _ _ _ hs, h => by
      simp only [Equiv.Corr.ptrFreeD] at h
      have := plain_of_ptrFree5F hs h
      simpa [dvPtrs, valNoprov] using this
  | _, _, _, .arr _ _ _ _ _ _ _ he, h => by
      simp only [Equiv.Corr.ptrFreeD] at h
      have := plain_of_ptrFree5E he h
      simpa [dvPtrs, valNoprov] using this
  | _, _, _, .vec _ _ _ _ _ _ _ he, h => by
      simp only [Equiv.Corr.ptrFreeD] at h
      have := plain_of_ptrFree5E he h
      simpa [dvPtrs, valNoprov] using this
theorem plain_of_ptrFree5F {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → Equiv.Corr.ptrFreeDL dts = true →
    dvPtrs.dvPtrsL vs = [] ∧ valNoprov.valNoprovL ws = false
  | _, _, _, .nil, _ => by simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL]
  | _, _, _, .cons hv hs, h => by
      simp only [Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at h
      have h1 := plain_of_ptrFree5 hv h.1
      have h2 := plain_of_ptrFree5F hs h.2
      simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL, h1.1, h1.2, h2.1, h2.2]
theorem plain_of_ptrFree5E {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → Equiv.Corr.ptrFreeD dt = true →
    dvPtrs.dvPtrsL vs = [] ∧ valNoprov.valNoprovL ws = false
  | _, _, _, .nil _, _ => by simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL]
  | _, _, _, .cons hv hs, h => by
      have h1 := plain_of_ptrFree5 hv h
      have h2 := plain_of_ptrFree5E hs h
      simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL, h1.1, h1.2, h2.1, h2.2]
end

/-- **A returned value is plain, F5** (`RelF3.plainV_of_ret3` at `retTyL5`): F5's return types
add `float`/`double`, whose values are LLVM2Lean integers. -/
theorem plainV_of_ret5 [Who] {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {w : Val}
    (ht : TyRel dt t) (hv : ValRel ι dt v w) (hr : Equiv.Corr.retTyL5 t = true ∨ t = .void) :
    Equiv.Sim.InstrF2.PlainV w := by
  rcases hr with hr | rfl
  · have h := tyD5_ptrFree_of_ret5 ht hr
    have hp : dt ≠ .DTYPE_Base .DTYPE_Pointer := by
      rintro rfl; simp [Equiv.Corr.ptrFreeD] at h
    exact Equiv.Sim.InstrF2.plainV_of_checkAttrs w
      (Equiv.Sim.CallF5.checkAttrs_empty_tyD5 hv h.1 hp "")
  · cases ht
    cases hv with
    | none => exact Equiv.Sim.InstrF2.plainV_unit
    | poison _ t' h => simp [Equiv.Bridge.toTy?] at h; subst h; exact Equiv.Sim.InstrF2.plainV_unit

/-- **A returned value has no pointer, F5** (`RelF3.plain_of_ret3` at `retTyL5`). -/
theorem plain_of_ret5 {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {w : Val}
    (ht : TyRel dt t) (hv : ValRel ι dt v w) (hr : Equiv.Corr.retTyL5 t = true ∨ t = .void) :
    dvPtrs v = [] ∧ dvAids v = [] ∧ valNoprov w = false := by
  have h : dvPtrs v = [] ∧ valNoprov w = false := by
    rcases hr with hr | rfl
    · exact plain_of_ptrFree5 hv (tyD5_ptrFree_of_ret5 ht hr).2
    · cases ht
      cases hv with
      | none => simp [dvPtrs, valNoprov]
      | poison _ t' h => simp [Equiv.Bridge.toTy?] at h; subst h; simp [dvPtrs, valNoprov, Val.poisonOf, Val.fill]
  refine ⟨h.1, ?_, h.2⟩
  cases ha : dvAids v with
  | nil => rfl
  | cons aid _ =>
    obtain ⟨p, hp, -⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids (v := v) (aid := aid) (by rw [ha]; simp)
    rw [h.1] at hp; cases hp

/-- **A scalar parameter's shape, F5** (`RelF3.scalar_shape` at `scalarTyL5`): a `float`/`double`
argument is an LLVM2Lean integer (or its poison), so it falls in the integer case. -/
theorem scalar_shape5 {ι} {s : St} {dt : dtyp} {t : Ty} {dv : dvalue} {w : Val}
    (ht : Equiv.Corr.scalarTyL5 t = true) (hT : TyRel dt t)
    (hV : ValRel ι dt dv w) (hP : Equiv.Sim.CallF3.PtrShape s dt w) :
    ((∃ n x, w = .int n x) ∨ ∃ p, w = .ptr (.val p) ∧ (s.mem.meta? p.blk).isSome = true) ∨
      w = .ptr .poison := by
  cases hT with
  | int sz =>
    cases hV with
    | int _ x => exact .inl (.inl ⟨_, _, rfl⟩)
    | poison _ t' h =>
      simp [Equiv.Bridge.toTy?] at h; subst h
      exact .inl (.inl ⟨_, _, rfl⟩)
  | fp v f hf =>
    cases hV with
    | float _ => exact .inl (.inl ⟨_, _, rfl⟩)
    | double _ => exact .inl (.inl ⟨_, _, rfl⟩)
    | poison _ t' h =>
      cases v <;> simp [Equiv.Bridge.fpTy?] at hf <;> subst hf <;>
        simp [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?] at h <;> subst h <;>
        exact .inl (.inl ⟨_, _, rfl⟩)
  | ptr =>
    rcases hP rfl with h | ⟨q, k, rfl, hk⟩
    · exact .inr h
    · exact .inl (.inr ⟨q, rfl, by simp [hk]⟩)
  | _ => simp [Equiv.Corr.scalarTyL5] at ht

end Ret5

/-! ## Vellvm's side of the call -/

/-- An F5 atom evaluates to its `atomVal5` value (`RelF4Walk.evalTo_atom4` at F5,
`OpdF5.VRun_atom5`). -/
theorem evalTo_atom5 {F : FTab} {t : Option dtyp} {e : exp dtyp} {s : FusedS} {v : dvalue}
    (h : Equiv.Sim.OpdF5.atomVal5 (locals s) (globals s) t e = some v) :
    Equiv.Whole.RunHypF3.EvalTo F t e s v :=
  fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r t e k s v h

/-- **A call's arguments evaluate, F5** (`PrefixLockGenCallStep.forall2_evalTo_args4` at
`atomVal5`): `CallPin`'s argument premise. -/
theorem forall2_evalTo_args5 {F : FTab} {s : FusedS} :
    ∀ {args : List ((dtyp × exp dtyp) × List param_attr)} {dvs : List dvalue},
      args.mapM (fun p => Equiv.Sim.OpdF5.atomVal5 (locals s) (globals s) (some p.1.1) p.1.2) =
        some dvs →
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        Equiv.Whole.RunHypF3.EvalTo F (some p.1.1) p.1.2 s dv) args dvs
  | [], dvs, h => by simp at h; subst h; exact .nil
  | p :: r, dvs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    exact .cons (evalTo_atom5 hw) (forall2_evalTo_args5 hws)

/-- **No library call at a call of a defined function, F5** (`RelF4.noLibHead_call_def` at
`f5frD?`): the callee is not an intrinsic and, being a definition of `q`, is not declared
(`InF5Facts.f5frD?_nodup`). -/
theorem noLibHead_call_def5 {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) {x : VPos}
    {id : instr_id} {dt : dtyp}
    {f : function_id} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) : GlueF4.NoLibHead q x := by
  intro i c hc
  rw [hcode] at hc; cases hc
  refine ⟨by simpa [GlueF4.libIntr?] using hni, ?_⟩
  cases f with
  | Name n =>
    have hN := (List.nodup_append.1 (Equiv.Whole.InF5Facts.f5frD?_nodup hD)).1
    have hany : q.m_declarations.any (fun d => decide (dc_name d = Name n)) = false := by
      rw [List.any_eq_false]
      intro d hd h
      exact (List.nodup_append.1 hN).2.2 _ (List.mem_map.2 ⟨d, hd, rfl⟩) _ hf (by simpa using h)
    simp only [GlueF4.libIO?, hany, Bool.and_false]
  | Anon _ => rfl
  | Raw _ => rfl

/-! ## The callee's entry -/

section Entries
open Equiv.Whole.RelF4 Equiv.Sim.Instr
open Equiv.Bridge (TyRel)
open Equiv.Ops (MemInv PtrFragCanon)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)

/-- **The callee's entries are related, F5** (`RelF4.R_F4_callee_entry` at `R_F5 … Rq`, any `Rq`;
`LockF5.R_F5_callee_entry` is this at `RqF5`), with the
counter premise `hOF` at the entry position: entering a function moves no oracle counter, so the
entry state's internal counter is `s1`'s. The proof is F4's, with `phiVals5` for `phiVals4` (the
entry block has no φ) and `hOF` for `AtBlockF5`'s `Tr` conjunct. -/
theorem R_F5_callee_entry5 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (Rq : VPos → List Req) (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hOF : OracleFrom (S5 q F) Rq o x (FVM.HasTicks.tick s1 .int)) (hos : s1.os.started = false) :
    ∃ n, R_F5 q ws m F genv o Rq μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) := by
  -- F3's entry at the empty-argument liveness, then `InvF4` at the arguments' F4 liveness: the
  -- invariant is the only part of `R_F3_callee_entry`'s conclusion that reads `ArgsLive`/`ArgvOnly`.
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : Equiv.Corr.findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [Equiv.Whole.Scope.vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hmeta : ∀ bk, (enterSt {} g (fng.attrs.meet {}) s1).mem.meta? bk = s1.mem.meta? bk := by
    intro bk; simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine ⟨Equiv.Whole.RelF1.nCalls vb.blk_code, ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, dfg, w,
    ⟨hg, hd, hw, hR, rfl, hty, hT⟩, hG, hGLog, hLib, Or.inl ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨0, b, vs.toArray, (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    ⟨vb, sc0, [], hb, hvb, hid, rfl, hsc, by simp [hphi, Equiv.Sim.TermF5.phiVals5], ?_, ?_, ?_, ?_,
    globalsLive4_enterSt _ _ _ hGL, rfl, hPd, ?_,
    fun _ => rfl, Nat.le_refl _, ?_, ?_, actsF4_enter {} g hfa hAc,
    fun _ h => by cases h; exact ⟨hLG, hMLG⟩, ?_, hOF⟩, hos⟩
  · exact EnvRel.mask _ (by simpa [addAll, GlueF4.entryL4, entryL, entryV] using hE)
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
    · obtain ⟨_, _, _, _, _, hfa⟩ := (Equiv.Corr.inertAttrsL_iff _).1 hfa
      simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true'] at hAF ⊢
      refine ⟨hAF.1, ?_, ?_⟩
      · simp [enterSt, hfa, hAF.2.1]
        rfl
      · -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
        -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); the entered activation's `errnomem` is the
        -- default `readwrite` (`FnAttrs.act`, `Sem/Frame.lean:233`) and `enterSt` keeps `addrs`
        simp only [Bool.or_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hAF ⊢
        simp [enterSt, hfa]
        exact hAF.2.2.imp_right fun h => ⟨rfl, h⟩
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · refine ⟨RelF3.memInv_setUsed _ _ ⟨Equiv.Bridge.MemRel.of_memory_stack
        (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
      hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
      ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
      hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩, RelF3.sizeBound_setUsed _ _ (SizeBound.push hMF.sb),
      Equiv.Ops.LiveBound.NoCopy.push hMF.nc, RelF3.ptrFragCanon_setUsed _ _ hMF.canon,
      ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩, MemF3.nofrag_pushFrame hMF.nofrag,
      fun b o hp => by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hMF.padG b o hp⟩
  · obtain ⟨h0, h4, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact RelF3.lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
      RelF3.stackKept_enterSt _ _ _ _, RelF3.fixedKept_enterSt _ _ _ _, noFrag4_enterSt hNF,
      calleeKeep4_enterSt, fun aid b base k hb hk => hBK aid b base k hb (by rw [hmeta] at hk; exact hk)⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · exact h4 w (by simpa using hw)
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases (h1 a ha' aid ha).2 with ⟨b, r, k, hb, hk, hgk⟩ | ⟨b, r, k, fam, hb, hk, hh, hpd⟩ |
          ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7, ⟨fr, hfr, hb⟩, h8⟩
      · exact Or.inl ⟨b, r, k, hb, by rw [hmeta]; exact hk, hgk⟩
      · exact Or.inr (Or.inl ⟨b, r, k, fam, hb, by rw [hmeta]; exact hk, hh, hpd⟩)
      · exact Or.inr (Or.inr ⟨le, b, k, h1, h2, by rw [hmeta]; exact h3, h4, h5, h6, h7,
          ⟨fr, by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, hfr], hb⟩, h8⟩)
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by rw [hmeta] at hk; exact hk) hs
    · intro aid b base k fam hb hk hs
      exact hHL aid b base k fam hb (by rw [hmeta] at hk; exact hk) hs
    · intro i v hv hex aid ha hGC
      obtain ⟨b, r, k, hb, hk, hgk⟩ := hGC
      obtain ⟨b', r', k', hb', hk', hl, hh, hpd⟩ :=
        hAO i v hv hex aid ha ⟨b, r, k, hb, by rw [hmeta] at hk; exact hk, hgk⟩
      exact ⟨b', r', k', hb', by rw [hmeta]; exact hk', hl, hh, hpd⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by rw [hmeta]; exact hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      rw [hmeta] at hk; exact hk
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl
  · -- No root has a slot at the entry scope (the arguments, `RelInit.entry_block`).
    obtain ⟨b', vb', hb', hvb', -, -, -, -, -, -, -, -, hsc'⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'
    rw [hsc] at hsc'
    have e0 : sc0 = dfg.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
    subst e0
    exact rootsF4_entry hR
  · exact GlueF4.constGlobals_of_meta hCG hmeta


end Entries

end Equiv.Whole.WalkCallF5
