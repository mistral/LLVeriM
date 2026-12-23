import Equiv.Whole.UBFreeF4VecPadOnlyLower
import Equiv.Whole.UBFreeF4Converse4
import Equiv.Whole.RunHypF3NoMem

/-!
# `badAllocEndV`

`badAllocEndV : badAllocEndV_stmt` has the `Equiv.FragX.f4? p = true` premise in the same position as in
`walkStep4XE_ctx_stmt`/`converse4E_stmt`.

**Proof** (lowered side only):
* The head `load`/`store`'s pointer operand is related to LLVM2Lean's by `OpdRel` (`MidBlockF4`'s
  `CodeRel`), so it is a local `%z`, a global name, or one of `undef`/`poison`/`zeroinitializer`/`null`.
  The last four evaluate to a value with no `ptrOf`.
* For a global name, `EvalTo` reads genv (`vrun_gread_ret`), and `VecPadOnly`'s global clause keeps
  every aid of `V` out of it.
* For a local `%z`, `EvalTo` reads the top frame's locals (`vrun_lread_ret`). `VecPadOnly` at `aid`
  gives `addr = le.base`, so the offset is 0, and `VecPadDef` puts `%z` at a vecPad `alloca` of size
  `le.size` in a definition `d'` whose block map is the frame's. The frame's map is the current
  definition's (`HeadF1`, `SegAt`), so the head's block `vb` is a block of `d'`.
  `allocEndVecElemD_lower` (with `f4?` and `AllocEndVecElem p`) gives `elemUsesOkD z le.size d'.blks`,
  and its `load`/`store` clause at the head is `Store_size t ≤ le.size`.
-/

namespace Equiv.Whole.UBFreeF4AllocEndVecE

open Equiv.Bridge (MemMap PtrMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf headAccess inAlloc)
open Equiv.Whole.GlueF4 (logG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4)

set_option autoImplicit false

/-- **(c) The `V` side of `BadAllocEnd`**: under `AllocEndVecElem p` and `VecPadOnly V`, a head
`load`/`store` through a pointer to an aid of `V` stays inside Vellvm's logged allocation, so
`BadAllocEnd` at a `V` aid is impossible and `converse4E`'s `BadAllocEnd` case only meets the `=`
side of `LogExactE`. -/
def badAllocEndV_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : LLVM2Lean.IR.Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (V : N → Prop), VecPadOnly (Equiv.Corr.lower p) V x →
    ∀ (t : dtyp) (kk : N) (du : dtyp) (e : exp dtyp) (v : dvalue) (addr : Z) (aid : N)
      (le : Equiv.Whole.RunHypF3.LogE),
    headAccess x = some (t, kk, du, e) → Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st v →
    ptrOf v = some (addr, aid) → logG (Equiv.Corr.lower p) x aid = some le → V aid →
    inAlloc (addr.toInt - le.base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat le.size.toNat = true

/-- A pointer's aid is among its value's aids. -/
theorem aid_mem_of_ptrOf' {v : dvalue} {addr : Z} {aid : N} (h : ptrOf v = some (addr, aid)) :
    aid ∈ RelF3.dvAids v := by
  unfold ptrOf at h
  split at h
  · rename_i a
    simp only [RelF3.dvAids]
    cases hq : Equiv.Bridge.VPtr.aid? a <;> simp_all
  · cases h

/-- The pointer operand of a head access, related by `OpdRel` at `ptr`, is a local, a global name, or
an atom whose value has no `ptrOf`. -/
theorem ptrOpd_cases {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {e : exp dtyp}
    {pL : LLVM2Lean.IR.Opd} (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e pL)
    {F : FTab} {s : FusedS} {v : dvalue}
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e s v) :
    (∃ z, e = EXP_Ident (ID_Local z) ∧ Maps.lookup z (locals s) = some v) ∨
    (∃ g, Maps.lookup g (globals s) = some v) ∨ ptrOf v = none := by
  have hgl : ∀ g, e = EXP_Ident (ID_Global g) → ∃ g, Maps.lookup g (globals s) = some v := by
    intro g rfl
    have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hv
    rw [Equiv.Sim.Call.denote_exp'_global] at h
    exact ⟨g, RelF4.vrun_gread_ret h⟩
  have hat : ∀ a, Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s)
      (some (.DTYPE_Base .DTYPE_Pointer)) e = some a → ptrOf a = none → ptrOf v = none := by
    intro a ha hpa
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hv (RelF4.evalTo_atom4 (F := F) ha)
    rw [this]; exact hpa
  cases hO with
  | @loc z _ _ =>
    have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hv
    rw [denote_exp'_local] at h
    exact .inl ⟨z, rfl, RelF4.vrun_lread_ret h⟩
  | const hc =>
    cases hc with
    | undef _ =>
      refine .inr (.inr (hat (DVALUE_Base DVALUE_Poison) ?_ rfl))
      · simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
          Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal]
        simp [poison_of_dtyp, dtyp_is_empty]
    | poison _ =>
      refine .inr (.inr (hat (DVALUE_Base DVALUE_Poison) ?_ rfl))
      · simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
          Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal]
        simp [poison_of_dtyp, dtyp_is_empty]
    | zero _ _ =>
      refine .inr (.inr (hat (DVALUE_Base (DVALUE_Pointer null)) ?_ rfl))
      simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
        Equiv.Sim.InstrF2.atomVal2, default_dvalue_of_dtyp, default_dvalue_base_of_dtyp_base]; rfl
    | null => exact .inr (.inr (hat (DVALUE_Base (DVALUE_Pointer null)) rfl rfl))
    | func _ _ => exact .inr (.inl (hgl _ rfl))
    | global _ _ => exact .inr (.inl (hgl _ rfl))
    | decl _ _ _ => exact .inr (.inl (hgl _ rfl))

theorem badAllocEndV : badAllocEndV_stmt := by
  intro p ws m F genv o _hC _hD _hL hf4 hel μ x w d cv cl hH hS hM V hV t kk du e v addr aid le
    hh hv hp hle haV
  have hElem := Equiv.Whole.UBFreeF4VecPadOnly.allocEndVecElemD_lower p hf4 hel
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  -- `VecPadOnly` at `aid`
  obtain ⟨le', hlog, hloc, hglob⟩ := hV aid haV
  have hle' : le = le' := by
    simp only [logG, hlog, Option.some_or, Option.some.injEq] at hle
    exact hle.symm
  subst hle'
  have haid := aid_mem_of_ptrOf' hp
  -- the head block `vb` is a block of every definition whose map is the frame's
  have hvbD : ∀ d' : VDef, x.top.bmap = ocfg_map (blks (df_instrs d')) → vb ∈ (df_instrs d').blks := by
    intro d' hbm
    have h1 : x.top.bmap = ocfg_map d.df_instrs.blks := by rw [← hS.1]; exact hH.2.2.2.2.1
    have hfind : Equiv.Corr.findBlock vb.blk_id d.df_instrs.blks = some vb := by
      simp only [Equiv.Whole.Scope.vblockOf, Option.bind_eq_some_iff] at hvb
      obtain ⟨bid, -, hf⟩ := hvb
      have hid : vb.blk_id = bid := by simpa [Equiv.Corr.findBlock] using List.find?_some hf
      rw [hid]; exact hf
    have : RM.find vb.blk_id (ocfg_map (blks (df_instrs d'))) = some vb := by
      rw [← hbm, h1, Equiv.Whole.CallGlue.findBlock_ocfg_map]; exact hfind
    exact RunHypF3NoMem.mem_of_find_ocfg_map this
  -- the head instruction
  rcases rest with _ | ⟨⟨⟨id, ins⟩, md⟩, c⟩
  · simp [headAccess, hcx] at hh
  have hmem : ((id, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
  -- the local case: `%z` holds `v`, so `z` is a vecPad `alloca` of size `le.size` of the frame's
  -- definition, whose `elemUseOkD` clause at the head bounds the access
  have hlocal : ∀ z, Maps.lookup z (locals x.st) = some v →
      (Equiv.Whole.UBFreeF4VecPadOnly.elemUseOkD z le.size ins = true →
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ≤ le.size.toNat) →
      inAlloc (addr.toInt - le.base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat le.size.toNat = true := by
    intro z hz hbound
    obtain ⟨hpv, d', hd', hbm, blk, hblk, t', anns, md', hal, hvp, hS'⟩ :=
      hloc (x.top.bmap, x.st) (List.mem_cons_self ..) z v hz haid
    rw [hp] at hpv
    simp only [Option.some.injEq, Prod.mk.injEq] at hpv
    obtain ⟨rfl, -⟩ := hpv
    have hel' := hElem d' hd' blk hblk z t' anns md' hal hvp
    rw [hS'] at hel'
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.elemUsesOkD, List.all_eq_true, Bool.and_eq_true] at hel'
    have hok := (hel' vb (hvbD d' hbm)).1.2 ((id, ins), md) hmem
    have := hbound hok
    simp only [inAlloc, Int.sub_self, Int.le_refl, decide_true, Int.zero_add, Bool.true_and,
      decide_eq_true_eq]
    exact_mod_cast this
  cases hCR with
  | cons hI _ _ =>
  have hst' : x.st = st := hst
  cases hI with
  | load _ _ hO _ _ =>
    simp only [headAccess, hcx, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, -, rfl, rfl⟩ := hh
    rcases ptrOpd_cases hO hv with ⟨z, rfl, hz⟩ | ⟨g, hg⟩ | hn
    · refine hlocal z hz fun hok => ?_
      simp only [Equiv.Whole.UBFreeF4VecPadOnly.elemUseOkD, beq_self_eq_true, Bool.not_true,
        Bool.false_or, decide_eq_true_eq] at hok
      exact hok
    · exact absurd haid (hglob g v hg)
    · rw [hn] at hp; cases hp
  | store _ _ _ hO _ =>
    simp only [headAccess, hcx, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, -, rfl, rfl⟩ := hh
    rcases ptrOpd_cases hO hv with ⟨z, rfl, hz⟩ | ⟨g, hg⟩ | hn
    · refine hlocal z hz fun hok => ?_
      simp only [Equiv.Whole.UBFreeF4VecPadOnly.elemUseOkD, beq_self_eq_true, Bool.not_true,
        Bool.false_or, decide_eq_true_eq, Bool.and_eq_true] at hok
      exact hok.2
    · exact absurd haid (hglob g v hg)
    · rw [hn] at hp; cases hp
  | _ => simp [headAccess, hcx] at hh

end Equiv.Whole.UBFreeF4AllocEndVecE
