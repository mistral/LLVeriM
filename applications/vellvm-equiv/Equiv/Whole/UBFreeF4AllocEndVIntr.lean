import Equiv.Whole.UBFreeF4VecPadOnlyCall
import Equiv.Whole.UBFreeF4VecPadOnlyLower
import Equiv.Whole.UBFreeF4AllocEndVecE

/-!
# `badAllocEndV_intr`

A head memory intrinsic (`llvm.memset/memcpy/memmove`) never accesses an aid of
the ghost set `V`:

* the accessed operand is one of the call's arguments, an F4 typed atom (`callOkD4`'s `tatomD4`);
* `RelF4.atomAids4` traces an aid of its value to a local the operand mentions, or to a global
  (`globalLogE`); the global needs `GlobPtrs`, from `MidBlockF4`'s `GlobalsLive4` and `CorrWith`
  (`globalsInv_of_globalsLive4`, `globPtrs_of_inv`);
* `VecPadOnly` excludes the global (`notV_of_globalLogE`) and puts the local at a vecPad `alloca` of
  the top frame's definition (`VecPadDef`);
* `AllocEndVecElemD` (`allocEndVecElemD_lower`, from `f4?` and `AllocEndVecElem p`) then forbids the
  call from mentioning that local (`elemUseOkD`'s last case, read at the call's block through
  `elemUses_block`): contradiction.

The call's block is a block of the top frame's map: `MidBlockF4` places the head in `vb`, a block of
`d` (`vblockOf`), and `HeadF1`/`SegAt` give `x.top.bmap = ocfg_map d.blks`.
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
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open LLVM2Lean.IR (Module Mem St)
open FVM (Orc)

set_option autoImplicit false

/-- **(c') The `V` side of `BadIntrAccess`**: under `f4?`, `AllocEndVecElem p` and `VecPadOnly V`,
no accessed operand of a head memory intrinsic (`llvm.memset/memcpy/memmove`) evaluates to a
pointer to an aid of `V`: the only locals holding such a pointer are vecPad `alloca` results
(`VecPadDef`), which `elemUsesOkD` forbids in any instruction other than a direct `load`/`store`;
globals hold none. So `converse4E`'s `BadIntrAccess` case (`checkUB_intr`) only meets the `=` side
of `LogExactE`. -/
def badAllocEndV_intr_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : LLVM2Lean.IR.Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (V : N → Prop), VecPadOnly (Equiv.Corr.lower p) V x →
    ∀ (i : LLVM2Lean.IR.Intrinsic) (args : List (dtyp × exp dtyp)) (a : dtyp × exp dtyp) (wr : Bool)
      (v : dvalue) (addr : Z) (aid : N),
    Equiv.Whole.GlueF4.headMemIntr x = some (i, args) → (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i args →
    Equiv.Whole.RunHypF3.EvalTo F (some a.1) a.2 x.st v → ptrOf v = some (addr, aid) → ¬ V aid

/-- `headMemIntr`'s inversion: the head is a direct call of a global, whose typed operands are
`args`. -/
theorem headMemIntr_some {x : VPos} {i : LLVM2Lean.IR.Intrinsic} {args : List (dtyp × exp dtyp)}
    (h : Equiv.Whole.GlueF4.headMemIntr x = some (i, args)) :
    ∃ (id : instr_id) (t : dtyp) (s : string) (argsE : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
      (c : code dtyp),
      x.top.code = ((id, INSTR_Call (t, EXP_Ident (ID_Global (Name s))) argsE anns obs), md) :: c ∧
      args = argsE.map Prod.fst := by
  unfold Equiv.Whole.GlueF4.headMemIntr at h
  split at h
  · rename_i id t s argsE anns obs md c heq
    cases hm : Equiv.Corr.memIntr? s with
    | none => rw [hm] at h; cases h
    | some i' =>
      rw [hm] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨id, t, s, argsE, anns, obs, md, c, heq, h.2.symm⟩
  · cases h

/-- An accessed operand of a memory intrinsic is one of its operands. -/
theorem mem_of_intrAccesses {i : LLVM2Lean.IR.Intrinsic} {args : List (dtyp × exp dtyp)}
    {a : dtyp × exp dtyp} {wr : Bool} (h : (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i args) :
    a ∈ args := by
  unfold Equiv.Whole.GlueF4.intrAccesses at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢ <;>
    first | exact absurd h id | (rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) | (obtain ⟨rfl, -⟩ := h; simp)

/-- **`badAllocEndV_intr`** (module docstring). -/
theorem badAllocEndV_intr : badAllocEndV_intr_stmt := by
  intro p ws m F genv o hC hD _hL hf4 hAE μ x w d cv cl hH hS hM V hV i args a wr v addr aid
    hh hacc hev hp hVa
  have hel : Equiv.Whole.UBFreeF4VecPadOnly.AllocEndVecElemD (Equiv.Corr.lower p) :=
    Equiv.Whole.UBFreeF4VecPadOnly.allocEndVecElemD_lower p hf4 hAE
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, -⟩ := hM
  obtain ⟨hpc, hcx, -, hst⟩ := hpos x rfl
  -- the head: a call of the intrinsic, in `vb`, a block of `d`
  obtain ⟨id, t, sn, argsE, anns, obs, md, c, hcode, rfl⟩ := headMemIntr_some hh
  have hrest : rest = ((id, INSTR_Call (t, EXP_Ident (ID_Global (Name sn))) argsE anns obs), md) :: c := by
    rw [← hcx, hcode]
  subst hrest
  obtain ⟨hdm, hvbd, hii⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hvbd hii ⟨_, _, _, _, rfl⟩
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.1 (mem_of_intrAccesses hacc)
  have hA : Equiv.Corr.atomD4 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pe.1.2 = true := by
    have h1 := (hok.1.1.1.1.1.2 pe hpe).1
    obtain ⟨⟨t', e'⟩, attrs⟩ := pe
    simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at h1
    exact h1.2
  -- the top frame's map is `d`'s, and finds `vb` at its id
  have hbm : x.top.bmap = ocfg_map d.df_instrs.blks := by rw [← hS.1]; exact hH.2.2.2.2.1
  have hfind : RM.find vb.blk_id x.top.bmap = some vb := by
    rw [hbm]
    simp only [Equiv.Whole.Scope.vblockOf, Option.bind_eq_some_iff] at hvb
    obtain ⟨bid, -, hf⟩ := hvb
    have hid : vb.blk_id = bid := by simpa [Equiv.Corr.findBlock] using List.find?_some hf
    rw [hid]; exact Equiv.Whole.Rel.find_ocfg_map hf
  -- the aid comes from a mentioned local or a global
  have hgp : Equiv.Whole.RelF4.GlobPtrs (Equiv.Corr.lower p) x :=
    Equiv.Whole.RelF4.globPtrs_of_inv (Equiv.Whole.RelF4.globalsInv_of_globalsLive4 hC hGL) x
      (by rw [hst, hFV.2.1])
  rcases Equiv.Whole.RelF4.atomAids4 (mcfg_ctx F) _ x hgp _ _ hA x.st v
      (RunHypF3Reach.RunsTo.vrun hev) aid (Equiv.Whole.UBFreeF4VecPadOnly.aid_mem_of_ptrOf hp) with
    ⟨y, u, hy, hm, hau⟩ | hg
  · obtain ⟨le, -, hLoc, -⟩ := hV aid hVa
    obtain ⟨-, d', hd', hbm', blk, hblk, t0, anns0, md0, hal, hvp, -⟩ :=
      hLoc (x.top.bmap, x.st) (List.mem_cons_self ..) y u hy hau
    have he := hel d' hd' blk hblk y t0 anns0 md0 hal hvp
    have h1 := (Equiv.Whole.UBFreeF4VecPadOnly.elemUses_block hfind hbm' he).1 _ hii
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.elemUseOkD, Equiv.Corr.instrMentionsD,
      Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false] at h1
    have h2 := h1.2 _ hpe
    simp only at hm
    simp [hm] at h2
  · exact Equiv.Whole.UBFreeF4VecPadOnly.notV_of_globalLogE hV hVa hg

end Equiv.Whole.UBFreeF4AllocEndVecE
