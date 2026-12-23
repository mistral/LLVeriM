import Equiv.Whole.AllocaSimF6
import Equiv.Whole.ProvMonoRunF6
import Equiv.Whole.F6Mutations
import Equiv.Whole.F6Oracle
import Equiv.Whole.RelF3Lock
import Equiv.Whole.RelF6EntryProof
import Equiv.Corr.FactsF6
import Equiv.Sim.InstrF5Mem
import Equiv.Ops.LayoutMemTyF5
import Equiv.Whole.GepFactsF6

/-!
# `OpSimF6.alloca_sim6`, the glue (`alloca_sim6'`)

`alloca_sim6'` is `OpSimF6.alloca_sim6` (the `alloca` class of `WalkOkF6.CodeStep6`),
proved from `AllocaSimF6.alloca_core6` (the `CodeSim6A` assembly) and
`AllocaF6.memF6_alloca` (`MemF6` at the post-state). This file supplies the rest:

* the head's facts: an F6 `alloca` has an F6 memory type (`memTyD6`) and `align`-only annotations,
  so one element (`numElems_none`), and LLVM2Lean's `i32 1` count;
* Vellvm's run (`alloca_run6`, deterministic) and the F6 step `VStep6` it makes;
* the oracle's answer: `Rq6 x = [.place c]` with `c` Vellvm's next address (`nextAddr`), so
  `OracleFrom6`'s hand-off gives `o.int (tick s .int) = c.toNat`, and the count is `1`;
* `PlaceOk` from `¬ Bad6` (`BadPlace`'s `alloca` arm), also the size agreement
  `allocSize = Store_size` (D-0026), so `Mem.alloca` on the charged memory takes `c`;
* `StepSide6` at the post-state (annotations, `argv` kept by SSA, `LeafConcl4` for the new block,
  `RootsF4` with the fresh local).

`provGe2_reach6`: Vellvm's provenance counter is at least `2` at every `Reach6` position, so the
fresh id is not `argv`'s (`memF6_alloca`'s `hna`). It is a use of `ProvGe2F6.provGe2_reach6`
(`ProvMonoRunF6`), with no premise;
the same fact as `OtherIntrStepF6.ProvGe2`.

Duplication: `memTyD6`/`good6`/`memTyD6_ft` are copies of the `InstrF6Mem` ones;
`instrX6_of_mem6` is `FactsF6Heads.instrX6_of_mem`;
`localsLive6_of_liveF6'` is `GepFactsF6.localsLive6_of_liveF6W`; `notRoot_of_code`, `argv_ne_def`
and `rootsF4_fresh` are the `StepSideF6` ones.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState TyRel ValRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel ExpInstRel codeSlots slotOf)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkStepF6
open Equiv.Whole.WalkOkF6
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 LeafConcl4 lvF4 llF4)
open Equiv.Whole.GlueF6Step (RecKeep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AllocaSimGlueF6

/-! ## Copies (see the module docstring) -/

/-! ## 1. F6's memory types -/

mutual
/-- The memory types of F6 (`FragmentX.memTyOk 6`): F5's (`Corr.memTyD5`) and `ptr`, also inside
arrays and structs; no zero-size part (D-0044). -/
def memTyD6 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Base .DTYPE_Pointer => true
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => n.toNat != 0 && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false n t => n.toNat != 0 && memTyD6 t
  | .DTYPE_Struct false ts => !ts.isEmpty && memTyD6L ts
  | _ => false
def memTyD6L : List dtyp → Bool
  | [] => true
  | t :: ts => memTyD6 t && memTyD6L ts
end

/-! ### Layouts -/

/-- `ptr` has the same layout on both sides: store size 8, alignment 8 (`LayEq`). -/
theorem ptr_lay : Equiv.Ops.LayoutMemTy.LayEq (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := by
  refine ⟨?_, ?_⟩
  · rw [Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; decide
  · rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide

open Equiv.Ops.LayoutMemTy (LayEq Good int_lay vec_lay arr_lay struct_lay nodeOk_of fieldsOk_of bw_cases vec_idx) in
mutual
/-- **`good` at F6** (`LayoutMemTyF5.good5` with `ptr`): an F6 memory type has LLVM2Lean's `Ty`
with every premise of `MemAgg.ser_ok`, `store_agree` and `alloca_agree` (`LayoutMemTy.Good`). -/
theorem good6 : ∀ dt : dtyp, memTyD6 dt = true → ∃ t, Equiv.Ops.LayoutMemTy.Good dt t
  | .DTYPE_Base .DTYPE_Pointer, _ =>
      ⟨.ptr 0, rfl, ptr_lay, by simp only [Equiv.Ops.layoutOk?]; exact nodeOk_of rfl ptr_lay, trivial, rfl⟩
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_I sz), h =>
      Equiv.Ops.LayoutMemTyF5.good5 _ (by simpa [memTyD6, Equiv.Ops.LayoutMemTyF5.byteTy5] using h)
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), h =>
      Equiv.Ops.LayoutMemTyF5.good5 _ (by
        simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        simp only [Equiv.Ops.LayoutMemTyF5.byteTy5, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, h.2⟩)
  | .DTYPE_Array false n e, h => by
      have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 e he
      have hl' := arr_lay n e t hl
      refine ⟨.arr n.toNat t, by simp [Equiv.Bridge.toTy?, ht], hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of (by simp [Equiv.Bridge.toTy?, ht]) hl', rfl⟩, hlo⟩
  | .DTYPE_Struct false ds, h => by
      have hd : memTyD6L ds = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨ts, hts, hl, hlo, hbv, hst⟩ := goodL6 ds hd
      have hl' := struct_lay ds ts hl
      have ht : Equiv.Bridge.toTy? (.DTYPE_Struct false ds) = some (.struct false ts) := by simp [Equiv.Bridge.toTy?, hts]
      refine ⟨.struct false ts, ht, hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of ht hl', fieldsOk_of ds ts hts hl⟩, hlo⟩
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP .FP_half), h | .DTYPE_Base (.DTYPE_FP .FP_bfloat), h
  | .DTYPE_Base (.DTYPE_FP .FP_x86_fp80), h | .DTYPE_Base (.DTYPE_FP .FP_fp128), h
  | .DTYPE_Base (.DTYPE_FP .FP_ppc_fp128), h
  | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [memTyD6] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [memTyD6] at h
/-- `good6` on every field. -/
theorem goodL6 : ∀ ds : List dtyp, memTyD6L ds = true →
    ∃ ts, Equiv.Bridge.toTyList? ds = some ts ∧ Equiv.Ops.LayoutMemTy.LayEqL ds ts ∧
      Equiv.Ops.layoutOkList? ds = true ∧ Equiv.Ops.ByteVecsList ts ∧ LLVM2Lean.IR.Ty.storableFields ts = true
  | [], _ => ⟨[], rfl, .nil, rfl, trivial, rfl⟩
  | d :: ds, h => by
      simp only [memTyD6L, Bool.and_eq_true] at h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 d h.1
      obtain ⟨ts, hts, hls, hlos, hbvs, hsts⟩ := goodL6 ds h.2
      refine ⟨t :: ts, by simp [Equiv.Bridge.toTyList?, ht, hts], .cons hl hls,
        by simp [Equiv.Ops.layoutOkList?, hlo, hlos], ⟨hbv, hbvs⟩, by simp [LLVM2Lean.IR.Ty.storableFields, hst, hsts]⟩
end

/-- `good6` at the `TyRel` image. -/
theorem good6_of {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true) : Equiv.Ops.LayoutMemTy.Good dt t := by
  obtain ⟨t', h⟩ := good6 dt hd
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h.1)
  exact h



section Facts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env
mutual
theorem memTyD6_ft : (t : typ) → memTyOk 6 t = true → memTyD6 (τ t) = true
  | t, h => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hn, hw⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]; exact hw
    · rw [Equiv.Corr.typ_to_dtyp_VecI]; simp [memTyD6, hn, hw]
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]; simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD6_ft u hu⟩
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [memTyD6, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
        List.map_eq_nil_iff]
      exact ⟨hne, memTyD6L_ft ts hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memTyD6L_ft : (ts : List typ) → memTyOkL 6 ts = true → memTyD6L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, memTyD6L, Bool.and_eq_true]
    exact ⟨memTyD6_ft t h.1, memTyD6L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end
end Env

/-- A private copy of `Equiv.Corr.FactsF6.instrX6_of_mem` (`FactsF6Heads`). -/
theorem instrX6_of_mem6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md}
    (hi : ((id, i), md) ∈ b.blk_code) :
    ∃ ha id0 i0, instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, i0) = true ∧
      i = tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (resolve_instr (attribute_groups p) (callee_attrs p) i0) := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  have h := hbs b0 hb0
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  have hx := (h.1.2 _ hm).1
  simp only [Prod.mk.injEq] at he
  exact ⟨_, id0, i0, hx, he.1.2.symm⟩

/-- **The facts of an F6 `alloca`** in a block of `lower p`: an F6 memory type (`memTyD6`) and
`align`-only annotations (`allocaAnnD`). -/
theorem alloca_facts6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {dt : dtyp}
    {anns : List (annotation dtyp)} {md}
    (hi : ((IId x, INSTR_Alloca dt anns), md) ∈ b.blk_code) :
    memTyD6 dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true ∧
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  obtain ⟨ha, id0, i0, hx, he⟩ := instrX6_of_mem6 hp hd hb hi
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  rcases id0 with _ | _ <;> cases i0 <;> simp [resolve_instr, tfmap] at he
  all_goals first
    | (simp [instrX, instrOk, instrF3] at hx; done)
    | skip
  rename_i t0 anns0
  obtain ⟨rfl, rfl⟩ := he
  simp only [instrX, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · simp [instrOk] at h
  · simp at h
  simp only [instrF3, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨memTyD6_ft _ t0 h1, ?_, Equiv.Corr.FactsF6.storeSize_pos6 _ t0 h1⟩
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  intro a ha'
  exact Equiv.Corr.LowerF3.allocaAnn_ft env a (h2 a ha')
end Facts

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W`, at any `wild`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6' {wild : Bool} {μ : MemMap} {ex : Option local_id}
    {x : Equiv.Whole.RunHypF3.VPos} {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem}
    (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ wild :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h

/-- **A non-call, non-`select` head binds no `malloc` root** (`RelF4.rootCode_cases`). -/
theorem notRoot_of_code {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {vb : VBlock} {pre c : code dtyp} {x0 : local_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd}
    (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcodeV : vb.blk_code = pre ++ ((IId x0, ins), md) :: c)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hns : ∀ fm cnd t1 a t2 b0, ins ≠ INSTR_Op (OP_Select fm cnd (t1, EXP_Ident (ID_Local a))
        (t2, EXP_Ident (ID_Local b0)))) :
    x0 ∉ Equiv.Corr.mallocRootsD d := by
  intro hx
  obtain ⟨-, -, -, hR, -⟩ := hH
  have hem : ((IId x0, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
  rcases Equiv.Whole.RelF4.rootCode_cases hR (Equiv.Whole.Scope.vblockOf_mem hvb).1 hem rfl hx with
    ⟨dt, fv, args, anns, obs, he⟩ | ⟨fm, cnd, t1, a, t2, b0, he, -, -⟩
  · exact hnc dt fv args anns obs he
  · exact hns fm cnd t1 a t2 b0 he

/-- **`argv` is not a block-defined local** (SSA; `RelF4Walk`'s (W7a) step). -/
theorem argv_ne_def {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws q m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {x0 : local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((IId x0, ins), md) :: c) :
    ∀ y, Equiv.Corr.argvOf d = some y → x0 ≠ y := by
  intro y hy hxy
  subst hxy
  obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
  obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
  rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
  have hargs : ∃ a0, d.df_args = [a0, x0] := by
    unfold Equiv.Corr.argvOf at hy
    split at hy
    · split at hy
      · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
      · cases hy
    · cases hy
  obtain ⟨a0, hargs⟩ := hargs
  obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
  rw [hvb] at hvb'; cases hvb'
  obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
    (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
  rw [hsc] at hsc'
  have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst hsc0
  have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
  rw [hcodeV] at hNd
  simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd
  have hm' : x0 ∈ (List.map (fun x => slotOf x.1.1) (((IId x0, ins), md) :: c)).filterMap _root_.id := by
    simp [slotOf]
  have hy0 : x0 ∈ sc0'.filterMap _root_.id :=
    List.mem_filterMap.2 ⟨some x0, List.mem_of_getElem? h1, rfl⟩
  exact (List.nodup_append.1 hNd).2.2 x0 hy0 x0 (by simp only [List.mem_append]; exact Or.inr hm') rfl

/-- **`RootsF4` after binding a fresh local `x0`** (`RootsF5Step.rootsF5_step5` at F6, from the
step's facts rather than `CodeOk4A`): the old roots keep their slots (the new one is the last), the
map grows (`μ.Le μ'`), the blocks keep their kind (`RecKeep6`) and the activations are unchanged. -/
theorem rootsF4_fresh {μ μ' : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : local_env}
    {ρ : Env} {s s' : St} {x0 : local_id} {v : dvalue} {wv : Val}
    (hRt : RootsF4 μ d sc l ρ s) (hlen : sc.length = ρ.size)
    (hle : μ.Le μ') (hK : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    (hroot : x0 ∈ Equiv.Corr.mallocRootsD d → ∀ a, v ≠ DVALUE_Base (DVALUE_Pointer a)) :
    RootsF4 μ' d (sc ++ [some x0]) (Maps.add x0 v l) (ρ.push wv) s' := by
  intro y hy v' q' hv' hq'
  have hyx : x0 ≠ y := by
    intro e; subst e
    simp only [lvF4, Equiv.Sim.RMLaw.lookup_add] at hv'
    split at hv'
    · rename_i a he; cases he; exact hroot hy a rfl
    · cases hv'
  have hlv : lvF4 l y = some v' := by
    simpa only [lvF4, Equiv.Sim.RMLaw.lookup_add_ne _ _ hyx] using hv'
  have hne : (some x0 : Option local_id) ≠ some y := fun e => hyx (Option.some.inj e)
  have hll : llF4 sc ρ y = some q' := by
    simp only [llF4, Equiv.Whole.RelF4.idxOf?_append_ne hne] at hq' ⊢
    cases hi : sc.idxOf? (some y) with
    | none => rw [hi] at hq'; cases hq'
    | some n =>
      rw [hi] at hq'
      dsimp only at hq' ⊢
      have hn : n < ρ.size := hlen ▸ (List.idxOf?_eq_some_iff.1 hi).1
      rwa [Array.getElem?_push, ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hq'
  obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk0, hkind⟩, hyy⟩⟩ := hRt y hy v' q' hlv hll
  obtain ⟨k', hk', hkk⟩ := Equiv.Whole.RelF4.kind_of_fixedKept hK.fixedKept hk0
  exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k', hk', hkk.trans hkind⟩, by rw [ha]; exact hyy⟩⟩


/-! ## The provenance bound and the fresh id -/

/-- Vellvm's provenance counter is at least `2` at every `Reach6` position (`build_main_args` leaves
it at `2`, and no `VStep6` decreases it). A use of `ProvGe2F6.provGe2_reach6` (`ProvMonoRunF6`),
with no premise; the same fact as `OtherIntrStepF6.ProvGe2`. -/
theorem provGe2_reach6 {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos}
    (h : Equiv.Whole.F6.Reach6 p F x) : 2 ≤ x.st.1.state_provenance.toNat :=
  Equiv.Whole.ProvGe2F6.provGe2_reach6 p F x h

/-- From a counter of at least `2`, Vellvm's fresh id is not `argv`'s (`1` or `2`). -/
theorem not_argvAid_next {pr : N} (h : 2 ≤ pr.toNat) :
    ¬ Equiv.Whole.RelF6.ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance pr) := by
  have := Equiv.Ops.next_provenance_toNat_gt pr
  rintro (he | he) <;> rw [he, Equiv.Bridge.Num.N_toNat_ofNat] at this <;> omega

/-! ## `LeafConcl4` at an `alloca` -/

open Equiv.Whole.RunHypF3 in
/-- **`LeafConcl4` for an `alloca`** (`RelF4.localsInLogG_leaf4_alloca`, with one element and a
non-`void` type as premises instead of F4's `instrOkD4`, so that it covers F6's `ptr` types). -/
theorem leafConcl4_alloca6 {q : mcfg dtyp} (F : FTab) (x : VPos)
    (i : VInstrT) (st' : FusedS) (log' : N → Option LogE) (ex : Option local_id)
    (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IId id, INSTR_Alloca t anns))
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log') :
    LeafConcl4 q x ex st' log' := by
  have hcases := logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.alloca_run_inv F id t anns md x.top.va x.st st' hne hv hrun
  rw [Equiv.Ops.AllocaAux.alloca_run t 1 _ x.st.1 hv] at hR
  cases hR
  rcases hcases with ⟨hn, -⟩ | ⟨y, t', anns', n, base, aidN, hN, hi', -, -, hl'⟩
  · exact absurd rfl (hn id t anns)
  refine ⟨fun j w hw hj aid haid => ?_, fun a mb aid0 hr => ?_⟩
  · by_cases hji : id = j
    · subst hji
      rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
      simp only [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at haid
      subst haid
      right; right; rw [hl', hN]; simp
    · rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
      exact .inl ⟨j, w, hw, hj, haid⟩
  · by_cases hin : ∃ j : Nat, j < (Vellvm.Utils.ListUtil.concat_acc
        (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))).length ∧
        a = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          x.st.1.state_memory_stack.Memory_stack_memory
          (match Vellvm.Semantics.Attributes.explicit_alignment anns with
            | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment t).preferred_alignment
            | some a => a)).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at hr; cases hr
      refine .inr fun aid haid => ?_
      rw [Equiv.Whole.RelF4.mbAids_of_mem_poison (List.getElem_mem hj)] at haid; cases haid
    · refine .inl ?_
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_out _ _ _ _ a
        (fun j hj he => hin ⟨j, hj, he⟩)] at hr
      exact hr


/-! ## Alignments -/

/-- **LLVM2Lean's alignment is `allocaAlignL`'s** (`BadPlace`'s): with `align a`, `a`; without,
the front end's `prefAlign`, which `InstRel.alloca`'s `AlignRel` records. -/
theorem allocaAlignL_eq {dt : dtyp} {t : Ty} {anns : List (annotation dtyp)} {a : Nat}
    (ht : TyRel dt t) (hal : Equiv.Corr.AlignRel anns [t.prefAlign] a) (hpos : a ≠ 0) :
    Equiv.Whole.F6.allocaAlignL dt anns = some (alignOr t a) := by
  unfold Equiv.Whole.F6.allocaAlignL
  rw [Equiv.Bridge.toTy?_eq_some_iff.mpr ht]
  simp only [Option.map_some, Option.some.injEq, alignOr, hpos, ite_false]
  unfold Equiv.Corr.AlignRel at hal
  unfold Vellvm.Semantics.Attributes.explicit_alignment
  revert hal
  cases Vellvm.Utils.ListUtil.find_option ann_align anns with
  | some y =>
    intro hal
    simp only [Vellvm.Numeric.Rocqlib.option_map, Equiv.Bridge.Num.Z_to_N_toNat,
      Vellvm.Semantics.Attributes.denote_int_syntax]
    simp only [Equiv.Corr.litInt] at hal
    split
    · rename_i h0
      have := congrArg N.toNat h0
      rw [Equiv.Bridge.Num.Z_to_N_toNat] at this
      exact absurd (by simp at this; omega) hpos
    · omega
  | none =>
    intro hal
    simp only [List.mem_singleton] at hal
    subst hal; rfl

/-- **Vellvm's alignment divides LLVM2Lean's** (`alloca_core6`'s `hdvd`). -/
theorem declAlign_dvd6 {dt : dtyp} {t : Ty} {anns : List (annotation dtyp)} {a : Nat}
    (hlay : Equiv.Ops.LayoutMemTy.LayEq dt t) (hal : Equiv.Corr.AlignRel anns [t.prefAlign] a)
    (hpos : a ≠ 0) :
    (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ alignOr t a := by
  simp only [alignOr, hpos, ite_false]
  have e : ∀ n : Nat, n = a → n ∣ a := fun n h => h ▸ Nat.dvd_refl _
  unfold Equiv.Corr.AlignRel at hal
  unfold Equiv.Whole.RunHypF3.declAlign Vellvm.Semantics.Attributes.explicit_alignment
  revert hal
  cases Vellvm.Utils.ListUtil.find_option ann_align anns with
  | some y =>
    intro hal
    simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_some, Equiv.Bridge.Num.Z_to_N_toNat,
      Vellvm.Semantics.Attributes.denote_int_syntax]
    simp only [Equiv.Corr.litInt] at hal
    apply e; omega
  | none =>
    intro hal
    simp only [List.mem_singleton] at hal
    subst hal
    simp only [Vellvm.Numeric.Rocqlib.option_map, Option.getD_none]
    rw [hlay.2]; exact Equiv.Sim.InstrF3.abiAlign_dvd_prefAlign t

/-- `nextAddr` at `declAlign` is `memF6_alloca`'s address. -/
theorem nextAddr_eq6 (σ : VState) (dt : dtyp) (anns : List (annotation dtyp)) :
    Equiv.Whole.RunHypF3.nextAddr σ (Equiv.Whole.RunHypF3.declAlign dt anns).toNat =
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory
        (Equiv.Whole.AllocaF6.vAllocaAlign dt (Vellvm.Semantics.Attributes.explicit_alignment anns))).toInt := by
  unfold Equiv.Whole.RunHypF3.nextAddr
  rw [Equiv.Bridge.Num.N_ofNat_toNat]
  unfold Equiv.Whole.RunHypF3.declAlign Equiv.Whole.AllocaF6.vAllocaAlign
  cases Vellvm.Semantics.Attributes.explicit_alignment anns <;> rfl

/-- A head of class `alloca` is an `alloca`. -/
theorem alloca_of_cls6 {ins : instr dtyp} (h : cls6 ins = .alloca) :
    ∃ dt anns, ins = .INSTR_Alloca dt anns := by
  cases ins <;> simp [cls6] at h ⊢
  revert h; split <;> simp_all

/-! ## The class lemma -/

section Main
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`BadPlace`'s `alloca` arm** (`F6.BadPlace`'s first disjunct, also `F6OracleAA.BadPlaceAA`'s):
an `alloca` head whose LLVM2Lean size is not Vellvm's, or whose Vellvm address fails `PlaceOk`. -/
def BadPlaceAlloca (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) : Prop :=
  ∃ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp) (n : N) (tl : LLVM2Lean.IR.Ty) (al : Nat),
    x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c ∧ Equiv.Whole.RunHypF3.AllocaCount F anns x.st n ∧
    Equiv.Bridge.toTy? t = some tl ∧ Equiv.Whole.F6.allocaAlignL t anns = some al ∧
    (tl.allocSize ≠ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∨
      ¬ Equiv.Whole.F6.PlaceOk x.st.1 (n.toNat * tl.allocSize) al
        (Equiv.Whole.RunHypF3.nextAddr x.st.1 (Equiv.Whole.RunHypF3.declAlign t anns).toNat))

/-- `BadPlaceAlloca` is `F6.BadPlace`'s first disjunct, so `Bad6` contains it. -/
theorem bad6_of_badPlaceAlloca {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos}
    (h : BadPlaceAlloca F x) : Equiv.Whole.GlueF6Step.Bad6 q F x := .inr (.inl (.inl h))

/-- **`alloca_sim6'` at any `Rq`, `Ad` and `Bx`**.
`alloca_sim6'_rq`'s proof with the three places it read the default instance made premises:
* `hBx`: the excluded positions `Bx` contain `BadPlace`'s `alloca` arm (`BadPlaceAlloca`), which is how
  `PlaceOk` and the size agreement are read off `¬ Bx x`;
* `hplace`: LLVM2Lean's `place` takes a `PlaceOk` address on a `MemF6 … Ad` memory (at the default,
  `AllocaF6.place_alloca`; at `AdAA`, through `PlaceInvR` and `HeapF6Reloc.admissible_allocaAA`);
* `hNew`: the new block at a reached `alloca` head, at Vellvm's address and `PlaceOk`, meets the
  carry's `New` for the fresh id (at the default, the address equation; at `AdAA`, `NewAA` needs the
  fresh id outside `R`).
`hrun` is generalised to `RunHypF6X Adm` (it is not read). -/
theorem alloca_sim6'_at {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (_hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (_hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hBx : ∀ x, BadPlaceAlloca F x → Bx x)
    (hplace : ∀ {μ : MemMap} {σ : VState} {mem : Mem} {size align : Nat} {c : Int},
      MemF6 μ σ mem wild Ad → Equiv.Whole.F6.PlaceOk σ size align c →
      mem.place .alive size align c.toNat = some c.toNat)
    (hNew : ∀ (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp), Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ∀ (size align : Nat) (cA : Int) (base : Z) (k' : BlockMeta),
      Equiv.Whole.F6.PlaceOk x.st.1 size align cA → base.toInt = cA →
      k'.addr = BitVec.ofInt 64 cA → k'.size = size → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) base k') :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG _hUO hT hst hcode hnc hli hP
  obtain ⟨dt, anns, rfl⟩ := alloca_of_cls6 hP
  subst hst
  cases hI with
  | alloca ht hann hcount hal =>
  rename_i x0 t cw count a
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hF := alloca_facts6 hF6 hdm hbm him
  have hne := Equiv.Corr.numElems_none hF.2.1
  rw [hne] at hcount
  cases hcount
  -- LLVM2Lean's shape: a sized type, a power-of-two alignment
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsized, hpow⟩ := hsh
  have hvoid : t ≠ .void := by rintro rfl; simp [LLVM2Lean.IR.Ty.sized] at hsized
  have hpos : a ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
  have hlay := (good6_of ht hF.1).2.1
  have hss : Equiv.Ops.StoreSizeAgree dt t := hlay.1
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  -- `¬ BadPlace`: LLVM2Lean's size is Vellvm's, and the placement is admissible
  have h1 : N.toNat 1 = 1 := rfl
  have hcnt1 : Equiv.Whole.RunHypF3.AllocaCount F anns x.st 1 := by
    unfold Equiv.Whole.RunHypF3.AllocaCount; rw [hne]
  have hAl := allocaAlignL_eq ht hal hpos
  have hTy := Equiv.Bridge.toTy?_eq_some_iff.mpr ht
  have hsz' : t.allocSize = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
    refine Classical.byContradiction fun hcon => ?_
    exact hB (hBx x ⟨x0, dt, anns, md, c, 1, t, alignOr t a, hcode, hcnt1, hTy, hAl, .inl hcon⟩)
  have hok : Equiv.Whole.F6.PlaceOk x.st.1 (N.toNat 1 * t.allocSize) (alignOr t a)
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 (Equiv.Whole.RunHypF3.declAlign dt anns).toNat) := by
    refine Classical.byContradiction fun hcon => ?_
    exact hB (hBx x ⟨x0, dt, anns, md, c, 1, t, alignOr t a, hcode, hcnt1, hTy, hAl, .inr hcon⟩)
  have hsz : t.allocSize = t.storeSize := hsz'.trans hlay.1
  have hmax : t.allocSize < Mem.maxAlloc := by
    have := hok.2.2.2.1
    rw [h1, Nat.one_mul] at this
    simp only [Equiv.Whole.F6.argvLow, Mem.maxAlloc] at this ⊢
    omega
  have hspos : 0 < N.toNat 1 * t.allocSize := by rw [h1, Nat.one_mul, hsz']; exact hF.2.2
  -- Vellvm's run
  obtain ⟨σ', v, hr⟩ : ∃ σ' v, Equiv.Ops.runMemE (handle_memoryM
      (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) x.st.1 = .raise_ret (σ', v) :=
    ⟨_, _, Equiv.Whole.AllocaF6.alloca_run6 dt 1 _ x.st.1 hv⟩
  have hrunV : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((IId x0, INSTR_Alloca dt anns), md) x.top.va)
      x.st () (withLocals (σ', x.st.2) (Maps.add x0 v (locals x.st))) := by
    intro T O r _ k
    exact Equiv.Sim.InstrF3.VRun_alloca1 r x0 dt anns md _ k x.st σ' v hne hr
  obtain ⟨log', hlog⟩ := Equiv.Whole.RelF3.logAfter_exists F ((IId x0, INSTR_Alloca dt anns), md) x.top.va
    x.st _ x.log hrunV (fun y t' anns' h => by
      simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at h
      obtain ⟨-, -, rfl⟩ := h; exact hne)
  have hVS : Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x
      ⟨{ x.top with code := c }, x.callers, withLocals (σ', x.st.2) (Maps.add x0 v (locals x.st)), log'⟩ :=
    Equiv.Whole.F6Mutations.vstep6_instr x.top _ c x.callers x.st _ x.log log' hcode rfl hrunV hlog
      ⟨hli, rfl⟩ rfl
  -- the oracle's answer
  have hRq : Rq x = [.place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat).toNat] := by
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode])]
    unfold Equiv.Whole.F6.Rq6; rw [hcode]
  have hO := Equiv.Whole.F6.oracleFrom6_handoff hT hVS (s := s) rfl
  have hc0 : o.int (FVM.HasTicks.tick s .int) = (Equiv.Whole.RunHypF3.nextAddr x.st.1
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat).toNat := by
    have := hO 0 (by simp [Equiv.Whole.F6.ansList6, hRq])
    simpa [Equiv.Whole.F6.ansList6, hRq, Equiv.Whole.F6.Req6.ans] using this
  -- LLVM2Lean's run on the charged memory
  have hMc : MemF6 μ x.st.1 (MemInst.charged s.mem (({} : SemCfg).cost.alloca
      (allocaStatic lb (.const (.int 32 1))) t.allocSize)) wild Ad :=
    Equiv.Whole.RelF6EntryProof.memF6_setUsed _ _ hMF
  have hpl := hplace hMc hok
  rw [← Equiv.Whole.AllocaF6.max_one_of_placeOk hok, h1, Nat.one_mul] at hpl
  obtain ⟨fr, hfr⟩ := hFL.1
  obtain ⟨q, m', hLc⟩ : ∃ q m', (MemInst.charged s.mem (({} : SemCfg).cost.alloca
      (allocaStatic lb (.const (.int 32 1))) t.allocSize)).alloca t.allocSize (alignOr t a) false
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 (Equiv.Whole.RunHypF3.declAlign dt anns).toNat).toNat =
      .ok (q, m') := by
    unfold Mem.alloca
    have hfr' : (MemInst.charged s.mem (({} : SemCfg).cost.alloca
      (allocaStatic lb (.const (.int 32 1))) t.allocSize)).frames = fr :: cl.s0.mem.frames := hfr
    rw [hfr']
    simp only [show ¬ (Mem.maxAlloc ≤ t.allocSize) by omega, ite_false]
    unfold Mem.alloc
    simp only [Bool.false_eq_true, ↓reduceIte]
    erw [hpl]
    exact ⟨_, _, rfl⟩
  -- `MemF6` at the post-state
  obtain ⟨aid, addr, haid, hv', hle, hMF', hval⟩ := Equiv.Whole.AllocaF6.memF6_alloca_at hMc dt t ht hvoid hss
    hsz 1 (Vellvm.Semantics.Attributes.explicit_alignment anns) (alignOr t a) hspos
    (by rw [h1, Nat.one_mul]; exact hmax) (nextAddr_eq6 x.st.1 dt anns)
    (by rw [h1, Nat.one_mul]; exact hpl)
    (by have := hok.2.2.2.1; simp only [Equiv.Whole.F6.argvLow] at this; omega)
    (not_argvAid_next (provGe2_reach6 hR))
    (fun base k' hbase hka hks hkk => hNew x x0 dt anns md c hR hcode _ _ _ base k' hok hbase hka hks hkk)
    hr (by rw [h1, Nat.one_mul]; exact hLc)
  simp only [h1, Nat.one_mul] at hle hMF' hval
  rw [← hc0] at hLc
  -- the old records stay
  have hfresh := (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1
  have hK : RecKeep6 s.mem m' := by
    intro b0 k hk
    have hk' : (MemInst.charged s.mem (({} : SemCfg).cost.alloca
        (allocaStatic lb (.const (.int 32 1))) t.allocSize)).meta? b0 = some k := hk
    have hne0 : b0 ≠ q.blk := fun he => by rw [he, hfresh] at hk'; cases hk'
    exact ⟨k, by rw [Mem.meta?_alloca hLc hne0]; exact hk', .inl rfl⟩
  -- the scope
  have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    rw [List.filterMap_append] at hN
    intro hm
    exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
  have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals x.st) ρ wild :=
    localsLive6_of_liveF6' hinv.1
  have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
    have := hE.toEnvRel.1; rwa [Equiv.Whole.RelF4.maskSc_length] at this
  rw [hRq]
  letI : Who := Who.main
  refine AllocaSimF6.alloca_core6 {} cl.f cl.fn lb o genv rfl hE hx ht hvoid hss hsz hmax hne
    (declAlign_dvd6 hlay hal hpos) (by simp only [alignOr, hpos, ite_false]; omega) hMF hL hr hLc
    haid hv' hle hMF' hval ?_
  -- `StepSide6` at the post-state
  refine ⟨fun y t' anns' h => ?_, fun y hy => ?_, fun log'' hlog'' => ?_, ?_⟩
  · simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact hF.2.1
  · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (argv_ne_def hC hH hb hvb hsc hcodeV y hy)]
  · exact leafConcl4_alloca6 F x _ _ log'' _ x0 dt anns rfl hne hv hrunV hlog''
  · have hsc' : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((IId x0, INSTR_Alloca dt anns), md)]) =
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [some x0] := by
      simp [Equiv.Corr.codeSlots, Equiv.Corr.slotOf]
    rw [hsc']
    exact rootsF4_fresh hRt hlen hle hK rfl (fun h => absurd h (notRoot_of_code hH hvb hcodeV
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)))

/-- **`alloca_sim6'` at any standard `Rq`** (`alloca_sim6'_at` at the default `Ad`/`Bx`:
`BadPlaceAlloca` is in `Bad6`, `place_alloca`, and the default `New` is the address equation). -/
theorem alloca_sim6'_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) wild Rq :=
  alloca_sim6'_at p ws m F genv o hC hc hF6 hrun hRqN (fun _ h => bad6_of_badPlaceAlloca h)
    (fun hM hok => Equiv.Whole.AllocaF6.place_alloca hM hok)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbase hka _ _ _ => by rw [hka, hbase])

/-- **`alloca_sim6'` at `Rq6`** (`alloca_sim6'_rq` by `rqStd_rq6`). -/
theorem alloca_sim6' {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) wild :=
  alloca_sim6'_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

end Main

end Equiv.Whole.AllocaSimGlueF6
