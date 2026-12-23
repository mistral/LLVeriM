import Equiv.Whole.WalkOkF6

/-!
# `StepSide6` for a fresh non-alloca local (shared)

`WalkOkF6.CodeStep6` asks each class owner for `StepSide6` at the ok outcome of its step. For an
instruction that binds one fresh local `x0` and is neither an `alloca` nor a `call` (an `op`, a
`load`, a pointer op), the four clauses are generic:

* the `alloca` clause is vacuous;
* `argv` is kept: `argv` is a parameter and `x0` a block-defined local (SSA, `Scope.ssa`);
* `LeafConcl4`: `logAfter` keeps the log, the old locals are old, and the new value's allocations
  are the caller's premise `hleaf` (`[]` for a value with no pointer); the memory bytes are kept
  (Vellvm's state is the old one);
* `RootsF4`: an old root keeps its slot (the new slot is the last), and `x0` is a root only if the
  premise `hroot` says its value is no pointer (`notRoot_of_code`: a non-call, non-`select` head
  binds no root, `RelF4.rootCode_cases`).

Used by `OpSimF6.op_sim6_ptrFree`, and intended for `load_sim6`, the pointer-op class and the
aggregate ops, so that the side facts are proved once.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock codeSlots slotOf)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 LeafConcl4 lvF4 llF4)
open Equiv.Whole.GlueF6Step (RecKeep6)
open Equiv.Whole.WalkOkF6 (StepSide6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.StepSideF6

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

/-- **`RootsF4` after binding a local `x0` that may be a root** (`rootsF4_fresh` with `hroot`
weakened): if `x0` is a root and the step binds a pointer on both sides, the caller shows the pair
is a root value (e.g. a `select` of two root locals copies one of them, `HeapSite.rootsInv_copy`).
The other roots keep their slots, as in `rootsF4_fresh`. -/
theorem rootsF4_fresh' {μ μ' : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : local_env}
    {ρ : Env} {s s' : St} {x0 : local_id} {v : dvalue} {wv : Val}
    (hRt : RootsF4 μ d sc l ρ s) (hlen : sc.length = ρ.size)
    (hle : μ.Le μ') (hK : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    (hroot : x0 ∈ Equiv.Corr.mallocRootsD d → ∀ a q, v = DVALUE_Base (DVALUE_Pointer a) →
      llF4 (sc ++ [some x0]) (ρ.push wv) x0 = some q → Equiv.Ops.HeapSite.RootVal μ' s' a q) :
    RootsF4 μ' d (sc ++ [some x0]) (Maps.add x0 v l) (ρ.push wv) s' := by
  intro y hy v' q' hv' hq'
  by_cases hyx : x0 = y
  · subst hyx
    simp only [lvF4, Equiv.Sim.RMLaw.lookup_add] at hv'
    split at hv'
    · rename_i he; cases hv'; exact hroot hy _ q' (by simpa using he) hq'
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

/-- **`RootsF4` after binding a fresh local `x0`** (`RootsF5Step.rootsF5_step5` at F6, from the
step's facts rather than `CodeOk4A`): the old roots keep their slots (the new one is the last), the
map grows (`μ.Le μ'`), the blocks keep their kind (`RecKeep6`) and the activations are unchanged. -/
theorem rootsF4_fresh {μ μ' : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {l : local_env}
    {ρ : Env} {s s' : St} {x0 : local_id} {v : dvalue} {wv : Val}
    (hRt : RootsF4 μ d sc l ρ s) (hlen : sc.length = ρ.size)
    (hle : μ.Le μ') (hK : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    (hroot : x0 ∈ Equiv.Corr.mallocRootsD d → ∀ a, v ≠ DVALUE_Base (DVALUE_Pointer a)) :
    RootsF4 μ' d (sc ++ [some x0]) (Maps.add x0 v l) (ρ.push wv) s' :=
  rootsF4_fresh' hRt hlen hle hK ha fun hx a _ hv _ => absurd hv (hroot hx a)

/-- **`StepSide6` for a fresh non-alloca local that may be a root** (`stepSide6_fresh` with
`rootsF4_fresh'`'s `hroot`): a root `x0` bound to a pointer on both sides must get a root value, as
a `select` of two root locals does. -/
theorem stepSide6_fresh' {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws q m) {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {x0 : local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((IId x0, ins), md) :: c)
    (hna : ∀ t anns, ins ≠ INSTR_Alloca t anns)
    {μ μ' : MemMap} {ρ : Env} {s s' : St} {v : dvalue} {wv : Val}
    (hRt : RootsF4 μ d (sc0 ++ codeSlots pre) (locals x.st) ρ s)
    (hlen : (sc0 ++ codeSlots pre).length = ρ.size)
    (hle : μ.Le μ') (hK : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    (hroot : x0 ∈ Equiv.Corr.mallocRootsD d → ∀ a q, v = DVALUE_Base (DVALUE_Pointer a) →
      llF4 ((sc0 ++ codeSlots pre) ++ [some x0]) (ρ.push wv) x0 = some q →
      Equiv.Ops.HeapSite.RootVal μ' s' a q)
    (hleaf : ∀ aid ∈ Equiv.Whole.RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
        aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (x.log aid).isSome = true) :
    StepSide6 q F x ((IId x0, ins), md) (Equiv.Corr.argvOf d) d
      (sc0 ++ codeSlots (pre ++ [((IId x0, ins), md)]))
      μ' (Maps.add x0 v (locals x.st)) (ρ.push wv) x.st.1 s' := by
  have hargv := argv_ne_def hC hH hb hvb hsc hcodeV
  refine ⟨fun y t anns h => ?_, fun y hy => ?_, fun log' hlog => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    exact absurd h.2 (hna t anns)
  · exact Equiv.Sim.RMLaw.lookup_add_ne _ _ (hargv y hy)
  · have hlog' : log' = x.log := by
      unfold Equiv.Whole.RunHypF3.logAfter at hlog
      split at hlog
      · rename_i y t anns he
        simp only [Prod.mk.injEq] at he
        exact absurd he.2 (hna t anns)
      · exact hlog
    subst hlog'
    refine ⟨fun j u hj hex aid hau => ?_, fun _ _ _ hr => .inl hr⟩
    simp only [locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hj
    by_cases hxj : x0 = j
    · simp only [hxj, ite_true, Option.some.injEq] at hj
      subst hj
      exact hleaf aid hau
    · simp only [hxj, ite_false] at hj
      exact .inl ⟨j, u, hj, hex, hau⟩
  · have hsc' : sc0 ++ codeSlots (pre ++ [((IId x0, ins), md)]) =
        (sc0 ++ codeSlots pre) ++ [some x0] := by
      simp [codeSlots, slotOf]
    rw [hsc']
    exact rootsF4_fresh' hRt hlen hle hK ha hroot

/-- **`StepSide6` for a fresh non-alloca local** (module docstring). The step binds `x0 := v` in
Vellvm (state `x.st.1` kept) and pushes `wv` in LLVM2Lean; `hleaf` places `v`'s allocations,
`hroot` handles `x0 ∈ mallocRootsD d` (see `notRoot_of_code`). -/
theorem stepSide6_fresh {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws q m) {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {x0 : local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((IId x0, ins), md) :: c)
    (hna : ∀ t anns, ins ≠ INSTR_Alloca t anns)
    {μ μ' : MemMap} {ρ : Env} {s s' : St} {v : dvalue} {wv : Val}
    (hRt : RootsF4 μ d (sc0 ++ codeSlots pre) (locals x.st) ρ s)
    (hlen : (sc0 ++ codeSlots pre).length = ρ.size)
    (hle : μ.Le μ') (hK : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    (hroot : x0 ∈ Equiv.Corr.mallocRootsD d → ∀ a, v ≠ DVALUE_Base (DVALUE_Pointer a))
    (hleaf : ∀ aid ∈ Equiv.Whole.RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
        aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (x.log aid).isSome = true) :
    StepSide6 q F x ((IId x0, ins), md) (Equiv.Corr.argvOf d) d
      (sc0 ++ codeSlots (pre ++ [((IId x0, ins), md)]))
      μ' (Maps.add x0 v (locals x.st)) (ρ.push wv) x.st.1 s' :=
  stepSide6_fresh' hC hH hb hvb hsc hcodeV hna hRt hlen hle hK ha
    (fun hx a _ hv _ => absurd hv (hroot hx a)) hleaf

end Equiv.Whole.StepSideF6
