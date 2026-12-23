import Equiv.Whole.RelF4
import Equiv.Whole.WalkSideF3
import Equiv.Sim.CodeSim4
import Equiv.Whole.Scope

/-!
# `RootsF4` along the walk

Helpers for `RelF4Walk.rootsF4_step4` and `WalkLibF4.rootsF4_lib4`, the two steps that bind a
local inside a block (a code step and a library call):

* **the old slots** (`env_prefix_of_instsB_eq`): a block step over `[iL] ++ rest` that equals one
  over `rest` from `ρ'` only appends to the environment, so `ρ'` agrees with `ρ` below its last
  slot (`blockStep_brAll`/`rets_stepI`: the `brAll` terminator reads every slot back).
* **`rootsF4_push`**: `RootsF4` across one appended slot, from the old roots (`hroot`), the
  unchanged locals other than the new one, scope `Nodup` and the new slot's own case.
* **the new slot** (`root_shape`, SSA): a root defined by a code entry is a `malloc` call or a
  `select` of two locals (`Corr.mallocStepD`; φs are not code entries).
* `rootVal_keep`: `RootVal` under `μ.Le`, `RecKeep4` (a block record kept, or a heap block freed,
  which keeps its kind) and the same activations.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.RootsF4Walk
variable [Who]

theorem evalList_loc (X : Env) : ∀ (is : List Nat), (∀ i ∈ is, i < X.size) →
    (Opd.evalList X (is.map Opd.loc) : M (List Val)) = pure (is.map fun i => X[i]!)
  | [], _ => by simp [Opd.evalList]
  | i :: is, h => by
    have hi : i < X.size := h i (by simp)
    have ih := evalList_loc X is (fun j hj => h j (by simp [hj]))
    simp only [Opd.evalList] at ih ⊢
    simp only [List.map_cons, List.mapM_cons, ih, Opd.eval]
    simp [hi]

theorem rets_evalList (X : Env) : ∀ (is : List Nat),
    Rets (fun vs : List Val => vs.length = is.length ∧ ∀ j (hj : j < is.length), X[is[j]]? = vs[j]?)
      (Opd.evalList X (is.map Opd.loc) : M (List Val))
  | [] => by simp only [Opd.evalList, List.map_nil, List.mapM_nil]; exact Rets.pure (by simp)
  | i :: is => by
    simp only [Opd.evalList, List.map_cons, List.mapM_cons]
    refine Rets.bind_of (Q := fun a => X[i]? = some a) ?_ fun a ha => ?_
    · simp only [Opd.eval]
      split
      · rename_i v hv; exact Rets.pure hv
      · exact Rets.throw _
    · refine Rets.bind_of (rets_evalList X is) fun vs ⟨hl, hv⟩ => Rets.pure ⟨by simp [hl], ?_⟩
      intro j hj
      cases j with
      | zero => simpa using ha
      | succ j => simpa using hv j (by simpa using hj)


theorem rets_stepI {P : (Label × Env) ⊕ Ret → Prop} (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hk : ∀ v, Rets P (blockStep (k v))) (hr : ∀ r, P (.inr r)) :
    Rets P (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases i with
  | call c =>
    obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
    simp only [stepI, blockStep_lift_bind]
    refine Rets.bind fun a => ?_
    split
    · exact hk _
    · repeat' (first
        | exact hk _
        | (rw [blockStep_pure]; exact Rets.pure (hr _))
        | (rw [blockStep_lift_bind]; refine Rets.bind fun _ => ?_)
        | split)
  | _ =>
    simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, LLVM2Lean.IR.execCasK,
      blockStep_lift_bind]
    repeat' (first | exact hk _ | refine Rets.bind fun _ => ?_)

/-- The block step of a `br` to `lb` passing every level of `X`. -/
theorem blockStep_brAll (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b) (X : Env) :
    blockStep (termB cfg m call f fn X (.br ⟨lb, (List.range X.size).map Opd.loc⟩)) =
      (pure (.inl (lb, Env.jump X b.inherit ((List.range X.size).map fun i => X[i]!))) :
        M ((Label × Env) ⊕ Ret)) := by
  simp only [termB, jumpB, blockStep_lift_bind, Func.block?, hb, List.nil_append]
  rw [show X ++ (#[] : Env) = X by simp, evalList_loc X _ (fun i hi => by simpa using hi)]
  simp

/-- **A one-instruction step keeps the old levels**: if the block steps of `[iL] ++ rest` from
`ρ` and of `rest` from `ρ'` agree for every terminator, every level of `ρ'` but its last is `ρ`'s
(the instruction pushes one result). -/
theorem env_prefix_of_instsB_eq {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St} (call : CallTarget → M Ret)
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    ∀ n, n + 1 < ρ'.size → ρ'[n]? = ρ[n]? := by
  intro n hn
  let N := ρ'.size
  let t : Term := .br ⟨lb, (List.range N).map Opd.loc⟩
  have e := h t []
  have hR : (blockStep (instsB cfg m call f fn lb t ρ' [])).run o s' =
      .ret [] (.ok (.inl (lb, Env.jump ρ' b.inherit ((List.range N).map fun i => ρ'[i]!))), s') := by
    simp only [instsB, t, N]
    rw [blockStep_brAll _ _ _ _ _ hb]
    rfl
  let P : (Label × Env) ⊕ Ret → Prop := fun r => (∃ x, r = .inr x) ∨
    ∃ v : Val, ∃ vs : List Val, r = .inl (lb, Env.jump (ρ.push v) b.inherit vs) ∧
      vs.length = N ∧ ∀ j (hj : j < N), (ρ.push v)[j]? = vs[j]?
  have hL : Rets P (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    refine rets_stepI _ _ _ _ _ _ _ _ _ (fun v => ?_) (fun r => .inl ⟨r, rfl⟩)
    simp only [t, termB, jumpB, blockStep_lift_bind, Func.block?, hb, List.nil_append]
    refine Rets.bind_of (Q := fun c => c = b) (Rets.pure rfl) fun c hc => ?_
    subst hc
    rw [show ρ.push v ++ (#[] : Env) = ρ.push v by simp]
    refine Rets.bind_of (rets_evalList _ _) fun vs ⟨hl, hv⟩ => ?_
    rw [blockStep_jump]
    exact Rets.pure (.inr ⟨v, vs, rfl, by simpa using hl, fun j hj => by
      have h1 := hv j (by simpa using hj)
      rw [List.getElem_range] at h1
      simpa using h1⟩)
  rcases hL o s _ _ _ (by rw [e, hR]) with ⟨x, hx⟩ | ⟨v, vs, hv, hl, hvs⟩
  · cases hx
  · simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hv
    have hN1 := hvs (N - 1) (by simp [N]; omega)
    have hlt : N - 1 < (ρ.push v).size := by
      rcases Nat.lt_or_ge (N - 1) (ρ.push v).size with hc | hc
      · exact hc
      · rw [Array.getElem?_eq_none hc, List.getElem?_eq_getElem (by omega)] at hN1
        cases hN1
    have hnρ : n < ρ.size := by simp at hlt; simp [N] at hlt; omega
    have hsz := congrArg Array.size hv
    simp only [Env.size_jump, List.length_map, List.length_range, hl] at hsz
    have hs : min b.inherit ρ'.size = min b.inherit (ρ.push v).size := by omega
    have := congrArg (fun E : Env => E[min b.inherit ρ'.size + n]?) hv
    simp only [Env.getElem?_jump, hs] at this
    simp only [Nat.not_lt.2 (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range (show n < N by simp [N]; omega), Option.map_some]
      at this
    have hn' : n < ρ'.size := by omega
    rw [getElem!_pos ρ' n hn'] at this
    rw [getElem?_pos ρ' n hn', this, ← hvs n (by simp [N]; omega),
      Array.getElem?_push_lt hnρ, getElem?_pos ρ n hnρ]

section Roots
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4 Equiv.Ops.HeapSite
/-- **`RootsF4` across a step that pushes one slot.** -/
theorem rootsF4_push {μ μ' : Equiv.Bridge.MemMap} {d : Equiv.Corr.VDef} {sc : Equiv.Corr.Scope}
    {o : Option Vellvm.Syntax.LLVMAst.local_id}
    {l l' : Vellvm.Semantics.Handlers.Local.local_env} {ρ ρ' : Env} {s s' : St}
    (hRt : RootsF4 μ d sc l ρ s)
    (hlen : sc.length + 1 = ρ'.size)
    (hpre : ∀ n, n + 1 < ρ'.size → ρ'[n]? = ρ[n]?)
    (hnd : ((sc ++ [o]).filterMap id).Nodup)
    (hl : ∀ y, o ≠ some y → Maps.lookup y l' = Maps.lookup y l)
    (hroot : ∀ v q, RootVal μ s v q → RootVal μ' s' v q)
    (hnew : ∀ x, o = some x → x ∈ Equiv.Corr.mallocRootsD d → ∀ v q, lvF4 l' x = some v →
      ρ'[sc.length]? = some (.ptr (.val q)) → RootVal μ' s' v q) :
    RootsF4 μ' d (sc ++ [o]) l' ρ' s' := by
  intro y hy v q hv hq
  simp only [llF4] at hq
  have hidx : (sc ++ [o]).idxOf? (some y) =
      (sc.idxOf? (some y)).or (([o].idxOf? (some y)).map (· + sc.length)) := by
    simp only [List.idxOf?, List.findIdx?_append]
  rw [hidx] at hq
  cases hs : sc.idxOf? (some y) with
  | some n =>
    rw [hs] at hq
    simp only [Option.some_or] at hq
    obtain ⟨hn, hnE, -⟩ := List.idxOf?_eq_some_iff.1 hs
    have hρ : ρ'[n]? = ρ[n]? := hpre n (by omega)
    rw [hρ] at hq
    have hmem : some y ∈ sc := hnE ▸ List.getElem_mem hn
    have hne : o ≠ some y := by
      rintro rfl
      rw [List.filterMap_append, List.nodup_append] at hnd
      exact hnd.2.2 y (List.mem_filterMap.2 ⟨_, hmem, rfl⟩) y (by simp) rfl
    have hv' : lvF4 l y = some v := by
      simp only [lvF4, hl y hne] at hv ⊢; exact hv
    exact hroot v q (hRt y hy v q hv' (by simp only [llF4, hs]; exact hq))
  | none =>
    rw [hs] at hq
    simp only [Option.none_or] at hq
    cases ho : [o].idxOf? (some y) with
    | none => rw [ho] at hq; simp at hq
    | some j =>
      rw [ho] at hq
      obtain ⟨hj, hjE, -⟩ := List.idxOf?_eq_some_iff.1 ho
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have hoy : o = some y := by simpa using hjE
      simp only [Option.map_some, Nat.zero_add] at hq
      exact hnew y hoy hy v q hv (by
        revert hq; cases ρ'[sc.length]? with
        | none => simp
        | some w => cases w <;> simp_all <;> (rename_i p; cases p <;> simp_all))

/-- The shapes of instruction that `mallocStepD` adds a root for. -/
def RootShape (ins : instr dtyp) : Prop :=
  (∃ dt f args anns obs, ins = INSTR_Call (dt, EXP_Ident (ID_Global f)) args anns obs ∧
    f = Equiv.FragX.nm "malloc") ∨
  (∃ fm c t1 a t2 b, ins = INSTR_Op (OP_Select fm c (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b))))

theorem mallocStepD_def (bs : List (block dtyp)) (S : List local_id) {x : local_id}
    (hx : x ∈ Equiv.Corr.mallocStepD bs S) :
    ∃ b ∈ bs, x ∈ Equiv.Corr.phiIds b.blk_phis ∨
      ∃ ins md, ((IId x, ins), md) ∈ b.blk_code ∧ RootShape ins := by
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rcases hx with ⟨⟨⟨y, ph⟩, md⟩, hmem, hy⟩ | ⟨⟨⟨iid, ins⟩, md⟩, hmem, hy⟩
  · obtain ⟨fm, dt, args⟩ := ph
    simp only at hy
    split at hy
    · cases hy; exact .inl (List.mem_map.2 ⟨_, hmem, rfl⟩)
    · cases hy
  · right
    obtain ⟨hid, hsh⟩ : iid = IId x ∧ RootShape ins := by
      revert hy
      cases iid with
      | IVoid _ => cases ins <;> simp
      | IId x' =>
        cases ins with
        | INSTR_Call fn args anns obs =>
          obtain ⟨dt, e⟩ := fn
          cases e <;> simp
          rename_i i; cases i <;> simp
          rename_i f
          intro hf hx; subst hx
          exact ⟨rfl, .inl ⟨_, _, _, _, _, rfl, by simpa using hf⟩⟩
        | INSTR_Op e =>
          cases e
          all_goals try (intro h; cases h)
          rename_i fm c v1 v2
          obtain ⟨t1, e1⟩ := v1; obtain ⟨t2, e2⟩ := v2
          cases e1
          all_goals try (intro h; cases h)
          rename_i i1; cases i1
          all_goals try (intro h; cases h)
          cases e2
          all_goals try (intro h; cases h)
          rename_i i2; cases i2
          all_goals try (intro h; cases h)
          intro hx
          have hx' : x' = x := by
            revert hx; split <;> rename_i heq <;> simp at heq <;> (try obtain ⟨⟨rfl, -⟩, -⟩ := heq) <;> simp
          subst hx'
          exact ⟨rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩
        | _ => intro h; cases h
    subst hid
    exact ⟨_, _, hmem, hsh⟩

theorem mallocRootsD_def (d : Equiv.Corr.VDef) {x : local_id} (hx : x ∈ Equiv.Corr.mallocRootsD d) :
    ∃ S, x ∈ Equiv.Corr.mallocStepD d.df_instrs.blks S := by
  unfold Equiv.Corr.mallocRootsD at hx
  simp only at hx
  generalize List.range _ = r at hx
  suffices h : ∀ (r : List Nat) (S : List local_id), x ∈ r.foldl
      (fun S _ => Equiv.Corr.mallocStepD d.df_instrs.blks S) S →
      x ∈ S ∨ ∃ S, x ∈ Equiv.Corr.mallocStepD d.df_instrs.blks S by
    rcases h r [] hx with h | h
    · cases h
    · exact h
  intro r
  induction r with
  | nil => intro S h; exact .inl h
  | cons n r ih =>
    intro S h
    rcases ih _ h with h | h
    · exact .inr ⟨S, h⟩
    · exact .inr h

/-- Two elements of a list whose `filterMap` is `Nodup`, with the same image, are equal. -/
theorem filterMap_inj {α β : Type} {f : α → Option β} {x : β} : ∀ (c : List α) {e1 e2 : α},
    (c.filterMap f).Nodup → e1 ∈ c → e2 ∈ c → f e1 = some x → f e2 = some x → e1 = e2
  | [], _, _, _, h1, _, _, _ => by cases h1
  | a :: c, e1, e2, hN, h1, h2, hx1, hx2 => by
    have hmem : ∀ e ∈ c, f e = some x → x ∈ c.filterMap f := fun e he hex =>
      List.mem_filterMap.2 ⟨e, he, hex⟩
    rw [List.filterMap_cons] at hN
    rcases List.mem_cons.1 h1 with e1a | h1c <;> rcases List.mem_cons.1 h2 with e2a | h2c
    · rw [e1a, e2a]
    · subst e1a; rw [hx1] at hN; exact absurd (hmem e2 h2c hx2) (List.nodup_cons.1 hN).1
    · subst e2a; rw [hx2] at hN; exact absurd (hmem e1 h1c hx1) (List.nodup_cons.1 hN).1
    · refine filterMap_inj c ?_ h1c h2c hx1 hx2
      cases ha : f a <;> rw [ha] at hN
      · exact hN
      · exact (List.nodup_cons.1 hN).2

/-- Two code entries defining one local in a code whose slots are distinct are equal. -/
theorem code_def_unique (c : code dtyp) {x : local_id} {e1 e2 : (instr_id × instr dtyp) × Equiv.Corr.VMd}
    (hN : ((Equiv.Corr.codeSlots c).filterMap id).Nodup) (h1 : e1 ∈ c) (h2 : e2 ∈ c)
    (hx1 : e1.1.1 = IId x) (hx2 : e2.1.1 = IId x) : e1 = e2 := by
  rw [Equiv.Corr.codeSlots, List.filterMap_map] at hN
  exact filterMap_inj (f := id ∘ fun ((id, _), _) => Equiv.Corr.slotOf id) (x := x) c hN h1 h2
    (by obtain ⟨⟨_, _⟩, _⟩ := e1; simp_all [Equiv.Corr.slotOf])
    (by obtain ⟨⟨_, _⟩, _⟩ := e2; simp_all [Equiv.Corr.slotOf])

/-- **SSA for a root**: a root defined by a code entry of a block of `d` is defined by an instruction
of a root shape (a `malloc` call or a `select` of locals). -/
theorem root_shape {m : Module} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : Equiv.Corr.FuncRel m w d fn) {vb : Equiv.Corr.VBlock} (hvb : vb ∈ d.df_instrs.blks)
    {x : local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} (hm : ((IId x, ins), md) ∈ vb.blk_code)
    (hx : x ∈ Equiv.Corr.mallocRootsD d) : RootShape ins := by
  obtain ⟨S, hS⟩ := mallocRootsD_def d hx
  obtain ⟨b', hb', hdef⟩ := mallocStepD_def _ S hS
  obtain ⟨-, hNd, -, hDis⟩ := Equiv.Whole.Scope.ssa hR
  have hxv : x ∈ Equiv.Corr.blockDefs vb := List.mem_append_right _
    (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩)
  by_cases hbe : b' = vb
  · subst hbe
    rcases hdef with hp | ⟨ins', md', hm', hsh⟩
    · have := hNd _ hvb
      rw [Equiv.Corr.blockDefs, List.nodup_append] at this
      exact absurd rfl (this.2.2 x hp x (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩))
    · have hN := hNd _ hvb
      rw [Equiv.Corr.blockDefs, List.nodup_append] at hN
      have := code_def_unique _ hN.2.1 hm hm' rfl rfl
      simp only [Prod.mk.injEq] at this
      rw [this.1.2]; exact hsh
  · exfalso
    refine hDis _ hb' _ hvb hbe x ?_ hxv
    rcases hdef with hp | ⟨ins', md', hm', -⟩
    · exact List.mem_append_left _ hp
    · exact List.mem_append_right _ (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hm', rfl⟩, rfl⟩)

/-- A root value survives a step that keeps every record up to `free` (`RecKeep4`) and the
activations, under a larger map. -/
theorem rootVal_keep {μ μ' : Equiv.Bridge.MemMap} {s s' : St} (hle : μ.Le μ')
    (hk : Equiv.Sim.CodeSim4.RecKeep4 s.mem s'.mem) (ha : s'.acts = s.acts)
    {v : Equiv.Bridge.VPtr} {q : Ptr} (h : RootVal μ s v q) : RootVal μ' s' v q := by
  obtain ⟨aid, hv, hι, hq, hpos, ⟨⟨k, hk0, hkind⟩, hy⟩⟩ := h
  refine ⟨aid, hv, hle.ι _ _ hι, hq, hpos, ⟨?_, ha ▸ hy⟩⟩
  rcases hk _ _ hk0 with h | ⟨-, -, h⟩
  · exact ⟨k, h, hkind⟩
  · exact ⟨_, h, hkind⟩

theorem codeSlots_snoc (sc0 : Equiv.Corr.Scope) (pre : code dtyp) (id : instr_id) (ins : instr dtyp)
    (md : Equiv.Corr.VMd) :
    sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)]) =
      (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
  simp [Equiv.Corr.codeSlots]

/-! ### The operands of a root `select` are roots

`mallocRootsD d` is `mallocStepD bs` iterated `n + 1` times from `[]`; the iterates increase
(`mallocStepD` is monotone), so `mallocRootsD d = mallocStepD bs Sₙ` with `Sₙ ⊆ mallocRootsD d`. A
root bound by `%x = select c, %a, %b` was added by its own code entry (SSA), with `a, b ∈ Sₙ`. -/

/-- `n` steps of `mallocStepD` from `[]`. -/
def rootsIter (bs : List (block dtyp)) : Nat → List local_id
  | 0 => []
  | k + 1 => Equiv.Corr.mallocStepD bs (rootsIter bs k)

theorem mallocStepD_mono (bs : List (block dtyp)) {S S' : List local_id} (h : ∀ y ∈ S, y ∈ S')
    {x : local_id} (hx : x ∈ Equiv.Corr.mallocStepD bs S) : x ∈ Equiv.Corr.mallocStepD bs S' := by
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx ⊢
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rcases hx with ⟨⟨⟨y, ph⟩, md⟩, hmem, hy⟩ | ⟨e, hmem, hy⟩
  · left
    refine ⟨⟨⟨y, ph⟩, md⟩, hmem, ?_⟩
    obtain ⟨fm, dt, args⟩ := ph
    simp only at hy ⊢
    split at hy
    · rename_i hc
      rw [if_pos]
      · exact hy
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hc ⊢
      refine ⟨hc.1, fun a ha => ?_⟩
      have := hc.2 a ha
      revert this
      split <;> simp_all
    · cases hy
  · right
    refine ⟨e, hmem, ?_⟩
    revert hy
    split
    · exact id
    · simp only [Bool.and_eq_true, List.contains_iff_mem] at *
      split
      · rename_i hc; intro hx; rw [if_pos ⟨h _ hc.1, h _ hc.2⟩]; exact hx
      · intro hx; cases hx
    · exact id

theorem rootsIter_mono (bs : List (block dtyp)) : ∀ k, ∀ y ∈ rootsIter bs k, y ∈ rootsIter bs (k + 1)
  | 0 => fun _ h => by cases h
  | k + 1 => fun _ h => mallocStepD_mono bs (rootsIter_mono bs k) h

theorem mallocRootsD_iter (d : Equiv.Corr.VDef) :
    ∃ k, Equiv.Corr.mallocRootsD d = rootsIter d.df_instrs.blks (k + 1) := by
  unfold Equiv.Corr.mallocRootsD
  simp only
  generalize d.df_instrs.blks.foldl _ 0 = n
  refine ⟨n, ?_⟩
  suffices h : ∀ k, (List.range k).foldl (fun S _ => Equiv.Corr.mallocStepD d.df_instrs.blks S) [] =
      rootsIter d.df_instrs.blks k from h (n + 1)
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- A local added by `mallocStepD` is a `φ` of a block or bound by a code entry that the step adds
(a `select` entry only when both operands are in `S`). -/
theorem mallocStepD_entry (bs : List (block dtyp)) (S : List local_id) {x : local_id}
    (hx : x ∈ Equiv.Corr.mallocStepD bs S) :
    ∃ b ∈ bs, x ∈ Equiv.Corr.phiIds b.blk_phis ∨
      ∃ e ∈ b.blk_code, e.1.1 = IId x ∧ ∀ fm c t1 a t2 b',
        e.1.2 = INSTR_Op (OP_Select fm c (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b'))) →
        a ∈ S ∧ b' ∈ S := by
  simp only [Equiv.Corr.mallocStepD, List.mem_flatMap, List.mem_append, List.mem_filterMap] at hx
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rcases hx with ⟨⟨⟨y, ph⟩, md⟩, hmem, hy⟩ | ⟨e, hmem, hy⟩
  · obtain ⟨fm, dt, args⟩ := ph
    simp only at hy
    split at hy
    · cases hy; exact .inl (List.mem_map.2 ⟨_, hmem, rfl⟩)
    · cases hy
  · right
    refine ⟨_, hmem, ?_⟩
    split at hy
    · split at hy
      · cases hy
        exact ⟨rfl, fun _ _ _ _ _ _ h => by cases h⟩
      · cases hy
    · split at hy
      · rename_i hc
        cases hy
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        refine ⟨rfl, fun _ _ _ _ _ _ h => ?_⟩
        cases h
        exact hc
      · cases hy
    · cases hy

/-- **The operands of a root `select` are roots** (SSA: the root's only binding is this entry). -/
theorem select_args_roots {m : Module} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : Equiv.Corr.FuncRel m w d fn) {vb : Equiv.Corr.VBlock} (hvb : vb ∈ d.df_instrs.blks)
    {x : local_id} {fm : List fast_math} {c : dtyp × exp dtyp} {t1 t2 : dtyp} {a b' : local_id}
    {md : Equiv.Corr.VMd}
    (hm : ((IId x, INSTR_Op (OP_Select fm c (t1, EXP_Ident (ID_Local a)) (t2, EXP_Ident (ID_Local b')))),
      md) ∈ vb.blk_code)
    (hx : x ∈ Equiv.Corr.mallocRootsD d) :
    a ∈ Equiv.Corr.mallocRootsD d ∧ b' ∈ Equiv.Corr.mallocRootsD d := by
  obtain ⟨k, hk⟩ := mallocRootsD_iter d
  rw [hk] at hx ⊢
  obtain ⟨bb, hbb, hdef⟩ := mallocStepD_entry _ _ hx
  obtain ⟨-, hNd, -, hDis⟩ := Equiv.Whole.Scope.ssa hR
  have hxv : x ∈ Equiv.Corr.blockDefs vb := List.mem_append_right _
    (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩)
  by_cases hbe : bb = vb
  · subst hbe
    rcases hdef with hp | ⟨e, he, hex, hsel⟩
    · have := hNd _ hvb
      rw [Equiv.Corr.blockDefs, List.nodup_append] at this
      exact absurd rfl (this.2.2 x hp x (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩))
    · have hN := hNd _ hbb
      rw [Equiv.Corr.blockDefs, List.nodup_append] at hN
      have := code_def_unique _ hN.2.1 hm he rfl hex
      subst this
      obtain ⟨ha, hb⟩ := hsel _ _ _ _ _ _ rfl
      exact ⟨rootsIter_mono _ k _ ha, rootsIter_mono _ k _ hb⟩
  · exfalso
    refine hDis _ hbb _ hvb hbe x ?_ hxv
    rcases hdef with hp | ⟨e, he, hex, -⟩
    · exact List.mem_append_left _ hp
    · obtain ⟨⟨i, ins⟩, md'⟩ := e
      simp only at hex; subst hex
      exact List.mem_append_right _ (List.mem_filterMap.2 ⟨some x, List.mem_map.2 ⟨_, he, rfl⟩, rfl⟩)

end Roots
end Equiv.Whole.RootsF4Walk
