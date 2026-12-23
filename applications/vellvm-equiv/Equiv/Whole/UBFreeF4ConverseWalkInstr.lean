import Equiv.Whole.UBFreeF4ConverseExact
import Equiv.Whole.RelF3Lock
import LLVM2Lean.IR.CallKept.WfInst

/-!
# The non-alloca arm of `walk_ok4_exact`

`walk_ok4_exact` (`UBFreeF4ConverseWalk`) carries `Exact3` across one
instruction step. Its `alloca` arm is `exact_step_alloca` with `hsz_lower`. This file is the other
arm, a non-call, non-`alloca` instruction (load, store, operation, cast, gep, ...):

* `heapAliveBack_of_size_le`: a step that keeps every old record exactly (`CodeKeep`'s second
  clause, `CodeOk4A`'s `CodeKeep`) and adds no block has `HeapAliveBack`.
* `blocks_size_of_instsB_eq`: a non-call, non-`alloca` step adds no block. Read off `CodeOk3`'s
  blockStep equation at a jump terminator, like `RelF3.frames_of_instsB_eq`, through the walk
  `SzWalk.SzK` (`Mem.Wf` and "at most `n` blocks"): `CallKept.ViewK` steps keep `infoOf`, hence the
  count (`size_eq_of_infoOf`); a `store` and a read-modify-write only write bytes
  (`Mem.store_eq_ok`, `Mem.rmw_mem`).
* `heapAliveBack_of_instsB_eq`: the two together.
* `exact_step_instr`: `Exact3` across the step, through `exact_frame`. The log and the globals
  are unchanged (read off `walk_ok4`'s `x'`).

No existing statement changes.
-/

namespace Equiv.Whole.UBFreeF4Converse4
open Equiv.Bridge (MemMap)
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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable logG withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4 (AlignLCand BadAlignL BadIntrRange)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open LLVM2Lean.IR (Module Mem St Fixed)
open LLVM2Lean.IR (SemCfg FnId Func Label Block Env Inst CallTarget M Ret Term instsB)
open FVM

set_option autoImplicit false

/-! ## The block count does not grow across a non-call, non-`alloca` instruction

`SzK x`: from a well-formed memory with at most `n` blocks, every run of `x` that returns ends in a
well-formed memory with at most `n` blocks. The walk of `CallKept.wfK_inst_exec`/`keeps_stepI` with
`SzK` for `WfK`/`Keeps`: a step that keeps the view (`CallKept.ViewK`, which fixes `infoOf`, hence the
count) keeps it, and so do a `store` (`writeBytes`, contents only) and a read-modify-write. -/

namespace SzWalk
open Std.WP Lean.Order
open LLVM2Lean FVM FVM.SemM LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst

section
variable [LLVM2Lean.IR.Who]

/-- **The block count stays at most `n`, and `Mem.Wf` holds**, on every run that returns. -/
def SzK (α : Type) (x : M α) : Prop :=
  ∀ n, KT (fun s => s.mem.Wf ∧ s.mem.blocks.size ≤ n) x (fun _ s => s.mem.Wf ∧ s.mem.blocks.size ≤ n)

instance SzK.closed : Closed SzK where
  pure a := fun _ => KT.pure a fun _ h => h
  bind hx hf := fun n => KT.bind (hx n) fun a => hf a n

omit [LLVM2Lean.IR.Who] in
/-- Equal records give an equal block count. -/
theorem size_eq_of_infoOf {m m' : Mem} (h : infoOf m' = infoOf m) :
    m'.blocks.size = m.blocks.size := by
  have key : ∀ {a b : Mem}, infoOf a = infoOf b → a.blocks.size ≤ b.blocks.size := by
    intro a b hab
    refine Nat.le_of_not_lt fun hlt => ?_
    have h1 := congrFun hab b.blocks.size
    simp only [infoOf, Mem.meta?] at h1
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_none (Nat.le_refl _)] at h1
    simp at h1
  exact Nat.le_antisymm (key h) (key h.symm)

/-- A step that keeps the view keeps the count. -/
theorem SzK.of_view {α : Type} {x : M α} (hx : ViewK α x) : SzK α x := fun n =>
  KT.intro fun s₀ h₀ => KT.of_run fun o s hs => by
    subst hs
    have := (hx s.mem).le_wp o s [] ⟨h₀.1, rfl, rfl⟩
    change wp x _ (_, _) o s [] at this
    rw [SemM.wp_eq] at this
    split
    · rename_i a s' heq
      rw [heq] at this
      obtain ⟨hw, -, hi⟩ := this
      exact ⟨hw, (size_eq_of_infoOf hi) ▸ h₀.2⟩
    · trivial
    · trivial

omit [LLVM2Lean.IR.Who] in
theorem SzK.storeVia {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat} :
    SzK Unit (IR.memWrite (·.storeVia sp t p v a)) := fun _ =>
  KT.memWrite fun s hs mm hm => by
    refine ⟨hs.1.storeVia hm, ?_⟩
    obtain ⟨q, k, -, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok hm)
    exact hs.2

omit [LLVM2Lean.IR.Who] in
theorem SzK.rmw {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} :
    SzK Val (IR.liftMem (·.rmw t p a f)) := fun _ =>
  KT.liftMem fun s hs r mm hm => by
    refine ⟨hs.1.rmw hm, ?_⟩
    rcases Mem.rmw_mem hm with rfl | ⟨x, hx⟩
    · exact hs.2
    · obtain ⟨q, k, -, -, -, -, rfl⟩ := Mem.store_eq_ok hx
      exact hs.2

theorem SzK.bind {α β : Type} {x : M α} {f : α → M β} (hx : SzK α x) (hf : ∀ a, SzK β (f a)) :
    SzK β (x >>= f) := Closed.bind hx hf
theorem SzK.map {α β : Type} {x : M α} (g : α → β) (hx : SzK α x) : SzK β (g <$> x) :=
  Closed.map g hx
theorem SzK.discard {α : Type} {x : M α} (hx : SzK α x) : SzK PUnit (Functor.discard x) :=
  Closed.discard hx
theorem SzK.forIn_list {β γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (hf : ∀ x b, SzK (ForInStep β) (f x b)) : SzK β (forIn xs b f) := Closed.forIn hf xs b
theorem SzK.mapM_list {β γ : Type} {f : γ → M β} {xs : List γ} (hf : ∀ x, SzK β (f x)) :
    SzK (List β) (xs.mapM f) := Closed.mapM hf xs
theorem SzK.foldlM_list {β γ : Type} {f : β → γ → M β} {xs : List γ} {b : β}
    (hf : ∀ b x, SzK β (f b x)) : SzK β (xs.foldlM f b) := Closed.foldlM hf xs b

end

/-- The structural steps of an `SzK` walk (`wf_struct`). -/
syntax "sz_struct" : tactic
macro_rules
  | `(tactic| sz_struct) => `(tactic| first
    | with_reducible refine SzK.forIn_list fun _ _ => ?_
    | with_reducible refine SzK.mapM_list fun _ => ?_
    | with_reducible refine SzK.foldlM_list fun _ _ => ?_
    | with_reducible refine SzK.bind ?_ fun _ => ?_
    | with_reducible refine SzK.map _ ?_
    | with_reducible refine SzK.discard ?_
    | simp only [access_mem, memAccess]
    | split
    | dsimp only)

section
variable [LLVM2Lean.IR.Who]

theorem szK_inst_exec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) : SzK Val (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec
  repeat' (first
    | sz_struct
    | with_reducible exact SzK.rmw
    | with_reducible exact SzK.storeVia
    | exact SzK.of_view (ViewK.of_run fun _ _ _ hs => hs)
    | exact SzK.of_view viewK_volatilePre
    | exact SzK.of_view viewK_cmpxchgCapture
    | ((with_reducible refine SzK.of_view ?_); view_leaf))

theorem szK_checkInstEffect (ρ : Env) (i : Inst) : SzK _ (checkInstEffect ρ i) := by
  unfold checkInstEffect
  repeat' (first
    | sz_struct
    | ((with_reducible refine SzK.of_view ?_); view_leaf))

theorem szK_jumpB (fn : Func) (ρ : Env) (j : Jump) :
    SzK _ (blockStep (jumpB fn ρ [] [] j : BMl Ret)) := by
  simp only [jumpB, blockStep_lift_bind, blockStep_jump]
  refine SzK.bind ?_ fun _ => SzK.bind (SzK.of_view viewK_opdEvalList) fun _ => Closed.pure _
  unfold Func.block?; split
  · exact Closed.pure _
  · exact SzK.of_view (ViewK.throwIllFormed _)

theorem szK_stepI (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hc : ∀ c, i ≠ .call c) (ha : Equiv.Corr.isAllocaL i = false)
    (hk : ∀ v, SzK _ (blockStep (k v))) :
    SzK _ (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp [Equiv.Corr.isAllocaL] at ha
  | _ =>
    simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, LLVM2Lean.IR.execCasK,
      blockStep_lift_bind]
    repeat' (first
      | exact hk _
      | exact szK_inst_exec _ _ _ _ _ _
      | exact szK_checkInstEffect _ _
      | exact SzK.of_view viewK_poisonInits
      | exact SzK.of_view (viewK_nosyncLate _ _)
      | exact SzK.of_view (viewK_checkCasWrite _ _ _)
      | sz_struct)

end
end SzWalk


/-- **No new block, every old record kept exactly**: no alive heap block appears. -/
theorem heapAliveBack_of_size_le {mem mem' : Mem}
    (hK : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k)
    (hn : mem'.blocks.size ≤ mem.blocks.size) : HeapAliveBack mem mem' := by
  intro b k' fam hk' _ hlive
  have hb : b < mem'.blocks.size := by
    simp only [Mem.meta?] at hk'
    exact (Array.getElem?_eq_some_iff.mp hk').1
  have hb' : b < mem.blocks.size := Nat.lt_of_lt_of_le hb hn
  have hk : mem.meta? b = some mem.blocks[b] := by
    simp [Mem.meta?, hb']
  have := hK b _ hk
  rw [hk'] at this
  cases this
  exact ⟨_, hk, rfl, hlive⟩

open LLVM2Lean.IR FVM in
/-- **A non-call, non-`alloca` step adds no block** (`CodeOk3`'s blockStep equation, read at a
jump terminator as in `RelF3.frames_of_instsB_eq`). LLVM intrinsics are `Inst.call` on LLVM2Lean's
side (`InstRel`'s call case), so `hc` excludes them; they belong to the library-call leg. -/
theorem blocks_size_of_instsB_eq [LLVM2Lean.IR.Who] {cfg : LLVM2Lean.IR.SemCfg} {m : Module}
    {f : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func} {lb : LLVM2Lean.IR.Label}
    {b : LLVM2Lean.IR.Block} {ρ ρ' : LLVM2Lean.IR.Env} {iL : LLVM2Lean.IR.Inst}
    {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (ha : Equiv.Corr.isAllocaL iL = false)
    (hb : fn.blocks[lb]? = some b) (hW : s.mem.Wf)
    (h : ∀ (call : LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M LLVM2Lean.IR.Ret)
      (t : LLVM2Lean.IR.Term) (rest : List LLVM2Lean.IR.Inst),
      (blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') :
    s'.mem.blocks.size ≤ s.mem.blocks.size := by
  have e := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  have hK : SzWalk.SzK _
      (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    exact SzWalk.szK_stepI _ _ _ _ _ _ _ _ _ hc ha fun _ => SzWalk.szK_jumpB _ _ _
  have hr := (hK s.mem.blocks.size).run (o := o) ⟨hW, Nat.le_refl _⟩
  rw [e] at hr
  simp only [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
    Opd.evalList, List.mapM_nil] at hr
  simp at hr
  exact hr.2

/-- **A non-call, non-`alloca` step has `HeapAliveBack`.** -/
theorem heapAliveBack_of_instsB_eq [LLVM2Lean.IR.Who] {cfg : LLVM2Lean.IR.SemCfg} {m : Module}
    {f : LLVM2Lean.IR.FnId} {fn : LLVM2Lean.IR.Func} {lb : LLVM2Lean.IR.Label}
    {b : LLVM2Lean.IR.Block} {ρ ρ' : LLVM2Lean.IR.Env} {iL : LLVM2Lean.IR.Inst}
    {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (ha : Equiv.Corr.isAllocaL iL = false)
    (hb : fn.blocks[lb]? = some b) (hW : s.mem.Wf)
    (hK : ∀ b k, s.mem.meta? b = some k → s'.mem.meta? b = some k)
    (h : ∀ (call : LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M LLVM2Lean.IR.Ret)
      (t : LLVM2Lean.IR.Term) (rest : List LLVM2Lean.IR.Inst),
      (blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') :
    HeapAliveBack s.mem s'.mem :=
  heapAliveBack_of_size_le hK (blocks_size_of_instsB_eq hc ha hb hW h)

/-- **`Exact3` across a non-call, non-`alloca` instruction step**: every record kept exactly
(`CodeKeep`), no alive heap block added, the log and the globals unchanged. -/
theorem exact_step_instr (q : mcfg dtyp)
    {μ μ' : Equiv.Bridge.MemMap} {x x' : VPos} {mem mem' : Mem}
    (hK : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k)
    (hH : HeapAliveBack mem mem') (hle : μ.Le μ') (hlog : x'.log = x.log)
    (hg : globals x'.st =
      globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' :=
  exact_frame q hle (fun b k hk => ⟨k, hK b k hk, rfl⟩) hH hlog hg

end Equiv.Whole.UBFreeF4Converse4
