import Equiv.Whole.WalkOkF6
import Equiv.Whole.AllocaF6Mem
import Equiv.Whole.OpWildF6

/-!
# The `alloca` step at F6, assembled (`alloca_core6`)

`OpSimF6.alloca_sim6` (the `alloca` arm of `WalkOkF6.allocaSim6`) splits
in three:

* **`AllocaF6.memF6_alloca`** (`AllocaF6Mem.lean`, proved): `MemF6` at the
  post-state, from the two memory runs and the placement (`PlaceOk`, Vellvm's address `c`).
* **`alloca_core6`** (this file):
  the `CodeSim6A` assembly of the one-instruction block `[x = alloca dt, anns]` /
  `[.alloca t 32 (i32 1) a false]` from `memF6_alloca`'s conclusion, both runs and the facts
  below; the F6 twin of the ok arm of `InstrF5Mem.alloca_sim5` (lines 663-776): `EnvRel.push`,
  `LocalsLive6` (the new pointer is a `StackPtr6`), `AllocaNew`/`AllocaFresh`, `CodeKeep6`,
  `VFrameStep`/`LFrameStep`, the two runs (`VRun_alloca1`, `blockStep_alloca1`), `CodeLeaf6`
  (the new local's leaf is the new stack block), and the tick (`+ 1`, the one `.place` answer).
  The step side `Side` is taken at the post-state (`hSide`). Proved; the only premise not
  consumed is `hsz` (the run equation `hLc` already fixes the size).
* the rest: the run inversions at the head, `PlaceOk` from `¬ Bad6` and the
  oracle's `.place` answer (so `hLc` is `Mem.alloca … c`), `memF6_alloca`'s premises
  (`hna` through `provGe2_reach6`), `StepSide6` at the post-state, `(Rq6 x).length = 1`, and the
  wiring into `OpSimF6.alloca_sim6`.

This file does not import `OpSimF6`, so that `OpSimF6` can import it to close `alloca_sim6`
(`OpSimF6.LocalsLive6.add`/`CodeLeaf6.add` are therefore not available here; their proofs are short).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Local Vellvm.Semantics.Handlers.Memory Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap VState TyRel ValRel)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AllocaSimF6

section Block
variable [Who]

/-- **The `alloca` step at F6, assembled**: given both
memory runs of `x = alloca dt, anns` (Vellvm's `Alloca dt 1 (explicit_alignment anns)` from `σ`,
LLVM2Lean's `Mem.alloca` of `t.allocSize` bytes at `alignOr t a` on the charged memory, at the
oracle's answer `o.int (tick s .int)`) and `memF6_alloca`'s conclusion at `n = 1`
(`haid`, `hv'`, `hle`, `hMF`, `hval`), the one-instruction block is `CodeSim6A 1 Side` whenever the
post-state meets `Side` (`hSide`).

The post-state is `blockStep_alloca1`'s: `μ' = μ.extend aid q.blk addr t.storeSize`,
`l' = l[x ↦ v]`, `ρ' = ρ.push (ptr q)`, `σ'`, and
`s' = ((bump s .int).setMem (charged s.mem _)).setMem m'`. -/
theorem alloca_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {x : local_id} {dt : dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : Ty} {a : Nat}
    -- the instruction and the scope
    (hb : cfg.budget = none) (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hx : x ∉ sc.filterMap id)
    (ht : TyRel dt t) (hvoid : t ≠ .void) (hss : Equiv.Ops.StoreSizeAgree dt t)
    (hsz : t.allocSize = t.storeSize) (hmax : t.allocSize < Mem.maxAlloc)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hdvd : (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ alignOr t a)
    (hapos : 0 < alignOr t a)
    -- the pre-state
    (hM : MemF6 μ σ s.mem wild Ad) (hL : LocalsLive6 μ s.mem ex l ρ wild)
    -- the two runs
    {σ' : VState} {v : dvalue} {q : Ptr} {m' : Mem}
    (hr : Equiv.Ops.runMemE (handle_memoryM
      (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) σ = .raise_ret (σ', v))
    (hLc : (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1)))
        t.allocSize)).alloca t.allocSize (alignOr t a) false (o.int (HasTicks.tick s .int)) =
      .ok (q, m'))
    -- `memF6_alloca`'s conclusion
    {aid : N} {addr : Z} (haid : μ.ι.blockOf aid = none)
    (hv' : v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])))
    (hle : μ.Le (μ.extend aid q.blk addr t.storeSize))
    (hMF : MemF6 (μ.extend aid q.blk addr t.storeSize) σ' m' wild Ad)
    (hval : ValRel (μ.extend aid q.blk addr t.storeSize).ι Equiv.Ops.ptrT v (.ptr (.val q)))
    -- the step side at the post-state
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (hSide : Side (μ.extend aid q.blk addr t.storeSize) (Maps.add x v l)
      (ρ.push (.ptr (.val q))) σ'
      (((HasTicks.bump s ChoiceKind.int).setMem (MemInst.charged s.mem
        (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1))) t.allocSize))).setMem m')) :
    CodeSim6A 1 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Alloca dt anns), md)] [.alloca t 32 (.const (.int 32 1)) a false] wild Ad := by
  subst hv'
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  have hfresh := (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.1
  -- the old records stay (`charged` keeps them; the new block is fresh)
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := by
    intro b k hk
    have hk' : (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1)))
        t.allocSize)).meta? b = some k := hk
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk'; cases hk'
    rw [Mem.meta?_alloca hLc hne]; exact hk'
  obtain ⟨-, -, k, hk, -, hkal, hks, hkl, hkh, hkr⟩ := LLVMKit.MemOps.alloca_new hLc
  -- `μ` has no padding on the fresh block (`padG`)
  have hpad : ∀ o, μ.pad q.blk o = false := by
    intro o0
    cases hp : μ.pad q.blk o0
    · rfl
    · obtain ⟨k0, hk0, -⟩ := hM.padG _ _ hp
      have hk0' : (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1)))
          t.allocSize)).meta? q.blk = some k0 := hk0
      rw [hfresh] at hk0'; cases hk0'
  have hE' := Equiv.Whole.WildPairsF6.EnvRel6.push (Equiv.Whole.OpWildF6.envRel6_mono hle.ptrLe hE)
    hx Equiv.Bridge.TyRel.ptr hval (fun _ => Equiv.Whole.WildPairsF6.wildPair_alloc addr aid q)
  refine .inl ⟨_, Maps.add x _ l, ρ.push (.ptr (.val q)), σ', _, ⟨hle, ?_, hMF, ?_, ?_, ?_, ?_,
    Equiv.Sim.InstrF3.VFrameStep.alloca hv hr, Equiv.Sim.InstrF3.LFrameStep.alloca hLc, ?_, ?_, ?_⟩,
    ?_, hSide⟩
  · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE'
  · -- `LocalsLive6`: old leaves keep their kind (records kept, `μ ≤ μ'`); the new local is a
    -- `StackPtr6` on the fresh block
    refine ⟨fun y u hy hey p hp => ?_, ?_⟩
    · rw [Equiv.Sim.RMLaw.lookup_add] at hy
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, Option.some.injEq] at hy
        subst hy
        cases hp
        cases wild <;>
        exact .inl ⟨addr, aid, q.blk, addr, k, rfl, by simp [Equiv.Bridge.MemMap.extend], hk, hks,
          hkh, fun o0 => hpad o0⟩
      · simp only [hxy, ite_false] at hy
        cases wild
        all_goals
          rcases hL.1 y u hy hey p hp with
            ⟨a0, aid0, b0, base0, k0, rfl, hb0, hk0, hs0, hh0, hp0⟩ |
            ⟨a0, aid0, b0, base0, k0, fam, rfl, hb0, hk0, hs0, hp0⟩ |
            ⟨a0, aid0, b0, base0, k0, rfl, hb0, hk0, hs0, hl0, hh0, hp0⟩ | h0
          · exact .inl ⟨a0, aid0, b0, base0, k0, rfl, hle.ι _ _ hb0, hmeta _ _ hk0, hs0, hh0,
              fun o0 => hle.pad ▸ hp0 o0⟩
          · exact .inr (.inl ⟨a0, aid0, b0, base0, k0, fam, rfl, hle.ι _ _ hb0, hmeta _ _ hk0, hs0,
              fun o0 => hle.pad ▸ hp0 o0⟩)
          · exact .inr (.inr (.inl ⟨a0, aid0, b0, base0, k0, rfl, hle.ι _ _ hb0, hmeta _ _ hk0,
              hs0, hl0, hh0, fun o0 => hle.pad ▸ hp0 o0⟩))
          · exact .inr (.inr (.inr h0))
    · -- `NoprovOk6`: asked only at `wild := false`; the new value is a provenanced pointer
      cases wild
      · intro u hu
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact hL.2 u hu
        · simp [Equiv.Whole.RelF3.valNoprov]
      · trivial
  · -- `AllocaNew`: the one new aid is this `alloca`'s
    intro aid0 b0 base0 h0 h0'
    by_cases ha : aid0 = aid
    · subst ha
      simp only [Equiv.Bridge.MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h0'
      obtain ⟨rfl, rfl⟩ := h0'
      have hfr' := (LLVM2Lean.IR.Mem.alloca_fresh hLc).2.2.2
      refine ⟨x, dt, anns, md, k, List.mem_singleton_self _, ?_, hk, hks, by simpa using hkl, hkh,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [Equiv.Sim.RMLaw.lookup_add]; simp
      · exact hkr
      · cases hh : m'.frames.head? with
        | none => simp [hh] at hfr'
        | some fr => exact ⟨fr, by simpa using hh, by simpa [hh] using hfr'⟩
      · simp only [Equiv.Bridge.MemMap.extend, ite_true]; exact hss.symm
      · rw [hkal]; exact hdvd
      · rw [hkal]; exact hapos
    · simp only [Equiv.Bridge.MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
  · -- `AllocaFresh`: `x` holds the fresh `aid`
    intro y t0 an0 md0 a0 aid0 hm hl
    simp only [List.mem_singleton, Prod.mk.injEq, instr_id.IId.injEq] at hm
    obtain ⟨⟨rfl, -⟩, -⟩ := hm
    rw [Equiv.Sim.RMLaw.lookup_add] at hl
    simp only [ite_true, Option.some.injEq, dvalue.DVALUE_Base.injEq,
      dvalue_base.DVALUE_Pointer.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    exact haid
  · -- `CodeKeep6`: only `x` is defined; old records stay; the top frame gains the new block
    refine Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
      (Equiv.Sim.InstrF3.CodeKeep.add hmeta (fun fr0 h0 b0 hb0 => ?_)
        (fun hna => absurd rfl (hna dt anns))))
    obtain ⟨fr, frs, x0, hf, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hLc
    have hf' : s.mem.frames = fr :: frs := hf
    rw [hf'] at h0; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h0
    subst h0
    exact ⟨_, by show m'.frames.head? = _; rw [hm']; rfl, List.mem_cons_of_mem _ hb0⟩
  · intro T O r va kv st hs1 hs2 _
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    have := Equiv.Sim.InstrF3.VRun_alloca1 r x dt anns md va (fun _ => kv ()) st σ' _ hne (by rw [hs1]; exact hr)
    rw [hs2] at this; exact this
  · intro call tm rest
    simp only [List.singleton_append]
    exact Equiv.Sim.InstrF3.blockStep_alloca1 cfg m call f fn lb tm ρ rest o s t a hb hmax q m' hLc
  · -- `CodeLeaf6`: the new local's leaf is the new stack block; old locals stay
    intro y u hy hey addr' aid' hu
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, Option.some.injEq] at hy
      subst hy
      cases hu
      refine .inr (.inr (.inl fun b0 base0 hb0 => ?_))
      simp only [Equiv.Bridge.MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hb0
      obtain ⟨rfl, -⟩ := hb0
      exact ⟨k, hk, .inl hks⟩
    · simp only [hxy, ite_false] at hy
      exact .inl ⟨y, u, addr', hy, hey, hu⟩
  · -- the tick: `allocaStep`'s one `chooseInt`
    show HasTicks.tick (HasTicks.bump s ChoiceKind.int) .int = _
    simp

end Block

end Equiv.Whole.AllocaSimF6
