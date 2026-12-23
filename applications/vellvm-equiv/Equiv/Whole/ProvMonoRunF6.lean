import Equiv.Whole.ProvMonoF6
import Equiv.Whole.PrefixLockLibBodyTail
import Equiv.Whole.ProvGe2F6

/-!
# A returning `VRun` does not decrease the provenance counter

This is the runner lift of `ProvMonoF6`'s handler lemmas, for
`provGe2_reach6` (`ProvGe2F6.RunProvMono`).

* `provKeepO e`: the fused handler `interp_vellvm_h e` of **every** `MCFGEtop` event keeps or raises
  Vellvm's provenance counter on an output run that returns. Memory events and intrinsics go through
  `memM_interp` to `ProvMonoF6.provMono_handle_memoryM`/`provMono_handle_intrinsicM`
  (`memM_interp_eq_runMemE`, `eou_outTo_ret`); every other event acts on the locals, the stack, the
  globals or nothing, and keeps the memory state.
* `prov_le_interp_state`: hence an output run of `interp_state interp_vellvm_h u` that returns keeps or
  raises the counter, for **any** `MCFGtop` tree `u` (finite or not, with or without calls):
  strong induction on the run's node count (`OutToN`), since each handled event is followed by a
  `Tau`.
* **`prov_le_of_vrun_outTo`**: a `VRun ctx t` output run that returns, for any call handler `ctx`
  (`VRun ctx t s = interp_state interp_vellvm_h (interp_intrinsics (interp_mrec ctx t)) s`).
  `prov_le_of_runsTo` is its `RunsTo` form, and **`runProvMono`** discharges the named
  premise `ProvGe2F6.RunProvMono F` (this file imports `ProvGe2F6`, so the close
  `provGe2_reach6 p F := provGe2_of_run p F (runProvMono F)` is at the end of this file).
-/

namespace Equiv.Whole.ProvMonoF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel
open Equiv.Ops
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.VInstr (VRun)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.PrefixLockLibBodyTail (OutToN OutToN.of_OutTo OutToN.bind_ret_inv OutToN.tau_ret_inv
  OutTo.bind_ret_inv OutTo.ret_ret)

set_option autoImplicit false

/-! ## Output runs of `EOU` trees and of the state lifts -/

/-- An `EOU` computation as a tree reaches a `Ret`, on an output run, only from `raise_ret`: the
failure, OOM and UB trees are a single non-output event. -/
theorem eou_outTo_ret {X : Type} {r : Vellvm.Semantics.EOU.EOU X} {w : Equiv.Out} {a : X}
    (h : OutTo (EOU_to_itree r : itree MCFGEbot X) w (Ret a)) : r = .raise_ret a := by
  cases r with
  | raise_ret x => exact congrArg _ (OutTo.ret_ret h)
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, bind_vis] at h
    exfalso
    generalize ht : (Vis _ _ : itree MCFGEbot X) = t at h
    cases h with
    | refl => exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ ht.symm
    | tau => exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ _ ht
    | out =>
      have := congrArg ITree.observe ht
      simp at this
      exact (cast this.1.symm ()).elim

/-- A returning output run of `memM_interp c` is a returning run of `runMemE c`. -/
theorem runMemE_of_outTo {X : Type} {c : memM X} {σ σ' : Equiv.Bridge.VState} {x : X} {w : Equiv.Out}
    (h : OutTo (Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) c σ) w (Ret (σ', x))) :
    runMemE c σ = .raise_ret (σ', x) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE] at h
  exact eou_outTo_ret h

/-- `on_mem f` runs `f` on the memory state. -/
theorem on_mem_outTo {T : Type} {f : stateT Equiv.Bridge.VState (itree MCFGEbot) T} {s s' : FusedS} {y : T}
    {w : Equiv.Out} (h : OutTo (on_mem f s) w (Ret (s', y))) : ∃ w1, OutTo (f s.1) w1 (Ret (s'.1, y)) := by
  obtain ⟨m, rest⟩ := s
  simp only [on_mem, ITree.bind_eq, ITree.pure_eq] at h
  obtain ⟨⟨m', r⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  cases OutTo.ret_ret h2
  exact ⟨w1, h1⟩

/-- `on_ls f` keeps the memory state. -/
theorem on_ls_outTo {T : Type} {f : stateT (Vellvm.Semantics.Handlers.Stack.stack_frame × Vellvm.Semantics.Handlers.Stack.stack) (itree MCFGEbot) T} {s s' : FusedS}
    {y : T} {w : Equiv.Out} (h : OutTo (on_ls f s) w (Ret (s', y))) : s'.1 = s.1 := by
  obtain ⟨m, ls, g⟩ := s
  simp only [on_ls, ITree.bind_eq, ITree.pure_eq] at h
  obtain ⟨⟨ls', r⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  cases OutTo.ret_ret h2
  rfl

/-- `on_genv f` keeps the memory state. -/
theorem on_genv_outTo {T : Type} {f : stateT Vellvm.Semantics.Handlers.Global.global_env (itree MCFGEbot) T} {s s' : FusedS}
    {y : T} {w : Equiv.Out} (h : OutTo (on_genv f s) w (Ret (s', y))) : s'.1 = s.1 := by
  obtain ⟨m, ls, g⟩ := s
  simp only [on_genv, ITree.bind_eq, ITree.pure_eq] at h
  obtain ⟨⟨g', r⟩, w1, w2, h1, h2⟩ := OutTo.bind_ret_inv h
  cases OutTo.ret_ret h2
  rfl

/-- A handler that returns its state unchanged after a tree keeps it. -/
theorem keep_bind_pure_outTo {Y : Type} {t : itree MCFGEbot Y} {s s' : FusedS} {y : Y}
    {w : Equiv.Out} (h : OutTo (ITree.bind t (fun x => Ret (s, x))) w (Ret (s', y))) : s' = s := by
  obtain ⟨x, _, _, _, h2⟩ := OutTo.bind_ret_inv h
  exact (congrArg Prod.fst (OutTo.ret_ret h2)).symm

/-! ## Every event's handler -/

/-- The fused handler of `e` keeps or raises the provenance counter on every output run that
returns. -/
def ProvKeepO {Y : Type} (e : MCFGEtop Y) : Prop :=
  ∀ (s s' : FusedS) (y : Y) (w : Equiv.Out), OutTo (interp_vellvm_h e s) w (Ret (s', y)) →
    s.1.state_provenance.toNat ≤ s'.1.state_provenance.toNat

section Handlers
set_option linter.unusedSimpArgs false

/-- **Every event of `MCFGEtop` keeps or raises the counter**: memory events and intrinsics by
`provMono_handle_memoryM`/`provMono_handle_intrinsicM`, the others keep the memory state. -/
theorem provKeepO {Y : Type} (e : MCFGEtop Y) : ProvKeepO e := by
  intro s s' y w hr
  rcases e with e | e | e | (e | e) | e | e
  · simp only [interp_vellvm_h, case_, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr
    exact (keep_bind_pure_outTo hr) ▸ Nat.le_refl _
  · simp only [interp_vellvm_h, case_, fused_intrinsic,
      Vellvm.Semantics.Handlers.Memory.handle_intrinsic] at hr
    obtain ⟨w1, h1⟩ := on_mem_outTo hr
    exact provMono_handle_intrinsicM e _ _ _ (runMemE_of_outTo h1)
  · simp only [interp_vellvm_h, case_, fused_global] at hr
    exact (on_genv_outTo hr) ▸ Nat.le_refl _
  · simp only [interp_vellvm_h, case_, fused_local] at hr
    exact (on_ls_outTo hr) ▸ Nat.le_refl _
  · simp only [interp_vellvm_h, case_, fused_stack] at hr
    exact (on_ls_outTo hr) ▸ Nat.le_refl _
  · simp only [interp_vellvm_h, case_, fused_memory,
      Vellvm.Semantics.Handlers.Memory.handle_memory] at hr
    obtain ⟨w1, h1⟩ := on_mem_outTo hr
    exact provMono_handle_memoryM e _ _ _ (runMemE_of_outTo h1)
  · rcases e with e | e | e | e | e | e <;>
    simp only [interp_vellvm_h, case_, fused_draw, fused_trigger, ITree.bind_eq, ITree.pure_eq] at hr <;>
    exact (keep_bind_pure_outTo hr) ▸ Nat.le_refl _

end Handlers

/-! ## The interpreter -/

/-- **A returning output run of `interp_state interp_vellvm_h u` keeps or raises the counter**, for
any `MCFGtop` tree `u`: strong induction on the run's node count. A handled event is followed by a
`Tau`, so the rest of the run is shorter. -/
theorem prov_le_interp_state {X : Type} (n : Nat) :
    ∀ (u : MCFGtop X) (s s1 : FusedS) (v : X) (w : Equiv.Out),
      OutToN n (interp_state interp_vellvm_h u s) w (Ret (s1, v)) →
        s.1.state_provenance.toNat ≤ s1.1.state_provenance.toNat := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro u s s1 v w hn
  rcases ITree.itree_cases u with ⟨r, rfl⟩ | ⟨t, rfl⟩ | ⟨Y, e, k, rfl⟩
  · rw [interp_state_ret] at hn
    cases OutTo.ret_ret hn.toOutTo
    exact Nat.le_refl _
  · rw [interp_state_tau] at hn
    obtain ⟨m, rfl, hm⟩ := OutToN.tau_ret_inv hn
    exact ih m (by omega) t s s1 v w hm
  · rw [interp_state_vis] at hn
    obtain ⟨⟨s2, y⟩, n1, n2, w1, w2, h1, h2, hle⟩ := OutToN.bind_ret_inv hn
    obtain ⟨m, rfl, hm⟩ := OutToN.tau_ret_inv h2
    exact Nat.le_trans (provKeepO e s s2 y w1 h1.toOutTo) (ih m (by omega) (k y) s2 s1 v w2 hm)

/-- **A `VRun` output run that returns keeps or raises Vellvm's provenance counter**, for every
call handler `ctx`. -/
theorem prov_le_of_vrun_outTo_ctx (ctx : CallE ~> CFGtop) {X : Type} {t : CFGtop X} {s s' : FusedS}
    {x : X} {w : Equiv.Out} (h : OutTo (VRun ctx t s) w (Ret (s', x))) :
    s.1.state_provenance.toNat ≤ s'.1.state_provenance.toNat := by
  obtain ⟨n, hn⟩ := OutToN.of_OutTo h
  exact prov_le_interp_state n _ s s' x w hn

/-- **`ProvGe2F6.RunProvMono`'s body**: a `VRun (mcfg_ctx F)` output run that returns keeps or raises
the counter. -/
theorem prov_le_of_vrun_outTo {X : Type} (F : Equiv.Whole.RunHypF3.FTab) {t : CFGtop X}
    {s s' : FusedS} {x : X} {w : Equiv.Out}
    (h : OutTo (VRun (mcfg_ctx F) t s) w (Ret (s', x))) :
    s.1.state_provenance.toNat ≤ s'.1.state_provenance.toNat :=
  prov_le_of_vrun_outTo_ctx _ h

/-- A `RunsTo` run keeps or raises the counter. -/
theorem prov_le_of_runsTo {X : Type} {F : Equiv.Whole.RunHypF3.FTab} {t : CFGtop X} {s s' : FusedS}
    {x : X} (h : Equiv.Whole.RunHypF3.RunsTo F t s x s') :
    s.1.state_provenance.toNat ≤ s'.1.state_provenance.toNat :=
  prov_le_of_vrun_outTo F (OutTo.of_TauTo (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h))

/-- **The runner lift**: the named premise of `ProvGe2F6.provGe2_of_run` holds for every
function table. -/
theorem runProvMono (F : Equiv.Whole.RunHypF3.FTab) : Equiv.Whole.ProvGe2F6.RunProvMono F :=
  fun _ _ _ _ _ h => prov_le_of_vrun_outTo F h

end Equiv.Whole.ProvMonoF6

namespace Equiv.Whole.ProvGe2F6

/-- **`ProvGe2`, discharged**: `provGe2_of_run` at the runner lift
`runProvMono`. No premise; in particular no `InF6 p` (`ArgvSealedPremsF6`'s announced shape
`∀ p F, InF6 p → ProvGe2 p F` is a consequence). -/
theorem provGe2_reach6 (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) :
    Equiv.Whole.ProvGe2Defs.ProvGe2 p F :=
  provGe2_of_run p F (Equiv.Whole.ProvMonoF6.runProvMono F)

end Equiv.Whole.ProvGe2F6
