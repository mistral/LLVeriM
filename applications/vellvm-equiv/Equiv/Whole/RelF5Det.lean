import Equiv.Whole.RelF5Reads
import Equiv.Whole.GlueF4
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.RunHypF3Ctl
import Equiv.Corr.FragmentF5

/-!
# Layer 3: F5's pinned run machine `S5`, and its determinism

`RelF5Reads.oracleRun S Rq x0` is a witness for `∃ o` once the runs of `S` from `x0` make
prefix-comparable requests (`ReadsDet`). For `S := GlueF4.VStep4 q F` that is not provable:
`VStep4` drops the ghost `VStep.call` only at library heads (`NoLibHead`), and at a user call head
`VStep.call` is tied to the instruction only through its `TauTo` premise, so the callee, its
arguments and the call-time state are not pinned (`RunHypF3.lean`, "The call pin"). (The `VStep4`
of `Main` already guards its `LibCallStep` alternative with `LibHeadOK`, so the ghost library step
at a user head is excluded there, `VStep4.not_lib_of_noIO`; the unpinned `VStep.call` is what
remains.) F5 tracks the requests on a **pinned** machine, and `ReadsDet` becomes a lemma, so
`equiv_F5_stmt` gains no premise.

* `S5 q F x y`: a `VStep4` step whose `VStep` alternative is also pinned (`RunHypF3.CallPin`), and
  whose `LibCallStep` alternative is taken only at a library head (`¬ NoLibHead q x`: an intrinsic
  `libIntr?` or a `puts`/`putchar` that `q` declares, `libIO?`). The two alternatives have
  complementary guards. At a `LibCallStep` (whose code is `i :: c`), `¬ NoLibHead q x` is
  equivalent to `VStep4`'s `LibHeadOK q x`; `NoLibHead` is kept so the guards are syntactically
  complementary. `S5.vstep4` forgets the extra conjuncts; `S5.of_call`, `S5.of_noncall`,
  `S5.of_lib` and `S5.of_nil` build an `S5` step from the facts F4's step lemmas have.
* `S5_det`: `S5 q F` is deterministic **at every position**, when `q`'s definition names are
  distinct. Non-call instructions, terminators, `φ`s and returns by `RunsTo.det` (with
  `logAfter_det` for the log), calls by `CallPin.det` (`EvalTo.det`), intrinsic calls by
  `RunsTo.det` and `logAfterLib_det`, `puts`/`putchar` by `TauTo_det` towards the `IO_stdout`
  event.
* `readsDet_S5`: on an `InF5D` program, the runs of `S5` make prefix-comparable requests, for
  every request map `Rq` and start `x0` (`readsDet_of_det`), so `oracleFrom_S5`:
  `oracleRun (S5 q F) Rq x0` answers them from counter `0`.

See `RelF5DetExamples.lean`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos VStep RunsTo EvalTo CallPin isCall logAfter)
open Equiv.Whole.GlueF4 (VStep4 NoLibHead LibCallStep libIntr? libIO? logAfterLib)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF5

/-- **F5's run machine**: `VStep4`, with its `VStep` alternative pinned (`CallPin`) and its
`LibCallStep` alternative only at a library head (module docstring). -/
def S5 (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop :=
  ((VStep q F x y ∧ NoLibHead q x ∧ CallPin q F x y) ∨ (LibCallStep F x y ∧ ¬ NoLibHead q x)) ∧
    y.st.2.2 = x.st.2.2

variable {q : mcfg dtyp} {F : FTab} {x y y' : VPos}

/-- An `S5` step is a `VStep4` step. -/
theorem S5.vstep4 (h : S5 q F x y) : VStep4 q F x y := by
  refine ⟨h.1.imp (fun ⟨a, b, _⟩ => ⟨a, b⟩) (fun ⟨a, hn⟩ => ⟨a, ?_⟩), h.2⟩
  intro i c hc hi
  cases hio : Equiv.Whole.GlueF4.libIO? q i
  · exact absurd (fun i' c' hc' => by rw [hc] at hc'; cases hc'; exact ⟨hi, hio⟩) hn
  · rfl

/-- A pinned `VStep` from a non-library head that keeps the global environment is an `S5` step. -/
theorem S5.of_call (h : VStep q F x y) (hL : NoLibHead q x) (hP : CallPin q F x y)
    (hg : y.st.2.2 = x.st.2.2) : S5 q F x y := by
  exact ⟨.inl ⟨h, hL, hP⟩, hg⟩

/-- A `VStep` from a non-library, non-call head that keeps the global environment is an `S5`
step (the pin is vacuous). -/
theorem S5.of_noncall (h : VStep q F x y) (hL : NoLibHead q x)
    (hn : ∀ i c, x.top.code = i :: c → isCall i = false) (hg : y.st.2.2 = x.st.2.2) : S5 q F x y := by
  exact S5.of_call h hL (Equiv.Whole.RunHypF3.callPin_of_not_call hn) hg

/-- A `LibCallStep` from a library head that keeps the global environment is an `S5` step. -/
theorem S5.of_lib (h : LibCallStep F x y) (hL : ¬ NoLibHead q x) (hg : y.st.2.2 = x.st.2.2) :
    S5 q F x y := by
  exact ⟨.inr ⟨h, hL⟩, hg⟩

/-- A `VStep4` step from the end of a block's code (a jump or a return) is an `S5` step. -/
theorem S5.of_nil (hn : x.top.code = []) (h : VStep4 q F x y) : S5 q F x y := by
  obtain ⟨hA, hg⟩ := h
  rcases hA with ⟨hv, hL⟩ | ⟨hl, -⟩
  · exact S5.of_noncall hv hL (fun i c hc => by rw [hn] at hc; cases hc) hg
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc => exact absurd (hn.symm.trans hc) (by simp)
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc => exact absurd (hn.symm.trans hc) (by simp)

/-- `AllocaCount` is functional: an `alloca`'s annotations and state fix its element count. Used by
`vstep_pin_det`'s instruction case. -/
theorem allocaCount_det {anns : List (annotation dtyp)} {s : FusedS} {n1 n2 : N}
    (h1 : Equiv.Whole.RunHypF3.AllocaCount F anns s n1)
    (h2 : Equiv.Whole.RunHypF3.AllocaCount F anns s n2) : n1 = n2 := by
  unfold Equiv.Whole.RunHypF3.AllocaCount at h1 h2
  rcases hf : Vellvm.Utils.ListUtil.find_option ann_num_elements anns with _ | ⟨t, e⟩ <;>
    rw [hf] at h1 h2
  · exact h1.trans h2.symm
  · obtain ⟨v1, vb1, e1, d1, rfl⟩ := h1
    obtain ⟨v2, vb2, e2, d2, rfl⟩ := h2
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det e1 e2
    rw [d1] at d2; cases d2; rfl

/-- **The log after a non-call instruction is a function of the states**. -/
theorem logAfter_det {i : VInstrT} {s s' : FusedS} {log l1 l2 : N → Option LogE}
    (h1 : logAfter F i s s' log l1) (h2 : logAfter F i s s' log l2) : l1 = l2 := by
  unfold logAfter at h1 h2
  split at h1 <;> rename_i heq <;> simp only [heq] at h2
  · obtain ⟨n1, v1, b1, a1, c1, lk1, p1, rfl⟩ := h1
    obtain ⟨n2, v2, b2, a2, c2, lk2, p2, rfl⟩ := h2
    cases allocaCount_det c1 c2
    rw [lk1] at lk2; cases lk2
    rw [p1] at p2; cases p2; rfl
  · exact h1.trans h2.symm

/-- **The log after a library intrinsic call is a function of the states**. -/
theorem logAfterLib_det {i : VInstrT} {s s' : FusedS} {log l1 l2 : N → Option LogE}
    (h1 : logAfterLib F i s s' log l1) (h2 : logAfterLib F i s s' log l2) : l1 = l2 := by
  unfold logAfterLib at h1 h2
  split at h1 <;> rename_i heq <;> simp only [heq] at h2
  · split at h1 <;> rename_i hm
    · simp only [hm, ↓reduceIte] at h2
      obtain ⟨v1, vb1, w1, b1, a1, e1, d1, lk1, p1, rfl⟩ := h1
      obtain ⟨v2, vb2, w2, b2, a2, e2, d2, lk2, p2, rfl⟩ := h2
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det e1 e2
      rw [d1] at d2; cases d2
      rw [lk1] at lk2; cases lk2
      rw [p1] at p2; cases p2; rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h2; exact h1.trans h2.symm
  · exact h1.trans h2.symm

/-- **A pinned `VStep` is deterministic** when the definitions' names are distinct. -/
theorem vstep_pin_det (hnd : (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (v1 : VStep q F x y) (hP1 : CallPin q F x y) (v2 : VStep q F x y') (hP2 : CallPin q F x y') :
    y = y' := by
  cases v1 with
  | instr fr i c cs s s1 log l1 hc hi hr hl =>
    obtain ⟨s2, l2, rfl, hr2, hl2⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hi v2
    cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr2).2
    cases logAfter_det hl hl2; rfl
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi =>
    exact Equiv.Whole.RunHypF3.CallPin.det hnd hc hi hP1 hP2
      (fun e1 e2 => Equiv.Whole.RunHypF3Reach.EvalTo.det e1 e2)
  | jump fr cs s s1 s2 log tgt b hc ht hb hp =>
    cases v2 with
    | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | jump _ _ _ s1' s2' _ tgt' b' _ ht' hb' hp' =>
      obtain ⟨e1, e2⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht'
      cases e1; cases e2
      rw [hb] at hb'; cases hb'
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hp hp').2; rfl
    | ret _ _ _ _ _ _ _ _ _ _ ht' =>
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht').1
  | ret fr c cs s s2 s3 log v fm hc ht hs hk =>
    cases v2 with
    | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | jump _ _ _ _ _ _ _ _ _ ht' =>
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht').1
    | ret _ _ _ _ s2' s3' _ v' fm' _ ht' hs' hk' =>
      obtain ⟨e1, e2⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det ht ht'
      cases e1; cases e2
      rw [hs] at hs'; cases hs'
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hk hk').2; rfl

/-- **A `LibCallStep` is deterministic**: intrinsics by `RunsTo.det`, `puts`/`putchar` through
`VRunner` towards the `IO_stdout` event. -/
theorem libCallStep_det (l1 : LibCallStep F x y) (l2 : LibCallStep F x y') : y = y' := by
  cases l1 with
  | intr fr i c cs s s1 log lg1 n hc hn hr hl =>
    cases l2 with
    | intr _ i' c' _ _ s2 _ lg2 n' hc' hn' hr' hl' =>
      rw [hc] at hc'; cases hc'
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr').2
      cases logAfterLib_det hl hl'; rfl
    | io _ i' c' _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
      rw [hc] at hc'; cases hc'; rw [hn] at hn'; cases hn'
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc H hn hl hld =>
    cases l2 with
    | intr _ i' c' _ _ _ _ _ _ hc' hn' =>
      rw [hc] at hc'; cases hc'; rw [hn] at hn'; cases hn'
    | io _ i' c' _ _ s1' s'' _ dt' cc' fv' args' kV' ld' bs' hc' H' =>
      rw [hc] at hc'; cases hc'
      let r := VRunner (mcfg_ctx F) Unit
      have hL := libCallLaw_VRunner (mcfg_ctx F) Unit
      obtain ⟨a1, k1, b1, c1⟩ := H r rfl hL (fun _ => Ret ())
      obtain ⟨a2, k2, b2, c2⟩ := H' r rfl hL (fun _ => Ret ())
      have e := Equiv.Whole.GlueExamples.TauTo_det (a1.trans b1) (a2.trans b2)
        (Equiv.Whole.GlueExamples.vis_ne_tau _ _) (Equiv.Whole.GlueExamples.vis_ne_tau _ _)
      have e' := congrArg observe e
      simp only [observe_Vis] at e'
      injection e' with _ _ hk
      subst hk
      have hr1 : r.run ((fun _ : Unit => (Ret () : CFGtop Unit)) ()) s' = Ret (s', ()) := VRun_ret _ _ _
      have hr2 : r.run ((fun _ : Unit => (Ret () : CFGtop Unit)) ()) s'' = Ret (s'', ()) := VRun_ret _ _ _
      rw [hr1] at c1; rw [hr2] at c2
      cases Equiv.Whole.GlueExamples.TauTo_ret_det c1 c2; rfl

/-- **`S5` is deterministic** at every position, when the definitions' names are distinct. -/
theorem S5_det (hnd : (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (h1 : S5 q F x y) (h2 : S5 q F x y') : y = y' := by
  obtain ⟨hA1, _⟩ := h1
  obtain ⟨hA2, _⟩ := h2
  rcases hA1 with ⟨v1, hL1, hP1⟩ | ⟨l1, hN1⟩ <;> rcases hA2 with ⟨v2, hL2, hP2⟩ | ⟨l2, hN2⟩
  · exact vstep_pin_det hnd v1 hP1 v2 hP2
  · exact absurd hL1 hN2
  · exact absurd hL2 hN1
  · exact libCallStep_det l1 l2

/-- The definitions of an `InF5D` program have distinct names (`f5frD?`'s `Nodup` clause). -/
theorem nodup_of_inF5D (hq : Equiv.Corr.InF5D q) :
    (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup := by
  have h := hq
  unfold Equiv.Corr.InF5D Equiv.Corr.f5frD? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1.1.2
  exact (List.nodup_append.1 (List.nodup_append.1 hn).1).2.1

/-- **`ReadsDet` for F5's machine is a lemma**: on an `InF5D` program, the runs of `S5` from any
`x0` make prefix-comparable requests, whatever the request map `Rq`. -/
theorem readsDet_S5 (hq : Equiv.Corr.InF5D q) (Rq : VPos → List Equiv.Ops.FOracle.Req) (x0 : VPos) :
    ReadsDet (S5 q F) Rq x0 := by
  exact readsDet_of_det (fun _ _ _ _ h1 h2 => S5_det (nodup_of_inF5D hq) h1 h2)

/-- **The witness answers F5's runs**: on an `InF5D` program, `oracleRun (S5 q F) Rq x0` answers
the requests of every `S5` run from `x0` from counter `0`. -/
theorem oracleFrom_S5 (hq : Equiv.Corr.InF5D q) (Rq : VPos → List Equiv.Ops.FOracle.Req) (x0 : VPos) :
    OracleFrom (S5 q F) Rq (oracleRun (S5 q F) Rq x0) x0 0 := by
  exact oracleFrom_oracleRun (readsDet_S5 hq Rq x0)

end Equiv.Whole.RelF5
