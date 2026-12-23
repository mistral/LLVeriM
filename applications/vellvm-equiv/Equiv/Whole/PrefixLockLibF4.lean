import Equiv.Whole.GlueF4
import Equiv.Whole.GlueExamples
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# Layer 3, library case: `LibCallStep` is deterministic

The **lib** case. The path comparison of `prefixLock_stmt`'s layer 3 follows the
`Reach4` path and the lock's path step by step. At a library-call head (`malloc`/`free`/`llvm.mem*`
through `LibCallStep.intr`, `puts`/`putchar` through `LibCallStep.io`) both paths take a
`LibCallStep`, and this file shows they reach the same position: `LibCallStep.det`.

* `intr`: the call instruction runs to one state (`RunsTo.det`), and `logAfterLib` fixes the log
  (`EvalTo.det` for `malloc`'s size, the result local of the final state for its block).
* `io`: at the real runner `VRunner (mcfg_ctx F)`, which has `LibCallLaw`, the instruction's tree
  reaches the output event `IO_stdout bs` under `Tau`s, so the event, its continuation and the
  final state are those of either step (`TauTo_det`, `Vis`'s injectivity, `TauTo_ret_det`).
* `intr` against `io`: `libIntr?` is `some` in one and `none` in the other.

**The case** (`lib_case`, `lib_case_of_follow`): `lib_case_stmt` holds because a `LibCallStep`
reads only the frame, state and log, which `SimPos` makes equal, and keeps the callers. So the
lock takes the same step (`LibCallStep.transport`) to a `SimPos` position. The only thing the lock
state `Lk` must give is that it is kept by that step, or `Done`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockLibF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos RunsTo EvalTo ptrOf)
open Equiv.Whole.GlueF4 (LibCallStep logAfterLib libIntr? isMallocExp)
open Equiv.Whole.GlueExamples (TauTo_det TauTo_ret_det ret_ne_tau vis_ne_tau)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `Vis` is injective in its continuation, at one answer type. -/
private theorem vis_inj_k {E : Type → Type} {A X : Type} {e e' : E X} {k k' : X → itree E A}
    (h : (Vis e k : itree E A) = Vis e' k') : e = e' ∧ k = k' := by
  have h' := congrArg observe h
  simp only [observe_Vis] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- `logAfterLib` is a function of the step: two logs after the same library call are equal. -/
private theorem logAfterLib_det {F : FTab} {i : VInstrT} {s s' : FusedS} {log l1 l2 : N → Option LogE}
    (h1 : logAfterLib F i s s' log l1) (h2 : logAfterLib F i s s' log l2) : l1 = l2 := by
  unfold logAfterLib at h1 h2
  split at h1
  · rename_i x f t e a b c heq
    rw [heq] at h2
    simp only at h2
    by_cases hm : isMallocExp f = true
    · simp only [hm, ↓reduceIte] at h1 h2
      obtain ⟨v, vb, w, base, aid, hv, hvb, hw, hp, rfl⟩ := h1
      obtain ⟨v', vb', w', base', aid', hv', hvb', hw', hp', rfl⟩ := h2
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hv hv'
      rw [hvb] at hvb'; cases hvb'
      rw [hw] at hw'; cases hw'
      rw [hp] at hp'; cases hp'
      rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact h1.trans h2.symm
  · split at h2
    · rename_i hne _ _ _ _ _ _ _ _ _ heq
      exact (hne _ _ _ _ _ _ _ _ heq).elim
    · exact h1.trans h2.symm

/-- The output step of `LibCallStep.io` at the real runner: the instruction's tree from `s` reaches
`IO_stdout bs`, and after it the final state `s'`. -/
private theorem io_reach {F : FTab} {i : VInstrT} {va} {s s1 s' : FusedS} {dt : dtyp} {cc : cconv}
    {fv : dvalue} {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop Unit}
    {bs : List Vellvm.Semantics.VellvmIntegers.int8}
    (h : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
        ∀ k : Unit → CFGtop T,
        TauTo (r.run (ITree.bind (denote_instr i va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (k ()) s')) :
    ∃ k' : Unit → MCFGbot (FusedS × Unit),
      TauTo (VRun (mcfg_ctx F) (ITree.bind (denote_instr i va) Ret) s) (Vis (.inl1 (IO_stdout bs)) k') ∧
      TauTo (k' ()) (Ret (s', ())) := by
  obtain ⟨h1, k', h2, h3⟩ := h (VRunner (mcfg_ctx F) Unit) rfl (libCallLaw_VRunner _ _) Ret
  refine ⟨k', h1.trans h2, ?_⟩
  simpa only [VRunner, VRun_ret] using h3

/-- **`LibCallStep` is deterministic**: two library-call steps from one position reach the same
position. -/
private theorem LibCallStep.det {F : FTab} {x y y' : VPos} (h1 : LibCallStep F x y) (h2 : LibCallStep F x y') :
    y = y' := by
  cases h1 with
  | intr fr i c cs s s' log log' n hc hi hr hl =>
    cases h2 with
    | intr _ i2 c2 _ _ s2 _ log2 n2 hc2 hi2 hr2 hl2 =>
      rw [hc] at hc2; cases hc2
      cases (Equiv.Whole.RunHypF3Reach.RunsTo.det hr hr2).2
      cases logAfterLib_det hl hl2
      rfl
    | io _ i2 c2 _ _ _ _ _ _ _ _ _ _ _ _ hc2 _ hn2 =>
      rw [hc] at hc2; cases hc2
      rw [hi] at hn2; cases hn2
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hn hld hpc =>
    cases h2 with
    | intr _ i2 c2 _ _ _ _ _ _ hc2 hi2 =>
      rw [hc] at hc2; cases hc2
      rw [hn] at hi2; cases hi2
    | io _ i2 c2 _ _ s1' s'' _ dt' cc' fv' args' kV' ld' bs' hc2 hrun2 =>
      rw [hc] at hc2; cases hc2
      obtain ⟨k1, ha, hb⟩ := io_reach hrun
      obtain ⟨k2, ha', hb'⟩ := io_reach hrun2
      have e := TauTo_det ha ha' (vis_ne_tau _ _) (vis_ne_tau _ _)
      obtain ⟨he, hk⟩ := vis_inj_k e
      cases hk
      have := TauTo_ret_det hb hb'
      cases this
      rfl

/-! ## The lib case of the path (`lib_case_stmt`)

The lock's position `z` has the same frame, state and log as the real `x` (`SimPos`). A
`LibCallStep` reads only those and keeps the callers, so the step that `x` takes is one that `z`
can take too (`LibCallStep.transport`), and the two results are `SimPos` again. The lock state `Lk`
must be kept by that step **or** LLVM2Lean's run must already be UB (`Done`): a library call can be
ok on Vellvm and UB on LLVM2Lean (`walk_step4_lib'`'s excused alternative), and there a faithful
`Lk` cannot hold after the step. `lib_case_of_follow` (primary, asked only
at `Ok`/`SimPos`-related positions) and `lib_case` (closure form) both allow that exit. -/

open Equiv.Whole.UBFreePrefixLockProofF4 (SimPos lib_case_stmt)

/-- A `LibCallStep` keeps the callers. -/
private theorem LibCallStep.callers {F : FTab} {x x' : VPos} (h : LibCallStep F x x') :
    x'.callers = x.callers := by
  cases h <;> rfl

/-- **The lock takes the real library step**: a `LibCallStep` from `x` is also one from any `z`
with `x`'s frame, state and log, to `x'`'s frame, state and log over `z`'s callers. -/
private theorem LibCallStep.transport {F : FTab} {x x' z : VPos} (h : LibCallStep F x x')
    (ht : x.top = z.top) (hs : x.st = z.st) (hl : x.log = z.log) :
    LibCallStep F z ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at ht hs hl
  subst ht hs hl
  cases h with
  | intr fr i c cs s s' log log' n hc hi hr hla =>
    exact .intr fr i c zc s s' log log' n hc hi hr hla
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hn hld hpc =>
    exact .io fr i c zc s s1 s' log dt cc fv args kV ld bs hc hrun hn hld hpc

/-- The transported step's result simulates the real one. -/
private theorem simPos_transport {F : FTab} {x x' z : VPos} (h : LibCallStep F x x') (hs : SimPos F x z) :
    SimPos F x' ⟨x'.top, z.callers, x'.st, x'.log⟩ := by
  obtain ⟨-, -, -, hc⟩ := hs
  exact ⟨rfl, rfl, rfl, by rw [LibCallStep.callers h]; exact hc⟩

/-- **The lib case** (`lib_case_stmt`), primary form for layer 4: whenever the lock is at an `Lk`
position related to a real one that takes a library step, either LLVM2Lean's run is already UB
(`Done`, e.g. a library call that is ok on Vellvm and UB on LLVM2Lean, `walk_step4_lib'`'s excused
alternative) or the lock takes *some* library step to an `Lk` position. That step is the transported
one, by `LibCallStep.det`. -/
theorem lib_case_of_follow {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    {q : mcfg dtyp} (hLk : ∀ x x' z, Ok x → Lk z → SimPos F x z → LibCallStep F x x' →
      Equiv.Whole.GlueF4.LibHeadOK q x → Done ∨ ∃ z', LibCallStep F z z' ∧ Lk z') :
    lib_case_stmt q F Ok Lk Done := by
  intro x x' z hx hz hs ⟨h, hH⟩ _
  rcases hLk x x' z hx hz hs h hH with hd | ⟨z', hzz, hz'⟩
  · exact .inl hd
  have ht := LibCallStep.transport h hs.1 hs.2.1 hs.2.2.1
  cases LibCallStep.det hzz ht
  exact .inr ⟨_, hz', simPos_transport h hs⟩

/-- **The lib case**, for a lock state `Lk` that a library step keeps unless LLVM2Lean's run is
already UB (`Done`). The lock follows the real step. -/
theorem lib_case {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    {q : mcfg dtyp} (hLk : ∀ z z', Lk z → LibCallStep F z z' → Done ∨ Lk z') :
    lib_case_stmt q F Ok Lk Done := by
  intro x x' z _ hz hs ⟨h, _⟩ _
  have ht := LibCallStep.transport h hs.1 hs.2.1 hs.2.2.1
  rcases hLk z _ hz ht with hd | hz'
  · exact .inl hd
  exact .inr ⟨_, hz', simPos_transport h hs⟩

end Equiv.Whole.PrefixLockLibF4
