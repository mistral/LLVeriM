import Equiv.Whole.GlueF3
import Equiv.Whole.F1fr

/-!
# The run hypotheses of `equiv_F3fr`, over Vellvm's run with `freeze`

`equiv_F3fr` is E2 under `RunHypF3fr p`: `GlueF3.RunHypF3`'s four clauses (`AccessInRange`,
`InboundsInObject`, `AlignedRun`, `MemBound`, with the same `Bad…` predicates) over the positions
of **F3fr's run machine** `VStepFr`, which is `RunHypF3.VStep` with every step over runners that are
`F1fr.Good` (call handler `mcfg_ctx F` **and** `freeze`'s draw law, `InstrFr.DrawLaw`) instead of
runners whose call handler is `mcfg_ctx F`.

**Why F3's machine cannot be used.** `VStep.instr` asks `RunsTo F (denote_instr i va) s () s'`, for
**every** runner with call handler `mcfg_ctx F`. A `freeze` of poison makes a `Draw` event
(`denote_instr`'s `OP_Freeze`), which such a runner may answer with any value, so no `s'` is reached
by all of them: Vellvm's run machine stops before the `freeze`. On `uninit_load.ll` (a `load` of an
uninitialised `alloca`, then `freeze`) every position after the `freeze` is unreachable under
`Reach`, so `RunHypF3` would say nothing about the rest of the program, and the lock, which walks
the block across the `freeze`, could not use it there. Under `Good` runners the draw is answered as
Vellvm's handler does (`default_dvalue_of_dtyp`), so `VStepFr` steps over the `freeze`
(`RunHypF3frExamples.uninit_reachFr_after`, `uninit_not_reach_after`).

**On freeze-free programs nothing changes**: every `VStep` is a `VStepFr` (`vstep_fr`, a `Good`
runner has call handler `mcfg_ctx F`), so `RunHypF3fr p → RunHypF3 p` always (`runHypF3_of_fr`),
and a program whose run machine never meets a `freeze` has the same positions under both
(`RunHypF3frExamples`, the rule-6 pair).

`ExcusedVGFr` is `RunHypF3.ExcusedVG` with `SegAtFr` (the segment runs to the position under `Good`
runners), StepF3fr's alternative 5.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Equiv.Whole.GlueF1 (SegV)
open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller VPos LogE RunsTo isCall logAfter entryFrm
  VStep VSteps VMainEntry EntryPin ArgsPin Reach Bad BadAccess BadInbounds BadAlign BadBound SegAt
  ExcusedVG)

namespace Equiv.Whole.RunHypF3fr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `t` from `s` returns `x` in `s'`, for every `F1fr.Good` runner of `F`. -/
def RunsToFr {X : Type} (F : FTab) (t : CFGtop X) (s : FusedS) (x : X) (s' : FusedS) : Prop :=
  ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
    ∀ k : X → CFGtop T, TauTo (r.run (ITree.bind t k) s) (r.run (k x) s')

theorem runsTo_fr {X : Type} {F : FTab} {t : CFGtop X} {s : FusedS} {x : X} {s' : FusedS}
    (h : RunsTo F t s x s') : RunsToFr F t s x s' :=
  fun r hr k => h r hr.1 k

/-- **One step of F3fr's run machine**: `RunHypF3.VStep` over `F1fr.Good` runners. -/
inductive VStepFr (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  /-- A non-call instruction (a `freeze` included). -/
  | instr (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s' : FusedS)
      (log log' : N → Option LogE) :
      fr.code = i :: c → isCall i = false → RunsToFr F (denote_instr i fr.va) s () s' →
      logAfter F i s s' log log' →
      VStepFr q F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log'⟩
  /-- A call of a defined function: its entry block. -/
  | call (fr : VFrm) (i : VInstrT) (c : code dtyp) (cs : List VCaller) (s s1 : FusedS)
      (log : N → Option LogE) (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) :
      fr.code = i :: c → isCall i = true →
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : Unit → CFGtop T, TauTo (r.run (ITree.bind (denote_instr i fr.va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)) →
      lookup_defn fv F = some (denote_function dfg) →
      dfg ∈ q.m_definitions → Maps.lookup (dc_name (df_prototype dfg)) s.2.2 = some fv →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      VStepFr q F ⟨fr, cs, s, log⟩
        ⟨entryFrm dfg b0 (some (callVa s1)), ⟨{ fr with code := c }, kV, s1⟩ :: cs,
          callSt s1 dfg args, log⟩
  /-- A jump to `tgt`, then `tgt`'s `φ`s. -/
  | jump (fr : VFrm) (cs : List VCaller) (s s' s'' : FusedS) (log : N → Option LogE)
      (tgt : block_id) (b : block dtyp) :
      fr.code = [] → RunsToFr F (denote_terminator fr.term) s (.inl tgt) s' →
      RM.find tgt fr.bmap = some b → RunsToFr F (denote_phis fr.cur b.blk_phis) s' () s'' →
      VStepFr q F ⟨fr, cs, s, log⟩ ⟨⟨fr.bmap, fr.va, tgt, b.blk_code, b.blk_term⟩, cs, s'', log⟩
  /-- A return to a caller, and the rest of its `call` instruction. -/
  | ret (fr : VFrm) (c : VCaller) (cs : List VCaller) (s s2 s3 : FusedS) (log : N → Option LogE)
      (v : dvalue) (fm : Frame) :
      fr.code = [] → RunsToFr F (denote_terminator fr.term) s (.inr v) s2 →
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm →
      RunsToFr F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 →
      VStepFr q F ⟨fr, c :: cs, s, log⟩ ⟨c.frm, cs, s3, log⟩

/-- Reflexive-transitive closure of `VStepFr q F`. -/
inductive VStepsFr (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VStepsFr q F x x
  | step {x y z : VPos} : VStepFr q F x y → VStepsFr q F y z → VStepsFr q F x z

/-- **F3fr's pinned machine**: `VStepFr` with `RunHypF3.CallPin`. -/
def VStepFrN (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop := VStepFr q F x y ∧ Equiv.Whole.RunHypF3.CallPin q F x y

inductive VStepsFrN (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VStepsFrN q F x x
  | step {x y z : VPos} : VStepFrN q F x y → VStepsFrN q F y z → VStepsFrN q F x z

/-- **Forget the pin.** -/
theorem VStepsFrN.vstepsFr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStepsFrN q F x y) : VStepsFr q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h.1 ih

/-- A step from an empty code is pinned. -/
theorem VStepFr.vstepN_of_nil {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStepFr q F x y)
    (hn : x.top.code = []) : VStepFrN q F x y :=
  ⟨h, Equiv.Whole.RunHypF3.callPin_of_not_call fun i c hc => by rw [hn] at hc; cases hc⟩

/-- A non-call head step is pinned, F3fr. -/
theorem VStepFr.pin {q : mcfg dtyp} {F : FTab} {x y : VPos} {i : Equiv.Whole.RunHypF3.VInstrT}
    {c : code dtyp} (h : VStepFr q F x y) (hc : x.top.code = i :: c)
    (hi : Equiv.Whole.RunHypF3.isCall i = false) : VStepFrN q F x y :=
  ⟨h, Equiv.Whole.RunHypF3.callPin_of_not_call fun i' c' hc' => by
    rw [hc] at hc'; cases hc'; exact hi⟩

theorem VStepFrN.one {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStepFrN q F x y) : VStepsFrN q F x y :=
  .step h (.refl _)

/-- A position of **`p`'s** run under F3fr's machine (`RunHypF3.Reach` with `VStepsFr`). -/
def ReachFr (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧ VStepsFrN (Equiv.Corr.lower p) F x0 x ∧
    EntryPin (Equiv.Corr.lower p) s0 ∧ ArgsPin a

/-! ## The clauses -/

def AccessInRange (p : Equiv.Fragment.Prog) : Prop := ∀ F x, ReachFr p F x → ¬ BadAccess F x
def InboundsInObject (p : Equiv.Fragment.Prog) : Prop := ∀ F x, ReachFr p F x → ¬ BadInbounds F x
def AlignedRun (p : Equiv.Fragment.Prog) : Prop := ∀ F x, ReachFr p F x → ¬ BadAlign F x
def MemBound (p : Equiv.Fragment.Prog) : Prop := ∀ F x, ReachFr p F x → ¬ BadBound F x

/-- **The run hypotheses of `equiv_F3fr`**: `GlueF3.RunHypF3`'s clauses over `ReachFr`. -/
def RunHypF3fr (p : Equiv.Fragment.Prog) : Prop :=
  AccessInRange p ∧ InboundsInObject p ∧ AlignedRun p ∧ MemBound p

/-! ## Excused segments -/

/-- The segment `cv` runs to the head of position `x`, under `Good` runners. -/
def SegAtFr (F : FTab) (cv : SegV) (x : VPos) : Prop :=
  cv.bmap = x.top.bmap ∧ cv.va = x.top.va ∧
  ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
    ∀ k : block_id ⊕ dvalue → CFGtop T,
    TauTo (r.run (ITree.bind cv.seg k) cv.st)
      (r.run (ITree.bind (ITree.bind (denote_code x.top.code x.top.va)
        (fun _ => denote_terminator x.top.term)) k) x.st)

/-- **An excused segment, F3fr** (StepF3fr's alternative 5): `ExcusedVG` with `SegAtFr`. -/
def ExcusedVGFr (S : VPos → VPos → Prop) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, S x y ∧ SegAtFr F cv y ∧ Bad F y

theorem segAt_fr {F : FTab} {cv : SegV} {x : VPos} (h : SegAt F cv x) : SegAtFr F cv x :=
  ⟨h.1, h.2.1, fun r hr k => h.2.2 r hr.1 k⟩

theorem excusedVG_fr {S : VPos → VPos → Prop} {F : FTab} {x : VPos} {cv : SegV}
    (h : ExcusedVG S F x cv) : ExcusedVGFr S F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, hxy, segAt_fr hs, hb⟩

/-! ## F3's machine is contained in F3fr's -/

theorem vstep_fr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y) : VStepFr q F x y := by
  cases h with
  | instr fr i c cs s s' log log' hc hi hr hl => exact .instr fr i c cs s s' log log' hc hi (runsTo_fr hr) hl
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi hr hl hm hn hb =>
      exact .call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hi (fun r hg k => hr r hg.1 k) hl hm hn hb
  | jump fr cs s s' s'' log tgt b hc ht hb hp =>
      exact .jump fr cs s s' s'' log tgt b hc (runsTo_fr ht) hb (runsTo_fr hp)
  | ret fr c cs s s2 s3 log v fm hc ht hf hk =>
      exact .ret fr c cs s s2 s3 log v fm hc (runsTo_fr ht) hf (runsTo_fr hk)

theorem vsteps_fr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps q F x y) : VStepsFr q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (vstep_fr h) ih

theorem vstepsN_fr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : Equiv.Whole.RunHypF3.VStepsN q F x y) :
    VStepsFrN q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step ⟨vstep_fr h.1, h.2⟩ ih

theorem reach_fr {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach p F x) : ReachFr p F x :=
  let ⟨fv, a, s0, x0, ht, he, hs, hpin, hargs⟩ := h; ⟨fv, a, s0, x0, ht, he, vstepsN_fr hs, hpin, hargs⟩

/-- **`RunHypF3fr` is at least `RunHypF3`**: F3fr's machine reaches every position F3's does. -/
theorem runHypF3_of_fr {p : Equiv.Fragment.Prog} (h : RunHypF3fr p) : GlueF3.RunHypF3 p :=
  ⟨fun F x hx => h.1 F x (reach_fr hx), fun F x hx => h.2.1 F x (reach_fr hx),
    fun F x hx => h.2.2.1 F x (reach_fr hx), fun F x hx => h.2.2.2 F x (reach_fr hx)⟩

/-- **On a program whose F3fr positions are F3 positions, the two coincide** (rule 6's reduction:
a freeze-free run never needs the draw law). -/
theorem runHypF3fr_of_reach {p : Equiv.Fragment.Prog}
    (hR : ∀ F x, ReachFr p F x → Reach p F x) (h : GlueF3.RunHypF3 p) : RunHypF3fr p :=
  ⟨fun F x hx => h.1 F x (hR F x hx), fun F x hx => h.2.1 F x (hR F x hx),
    fun F x hx => h.2.2.1 F x (hR F x hx), fun F x hx => h.2.2.2 F x (hR F x hx)⟩

/-! ## Closure and refutation -/

theorem VStepsFr.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VStepsFr q F x y)
    (h2 : VStepsFr q F y z) : VStepsFr q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem VStepsFrN.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VStepsFrN q F x y)
    (h2 : VStepsFrN q F y z) : VStepsFrN q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem ReachFr.steps {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : ReachFr p F x)
    (hxy : VStepsFrN (Equiv.Corr.lower p) F x y) : ReachFr p F y :=
  let ⟨fv, a, s0, x0, ht, he, hs, hpin, hargs⟩ := h; ⟨fv, a, s0, x0, ht, he, hs.trans hxy, hpin, hargs⟩

/-- **No position of `p`'s F3fr run is `Bad` under `RunHypF3fr p`.** -/
theorem runHypFr_not_bad {p : Equiv.Fragment.Prog} (h : RunHypF3fr p) {F : FTab} {x : VPos}
    (hx : ReachFr p F x) : ¬ Bad F x := by
  rintro (hb | hb | hb | hb)
  · exact h.1 F x hx hb
  · exact h.2.1 F x hx hb
  · exact h.2.2.1 F x hx hb
  · exact h.2.2.2 F x hx hb

/-- **Alternative 5 of StepF3fr is refuted along `p`'s run.** -/
theorem runHypFr_not_excused {p : Equiv.Fragment.Prog} (h : RunHypF3fr p) {F : FTab} {x : VPos}
    {cv : SegV} (hx : ReachFr p F x) : ¬ ExcusedVGFr (VStepsFrN (Equiv.Corr.lower p) F) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => runHypFr_not_bad h (hx.steps hxy) hb

end Equiv.Whole.RunHypF3fr
