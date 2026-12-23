import Equiv.Whole.RelF4
import Equiv.Whole.RelF5Reads
import Equiv.Sim.TermF5

/-!
# Layer 2: F4's block positions with LLVM2Lean's internal counter

No F4 file changes. `AtBlockF5`/`MidBlockF5` are the bodies of
`RelF4.AtBlockF4`/`MidBlockF4`, copied, with one more conjunct `Tr (tick s .int)` on the
**same** existential LLVM2Lean state `s` that their run equation `cl.run X = … s …` names.
`AtBlockF5` has one other change: its φ values are `Sim.TermF5.phiVals5` (F5's atoms, with
floating-point literals), not `TermF4.phiVals4`, which is `none` on `phi double [2.0, …]`
(`TermF5.Examples.phiVals4_phi2`), so F4's predicate has no position after such an edge. `Tr` is the
run-level oracle invariant: `RelF5` instantiates it at `OracleFrom S Rq o x` (`RelF5Reads`), so that
the oracle answers the requests of Vellvm's run from `x` from `s`'s counter on.

* `AtBlockF5.toF4`/`MidBlockF5.toF4`: forget the conjunct (F4's facts apply). At a block's entry this
  needs the entered block's φ values to be F4's too (`PhisAgreeAt`: `phiVals5` agrees with
  `phiVals4` on that block's φs from `cv.fr`; `PhisAgreeAt.of_noPhis` for a φ-free block, and
  `TermF5.Examples.phiVals5_phiI32` for an integer φ).
* `AtBlockF5.ofF4`/`MidBlockF5.ofF4`: an F4 position whose run-equation state `s` satisfies `Tr` is an
  F5 position. The state is the one of the F4 witness, so preservation by an F4 step lemma needs that
  lemma's witness `s'`.
* `AtBlockF5.mono`/`MidBlockF5.mono`: monotone in `Tr`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.RelF5


open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.RelF4

/-- **At a block's entry, F5**: `RelF4.AtBlockF4`'s body, with F5's φ values (`TermF5.phiVals5`) and `Tr`
at the state's internal counter. -/
def AtBlockF5 (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop := fun _ _ => True)
    (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF5.phiVals5 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ cv.st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧
    Tr (FVM.HasTicks.tick s .int)

/-- **In a block, F5**: `RelF4.MidBlockF4`'s body, with `Tr` at the state's internal counter. -/
def MidBlockF5 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV)
    (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop := fun _ _ => True) (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧
    Tr (FVM.HasTicks.tick s .int)

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr Tr' : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos}

/-- **The φ values of the entered block are F4's**: at every block `vb` of `d` that the position
names (`vblockOf w d lb = some vb`, `vb.blk_id = cv.cur`), F5's φ values entering from `cv.fr`
(`phiVals5`) are also F4's (`phiVals4`). Only that block's φ list is constrained (over every φ list
the premise is false, `TermF5.Examples.phiVals4_phi2`). -/
def PhisAgreeAt (w : FnWit) (d : VDef) (cv : SegV) : Prop :=
  ∀ (lb : Label) (vb : VBlock), Equiv.Whole.Scope.vblockOf w d lb = some vb → vb.blk_id = cv.cur →
    ∀ vs, Equiv.Sim.TermF5.phiVals5 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs →
      Equiv.Sim.TermF4.phiVals4 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs

/-- **A φ-free entered block**: `PhisAgreeAt` holds (both φ value lists are `[]`). -/
theorem PhisAgreeAt.of_noPhis
    (h : ∀ (lb : Label) (vb : VBlock), Equiv.Whole.Scope.vblockOf w d lb = some vb →
      vb.blk_id = cv.cur → vb.blk_phis = []) :
    PhisAgreeAt w d cv := by
  intro lb vb hvb hid vs h5
  rw [h lb vb hvb hid] at h5 ⊢
  simpa [Equiv.Sim.TermF5.phiVals5, Equiv.Sim.TermF4.phiVals4] using h5

/-- **Mutation**: `PhisAgreeAt` fails when the entered block is `phi double [2.0, %0]` entered from
`%0` (`TermF5.Examples.phi2`): F5 has a value there and F4 has none. -/
theorem not_phisAgreeAt_phi2 {lb : Label} {vb : VBlock}
    (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb) (hid : vb.blk_id = cv.cur)
    (hp : vb.blk_phis = Equiv.Sim.TermF5.Examples.phi2) (hfr : cv.fr = .Anon 0) :
    ¬ PhisAgreeAt w d cv := by
  intro hP
  have h := hP lb vb hvb hid _ (by rw [hp, hfr]; rfl)
  have h4 : ∀ l g, Equiv.Sim.TermF4.phiVals4 l g (.Anon 0) Equiv.Sim.TermF5.Examples.phi2 = none :=
    fun _ _ => rfl
  rw [hp, hfr, h4] at h
  cases h

/-- **Forget the counter, at a block's entry**, when the entered block's φ values are F4's
(`PhisAgreeAt`). -/
theorem AtBlockF5.toF4 (h : AtBlockF5 q μ m o genv w d dead cv cl Tr inv x?)
    (hP : PhisAgreeAt w d cv) :
    AtBlockF4 q μ m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ht⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, hP _ _ h2 h3 _ h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

/-- **Forget the counter, in a block.** -/
theorem MidBlockF5.toF4 (h : MidBlockF5 q μ F m o genv w d dead cv cl Tr inv x?) :
    MidBlockF4 q μ F m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, ht⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩

/-- **`AtBlockF5` is monotone in the counter predicate.** -/
theorem AtBlockF5.mono (hT : ∀ k, Tr k → Tr' k) (h : AtBlockF5 q μ m o genv w d dead cv cl Tr inv x?) :
    AtBlockF5 q μ m o genv w d dead cv cl Tr' inv x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ht⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hT _ ht⟩

/-- **`MidBlockF5` is monotone in the counter predicate.** -/
theorem MidBlockF5.mono (hT : ∀ k, Tr k → Tr' k) (h : MidBlockF5 q μ F m o genv w d dead cv cl Tr inv x?) :
    MidBlockF5 q μ F m o genv w d dead cv cl Tr' inv x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, ht⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hT _ ht⟩

/-- **An F4 entry position whose every run-equation state satisfies `Tr` is an F5 one.** The premise
quantifies over the states `s` whose run equation is `cl`'s: when `cl.run` pins its state (no
divergence hides it) there is one, and the step lemmas' wrappers supply it. -/
theorem AtBlockF5.ofF4 (h : AtBlockF4 q μ m o genv w d dead cv cl inv x?)
    (hT : ∀ (lb : Label) (j : Env) (s : St), (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, j) s (GlueF4.declFix m X)) →
      Tr (FVM.HasTicks.tick s .int)) :
    AtBlockF5 q μ m o genv w d dead cv cl Tr inv x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, Equiv.Sim.TermF5.phiVals5_of_phiVals4 _ _ _ _ _ h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hT lb ρ s h15⟩

/-- **An F4 in-block position whose every run-equation state satisfies `Tr` is an F5 one.** -/
theorem MidBlockF5.ofF4 (h : MidBlockF4 q μ F m o genv w d dead cv cl inv x?)
    (hT : ∀ (lb : Label) (t : Term) (ρ : Env) (isr : List Inst) (s : St),
      (∀ X, cl.run X = (haveI : Who := Who.main;
        blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb t ρ isr)).run o s) →
      Tr (FVM.HasTicks.tick s .int)) :
    MidBlockF5 q μ F m o genv w d dead cv cl Tr inv x? := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hT lb b.term ρ isr s h17⟩

/-- **Rule 6, mutation: the counter conjunct is not vacuous.** At `Tr := fun _ => False` there is no
F5 block position, whatever F4 holds. -/
theorem AtBlockF5.not_false (h : AtBlockF5 q μ m o genv w d dead cv cl (fun _ => False) inv x?) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  exact ht

/-- **Rule 6, mutation (in a block).** -/
theorem MidBlockF5.not_false (h : MidBlockF5 q μ F m o genv w d dead cv cl (fun _ => False) inv x?) :
    False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  exact ht

end

/-! ### `AtBlockF5` and `MidBlockF5` at pinned witnesses, and with LLVM2Lean's OS state unstarted

`RelF4.AtBlockF4At`/`MidBlockF4At`'s pattern over F5's bodies: the witnesses LLVM2Lean's cursor names
(`lb b ρ s`, and `isp isr` mid-block) become parameters, and `atBlockF5_iff`/`midBlockF5_iff` give back
`AtBlockF5`/`MidBlockF5`, whose texts do not change. `AtBlockF5Os`/`MidBlockF5Os` are `RelF4.AtBlockF4Os`/
`MidBlockF4Os` at F5: the pinned position at some block state `s` with `s.os.started = false`
(condition C1 of `RelF4`'s section on the OS state: a library output call writes to stream `fd` exactly
when the OS table is unstarted, llvm2lean `IR/Sem/Libc/Base.lean:222-234`). `GlueF5Step.R_F5` uses them. -/

/-- **`AtBlockF5` at pinned `lb b ρ s`** (the other witnesses stay existential). -/
def AtBlockF5At (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop)
    (x? : Option VPos) (lb : Label) (b : Block) (ρ : Env) (s : St) : Prop :=
  ∃ (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue)),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF5.phiVals5 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ cv.st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧
    Tr (FVM.HasTicks.tick s .int)

/-- **`AtBlockF5` is `AtBlockF5At` at some `lb b ρ s`.** -/
theorem atBlockF5_iff (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue)
    (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop)
    (inv : Env → Mem → Prop) (x? : Option VPos) :
    AtBlockF5 q μ m o genv w d dead cv cl Tr inv x? ↔
      ∃ lb b ρ s, AtBlockF5At q μ m o genv w d dead cv cl Tr inv x? lb b ρ s :=
  ⟨fun ⟨lb, b, vb, sc0, vs, ρ, s, h⟩ => ⟨lb, b, ρ, s, vb, sc0, vs, h⟩,
   fun ⟨lb, b, ρ, s, vb, sc0, vs, h⟩ => ⟨lb, b, vb, sc0, vs, ρ, s, h⟩⟩

/-- **`MidBlockF5` at pinned `lb b isp isr ρ s`** (the other witnesses stay existential). -/
def MidBlockF5At (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop) (x? : Option VPos)
    (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St) : Prop :=
  ∃ (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp) (st : FusedS),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    EnvRel μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF4 s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧
    Tr (FVM.HasTicks.tick s .int)

/-- **`MidBlockF5` is `MidBlockF5At` at some `lb b isp isr ρ s`.** -/
theorem midBlockF5_iff (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop) (x? : Option VPos) :
    MidBlockF5 q μ F m o genv w d dead cv cl Tr inv x? ↔
      ∃ lb b isp isr ρ s, MidBlockF5At q μ F m o genv w d dead cv cl Tr inv x? lb b isp isr ρ s :=
  ⟨fun ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩ =>
      ⟨lb, b, isp, isr, ρ, s, vb, sc0, pre, rest, st, h⟩,
   fun ⟨lb, b, isp, isr, ρ, s, vb, sc0, pre, rest, st, h⟩ =>
      ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩⟩

/-- **`AtBlockF5` with the OS state unstarted at its block state**: `AtBlockF5At` at some `lb b ρ s`
with `s.os.started = false`. -/
def AtBlockF5Os (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop)
    (x? : Option VPos) : Prop :=
  ∃ lb b ρ s, AtBlockF5At q μ m o genv w d dead cv cl Tr inv x? lb b ρ s ∧ s.os.started = false

/-- **`MidBlockF5` with the OS state unstarted at its block state**: `MidBlockF5At` at some
`lb b isp isr ρ s` with `s.os.started = false`. -/
def MidBlockF5Os (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop) (x? : Option VPos) : Prop :=
  ∃ lb b isp isr ρ s, MidBlockF5At q μ F m o genv w d dead cv cl Tr inv x? lb b isp isr ρ s ∧
    s.os.started = false

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr Tr' : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos}

/-- `AtBlockF5Os` forgets to `AtBlockF5`. -/
theorem AtBlockF5Os.toAt (h : AtBlockF5Os q μ m o genv w d dead cv cl Tr inv x?) :
    AtBlockF5 q μ m o genv w d dead cv cl Tr inv x? :=
  let ⟨lb, b, ρ, s, h, _⟩ := h
  (atBlockF5_iff q μ m o genv w d dead cv cl Tr inv x?).2 ⟨lb, b, ρ, s, h⟩

/-- `MidBlockF5Os` forgets to `MidBlockF5`. -/
theorem MidBlockF5Os.toMid (h : MidBlockF5Os q μ F m o genv w d dead cv cl Tr inv x?) :
    MidBlockF5 q μ F m o genv w d dead cv cl Tr inv x? :=
  let ⟨lb, b, isp, isr, ρ, s, h, _⟩ := h
  (midBlockF5_iff q μ F m o genv w d dead cv cl Tr inv x?).2 ⟨lb, b, isp, isr, ρ, s, h⟩


/-- **`AtBlockF5Os` forgets the counter to `RelF4.AtBlockF4Os`** at the same block state, when the
entered block's φ values are F4's (`PhisAgreeAt`, as `AtBlockF5.toF4`). -/
theorem AtBlockF5Os.toF4 (h : AtBlockF5Os q μ m o genv w d dead cv cl Tr inv x?)
    (hP : PhisAgreeAt w d cv) :
    AtBlockF4Os q μ m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, -⟩, hos⟩ := h
  exact ⟨lb, b, ρ, s, ⟨vb, sc0, vs, h1, h2, h3, h4, h5, hP _ _ h2 h3 _ h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩, hos⟩

/-- **`MidBlockF5Os` forgets the counter to `RelF4.MidBlockF4Os`** at the same block state. -/
theorem MidBlockF5Os.toF4 (h : MidBlockF5Os q μ F m o genv w d dead cv cl Tr inv x?) :
    MidBlockF4Os q μ F m o genv w d dead cv cl inv x? := by
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -⟩, hos⟩ := h
  exact ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩, hos⟩

end

