import Equiv.Whole.EndsF6
import Equiv.Whole.WalkLibF6
import Equiv.Whole.F6CoverageCexRun

/-!
# The excuse predicate `Bx` along `Reach6`

F6's step statements (`StepF6`, `RelF6Lock.WalkStep6`/`CallStep6`/`TermStep6`,
`WalkStepF6.WalkStep6On`, `WalkOkF6.CodeStep6`, `WalkLibF6.LibStep6`) take an excuse predicate
`Bx` (default `Bad6 q F`). This file is generic in `Bx`. It supplies what the assembly needs at a
non-default `Bx` (instantiated at `Bad6AA`), with `P := Reach6 p F` as in `GlueF6`:

* **(a) excuses along `Reach6`.**
  * `excusedV6_rebase` moves an `ExcusedV6 … Bx` at a reached position to `Bx'`, given the pointwise
    implication `himp : ∀ y, Reach6 p F y → Bx y → Bx' y`.
  * `not_excusedV6_of_reach` is its refutation case (`Bx' := fun _ => False`).
  * The same rebase holds for `StepF6` (`stepF6_rebase`), `WalkStep6On`, `WalkStep6`,
    `CallStep6`, `TermStep6`, `CodeStep6` and `LibStep6` (`*_rebase`). `CodeStep6`/`LibStep6`
    read `¬ Bx x` as a premise, so the same implication runs the other way there.
* **(b) `noEndF6_step_bx`/`noEndF6_div_bx`.** These are `EndsF6.G3.noEndF6_step`/
  `noEndF6_div` at any `Bx`. The one excused alternative becomes two explicit refutations:
  * `hPxB` refutes `ExcusedV6 … Bx`;
  * `hPxG` refutes F3's `ExcusedVG` along `VSteps6`, which `StepF6G` still lands in `Bad`, not
    in `Bx`.
  `not_excusedVG_of_runHypF6X` supplies `hPxG` from `RunHypF6X`'s clause 0 at any `Adm`. At the
  default `Bx` the two lemmas are the existing ones (`noEndF6_step_default`, `noEndF6_div_default`).
* **(c) `walkStep6On_of_simW_bx` / `walkStep6On_of_lib_bx`.** These are `WalkOkF6.walkStep6On_of_simW`
  and `WalkLibF6.walkStep6On_of_lib` at any `Bx`, with the extra premise
  `hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → P i → ¬ Bx x → ¬ Bad6 (lower p) F x`.
  A `Bx` head is excused at `x`. Otherwise `hBB` gives `¬ Bad6`, and the proof goes
  through the default-`Bx` producer (`CodeStep6`/`LibStep6`) and `walk_ok6W`/`walk_lib_ok6`.
  They take `RunHypF6X Adm p` at any `Adm`, so they apply when
  `Adm := AddrAdmissibleAA p`, where `AddrAdmissible` fails. `walk_ok6W`/`walk_lib_ok6` take it at
  any `Adm` too: their bodies never read it. The producers are at the default `Ad` (`CodeStep6`,
  `LibStep6`, `StoreNoBVR6` are at `AddrAgreeNoArgv`).
* **`Bad6` from `RunHypF6X`.**
  * `not_bad6_of_X`: at a reached position, `RunHypF6X Adm p` rules out every `Bad6` disjunct
    except `BadPlace`, which is a premise.
  * `not_badPlace_of_head`: a head that is neither an `alloca` nor `headMalloc` is not a `BadPlace`.
  * `not_bad6_of_X_head` combines the two.

**Rule 6** (section Examples):
* The default instances are one-liners (`*_default`).
* `excused_true_reached`: the toy `Bx := fun _ => True` is an `ExcusedV6` at a reached position of
  `null_load.ll`, so the refutation hypothesis of `not_excusedV6_of_reach` cannot be dropped.
* `bad6_reached_nullLoad`: the default `Bad6` holds at a reached position of the same program
  (`BadWild`). There `RunHypF6`'s `NoWildAccess` is what refutes the excuse.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 VStep6 VSteps6 OracleFrom6 Rq6 Req6)
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 AddrAgreeNoArgv)
open Equiv.Whole.GlueF6Step (RetK6 RetValOk6 RetValOk6V ExcusedV6 StepF6 StepF6G StepF6Lib Bad6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6 CallStep6 TermStep6)
open Equiv.Whole.WalkStepF6 (WalkStep6On)
open Equiv.Whole.WalkOkF6 (CodeStep6 walk_ok6W)
open Equiv.Whole.WalkLibF6 (LibStep6 walk_lib_ok6)
open Equiv.Whole.EndsF6 (EndsF6 NoEndF6 excusedVG_excusedV6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF6Bx

/-! ## (a) Excuses along `Reach6` -/

section Rebase
variable {p : Equiv.Fragment.Prog} {F : FTab}

/-- **An excuse at a reached position moves along a pointwise implication**: every position an
`ExcusedV6` reaches is reached (`F6Mutations.Reach6.steps`), so `himp` applies there. -/
theorem excusedV6_rebase {Bx Bx' : VPos → Prop} (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    {x : VPos} (hx : Reach6 p F x) {cv : SegV}
    (h : ExcusedV6 (Equiv.Corr.lower p) F x cv Bx) : ExcusedV6 (Equiv.Corr.lower p) F x cv Bx' :=
  let ⟨y, hxy, hs, hb⟩ := h
  ⟨y, hxy, hs, himp y (F6Mutations.Reach6.steps hx hxy) hb⟩

/-- **(a) No excuse at a reached position when `Bx` never holds along `Reach6`.** -/
theorem not_excusedV6_of_reach {Bx : VPos → Prop} (hB : ∀ y, Reach6 p F y → ¬ Bx y)
    {x : VPos} (hx : Reach6 p F x) (cv : SegV) : ¬ ExcusedV6 (Equiv.Corr.lower p) F x cv Bx :=
  fun h => let ⟨_, _, _, hf⟩ := excusedV6_rebase (Bx' := fun _ => False) hB hx h; hf

/-- **`StepF6` at a reached position moves along a pointwise implication.** Only `StepF6Lib`'s
`ExcusedV6` reads `Bx`. -/
theorem stepF6_rebase {Bx Bx' : VPos → Prop} (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    {m : Module} {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    (hx : Reach6 p F x)
    (h : StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx') := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (excusedV6_rebase himp hx h))
  · exact .inr (.inr h)

/-- **(a) at the step**: when `Bx` never holds along `Reach6`, a `StepF6 … Bx` at a reached position
has no excused library alternative (it is a `StepF6` at `Bx := fun _ => False`). -/
theorem stepF6_unexcused {Bx : VPos → Prop} (hB : ∀ y, Reach6 p F y → ¬ Bx y)
    {m : Module} {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos}
    {cv : SegV} {cl : SegL} {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    (hx : Reach6 p F x)
    (h : StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    StepF6 F m o (Equiv.Corr.lower p) R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := fun _ => False) :=
  stepF6_rebase hB hx h

end Rebase

section RebaseSteps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`WalkStep6On` moves along a pointwise implication.** -/
theorem walkStep6On_rebase {P : Equiv.Whole.RunHypF3.VInstrT → Prop} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx Bx' : VPos → Prop}
    (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx') := by
  intro μ x w d cv cl hH hS hG hGL hLib hR hM i c hc hnc hP
  rcases h hH hS hG hGL hLib hR hM i c hc hnc hP with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (excusedV6_rebase himp hR h))

/-- **`WalkStep6` moves along a pointwise implication.** -/
theorem walkStep6_rebase {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx Bx' : VPos → Prop} (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx') := by
  intro μ x w d cv cl hH hS hG hGL hLib hR hM i c hc hnc
  rcases h hH hS hG hGL hLib hR hM i c hc hnc with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (excusedV6_rebase himp hR h))

/-- **`CallStep6` moves along a pointwise implication.** -/
theorem callStep6_rebase {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx Bx' : VPos → Prop} (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : CallStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    CallStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx') :=
  fun hH hS hG hGL hLib hR hM id dt fe args anns obs md rest' hc hni =>
    stepF6_rebase himp hR (h hH hS hG hGL hLib hR hM id dt fe args anns obs md rest' hc hni)

/-- **`TermStep6` moves along a pointwise implication.** -/
theorem termStep6_rebase {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx Bx' : VPos → Prop} (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : TermStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    TermStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx') :=
  fun hH hG hGL hLib hR hA => stepF6_rebase himp hR (h hH hG hGL hLib hR hA)

/-- **`CodeStep6` moves along a pointwise implication.** Its `Bx` is a premise (`¬ Bx x`), so
`himp` is used at `x` to turn `¬ Bx' x` into `¬ Bx x`. -/
theorem codeStep6_rebase {P : Equiv.Whole.RunHypF3.VInstrT → Prop} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx Bx' : VPos → Prop}
    (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : CodeStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    CodeStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx') :=
  fun hH hS hG hGL hLib hR hB => h hH hS hG hGL hLib hR (fun hb => hB (himp _ hR hb))

/-- **`LibStep6` moves along a pointwise implication** (as `codeStep6_rebase`). -/
theorem libStep6_rebase {P : Equiv.Whole.RunHypF3.VInstrT → Prop} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop} {Bx Bx' : VPos → Prop}
    (himp : ∀ y, Reach6 p F y → Bx y → Bx' y)
    (h : LibStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    LibStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx') :=
  fun hH hS hG hGL hLib hR hB => h hH hS hG hGL hLib hR (fun hb => hB (himp _ hR hb))

end RebaseSteps

/-! ## `Bad6` from `RunHypF6X` -/

section BadX

/-- **`RunHypF6X Adm p` rules out `Bad6` at a reached position, except `BadPlace`**
(`GlueF6Step.runHypF6_not_bad6` with clause 1 replaced by the premise `hP`). -/
theorem not_bad6_of_X {Adm : Prop} {p : Equiv.Fragment.Prog} (h : F6.RunHypF6X Adm p) {F : FTab}
    {x : VPos} (hx : Reach6 p F x) (hP : ¬ F6.BadPlace F x) : ¬ Bad6 (Equiv.Corr.lower p) F x := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, hS, hW, hU, hD, hM, -⟩ := h
  rintro ((b | b | b | b | b | b) | b | b | b | b | b | b)
  · exact h1 F x hx b
  · exact h2 F x hx b
  · exact h3 F x hx b
  · exact h4 F x hx b
  · exact h5 F x hx b
  · exact h6 F x hx b
  · exact hP b
  · exact (hS F x hx).1 b
  · exact hW F x hx b
  · exact hU F x hx b
  · exact hD F x hx b
  · exact hM F x hx b

/-- **A head that is neither an `alloca` nor a `malloc` call is not a `BadPlace`.** -/
theorem not_badPlace_of_head {F : FTab} {x : VPos}
    (hA : ∀ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp), x.top.code ≠ ((IId id, INSTR_Alloca t anns), md) :: c)
    (hM : GlueF4.headMalloc x = none) : ¬ F6.BadPlace F x := by
  rintro (⟨id, t, anns, md, c, -, -, -, hc, -⟩ | ⟨t, e, -, -, hm, -⟩)
  · exact hA id t anns md c hc
  · rw [hM] at hm; cases hm

/-- **`not_bad6_of_X` at a head that is neither an `alloca` nor a `malloc` call.** -/
theorem not_bad6_of_X_head {Adm : Prop} {p : Equiv.Fragment.Prog} (h : F6.RunHypF6X Adm p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x)
    (hA : ∀ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp), x.top.code ≠ ((IId id, INSTR_Alloca t anns), md) :: c)
    (hM : GlueF4.headMalloc x = none) : ¬ Bad6 (Equiv.Corr.lower p) F x :=
  not_bad6_of_X h hx (not_badPlace_of_head hA hM)

/-- **F3's excused alternative is refuted along `Reach6` by `RunHypF6X`'s clause 0**, at any `Adm`
(the second refutation `hPxG` of `noEndF6_step_bx`). -/
theorem not_excusedVG_of_runHypF6X {Adm : Prop} {p : Equiv.Fragment.Prog} (h : F6.RunHypF6X Adm p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x) (cv : SegV) :
    ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F x cv :=
  fun ⟨y, hs, _, hb⟩ => h.1.1 F y (F6Mutations.Reach6.steps hx hs) (GlueF4.bad_withLogG hb)

end BadX

/-! ## (b) `noEndF6_step`/`noEndF6_div` at any `Bx` -/

namespace G3
open Equiv.Whole.GlueF1 (tv restL)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.GlueF4.G3 (OutToP OutLW)
open Equiv.Whole.GlueF1 (tv_eq rK rK_ret rK_jump rK_call rK_resume restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (LogMatch StackLogged AlignInv StackKept FixedKept)
open Equiv.Whole.GlueF4 (ResF4 jumpL4 entryL4 restL_jumpL4 restL_entryL4 HeapRetLog4 libCallLaw_rK
  callUbLaw_rK restL_thenL events_prepend events_out1 declFix)

/-- **A pair that never ends steps** to another that never ends, at any excuse predicate `Bx`
(`EndsF6.G3.noEndF6_step` with its proof copied). `StepF6 … Bx`'s two excused alternatives are refuted
separately: `hPxB` refutes `ExcusedV6 … Bx` (`StepF6Lib`), and `hPxG` refutes F3's `ExcusedVG` along
`VSteps6` (`StepF6G`'s alternative 5, which lands in `Bad`, not in `Bx`). -/
theorem noEndF6_step_bx {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop} {Bx : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPxB : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv Bx)
    (hPxG : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 q F) F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF6 q F m o wild Ad R P μ' x' cv' cl' (Rq := Rq) ∧ OutLW m o wild cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  open Equiv.Whole.GlueF1 (tv_eq rK rK_jump rK_call rK_resume callee_enter) in
  open Equiv.Whole.GlueF4 (entryL4 jumpL4 restL_entryL4 libCallLaw_rK events_out1 declFix) in
  open Lean.Order in
  (
    obtain ⟨hRc, hPx0, hne⟩ := h
    rcases hR μ x cv cl hRc with
      ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
        hLE, hLM, hSL, hAI⟩ |
      ⟨msg, msg', s', hV, hL⟩ |
      ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
        hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
      hex) | hex4 | hlib | hexl | ⟨msg, msg', s', hVu, hLu⟩)
    · exact absurd ⟨_, EndsF6.ret hV hRF hgl hL hFB hle hval hwk hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI⟩
        hne
    · exact absurd ⟨_, EndsF6.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
    · have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res (Rq := Rq) :=
        fun ⟨res, he⟩ => hne ⟨res, EndsF6.jump hb hV hL hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
        fun K => ⟨K, ?_⟩⟩
      rw [tv_eq]
      refine OutToP.pre (hV (rK F K) rfl _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau (.refl _)
    · have hPx1 : P x1 := hPs hPx0 hxx1
      by_cases hE : ∃ res, EndsF6 q F m o wild Ad μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n0) res (Rq := Rq)
      · obtain ⟨res, hE⟩ := hE
        cases res with
        | ub msg msg' s2 wc =>
          exact absurd ⟨_, EndsF6.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
        | ret v w st2 s2 μ' y wc =>
          obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hx1y,
            hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
          obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
            hres μ' v w st2 fm s2 y hle' hval hwk hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
              hLE hLM hSL hAI.1 hAI.2
          have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
              { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res (Rq := Rq) :=
            fun ⟨res, he⟩ => hne ⟨_, EndsF6.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
              hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
          have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 =
              .ret lc (.ok (.ret w), s2) := by
            show Equiv.Whole.GlueF1.callL m o g vs tys s1 = _
            rw [Equiv.Whole.GlueF6ArgsW.callL_eqR6 m o n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
          refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (VSteps6.single hyx2)), hne'⟩,
            .inr (.inr ⟨fun X => (X ⟨.fn g, vs, tys, {}⟩).run o s1, kL, w, s2, n', hL,
              fun X hX => SemM.run_le (hX _) o s1, hcall, hn', rfl⟩), hEc, fun K => ⟨K, ?_⟩⟩
          refine OutToP.of_tau ?_
          rw [tv_eq]
          refine OutTo.pre (hV (rK F K) rfl _) ?_
          rw [rK_call]
          refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
            (OutTo.post (hVc _) ?_))
          refine (Run_retK (VRunner (mcfg_ctx F) _) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans
            (.of_eq ?_)
          exact rK_resume F K cv kV (.inr v) _
      · refine ⟨_, _, _, _, [], {}, ⟨hent, hPx1, hE⟩,
          .inr (.inl ⟨g, fng, vs, tys, s1, n0, kL, hg, hok, hrn, hA, hnr, hL, rfl, rfl⟩), rfl,
          fun K => ?_⟩
        have h1 := hV (rK F K) rfl (fun x => ITree.bind (Equiv.Whole.GlueF1.ocfgK cv.bmap cv.va cv.cur x)
          Equiv.Whole.GlueF1.cfgK)
        rw [rK_call, ← tv_eq] at h1
        exact ⟨_, OutToP.pre h1 (.tau (OutTo.of_TauTo
          (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)))⟩
    · exact absurd hex (hPxG cv hPx0)
    · exact absurd hex4 (hPxB cv hPx0)
    · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
        hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
      have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x' { cv with seg := kV (.inr v), st := st2 }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n } res (Rq := Rq) :=
        fun ⟨res, he⟩ => hne ⟨_, EndsF6.lib hV hL hcall hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
        .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
        events_out1 _, fun K => ⟨K, ?_⟩⟩
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
      rw [tv_eq]
      have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
      rw [Equiv.Whole.GlueF4.Out.append_empty'] at this
      rw [tv_eq]; exact this
    · exact absurd hexl (hLo cl)
    · exact absurd ⟨_, EndsF6.ub hVu hLu⟩ hne)

/-- **A pair that never ends diverges**, at any excuse predicate `Bx` (`EndsF6.G3.noEndF6_div` with
its proof copied, over `noEndF6_step_bx`). -/
theorem noEndF6_div_bx {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop} {Bx : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPxB : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv Bx)
    (hPxG : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 q F) F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  open Equiv.Whole.GlueF4.G3 (restL_eq_div streamOut_Lim_ok orb orb_succ' ObsV_div_of_chain sameLimit_Lim) in
  open Equiv.Whole.GlueF4 (callInduct_declFix declFix_call) in
  (
    let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF6 q F m o wild Ad R P t.1 t.2.1 t.2.2.1 t.2.2.2 (Rq := Rq)}
    have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
        OutLW m o wild a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
        ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
          OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
      obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF6_step_bx hR hPs hPxB hPxG hLo a.2
      exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
    let nx : β → β := fun a => Classical.choose (hst a)
    let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
    let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hO : ∀ a, OutLW m o wild a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
    have hev : ∀ a, L.events (l a) = (W a, none) := fun a => (hsp a).2.1
    have hV : ∀ a {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F a.1.2.2.1 K) (W a) (tv F (nx a).1.2.2.1 K') := fun a => (hsp a).2.2
    let a0 : β := ⟨(μ, x, cv, cl), h⟩
    obtain ⟨s, hs, rfl⟩ := restL_eq_div (fun a : β => a.1.2.2.2) nx l (callInduct_declFix m) (declFix_call m) hO a0
    refine ⟨_, hs, streamOut_Lim_ok nx l W hev a0, fun {T} K k => ?_⟩
    let Ks : Nat → (exc ⊕ dvalue → CFGtop T) := fun i =>
      Nat.rec K (fun j Kj => Classical.choose (hV (orb nx a0 j) Kj)) i
    have hT : ∀ i, OutToP (ITree.bind (tv F (orb nx a0 i).1.2.2.1 (Ks i)) k) (W (orb nx a0 i))
        (ITree.bind (tv F (orb nx a0 (i + 1)).1.2.2.1 (Ks (i + 1))) k) := fun i => by
      rw [orb_succ']
      exact (Classical.choose_spec (hV (orb nx a0 i) (Ks i))).bind_left k
    obtain ⟨ws, hObs, h1, h2⟩ := ObsV_div_of_chain _ _ hT
    exact ⟨_, hObs, sameLimit_Lim nx l W hev a0 ws h1 h2⟩)
/-- **The default instance of `noEndF6_step_bx`**: at `Bx := Bad6 q F` both refutations come from
`EndsF6.G3.noEndF6_step`'s `hPx` (the second through `excusedVG_excusedV6`). -/
theorem noEndF6_step_default {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF6 q F m o wild Ad R P μ' x' cv' cl' (Rq := Rq) ∧ OutLW m o wild cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') :=
  noEndF6_step_bx hR hPs hPx (fun cv h hex => hPx cv h (excusedVG_excusedV6 hex)) hLo h

/-- **The default instance of `noEndF6_div_bx`** (as `noEndF6_step_default`). -/
theorem noEndF6_div_default {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) :=
  noEndF6_div_bx hR hPs hPx (fun cv h hex => hPx cv h (excusedVG_excusedV6 hex)) hLo h

end G3

/-! ## (c) The walk producers at any `Bx` -/

section Walk
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`WalkOkF6.walkStep6On_of_simW` at any excuse predicate `Bx`.** `hBB` turns `¬ Bx` at a reached
`P` head into `¬ Bad6`. A `Bx` head is excused at `x` itself (`.refl`, `hS`); otherwise the proof is
the original one, with the default-`Bx` producer `h` and `walk_ok6W`. -/
theorem walkStep6On_of_simW_bx {wild : Bool} {Rq : VPos → List Req6} {Bx : VPos → Prop} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq))
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) (h : CodeStep6 p ws m F genv o P wild (Rq := Rq))
    (hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → P i → ¬ Bx x → ¬ Bad6 (Equiv.Corr.lower p) F x) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM i c hcode hnc hPi
  by_cases hBx : Bx x
  · exact .inr (.inr ⟨x, .refl x, hS, hBx⟩)
  have hB : ¬ Bad6 (Equiv.Corr.lower p) F x := hBB x i c hR hcode hPi hBx
  have hli := hPc i hPi
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x :=
    hSBR ⟨hS, d, w, hH, hG, hGLog, hLib, .inr hM⟩
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  rcases h hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc.1
      (hLG x rfl).1 (hLG x rfl).2 hCG (hUO x rfl) hT hst hcode hnc hli hPi with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', hV, hLub⟩
  · obtain ⟨x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩ := walk_ok6W p ws m F genv o hC hP hF6 hrun hMPS hH hS
      hG hGLog hLib hR hB hSB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL
      hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside hos
    exact .inl ⟨μ', x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'

/-- **`WalkLibF6.walkStep6On_of_lib` at any excuse predicate `Bx`** (as `walkStep6On_of_simW_bx`, with
`walk_lib_ok6`). -/
theorem walkStep6On_of_lib_bx {wild : Bool} {Rq : VPos → List Req6} {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n) (h : LibStep6 p ws m F genv o P wild (Rq := Rq))
    (hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → P i → ¬ Bx x → ¬ Bad6 (Equiv.Corr.lower p) F x) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM i c hcode hnc hPi
  by_cases hBx : Bx x
  · exact .inr (.inr ⟨x, .refl x, hS, hBx⟩)
  have hB : ¬ Bad6 (Equiv.Corr.lower p) F x := hBB x i c hR hcode hPi hBx
  obtain ⟨n, hli⟩ := hPc i hPi
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  rcases h hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc
      (hLG x rfl).1 (hLG x rfl).2 hCG hT hst hcode hnc hli hPi with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', hV, hLub⟩
  · obtain ⟨x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩ := walk_lib_ok6 p ws m F genv o hC hP hF6 hrun hMPS hH hS
      hG hGLog hLib hR hB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL
      hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside hos
    exact .inl ⟨μ', x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr'


/-- **The default instance of `walkStep6On_of_simW_bx`**: at `Bx := Bad6`, `hBB` is the identity. -/
theorem walkStep6On_of_simW_default {wild : Bool} {Rq : VPos → List Req6} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq))
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) (h : CodeStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) :=
  walkStep6On_of_simW_bx p ws m F genv o hC hP hF6 ((F6.runHypF6_iff_X p).1 hrun) hMPS hSBR hPc h (fun _ _ _ _ _ _ hb => hb)

/-- **The default instance of `walkStep6On_of_lib_bx`**: at `Bx := Bad6`, `hBB` is the identity. -/
theorem walkStep6On_of_lib_default {wild : Bool} {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n) (h : LibStep6 p ws m F genv o P wild (Rq := Rq)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) :=
  walkStep6On_of_lib_bx p ws m F genv o hC hP hF6 ((F6.runHypF6_iff_X p).1 hrun) hMPS hPc h (fun _ _ _ _ _ _ hb => hb)

end Walk

/-! ## Examples (rule 6) -/

namespace Examples
open Equiv.Whole.F6CoverageCex (nullLoadP)
open Equiv.Whole.F6CoverageCexRun (nullLoad_reach_bad)

/-- **The default `hPxG` from `RunHypF6`**: `not_excusedVG_of_runHypF6X` at `Adm := AddrAdmissible p`. -/
theorem not_excusedVG_of_runHypF6 {p : Equiv.Fragment.Prog} (h : F6.RunHypF6 p) {F : FTab} {x : VPos}
    (hx : Reach6 p F x) (cv : SegV) :
    ¬ Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 (Equiv.Corr.lower p) F) F x cv :=
  not_excusedVG_of_runHypF6X ((F6.runHypF6_iff_X p).1 h) hx cv

/-- The segment that starts at `x` (`SegAt F (segOf x) x` by `TauTo.refl`). -/
def segOf (x : VPos) : SegV where
  bmap := x.top.bmap
  va := x.top.va
  dt := DTYPE_Void
  fr := x.top.cur
  cur := x.top.cur
  seg := ITree.bind (denote_code x.top.code x.top.va) (fun _ => denote_terminator x.top.term)
  st := x.st
  s0 := x.st

theorem segAt_segOf (F : FTab) (x : VPos) : SegAt F (segOf x) x :=
  ⟨rfl, rfl, fun _ _ _ => .refl _⟩

/-- **The toy `Bx := fun _ => True` is excused at a reached position** of `null_load.ll`: without the
refutation hypothesis, `not_excusedV6_of_reach`'s conclusion fails. -/
theorem excused_true_reached : ∃ F x, Reach6 nullLoadP F x ∧
    ExcusedV6 (Equiv.Corr.lower nullLoadP) F x (segOf x) (fun _ => True) ∧
    ¬ ∀ y, Reach6 nullLoadP F y → ¬ (fun _ : VPos => True) y := by
  obtain ⟨F, x, hx, -⟩ := nullLoad_reach_bad
  exact ⟨F, x, hx, ⟨x, .refl x, segAt_segOf F x, trivial⟩, fun h => h x hx trivial⟩

/-- **The default `Bad6` holds at a reached position** of `null_load.ll` (its `BadWild` disjunct), so
the default excuse is live there too; `RunHypF6`'s `NoWildAccess` is what refutes it, and
`null_load.ll` fails it. -/
theorem bad6_reached_nullLoad : ∃ F x, Reach6 nullLoadP F x ∧
    Bad6 (Equiv.Corr.lower nullLoadP) F x ∧
    ExcusedV6 (Equiv.Corr.lower nullLoadP) F x (segOf x) := by
  obtain ⟨F, x, hx, hb⟩ := nullLoad_reach_bad
  have hB : Bad6 (Equiv.Corr.lower nullLoadP) F x := .inr (.inr (.inr (.inl hb)))
  exact ⟨F, x, hx, hB, GlueF6Step.excusedV6_of_bad (segAt_segOf F x) hB⟩

end Examples

end Equiv.Whole.GlueF6Bx
