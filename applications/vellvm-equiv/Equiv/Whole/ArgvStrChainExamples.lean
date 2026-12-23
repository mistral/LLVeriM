import Equiv.Whole.ArgvStrChain
import Equiv.Whole.ArgvStrLockExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule-6 examples for the argc-drop chain invariant C (`ArgvStrChain`)

Two argc `@main` programs, run on the `"todo"` file at
stand-in oracles of `oracleOf6`'s shape (`ArgvStrSimExamples.oM`'s pattern: `initModule`'s answers,
then `argvLow` and `argvLow + 2^33` at the `argv` ticks):

* `mainargs.ll` (`@main` is function 0) at `ArgvStrSimExamples.oM`: 5 reached
  configurations;
* `ptr_callee_out.ll` (`@main` is function 2, two callees that
  write and read through a pointer to `@main`'s `alloca`) at `oP` (`oM`'s ticks, then two `alloca`
  addresses): 19 reached configurations, with calls and returns into function frames.

**What is kernel-checked here** (all by `decide +kernel` on the closed list of reached
configurations, `reachG_mem`):

* the **case cut**: `caseB` classifies a configuration, and `chainCaseN_iff` shows it is exactly the
  `ChainCase2` … `ChainCase6` it lands in, so every continuing step is in **exactly one** case
  (`mainargs_facts`, `pco_facts`, through `ChainLFacts.cut`). The per-step lists are `mainargs_cases` (`4 3 6 6`, end) and
  `pco_cases` (`4 2 2 2 4 4 2 3 5 4 4 2 2 3 5 3 6 6`, end): every case 2 to 6 is taken. Index 0 is
  the start `.call c rootStack`, which is `ChainStart`'s (case 1) and also matches `ChainCase4`'s
  `.call c st, c.code = .fn g` disjunct;
* `accessFree = true` at every reached configuration (the premise of every `ChainStepIn` case);
* the **stack skeleton** that `StackF6` needs: below the top, function frames down to one
  environment frame at the bottom, with `exit.isSome` (`stackSkelB`) at every `.call`, `.exec (.fn _)`
  and `.ret` with a non-empty stack, and at the acting environment frame the empty stack with
  `exit.isSome` (the second disjunct of `ChainAt`'s env arm);
* **the mutation** (rule 6 for the `.ret` arm): the old arm `RetF6 ∧ StackF6 st`
  (`ChainAtOld`, stated here only) fails at `mainargs.ll`'s 5th reached
  configuration `.ret r []` for every `μ` and `x`, since `StackF6` has no `[]` constructor, while the
  current arm holds there (`chain_ret_nil_mainargs`).

**What is not here.** `CallF6`, `CallerF6` and `RetF6` are opaque, and
`ChainCtx` needs `RunHypF6` of the program and the oracle `oracleOf6 p m "todo"`, so no full
`ChainF6` instance is stated. The
stand-in oracles are not `oracleOf6 p m "todo"`, as in `ArgvStrSimExamples`.
-/

namespace Equiv.Whole.ArgvStrChainExamples

open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq step?_of_eq trace closedB mem_trace)
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.RunHypF3 (VPos)
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Runs of `@main` at any function index -/

/-- The start configuration of an argc run of function `f` at `file`, if the set-up returns
(`LockEx.start?` at `f`). -/
def startG? (m : Module) (f : FnId) (file : String) (o : Orc) : Option MCfg :=
  match (mainSetupG m f (argcArgsL file)).run o St.init with
  | .ret _ (.ok c, s) => some (.call c rootStack, s)
  | _ => none

/-- The run's configurations in at most `fuel` steps. -/
def runG (m : Module) (f : FnId) (file : String) (o : Orc) (fuel : Nat) : List MCfg :=
  match startG? m f file o with
  | some x0 => trace m o fuel x0
  | none => []

/-- **A closed run holds every reached configuration** (`LockEx.reach_mem` at `f`). -/
theorem reachG_mem {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat}
    (hc : closedB m o (runG m f file o fuel) = true) :
    ∀ y, ReachL m f (argcArgsL file) o y → y ∈ runG m f file o fuel := by
  intro y hy
  induction hy with
  | start heq =>
    unfold runG startG?
    rw [heq]
    exact mem_trace fuel _
  | step _ hs ih =>
    have := List.all_eq_true.mp hc _ ih
    rw [step?_of_eq hs] at this
    simpa using this

/-- Every configuration of a run is reached. -/
theorem reachG_of_mem {m : Module} {f : FnId} {file : String} {o : Orc} :
    ∀ (fuel : Nat) (x0 : MCfg), ReachL m f (argcArgsL file) o x0 →
      ∀ y ∈ trace m o fuel x0, ReachL m f (argcArgsL file) o y
  | 0, x0, h0, y, hy => by simp [trace] at hy; subst hy; exact h0
  | n + 1, x0, h0, y, hy => by
    simp only [trace, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h0
    · split at hy
      · rename_i l z hz
        exact reachG_of_mem n z (.step h0 (step?_eq hz)) y hy
      · cases hy

theorem reachG_start {m : Module} {f : FnId} {file : String} {o : Orc} {x0 : MCfg}
    (h : startG? m f file o = some x0) : ReachL m f (argcArgsL file) o x0 := by
  unfold startG? at h
  split at h
  · rename_i l c s heq
    cases h
    exact .start heq
  · cases h

/-! ## The case cut as a check -/

/-- **The case of a configuration**: 2 to 6 for `ChainCase2` … `ChainCase6`, 0 for none (an
`.indirect` callee, a `.call` of a block, the run's end `.ret r []`). -/
def caseB (m : Module) : MCfg → Nat
  | (.exec (.fn fr) _, _) => match headInst m fr with
    | none => 3
    | some (.call c) => match c.callee with
      | .intrinsic _ => 2
      | .defined _ => 4
      | .external _ => 4
      | .indirect _ => 0
    | some _ => 2
  | (.call c _, _) => match c.code with
    | .fn _ => 4
    | .decl _ => 6
    | .block _ _ => 0
  | (.exec (.env _) _, _) => 6
  | (.ret _ (.fn _ :: _), _) => 5
  | (.ret _ (.env _ :: _), _) => 6
  | (.ret _ [], _) => 0

/-- The case `k`'s `K` (`ChainStepIn`'s), `False` outside 2 to 6. -/
def ChainCaseN (m : Module) : Nat → MCfg → Prop
  | 2, y => ChainCase2 m y
  | 3, y => ChainCase3 m y
  | 4, y => ChainCase4 m y
  | 5, y => ChainCase5 y
  | 6, y => ChainCase6 y
  | _, _ => False

/-- **`caseB` is the case cut**: a configuration is in `ChainCaseN k` iff `caseB` is `k ≠ 0`. -/
theorem chainCaseN_iff (m : Module) (k : Nat) (y : MCfg) :
    ChainCaseN m k y ↔ k ≠ 0 ∧ caseB m y = k := by
  obtain ⟨ms, s⟩ := y
  rcases ms with ⟨c, st⟩ | ⟨fr | e, st⟩ | ⟨r, st⟩
  · -- `.call c st`
    rcases hc : c.code with g | d | ⟨g, l⟩ <;>
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB, hc]
  · -- `.exec (.fn fr) st`
    rcases hi : headInst m fr with _ | i
    · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB, hi]
    · cases i
      case call c =>
        rcases hcc : c.callee with g | d | q | ii <;>
          rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB, hi, hcc]
      all_goals
        rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB, hi]
  · rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB]
  · rcases st with _ | ⟨fr | e, st⟩ <;>
      rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [ChainCaseN, ChainCase2, ChainCase3, ChainCase4, ChainCase5, ChainCase6, caseB]


/-- **Exactly one case**: a configuration with `caseB ≠ 0` is in that case and in no other. -/
theorem chainCase_unique {m : Module} {y : MCfg} (h : caseB m y ≠ 0) :
    ChainCaseN m (caseB m y) y ∧ ∀ k, ChainCaseN m k y → k = caseB m y :=
  ⟨(chainCaseN_iff m _ y).2 ⟨h, rfl⟩, fun _ hk => ((chainCaseN_iff m _ y).1 hk).2.symm⟩

/-! ## The stack skeleton -/

/-- **`StackF6`'s shape**: function frames down to one environment frame with `exit.isSome`. -/
def stackSkelB : List CallFrame → Bool
  | [.env e] => e.exit.isSome
  | .fn _ :: st => stackSkelB st
  | _ => false

/-- **The callers along a stack** below a top frame at position `x` with link `lk`: each function
frame is a `CallerF6` relative to the frame above it, and the frames below it are indexed by its own
call position `xc` and link `lkc` (`StackF6.caller`'s indexing). -/
def CallersF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) : VPos → Link → List CallFrame → Prop
  | x, lk, .fn fr :: st => ∃ xc lkc, CallerF6 p ws m F genv o μ x xc lk lkc fr ∧
      CallersF6 p ws m F genv o μ xc lkc st
  | _, _, _ => True

/-- **`StackF6` is the skeleton and the callers**: with `CallerF6` at each suspended function frame,
indexed down the stack, the skeleton is a `StackF6`, and conversely. -/
theorem stackF6_iff_skel {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} : ∀ {x : VPos} {lk : Link} {st : List CallFrame},
      StackF6 p ws m F genv o μ x lk st ↔
        stackSkelB st = true ∧ CallersF6 p ws m F genv o μ x lk st
  | x, lk, [] => by
    simp only [stackSkelB, Bool.false_eq_true, false_and, iff_false]
    intro h; cases h
  | x, lk, [.env e] => by
    simp only [stackSkelB, CallersF6, and_true]
    exact ⟨fun h => by cases h; assumption, fun h => .bottom h⟩
  | x, lk, .env _ :: _ :: _ => by
    simp only [stackSkelB, Bool.false_eq_true, false_and, iff_false]
    intro h; cases h
  | x, lk, .fn fr :: st => by
    simp only [stackSkelB, CallersF6]
    constructor
    · intro h
      cases h with
      | caller hc hs =>
        obtain ⟨hk, hcs⟩ := stackF6_iff_skel.1 hs
        exact ⟨hk, _, _, hc, hcs⟩
    · rintro ⟨hk, xc, lkc, hc, hcs⟩
      exact .caller hc (stackF6_iff_skel.2 ⟨hk, hcs⟩)

/-- **`StackF6` from the skeleton and the callers** (the direction the instances use). -/
theorem stackF6_of_skel {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {st : List CallFrame} (h : stackSkelB st = true)
    (hc : CallersF6 p ws m F genv o μ x lk st) : StackF6 p ws m F genv o μ x lk st :=
  stackF6_iff_skel.2 ⟨h, hc⟩

/-- The L-decidable part of `ChainAt` at a configuration: the skeleton below a `.call`, a function
frame and a `.ret` above a frame; an acting environment frame is the start frame in exit
processing (`ChainAt`'s second env disjunct: these runs make no library call); the run's end
`.ret r []` is `ChainAt`'s second `.ret` disjunct. -/
def skelB : MCfg → Bool
  | (.call _ st, _) => stackSkelB st
  | (.exec (.fn _) st, _) => stackSkelB st
  | (.exec (.env e) st, _) => st.isEmpty && e.exit.isSome
  | (.ret _ [], _) => true
  | (.ret _ st, _) => stackSkelB st

/-- At an environment frame, `skelB` is `ChainAt`'s second disjunct, for every `μ` and `x`. -/
theorem chainAt_env_of_skel {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {e : EnvFrame} {st : List CallFrame} {s : St}
    (h : skelB (.exec (.env e) st, s) = true) :
    ChainAt p ws m F genv o μ x lk (.exec (.env e) st, s) := by
  simp only [skelB, Bool.and_eq_true, List.isEmpty_iff] at h
  exact Or.inr h

/-! ## Every reached configuration, as a check -/

/-- At `y`: `accessFree`, the skeleton, and a case (`caseB ≠ 0`) whenever `y` steps on. -/
def cfgB (m : Module) (o : Orc) (y : MCfg) : Bool :=
  y.2.accessFree && skelB y && ((step? m o y).isNone || caseB m y != 0)

/-- The run of `f` in at most `fuel` steps is closed and has `cfgB` everywhere. -/
def runOkB (m : Module) (f : FnId) (file : String) (o : Orc) (fuel : Nat) : Bool :=
  closedB m o (runG m f file o fuel) && (runG m f file o fuel).all (cfgB m o)

/-- What `runOkB` gives at every reached configuration. -/
structure ChainLFacts (m : Module) (o : Orc) (y : MCfg) : Prop where
  af : y.2.accessFree = true
  skel : skelB y = true
  cut : ∀ (y' : MCfg) (l' : List Event), machineT {} m o y = .ret l' (.inl y') →
    caseB m y ≠ 0 ∧ ChainCaseN m (caseB m y) y ∧ ∀ k, ChainCaseN m k y → k = caseB m y

theorem chainLFacts_of {m : Module} {f : FnId} {file : String} {o : Orc} {fuel : Nat}
    (h : runOkB m f file o fuel = true) :
    ∀ y, ReachL m f (argcArgsL file) o y → ChainLFacts m o y := by
  unfold runOkB at h
  simp only [Bool.and_eq_true] at h
  intro y hy
  have hc := List.all_eq_true.mp h.2 y (reachG_mem h.1 y hy)
  unfold cfgB at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨haf, hsk⟩, hcut⟩ := hc
  refine ⟨haf, hsk, fun y' l' hs => ?_⟩
  have h0 : caseB m y ≠ 0 := by
    rcases hcut with hn | hn
    · rw [step?_of_eq hs] at hn; cases hn
    · exact hn
  exact ⟨h0, chainCase_unique h0⟩

/-! ## `mainargs.ll` -/

open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM)

/-- The run's five configurations: start `.call`, `@main`'s terminator, the return into the start
frame, its exit processing, the end `.ret r []`. -/
theorem mainargs_cases : (runG mainargsM 0 "todo" oM 8).map (caseB mainargsM) = [4, 3, 6, 6, 0] := by
  decide +kernel

/-- **Every reached configuration of `mainargs.ll`** (at `oM`) has `accessFree`, the skeleton, and
each continuing step in exactly one case. -/
theorem mainargs_facts : ∀ y, ReachL mainargsM 0 (argcArgsL "todo") oM y → ChainLFacts mainargsM oM y :=
  chainLFacts_of (fuel := 8) (by decide +kernel)

/-! ### The mutation: the earlier `.ret` arm -/

/-- `ChainAt` with the **old** `.ret` arm (`RetF6 ∧ StackF6 st`, its earlier text), the other
arms as `ChainAt`'s. Stated here only. -/
def ChainAtOld (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) : MCfg → Prop
  | (.ret r st, s) => RetF6 p ws m F genv o μ x lk r s ∧ StackF6 p ws m F genv o μ x lk st
  | y => ChainAt p ws m F genv o μ x lk y

/-- `ChainF6` with the old `.ret` arm. -/
def ChainF6Old (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc)
    (sb : BlockId) (y : MCfg) : Prop :=
  ∃ (μ : MemMap) (x : VPos) (lk : Link), ChainCtx p ws m μ sb ∧ ChainAtOld p ws m F genv o μ x lk y

/-- Is the run's end. -/
def retNilB : MCfg → Bool
  | (.ret _ [], _) => true
  | _ => false

theorem mainargs_end_at : (LockEx.at? mainargsM "todo" oM 4).any retNilB = true := by
  decide +kernel

/-- **The `.ret` fix's mutation** (rule 6): `mainargs.ll`'s 5th reached configuration (index 4 of
`LockEx.at?`) is the run's end `.ret r []`. There the old arm fails for **every** program, witness,
`μ` and `x` (`StackF6` has no `[]` constructor), so `ChainF6Old` fails at a reached configuration:
the old invariant cannot hold there (the old `ChainStmt` itself would also need `ChainCtx`'s premises
at this program). The current arm holds there for every `μ` and `x`. -/
theorem chain_ret_nil_mainargs : ∃ r s,
    LockEx.at? mainargsM "todo" oM 4 = some (.ret r [], s) ∧
    ReachL mainargsM 0 (argcArgsL "todo") oM (.ret r [], s) ∧
    (∀ p ws F genv o μ x lk, ¬ ChainAtOld p ws mainargsM F genv o μ x lk (.ret r [], s)) ∧
    (∀ p ws F genv o sb, ¬ ChainF6Old p ws mainargsM F genv o sb (.ret r [], s)) ∧
    (∀ p ws F genv o μ x lk, ChainAt p ws mainargsM F genv o μ x lk (.ret r [], s)) := by
  have he := mainargs_end_at
  obtain ⟨oy, hy⟩ : ∃ oy, LockEx.at? mainargsM "todo" oM 4 = oy := ⟨_, rfl⟩
  rw [hy] at he
  rcases oy with _ | ⟨⟨_ | _ | ⟨r, _ | _⟩, s⟩⟩ <;> simp [retNilB] at he
  have hold : ∀ p ws F genv o μ x lk,
      ¬ ChainAtOld p ws mainargsM F genv o μ x lk (.ret r [], s) := by
    intro p ws F genv o μ x lk h
    simp only [ChainAtOld] at h
    cases h.2
  refine ⟨r, s, hy, LockEx.reach_at hy, hold, ?_, fun _ _ _ _ _ _ _ _ => ?_⟩
  · rintro p ws F genv o sb ⟨μ, x, lk, -, h⟩
    exact hold p ws F genv o μ x lk h
  · unfold ChainAt
    exact Or.inr rfl

/-! ## `ptr_callee_out.ll` -/

/-- `ptr_callee_out.ll`: `@main` (function 2) passes a pointer to
its `alloca` to `@put` (writes through it) and `@get` (reads it back). -/
def pcoM : Module := ll_file% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll"

/-- `oM`'s pattern for `ptr_callee_out.ll`: the `argv` ticks 6 and 7, then `@main`'s two `alloca`s
at ticks 8 and 9 (16-aligned, apart from the `argv` blocks), `0` elsewhere. -/
def oP : Orc :=
  ⟨fun n => if n = 6 then Equiv.Whole.F6.argvLow else if n = 7 then Equiv.Whole.F6.argvLow + 2^33
    else if n = 8 then 2^20 else if n = 9 then 2^20 + 64 else 0, fun _ => 0⟩

/-- The run's 19 configurations by case: two calls and two returns into `@main` (cases 4, 5),
instructions and terminators (2, 3), the return into the start frame and its exit (6). -/
theorem pco_cases : (runG pcoM 2 "todo" oP 40).map (caseB pcoM) =
    [4, 2, 2, 2, 4, 4, 2, 3, 5, 4, 4, 2, 2, 3, 5, 3, 6, 6, 0] := by
  decide +kernel

/-- **Every reached configuration of `ptr_callee_out.ll`** (at `oP`) has `accessFree`, the
skeleton, and each continuing step in exactly one case. -/
theorem pco_facts : ∀ y, ReachL pcoM 2 (argcArgsL "todo") oP y → ChainLFacts pcoM oP y :=
  chainLFacts_of (fuel := 40) (by decide +kernel)

/-- The start is reached (the run is not empty). -/
theorem pco_start : ∃ y, startG? pcoM 2 "todo" oP = some y ∧ ReachL pcoM 2 (argcArgsL "todo") oP y := by
  cases h : startG? pcoM 2 "todo" oP with
  | none => exact absurd h (by decide +kernel)
  | some y => exact ⟨y, rfl, reachG_start h⟩

end Equiv.Whole.ArgvStrChainExamples
