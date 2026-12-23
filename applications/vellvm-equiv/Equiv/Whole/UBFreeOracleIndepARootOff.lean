import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepABase
import Equiv.Whole.UBFreeOracleIndepBM4
import Equiv.Whole.UBFreeOracleIndepAEnvCase
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.RootsF4Walk
import Equiv.Whole.UBFreeOracleIndepAStepAlloc

/-!
# `malloc` roots stay at offset 0

The `free` step needs the pointer handed to `free` at offset 0 and with provenance:
`freeChecked_ren` (`UBFreeOracleIndepAStep.lean:397`) takes `hnp` (not `.noprov`) and `hoff`
(offset 0). Neither comes from `InvOwn4`; both come from `RootOff0`, a reached-configuration
invariant of LLVM2Lean's run in `UBFreeF4.Setting`.

**Why it holds.**
* `FragX.freeOk` (D-0042, `FragmentX.lean:681`; `Corr.freeOkD`, `FragmentF4.lean:328`): in F4 every
  `free` takes a local of `mallocRootsD d`, that is a `malloc` result, or a φ/`select` all of whose
  inputs are roots. No `getelementptr` result is a root.
* `malloc` (`heapAlloc`, `Libc/Stdlib.lean:25`, from `Mem.malloc`) returns null or a new block at
  offset 0, with provenance. A φ or `select` of roots is a root value, or poison.
* `realloc` (the other `freeChecked` site) is not an F4 declaration
  (`FragX.libDecls`, `FragmentX.lean:435`: `malloc`, `free`, `puts`, `putchar`).
* F4 has no `inttoptr` (`constL4`/`instL4`, `FragmentF4.lean:607-662`), and a root is never a
  `ptrtoint`/`inttoptr` result, so a root is never `.noprov`.

**Shape.** The roots are Vellvm locals; LLVM2Lean's frame holds them in the slots `CorrWith`'s
witness names (`FnWit.scopes`, `BlockRel`: block `l`'s scope is its first instruction's scope
followed by its code's slots, and the frame's environment is a prefix of it). `RootOff0W P ws m x`
asks, for the witness `ws`:
* every defined function's frame of `x` (running or suspended): every bound slot naming a root
  holds a `RootVal0` (`FrRootOff0`);
* every environment frame of `free` that acts: its first argument is a `RootVal0` (`EnvFree`);
* a pending call of `free` (`.call c st`): its first argument is a `RootVal0` (`CallOk`);
* a result coming back to a frame whose pending slot is a root is a `RootVal0` (`RetOk`).
`RootOff0 p m x` is `RootOff0W` at every witness of `CorrWith _ (lower p) m`, and `rootOff0_stmt`
asks it of every reached configuration, with `invOwn4_stmt`'s binders.

**Consumers.**
* `UBFreeOracleIndepAStepAlloc` carries `FreeArgOff0Stmt`. `FreeArgOff0`/`FreeArgOff0Stmt`
  are `UBFreeOracleIndepAStepAlloc`'s definitions, exported here (one copy; AFinal consumes them),
  and `freeArgOff0_of_rootOff0 : rootOff0_stmt → FreeArgOff0Stmt` plugs in.
  `freeArgNoprov_of_rootOff0` gives `hnp` the same way.
* `.compose` takes `rootOff0_stmt` as a named reached-state hypothesis.

**Assembly.** `rootOff0_of_reach`: the six RootOff0-specific cases (`StartCase0` … `EnvResumeCase0`,
the transitions of `UBFreeOracleIndepAReach`, whose `InvOwn4` cases are not reused) give
`rootOff0_stmt`, by induction on `ReachL`.

**Rule 6.** `rootoff_ok.ll` (`%p = malloc 16; free %p`) is the instance: in `Setting`
(`setting_ok`). `rootoff_gep.ll` (`free` of `getelementptr i8, ptr %p, i64 8`) is the mutation: it
is outside F4 by `freeOkD` (`not_inF4_gep`), and its run reaches `free`'s environment frame with the
argument at offset 8 (`rootoff_gep_mut`), so the premise that excludes it is needed.

**Status: proved**. This file proves the assembly `rootOff0_of_reach`, the two
corollaries, the rule-6 pair and five of the six cases (`startCase0`, `initCase0`, `envStepCase0`,
`fnResumeCase0`, `envResumeCase0`). The sixth, `FnStepCase0`, is `fnStepCase0` in
`UBFreeOracleIndepARootOffFnAssembly`, which also states the unconditional
`rootOff0 : rootOff0_stmt` and `freeArgOff0 : FreeArgOff0Stmt`.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOff

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepAReach
  Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAEnvCase

set_option autoImplicit false

/-! ## The invariant -/

/-- **A root value**: a pointer with provenance at offset 0 (null included), or anything that is
not a pointer with provenance, except a pointer without provenance (`.noprov`). Poison counts. -/
def RootVal0 (v : Val) : Prop :=
  (∀ q, v = .ptr (.val q) → q.off = 0) ∧ ∀ a r sl ts, v ≠ .ptr (.noprov a r sl ts)

/-- **Slot `n` of block `l` of the defined function `f` is the Vellvm local `i`**, in the witness
`ws` of `CorrWith` (`FnWit.scopes`: the terminator's scope of block `l`, whose prefix is the
frame's environment at any `pc`). -/
def SlotName (ws : List Equiv.Corr.FnWit) (f : FnId) (l n : Nat) (i : Equiv.Corr.LocalId) : Prop :=
  ∃ w sc, ws[f]? = some w ∧ w.scopes[l]? = some sc ∧ sc[n]? = some (some i)

/-- **A defined function's frame keeps its roots at offset 0**: every bound slot that names a local
of `mallocRootsD d` (`d` the frame's definition) holds a `RootVal0`. -/
def FrRootOff0 (P : Equiv.Corr.VProg) (ws : List Equiv.Corr.FnWit) (fr : FnFrame) : Prop :=
  ∀ d, P.m_definitions[fr.fn]? = some d → ∀ n i, SlotName ws fr.fn fr.blk n i →
    i ∈ Equiv.Corr.mallocRootsD d → ∀ v, fr.env[n]? = some v → RootVal0 v

/-- **An acting environment frame of `free` has a root argument.** -/
def EnvFree (m : Module) (e : EnvFrame) : Prop :=
  e.exit = none → ∀ dc, m.decls[e.decl]? = some dc → dc.name = "free" →
    ∀ v, e.args.head? = some v → RootVal0 v

/-- The frames of a machine state: the running one, if any, and the suspended ones. -/
def frames : MState CallTarget CallFrame Ret → List CallFrame
  | .call _ st => st
  | .exec fr st => fr :: st
  | .ret _ st => st

/-- One frame's clause: `FrRootOff0` for a defined function's, `EnvFree` for an environment's. -/
def FrOk (P : Equiv.Corr.VProg) (ws : List Equiv.Corr.FnWit) (m : Module) : CallFrame → Prop
  | .fn fr => FrRootOff0 P ws fr
  | .env e => EnvFree m e

/-- **A pending call of `free` has a root argument** (it becomes the environment frame's `args`,
`init`'s `.decl` arm). -/
def CallOk (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .call c _ => ∀ d, c.code = .decl d → ∀ dc, m.decls[d]? = some dc → dc.name = "free" →
      ∀ v, c.args.head? = some v → RootVal0 v
  | _ => True

/-- **A result coming back into a root slot is a root value**: the pending call's result fills
slot `fr.env.size` (`fnResume` pushes it), so if that slot names a root, the result is a
`RootVal0`. -/
def RetOk (P : Equiv.Corr.VProg) (ws : List Equiv.Corr.FnWit) :
    MState CallTarget CallFrame Ret → Prop
  | .ret (.ret v) (.fn fr :: _) => ∀ d, P.m_definitions[fr.fn]? = some d → ∀ i,
      SlotName ws fr.fn fr.blk fr.env.size i → i ∈ Equiv.Corr.mallocRootsD d → RootVal0 v
  | _ => True

/-- **`RootOff0` at the witness `ws`.** -/
def RootOff0W (P : Equiv.Corr.VProg) (ws : List Equiv.Corr.FnWit) (m : Module) (x : MCfg) : Prop :=
  (∀ fr ∈ frames x.1, FrOk P ws m fr) ∧ CallOk m x.1 ∧ RetOk P ws x.1

/-- **`RootOff0 p m x`**: `RootOff0W` at every witness of `CorrWith _ (lower p) m`. -/
def RootOff0 (p : Equiv.Fragment.Prog) (m : Module) (x : MCfg) : Prop :=
  ∀ ws, Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m → RootOff0W (Equiv.Corr.lower p) ws m x

/-- **(statement)** Every configuration reached by LLVM2Lean's run in `UBFreeF4.Setting` at a
`LibOk` oracle satisfies `RootOff0` (`invOwn4_stmt`'s binders). -/
def rootOff0_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → ∀ f args, startL m file = some (f, args) →
    ∀ o, LibOk m file o → ∀ x, ReachL m f args o x → RootOff0 p m x

/-! ## The consumer's form -/

/-! **`free`'s argument at offset 0** (`FreeArgOff0`) and its reached-state form
(`FreeArgOff0Stmt`) are `Equiv.Whole.UBFreeOracleIndepAStepAlloc`'s definitions, the ones
AFinal consumes. The names here are exported aliases of the one copy. -/
export Equiv.Whole.UBFreeOracleIndepAStepAlloc (FreeArgOff0 FreeArgOff0Stmt)

/-- **`free`'s argument is not `.noprov`** at an acting environment frame of `free` (`hnp`). -/
def FreeArgNoprov (m : Module) (x : MCfg) : Prop :=
  ∀ e st, x.1 = .exec (.env e) st → e.exit = none → ∀ dc, m.decls[e.decl]? = some dc →
    dc.name = "free" → ∀ a r sl ts, e.args.head? ≠ some (.ptr (.noprov a r sl ts))

/-- A `Setting` has a witness (`CorrP p m` is `Corr (lower p) m ∧ …`, `Corr` is `∃ ws, CorrWith`). -/
theorem ws_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (h : UBFreeF4.Setting p m file) : ∃ ws, Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m :=
  h.2.2.1.1

theorem envFree_of_rootOff0 {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hset : UBFreeF4.Setting p m file) {x : MCfg} (h : RootOff0 p m x) {e : EnvFrame}
    {st : List CallFrame} (hx : x.1 = .exec (.env e) st) : EnvFree m e := by
  obtain ⟨ws, hws⟩ := ws_of_setting hset
  have := (h ws hws).1 (.env e) (by rw [hx]; exact List.mem_cons_self ..)
  exact this

/-- **(b)**: `rootOff0_stmt` gives `FreeArgOff0Stmt`. -/
theorem freeArgOff0_of_rootOff0 (h : rootOff0_stmt) : FreeArgOff0Stmt := by
  intro p m file hset f args hst o hlib x hx e st hxe hex dc hdc hn q hq
  exact (envFree_of_rootOff0 hset (h p m file hset f args hst o hlib x hx) hxe hex dc hdc hn _ hq).1
    q rfl

/-- **`hnp`**: `rootOff0_stmt` gives `FreeArgNoprov` at every reached configuration. -/
theorem freeArgNoprov_of_rootOff0 (h : rootOff0_stmt) :
    ∀ p m file, UBFreeF4.Setting p m file → ∀ f args, startL m file = some (f, args) →
      ∀ o, LibOk m file o → ∀ x, ReachL m f args o x → FreeArgNoprov m x := by
  intro p m file hset f args hst o hlib x hx e st hxe hex dc hdc hn a r sl ts hq
  exact (envFree_of_rootOff0 hset (h p m file hset f args hst o hlib x hx) hxe hex dc hdc hn _ hq).2
    a r sl ts rfl

/-! ## The cases (RootOff0-specific; `UBFreeOracleIndepAReach`'s transitions) -/

/-- The setting of `rootOff0_stmt` at a witness: `InSetting`'s with the program and `ws` named. -/
def InSetting0 (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : Module) (f : FnId)
    (args : M (List Val)) (o : Orc) : Prop :=
  ∃ file, UBFreeF4.Setting p m file ∧ startL m file = some (f, args) ∧ LibOk m file o ∧
    Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m

/-- **The set-up**: `main`'s call above the start frame. -/
def StartCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.call c rootStack, s)

/-- **A call starts** (`init`). -/
def InitCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ c st s, ReachL m f args o (.call c st, s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.call c st, s) →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        RootOff0W (Equiv.Corr.lower p) ws m (.exec fr st, s')

/-- **A defined function's frame steps** (`fnStep`). -/
def FnStepCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.exec (.fn fr) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → RootOff0W (Equiv.Corr.lower p) ws m (x', s')

/-- **An environment frame steps** (`envStep`). -/
def EnvStepCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.exec (.env e) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → RootOff0W (Equiv.Corr.lower p) ws m (x', s')

/-- **A result comes back to a defined function's frame** (`fnResume`). -/
def FnResumeCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.ret r (.fn fr :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → RootOff0W (Equiv.Corr.lower p) ws m (x', s')

/-- **A result comes back to an environment frame** (`EnvFrame.resume`). -/
def EnvResumeCase0 : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.ret r (.env e :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → RootOff0W (Equiv.Corr.lower p) ws m (x', s')

/-! ## The assembly -/

/-- **`rootOff0_stmt` from the six cases**, by induction on `ReachL` (as `invOwn4_of_reach`). -/
theorem rootOff0_of_reach (hS : StartCase0) (hI : InitCase0) (hF : FnStepCase0)
    (hE : EnvStepCase0) (hR : FnResumeCase0) (hER : EnvResumeCase0) : rootOff0_stmt := by
  intro p m file hset f args hst o hlib x hx ws hws
  have hC : InSetting0 p ws m f args o := ⟨file, hset, hst, hlib, hws⟩
  induction hx with
  | start h => exact hS p ws m f args o hC _ _ _ h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, h2⟩ := run_map_ok h
      cases h2
      exact hI p ws m f args o hC cc st s hx ih l fr s' h1
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hF p ws m f args o hC fr st s hx ih l y s' h1 c' h2
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hE p ws m f args o hC e st s hx ih l y s' h1 c' h2
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hR p ws m f args o hC r fr st s hx ih l y s' h1 c' h2
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hER p ws m f args o hC r e st s hx ih l y s' h1 c' h2

/-! ## Proved cases -/

/-- **`StartCase0`**: after `main`'s set-up the pending call is to `main`'s own function
(`setup_code`: `c.code = .fn f`), so `CallOk` is vacuous; the start stack's only frame is
`EnvFrame.start`, whose `exit` is `some .main`; and no result is pending. -/
theorem startCase0 : StartCase0 := by
  intro p ws m f args o ⟨file, hset, hst, hlib, hws⟩ l c s hr
  obtain ⟨fn, -, ha⟩ := Equiv.Whole.UBFreeOracleIndepARoute.startL_fn hst
  have h1 := (Equiv.Whole.UBFreeOracleIndepB.setup_code m f ha).run (o := o) (s := St.init) rfl
  rw [hr] at h1
  refine ⟨?_, ?_, trivial⟩
  · intro fr hfr
    simp only [frames, rootStack, List.mem_singleton] at hfr
    subst hfr
    intro hex
    simp [EnvFrame.start] at hex
  · intro d hd
    rw [h1.1] at hd
    cases hd

/-- **`EnvResumeCase0`**: `EnvFrame.resume` keeps the stack below. The start frame taking
`main`'s result sets `exit := some _` (so `EnvFree` is vacuous), the other `.ret` arms keep `e`,
and `.unwind` passes up; no call or root result is pending afterwards. -/
theorem envResumeCase0 : EnvResumeCase0 := by
  intro p ws m f args o _ r e st s _ hI l y s' hrun x' hk
  have hst : ∀ fr ∈ st, FrOk (Equiv.Corr.lower p) ws m fr :=
    fun fr h => hI.1 fr (List.mem_cons_of_mem _ h)
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      refine ⟨?_, trivial, trivial⟩
      intro fr hfr
      rcases List.mem_cons.1 hfr with rfl | h
      · intro hex; simp at hex
      · exact hst fr h
    · rw [SemM.run_pure] at hrun; cases hrun
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨fun fr hfr => hI.1 fr hfr, trivial, trivial⟩
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [SemM.run_pure] at h6; cases h6
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨fun fr hfr => hI.1 fr hfr, trivial, trivial⟩
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

theorem rootVal0_poison : RootVal0 (.ptr .poison) := by
  refine ⟨fun _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> cases h

theorem rootVal0_vec (vs : List Val) : RootVal0 (.vec vs) := by
  refine ⟨fun _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> cases h

section
variable [Who]

/-- `applyPoison {}` keeps a root value a root value (a pointer is kept or poisoned; a vector
stays a vector). -/
theorem rets_applyPoison0 (v : Val) :
    Rets (fun w => RootVal0 v → RootVal0 w) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind_of (Q := fun _ => True) (fun _ _ _ _ _ _ => trivial) fun ws _ =>
      Rets.pure fun _ => rootVal0_vec ws
  | ptr p =>
    simp only [ValMd.applyPoison]
    rw [Equiv.Whole.UBFreeOracleIndepB.applyLeaf_empty_ptr]
    intro o s l a s' h hv
    rw [run_memRead] at h
    cases h
    split
    · exact hv
    · exact rootVal0_poison
  | int n x =>
    simp only [ValMd.applyPoison]
    rw [Equiv.Whole.UBFreeOracleIndepB.applyLeaf_empty_int']
    exact Rets.pure id
  | _ => simp only [ValMd.applyPoison]; exact Rets.pure id

/-- The F4 call result check keeps a root value a root value. -/
theorem rets_checkAttrsAll0 (v : Val) :
    Rets (fun w => RootVal0 v → RootVal0 w) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [Equiv.Whole.UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Rets.bind_of (rets_applyPoison0 v) fun a ha => Rets.bind_of (rets_applyPoison0 a) fun b hb =>
    fun o s l c s' h hv => rets_applyPoison0 b o s l c s' h (hb (ha hv))

end

/-- A frame that pushes one slot onto `fr`'s environment, in the same function and block, keeps
`FrRootOff0` when the pushed value is a root value whenever its slot names a root. -/
theorem frRootOff0_push {P : Equiv.Corr.VProg} {ws : List Equiv.Corr.FnWit} {fr fr' : FnFrame}
    (h : FrRootOff0 P ws fr) (hfn : fr'.fn = fr.fn) (hblk : fr'.blk = fr.blk) {w : Val}
    (henv : fr'.env = fr.env.push w)
    (hw : ∀ d, P.m_definitions[fr.fn]? = some d → ∀ i, SlotName ws fr.fn fr.blk fr.env.size i →
      i ∈ Equiv.Corr.mallocRootsD d → RootVal0 w) : FrRootOff0 P ws fr' := by
  intro d hd n i hn hi v hv
  rw [hfn] at hd; rw [hfn, hblk] at hn
  rw [henv] at hv
  by_cases hlt : n < fr.env.size
  · rw [Array.getElem?_push_lt hlt] at hv
    exact h d hd n i hn hi v (by rw [Array.getElem?_eq_getElem hlt]; exact hv)
  · by_cases heq : n = fr.env.size
    · subst heq
      rw [Array.getElem?_push_eq] at hv
      cases hv
      exact hw d hd i hn hi
    · rw [Array.getElem?_eq_none (by simp; omega)] at hv
      cases hv

/-- **`FnResumeCase0`**: a value returned into a reached caller (`FrameF4`, no unwind, by
`UBFreeOracleIndepAStack.resumeF4_of_reach`) is pushed after `checkAttrsAll` (three
`applyPoison {}`), which keeps a root value or poisons it; `RetOk` gives the root value when the
pushed slot names a root. Hiding the frame changes only memory. -/
theorem fnResumeCase0 : FnResumeCase0 := by
  intro p ws m f0 args0 o hC r fr st s hR hI l y s' hr x' hx
  letI : Who := Who.main
  obtain ⟨file, hset, hst, hlib, -⟩ := hC
  obtain ⟨hF, hnu⟩ := Equiv.Whole.UBFreeOracleIndepAStack.resumeF4_of_reach m f0 args0 o
    ⟨p, file, hset, hst, hlib⟩ r fr st s hR
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hfr : FrRootOff0 (Equiv.Corr.lower p) ws fr := hI.1 (.fn fr) (List.mem_cons_self ..)
  have hst' : ∀ c ∈ st, FrOk (Equiv.Corr.lower p) ws m c :=
    fun c hc => hI.1 c (List.mem_cons_of_mem _ hc)
  unfold fnResume at hr
  rw [hcc, releaseCopies_zero, pure_bind] at hr
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf] at hr
    obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
    cases h1
  | some fn =>
    rw [func?_of hf, pure_bind] at hr
    cases r with
    | unwind e => exact absurd rfl (hnu e)
    | ret v =>
      have hret := hI.2.2
      simp only [RetOk] at hret
      dsimp only at hr
      rw [hcr, hcl, Equiv.Whole.UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk'] at hr
      have key : ∀ {s0 : St} {l0 : List Event} (g : Val → M (CallFrame ⊕ Ret)),
          (∀ w o1 s1 l1 y1 s2, (g w).run o1 s1 = .ret l1 (.ok y1, s2) →
            ∃ fr' : FnFrame, y1 = .inl (.fn fr') ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧
              fr'.env = fr.env.push w) →
          ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 = .ret l0 (.ok y, s') →
          RootOff0W (Equiv.Corr.lower p) ws m (x', s') := by
        intro s0 l0 g hg hr0
        obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        have hw := rets_checkAttrsAll0 v o s0 l1 w s1 h1
        obtain ⟨fr', rfl, hfn, hblk, henv⟩ := hg w o s1 l2 y s' h2
        simp only [retK, Sum.inl.injEq] at hx
        subst hx
        refine ⟨?_, trivial, trivial⟩
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact frRootOff0_push hfr hfn hblk henv fun d hd i hn hi => hw (hret d hd i hn hi)
        · exact hst' c hc
      have hg : ∀ (fr' : FnFrame), ∀ (o1 : Orc) (s1 : St) (l1 : List Event) (y1 : CallFrame ⊕ Ret) (s2 : St),
          ((pure (Sum.inl (CallFrame.fn fr')) : M (CallFrame ⊕ Ret))).run o1 s1 = .ret l1 (.ok y1, s2) →
          y1 = .inl (.fn fr') := by
        intro fr' o1 s1 l1 y1 s2 h2
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        exact h2.2.1.symm
      simp only at hr
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        refine key _ ?_ h2
        intro w o1 s1 l1 y1 s2 h
        exact ⟨_, hg _ o1 s1 l1 y1 s2 h, rfl, rfl, rfl⟩
      · refine key _ ?_ hr
        intro w o1 s1 l1 y1 s2 h
        exact ⟨_, hg _ o1 s1 l1 y1 s2 h, rfl, rfl, rfl⟩

section
variable [Who]

/-- **A finished `initFn`**: the frame is `f`'s entry block, and each of its slots is a parameter
slot (below `fn.ty.params.length`). -/
theorem initFn_slots (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) {args : List Val} {o : Orc} {s s' : St} {l : List Event}
    {fr : FnFrame} (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    fr.fn = f ∧ fr.blk = 0 ∧ ∀ i v, fr.env[i]? = some v → i < fn.ty.params.length := by
  unfold initFn at h
  simp only [func?_of hf, pure_bind] at h
  split at h
  · rename_i hlen
    obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
    obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
    obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
    obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hr1 := UBFreeOracleIndepAReachInit.rets_mapM_mem (R := fun _ _ => True) _
      (fun x _ => Rets.bind_of (Q := fun _ => True) (fun _ _ _ _ _ _ => trivial)
        fun _ _ => fun _ _ _ _ _ _ => trivial) o s l1 args1 s1 h1
    have hr7 := UBFreeOracleIndepAReachInit.rets_bindRoots cfg _ fn.paramAttrs args1 o s5 l7 args2
      s7 h7
    refine ⟨rfl, rfl, fun i v hv => ?_⟩
    simp only [Env.getElem?_jump, Array.size_empty, Nat.min_self, Nat.lt_irrefl, ite_false,
      Nat.sub_zero] at hv
    obtain ⟨u, hu, -⟩ := hr7 i v hv
    obtain ⟨x, hx, -⟩ := hr1 i u hu
    have hi : i < (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).length :=
      (List.getElem?_eq_some_iff.1 hx).1
    simp only [List.length_zip] at hi
    have : args.length = fn.ty.params.length := by simpa using hlen
    omega
  · obtain ⟨l1, u1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    have : (throwIllFormed "call: argument count" : M Unit).run o s =
        .ret [] (.error (.illFormed "call: argument count"), s) := rfl
    rw [this] at h1; cases h1

end

/-- A local defined by a block (a φ or a code entry's result) is in its `blockDefs`. -/
theorem mem_blockDefs_of_shape {b : Equiv.Corr.VBlock} {x : Equiv.Corr.LocalId}
    (h : x ∈ Equiv.Corr.phiIds b.blk_phis ∨
      ∃ ins md, ((Vellvm.Syntax.LLVMAst.instr_id.IId x, ins), md) ∈ b.blk_code ∧
        RootsF4Walk.RootShape ins) : x ∈ Equiv.Corr.blockDefs b := by
  unfold Equiv.Corr.blockDefs
  rcases h with h | ⟨ins, md, hm, -⟩
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ (List.mem_filterMap.2 ⟨some x, ?_, rfl⟩)
    exact List.mem_map.2 ⟨_, hm, rfl⟩

/-- **No parameter is a root**: a local of `mallocRootsD d` is defined by a block, and blocks
define no argument (`Scope.ssa`). -/
theorem not_root_arg {m : Module} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : Equiv.Corr.FuncRel m w d fn) {x : Equiv.Corr.LocalId} (hx : x ∈ d.df_args) :
    x ∉ Equiv.Corr.mallocRootsD d := by
  letI : Who := Who.main
  intro hr
  obtain ⟨S, hS⟩ := RootsF4Walk.mallocRootsD_def d hr
  obtain ⟨b, hb, hsh⟩ := RootsF4Walk.mallocStepD_def _ S hS
  exact (Scope.ssa hR).2.2.1 b hb x (mem_blockDefs_of_shape hsh) hx

/-- **`InitCase0`**: entering a defined function binds only parameter slots of the entry block,
none of which names a root (`not_root_arg`); entering a declaration makes an environment frame
with the pending call's arguments, so `CallOk` gives `EnvFree`. The stack below is unchanged. -/
theorem initCase0 : InitCase0 := by
  intro p ws m f0 args0 o hC c st s _ hI l fr s' hr
  letI : Who := Who.main
  obtain ⟨file, hset, hst, hlib, hws⟩ := hC
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting ⟨p, file, hset, hst, hlib⟩
  have hst' : ∀ c ∈ st, FrOk (Equiv.Corr.lower p) ws m c := hI.1
  have hcall := hI.2.1
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init at hr
    dsimp only at hr
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf] at hr
      obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
      cases h1
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, UBFreeOracleIndepB.varargs_of_InF4L hm hfn,
        Bool.false_eq_true, ite_false] at hr
      have key : ∀ {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m f args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o s0 = .ret l0 (.ok fr, s') →
          RootOff0W (Equiv.Corr.lower p) ws m (.exec fr st, s') := by
        intro s0 l0 hr0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, rfl, rfl⟩ := h2
        obtain ⟨hfn0, hblk0, hsl⟩ := initFn_slots {} m f fn site hf h1
        refine ⟨?_, trivial, trivial⟩
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · intro d hd n i hn hi v hv
          obtain ⟨d', w', hd', hw', hR, -⟩ := Scope.of_corrWith hws hf
          obtain ⟨w, sc, hw, hsc, hi'⟩ := hn
          rw [hfn0] at hd hw
          rw [hd] at hd'; cases hd'
          rw [hw] at hw'; cases hw'
          rw [hblk0] at hsc
          have hlt := hsl n v hv
          obtain ⟨b, hb⟩ := Scope.block_of_scope hR hsc
          obtain ⟨vb, -, hsc0⟩ := Scope.scope_entry hR hb
          rw [hsc] at hsc0; cases hsc0
          have hlen := hR.len
          have hn' : n < d.df_args.length := by omega
          rw [List.getElem?_append_left (by simpa using hn'), List.getElem?_map,
            List.getElem?_eq_getElem hn'] at hi'
          simp only [Option.map_some, Option.some.injEq] at hi'
          subst hi'
          exact absurd hi (not_root_arg hR (List.getElem_mem hn'))
        · exact hst' c hc
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
        cases h1
      · exact key hr
  | decl d =>
    unfold IR.init at hr
    dsimp only at hr
    obtain ⟨l1, dc, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
    obtain ⟨-, rfl, rfl⟩ := h2
    refine ⟨?_, trivial, trivial⟩
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · intro _ dc' hdc' hname v hv
      exact hcall d rfl dc' hdc' hname v hv
    · exact hst' c hc
  | block _ _ =>
    unfold IR.init at hr
    cases hr

/-! ## `EnvStepCase0`

Exit processing at a reached environment frame has no handler
(`UBFreeOracleIndepAEnvFacts.handlers_of_reach`), so it returns the entry function's result
`v`. `RetOk` holds there because the frame is the start frame at the stack's bottom (`BotL`,
`botL_of_reach`): no function frame waits below it. A built-in's `.ret v` is a root value
(`builtin_root`: `malloc` gives `Ptr.null` or a fresh block at offset 0; `free`, `puts` and
`putchar` give `void` or an integer). Every other arm keeps the frame's declaration and
arguments. -/

/-- **Not the start frame's kind**: a function frame, or an environment frame that neither waits
for nor holds the entry function's result. -/
def NotLow : CallFrame → Prop
  | .fn _ => True
  | .env e => ∀ h, e.exit = some h → ∃ c, h = .status c

/-- **Only the bottom frame can be the start frame's kind.** -/
def BotL : List CallFrame → Prop
  | [] => True
  | f :: st => (st ≠ [] → NotLow f) ∧ BotL st

/-- What a frame step pushes or continues with is not the start frame's kind. -/
def StepNL : StepRes → Prop
  | .inl f => NotLow f
  | .inr (.inl _) => True
  | .inr (.inr (_, f)) => NotLow f

section
variable [Who]

theorem rets_takeJumpNL (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Rets NotLow (takeJump fn fr ρ vis pushed j : M CallFrame) := by
  unfold takeJump
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial

/-- A walk proving `StepNL` of a function frame's step. -/
macro "nl_walk" : tactic => `(tactic| repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact UBFreeOracleIndepAStack.rets_mono (UBFreeOracleIndepAStack.rets_leave _ _ _)
        fun y hy => by subst hy; trivial
    | exact Rets.bind_of (rets_takeJumpNL _ _ _ _ _ _) fun x hx => Rets.pure hx
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)))

theorem rets_fnStepNL (cfg : SemCfg) {m : Module} (hm : Equiv.Corr.InF4L m) (fr : FnFrame) :
    Rets StepNL (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (UBFreeOracleIndepAStack.rets_func? m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (UBFreeOracleIndepAStack.rets_block? fn fr.blk) fun b hb => ?_
  obtain ⟨-, hterm⟩ := UBFreeOracleIndepAStack.blockL4_of hm hfn hb
  dsimp only
  split
  · refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · split
      all_goals
        first
        | (refine Rets.bind fun _ => Rets.pure trivial)
        | (refine Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial)
  · nl_walk
  · nl_walk
  · split
    next => exact Rets.bind_of (rets_takeJumpNL _ _ _ _ _ _) fun x hx => Rets.pure hx
    next =>
      refine Rets.bind fun _ => Rets.bind fun _ => ?_
      exact Rets.bind_of (rets_takeJumpNL _ _ _ _ _ _) fun x hx => Rets.pure hx
    next =>
      refine Rets.bind fun _ => Rets.bind fun _ => ?_
      exact Rets.bind_of (rets_takeJumpNL _ _ _ _ _ _) fun x hx => Rets.pure hx
    next =>
      exact UBFreeOracleIndepAStack.rets_mono (UBFreeOracleIndepAStack.rets_leave _ _ _)
        fun y hy => by subst hy; trivial
    next =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact UBFreeOracleIndepAStack.rets_mono (UBFreeOracleIndepAStack.rets_leave _ _ _)
        fun y hy => by subst hy; trivial
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hterm
      simp [Equiv.Corr.termL4] at hterm

theorem rets_fnResumeNL (m : Module) (fr : FnFrame) (r : Ret) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c → NotLow c) (fnResume m fr r : M _) := by
  unfold fnResume
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure (fun c hc => by cases hc <;> trivial)
    | exact Rets.bind_of (rets_takeJumpNL _ _ _ _ _ _) fun x hx =>
        Rets.pure fun c hc => by cases hc; exact hx
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

theorem rets_initNL (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Rets NotLow (init cfg m c : M CallFrame) := by
  unfold IR.init
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure (fun h hh => by cases hh)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

theorem rets_envStepNL (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) (hex : e.exit = none) : Rets StepNL (envStep cfg m e : M StepRes) := by
  unfold envStep
  rw [hex]
  dsimp only
  cases hd : m.decls[e.decl]? with
  | none =>
    have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
      unfold Module.decl?; rw [hd]
    rw [this]
    exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
  | some dc =>
    obtain ⟨f, hb, -⟩ := hdb _ _ hd
    have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
    rw [this, pure_bind, hb]
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (by simp [StepNL, NotLow, hex])
      | exact rets_mono (UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
          fun y hy => by subst hy; intro h hh; injection hh with hh; exact ⟨_, hh.symm⟩
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

end

theorem rets_exitStepNL [Who] (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets (fun y : StepRes => (∀ f, y ≠ .inl f) ∧ ∀ c f, y = .inr (.inr (c, f)) → f = .env e)
      (exitStep m e how : M StepRes) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure (by refine ⟨fun f h => ?_, fun c f h => ?_⟩ <;> cases h <;> rfl)
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

theorem rets_envResumeNL [Who] (e : EnvFrame) (r : Ret) :
    Rets (fun y : CallFrame ⊕ Ret => ∀ c, y = .inl c → c = .env e ∨ e.exit = some .main)
      (EnvFrame.resume e r : M _) := by
  unfold EnvFrame.resume
  cases r with
  | ret v =>
    dsimp only
    cases hx : e.exit with
    | none =>
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure (fun c hc => by cases hc; exact .inl rfl)
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))
    | some h =>
      cases h with
      | main => exact Rets.bind fun _ => Rets.pure fun c hc => .inr rfl
      | ret w => exact Rets.pure fun c hc => by cases hc; exact .inl rfl
      | status w => exact Rets.pure fun c hc => by cases hc; exact .inl rfl
  | unwind q =>
    dsimp only
    repeat (first
      | exact Rets.throw _
      | exact Rets.pure (fun c hc => by cases hc)
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only))

/-- **`BotL` along `ReachL`**: the start frame (`exit = some .main`, later `some (.ret v)`) stays at
the stack's bottom; every frame pushed above it is a function frame or an environment frame acting
or exiting with a status. -/
theorem botL_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) {x : MCfg} (hx : ReachL m f args o x) : BotL (frames x.1) := by
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  obtain ⟨p, file, hs, -, -⟩ := hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  induction hx with
  | start h => exact ⟨fun h => absurd rfl h, trivial⟩
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h, ih with
    | .call cc st, h, ih =>
      obtain ⟨fr, h1, he⟩ := run_map_ok h
      cases he
      exact ⟨fun _ => rets_initNL {} m cc _ _ _ _ _ h1, ih⟩
    | .exec (.fn fr) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy := rets_fnStepNL {} hm fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ⟨fun _ => hy, ih.2⟩
      · exact ih.2
      · exact ⟨fun _ => hy, ih.2⟩
    | .exec (.env e) st, h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      change (envStep {} m e : M StepRes).run _ _ = _ at h1
      cases hex : e.exit with
      | some how =>
        have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
          unfold envStep; simp only [hex]
        rw [hE] at h1
        have hy := rets_exitStepNL m e how _ _ _ _ _ h1
        rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
        · exact absurd rfl (hy.1 fr')
        · exact ih.2
        · rw [hy.2 cc susp rfl]; exact ih
      | none =>
        have hy := rets_envStepNL {} hdb e hex _ _ _ _ _ h1
        rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
        · exact ⟨fun _ => hy, ih.2⟩
        · exact ih.2
        · exact ⟨fun _ => hy, ih.2⟩
    | .ret r [], h, _ =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy := rets_fnResumeNL m fr r _ _ _ _ _ h1
      rcases y with c | r' <;> cases he
      · exact ⟨fun _ => hy c rfl, ih.2⟩
      · exact ih.2
    | .ret r (.env e :: st), h, ih =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy := rets_envResumeNL e r _ _ _ _ _ h1
      rcases y with c | r' <;> cases he
      · rcases hy c rfl with rfl | hm
        · exact ih
        · cases st with
          | nil => exact ⟨fun h => absurd rfl h, trivial⟩
          | cons g st =>
            obtain ⟨c0, hc0⟩ := ih.1 (List.cons_ne_nil _ _) .main hm
            cases hc0
      · exact ih.2

theorem rootVal0_int (n : Nat) (x : PVal n) : RootVal0 (.int n x) := by
  refine ⟨fun _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> cases h

theorem rootVal0_unit : RootVal0 .unit := by
  refine ⟨fun _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> cases h

/-- `Mem.malloc` returns null or a fresh block's pointer: offset 0 either way. -/
theorem malloc_off0 {mm mm' : Mem} {fam : Fam} {size align : Nat} {sc : Bool} {c : Nat} {q : Ptr}
    (h : mm.malloc fam size align sc c = .ok (q, mm')) : q.off = 0 := by
  unfold Mem.malloc at h
  split at h
  · cases h; rfl
  · unfold Mem.alloc at h
    split at h
    · have := congrArg Prod.fst (Except.ok.inj h)
      simp only [Mem.newBlock] at this
      rw [← this]
    · cases h

section
variable [Who]

theorem rets_outEnd0 (e : EnvFrame) :
    Rets (fun x : Option Libc.Res => ∀ r, x = some r → ∀ v, r = .ret v → RootVal0 v)
      (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?
  refine Rets.bind fun k => ?_
  split <;> exact Rets.pure (by intro r hr v hv; simp_all)

theorem rets_stdio0 (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (as : List Val)
    (hf : f = .puts ∨ f = .putchar) :
    Rets (fun r : Libc.Res => ∀ v, r = .ret v → RootVal0 v)
      (Libc.execStdio {} f e dc as : M Libc.Res) := by
  unfold Libc.execStdio
  split
  · refine Rets.bind fun _ => Rets.bind fun bs => Rets.bind_of (rets_outEnd0 e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact rootVal0_int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact rootVal0_int _ _
  · refine Rets.bind fun _ => Rets.bind_of (rets_outEnd0 e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact rootVal0_int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact rootVal0_int _ _
  · exfalso; simp at hf
  · exact Rets.throw _

end

/-- **An F4 built-in's own run returns a root value.** -/
theorem builtin_root {m : Module} {e : EnvFrame} {dc : Decl} {fn : Libc.Fn} {as : List Val} {o : Orc}
    {s s2 : St} {l : List Event} {r : Libc.Res}
    (hf : fn = .malloc ∨ fn = .free ∨ fn = .puts ∨ fn = .putchar)
    (h : (haveI : Who := Who.main; (Libc.exec {} m fn e dc as : M Libc.Res)).run o s =
      .ret l (.ok r, s2)) :
    ∀ v, r = .ret v → RootVal0 v := by
  letI : Who := Who.main
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hm, -, rfl⟩ := UBFreeOracleIndepAEnvFacts.malloc_run e dc as h
    intro v hv
    cases hv
    refine ⟨fun q' hq => ?_, fun a r sl ts h => by cases h⟩
    cases hq
    exact malloc_off0 hm
  · obtain ⟨-, rfl⟩ := UBFreeOracleIndepAEnvFacts.free_run e dc as h
    intro v hv
    cases hv
    exact rootVal0_unit
  · exact rets_stdio0 e dc .puts as (.inl rfl) o s l r s2 h
  · exact rets_stdio0 e dc .putchar as (.inr rfl) o s l r s2 h

/-- An environment frame continuing with its declaration and arguments keeps `RootOff0W`. -/
theorem rootOff0W_envSelf {P : Equiv.Corr.VProg} {ws : List Equiv.Corr.FnWit} {m : Module}
    {e e' : EnvFrame} {st : List CallFrame} {s s' : St}
    (h : RootOff0W P ws m (.exec (.env e) st, s)) (hd : e'.decl = e.decl) (ha : e'.args = e.args)
    (hex : e'.exit = none → e.exit = none) : RootOff0W P ws m (.exec (.env e') st, s') := by
  have hE : EnvFree m e := h.1 (.env e) List.mem_cons_self
  refine ⟨?_, trivial, trivial⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · intro hn dc hdc hname v hv
    rw [hd] at hdc
    rw [ha] at hv
    exact hE (hex hn) dc hdc hname v hv
  · exact h.1 c (List.mem_cons_of_mem _ hc)

/-- A root value returned onto `st` keeps `RootOff0W`. -/
theorem rootOff0W_ret {P : Equiv.Corr.VProg} {ws : List Equiv.Corr.FnWit} {m : Module}
    {st : List CallFrame} {s' : St} {v : Val} (hst : ∀ c ∈ st, FrOk P ws m c)
    (hv : RootVal0 v) : RootOff0W P ws m (.ret (.ret v) st, s') := by
  refine ⟨hst, trivial, ?_⟩
  match st with
  | [] => trivial
  | .fn _ :: _ => exact fun _ _ _ _ _ => hv
  | .env _ :: _ => trivial

/-- **`EnvStepCase0`**. -/
theorem envStepCase0 : EnvStepCase0 := by
  intro p ws m f args o hC e st s hx hI l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨file, hs, hst0, hlib, -⟩ := id hC
  have hC' : InSetting m f args o := ⟨p, file, hs, hst0, hlib⟩
  have hFr : ∀ c ∈ st, FrOk (Equiv.Corr.lower p) ws m c :=
    fun c h => hI.1 c (List.mem_cons_of_mem _ h)
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    have hh : s.atexit.handlers = [] := UBFreeOracleIndepAEnvFacts.handlers_of_reach hC' hx
    simp only [hh] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      cases st with
      | nil => exact ⟨fun c hc => (by simp [frames] at hc), trivial, trivial⟩
      | cons g st =>
        have hB : BotL (.env e :: g :: st) := botL_of_reach hC' hx
        obtain ⟨c, hc⟩ := hB.1 (List.cons_ne_nil _ _) (.ret v) hex
        cases hc
  | none =>
    obtain ⟨hp4, h2, hc, h4, h5⟩ := hs
    have hdb : Equiv.Corr.DeclsBuiltin m :=
      Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
    have hat := UBFreeOracleIndepB.declAttrsNilL_of_setting ⟨hp4, h2, hc, h4, h5⟩
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at hrun
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hb, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hpa := (hat dc hmem).1
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hb, hr, pure_bind] at hrun
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
        exact rootOff0W_envSelf hI rfl rfl (fun _ => hex)
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, as, s1, _, h1, hrun⟩ := run_bind_ok_inv hrun
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have hV := builtin_root hf hxr
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have hv1 : v1 = v := by
            unfold builtinResult at hbr
            rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hpa] at hbr
            split at hbr
            · obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
              exact absurd (show (throw _ : M Unit).run o s5 = _ from hu)
                (by rw [SemM.run_throw]; simp)
            · simp only [pure_bind, SemM.run_pure] at hbr; cases hbr; rfl
          subst hv1
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          rw [SemM.run_pure] at hr3; cases hr3
          simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
          exact rootOff0W_ret hFr (hV v1 rfl)
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have hy := rets_beginExit e (.status c) _ _ _ _ _ hr2
          subst hy
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact rootOff0W_envSelf hI rfl rfl (fun h => by simp at h)
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact rootOff0W_envSelf hI rfl rfl (fun _ => hex)
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact rootOff0W_envSelf hI rfl rfl (fun _ => hex)

/-! ## Rule 6: `rootoff_ok.ll` (instance) and `rootoff_gep.ll` (mutation) -/

namespace UBFreeOracleIndepARootOffExamples

open Equiv.Whole.UBFreeOracleIndepARootOff LibOkExact

/-- The pointer `free`'s acting environment frame is handed, if `x` is one. -/
def freeHead? (m : Module) (x : MCfg) : Option Ptr :=
  match x.1 with
  | .exec (.env e) _ =>
    match e.exit, m.decls[e.decl]? with
    | none, some dc =>
      if dc.name = "free" then
        match e.args.head? with
        | some (.ptr (.val q)) => some q
        | _ => none
      else none
    | _, _ => none
  | _ => none

theorem freeArgOff0_head {m : Module} {x : MCfg} (h : FreeArgOff0 m x) {q : Ptr}
    (hq : freeHead? m x = some q) : q.off = 0 := by
  obtain ⟨c, s⟩ := x
  unfold freeHead? at hq
  split at hq
  · rename_i e st hc
    split at hq
    · rename_i dc hex hd
      split at hq
      · rename_i hn
        split at hq
        · rename_i q' hh
          cases hq
          exact h e st hc hex dc hd hn q hh
        · cases hq
      · cases hq
    · cases hq
  · cases hq

/-- Some configuration of the run from the set-up, within `k`, hands `free` a pointer whose
offset is `off` (a closed Boolean, decided in the kernel). -/
def freeAtStart (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (k : Nat)
    (off : BitVec 64) : Bool :=
  match startCfg m f args o with
  | some x0 => (runCfgs m o k x0).any fun x =>
      match freeHead? m x with
      | some q => q.off == off
      | none => false
  | none => false

theorem reached_free_of {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {k : Nat}
    {off : BitVec 64} (h : freeAtStart m f args o k off = true) :
    ∃ x q, ReachL m f args o x ∧ freeHead? m x = some q ∧ q.off = off := by
  unfold freeAtStart at h
  split at h
  · rename_i x0 h0
    obtain ⟨y, hy, hb⟩ := List.any_eq_true.1 h
    refine ⟨y, ?_⟩
    have hr := runCfgs_reachL (reachL_start h0) k x0 .refl y hy
    revert hb
    split
    · rename_i q hq; intro hb; exact ⟨q, hr, hq, by simpa using hb⟩
    · intro hb; cases hb
  · cases h

section Programs
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Corr

@[local simp] private theorem t2d_I (env) (sz) :
    typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem t2d_Void (env) :
    typ_to_dtyp env TYPE_Void = DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def okP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/oracle-indep/rootoff_ok.v.ast"
def okV : VProg := vellvm_prog% "docs/hypotheses/ubfree/oracle-indep/rootoff_ok.v.ast"
def okM : Module := ll_file% "docs/hypotheses/ubfree/oracle-indep/rootoff_ok.ll"
def gepP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/oracle-indep/rootoff_gep.v.ast"
def gepM : Module := ll_file% "docs/hypotheses/ubfree/oracle-indep/rootoff_gep.ll"

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_ok : lower okP = okV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs okP) =
      some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs okP) =
      some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs okP) =
      some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs okP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, okP, okV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

/-- **Instance**: `rootoff_ok.ll` (`%p = malloc 16; free %p`) is in the setting of
`rootOff0_stmt`. -/
theorem setting_ok : UBFreeF4.Setting okP okM "rootoff_ok.ll" :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨lower_ok ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩,
    by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 0) (fn := okM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)⟩

theorem start_ok : startL okM "rootoff_ok.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := okM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- The mutation is outside F4: `free`'s operand `%r` is a `getelementptr`, not a `malloc` root
(`freeOkD`, D-0042). -/
theorem not_inF4_gep : ¬ Equiv.Fragment.InF4 gepP := by decide +kernel

theorem start_gep : startL gepM "rootoff_gep.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := gepM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

end Programs

set_option maxRecDepth 100000

theorem free_ok_run : freeAtStart okM 0 (pure []) Orc.zero 64 0 = true := by decide +kernel
theorem free_gep_run : freeAtStart gepM 0 (pure []) Orc.zero 64 8 = true := by decide +kernel

/-- **Instance**: on `rootoff_ok.ll`, in `Setting`, the run reaches `free` with the root at
offset 0, as `FreeArgOff0` says. -/
theorem rootoff_ok_inst : UBFreeF4.Setting okP okM "rootoff_ok.ll" ∧
    ∃ x q, ReachL okM 0 (pure []) Orc.zero x ∧ freeHead? okM x = some q ∧ q.off = 0 :=
  ⟨setting_ok, reached_free_of free_ok_run⟩

/-- **Mutation**: on `rootoff_gep.ll` the run (at `Orc.zero`, a `LibOk` oracle) reaches `free`
with its argument at offset 8, so `FreeArgOff0` fails at a reached configuration; F4 (`freeOkD`)
is the premise that excludes the program. -/
theorem rootoff_gep_mut : ¬ Equiv.Fragment.InF4 gepP ∧ LibOk gepM "rootoff_gep.ll" Orc.zero ∧
    ¬ ∀ x, ReachL gepM 0 (pure []) Orc.zero x → FreeArgOff0 gepM x := by
  refine ⟨not_inF4_gep, libOk_zero _ _, fun h => ?_⟩
  obtain ⟨x, q, hr, hq, ho⟩ := reached_free_of free_gep_run
  have := freeArgOff0_head (h x hr) hq
  rw [ho] at this
  exact absurd this (by decide)

end UBFreeOracleIndepARootOffExamples

end Equiv.Whole.UBFreeOracleIndepARootOff
