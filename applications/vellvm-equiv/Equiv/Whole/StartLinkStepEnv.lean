import Equiv.Whole.StartLinkExtra
import Equiv.Whole.UBFreeOracleIndepAStepAlloc

/-!
# `stepSim_stmt .env`, the environment-frame steps of R

The statement `StartLinkRel.stepSim_stmt .env` is taken verbatim; this file does
not change it. An environment-frame step of `main`'s run is `envStep {} m e` (LLVM2Lean
Sem/Env.lean): exit processing (`e.exit = some _`), or a built-in. In F4 every declaration is
one of `malloc`, `free`, `puts`, `putchar` (`Equiv.Corr.DeclsBuiltin`, FragmentF4.lean:3416), so
the cases are:

| case | `envStep` | premise used |
|---|---|---|
| `e.exit = some _` | `exitStep` | — |
| no declaration `e.decl` | `throwIllFormed` on both sides | — |
| `e.started` | `.inl (.env e)` on both sides | — |
| `malloc` | `Libc.prelude`, `withLimits (execAlloc …)`, `builtinResult` | `MemRen.malloc_ren`, `ExtraBound` |
| `free` | `freeChecked` (`deallocArg`, `freeGuard`, `.free`) | `FreeOff0U` (O2) |
| `puts`, `putchar` | `execStdio`: `outEnd?`, `writeOrFail` | `LibOk` (env answers 0) |

## The named premises (no change to R or to `stepSim_stmt`)

* **`ExtraBound m lm xL`** (StartLinkExtra.lean:84): the extras'
  live bytes are at most 4. It feeds `hE` of `MemRen.malloc_ne_oom_L` (StartLinkMemOom). It is an
  invariant of the linked run alone: `StepSimEnvAt` strengthens the pair predicate with it, and
  `stepSimEnv_inst` removes it again by `extraBound_reach` (StartLinkExtra.lean:146).
* **Option (4)** (address-free `MemRen`): there is no
  address set `X` and no placement map; the unlinked oracle is `o` itself. `malloc`'s memory step is
  `MemRen.malloc_ren` (two independent placements), so `place_step_stmt` is gone.
* **`FreeOff0U m lm file f args o`**: the argument of an acting `free` in the unlinked run at
  `o` is at offset 0 (`UBFreeOracleIndepAStepAlloc.FreeArgOff0`). `deallocArg` treats a null
  address as a no-op: a block's linked and unlinked addresses differ but neither
  is `0` (per side `Mem.Placed`), so the two sides agree only at offset 0. It is discharged at the
  assembly from `UBFreeOracleIndepARootOffFnAssembly.freeArgOff0`
  under `UBFreeF4.Setting`, whose `GlueF3.ArgcFileOk m file` is the start-link premise (h).
  `FreeOff0U_stmt` states it at `stepSim_stmt`'s binders plus `ArgcFileOk`;
  `stepSim_stmt` has `ArgcFileOk` too, so `stepSim_env_of_free` discharges it at
  the class level.

## Status

The case split (`stepSimEnvAt_of_cases`) and the `ExtraBound` bridge (`stepSimEnv_inst`, the
assembly's instance form; `stepSim_env_of_free`) are proved. The arms are the named `Prop`s
`EnvCase …`; nothing assumes them outside this file. No `sorry`.
`FreeOff0U_stmt` is proved in `StartLinkFreeOff0.lean`
(`freeOff0U`, with `fileOk_of_startFileOk`).

**What is claimed**: `stepSim_stmt` carries `GlueF3.ArgcFileOk m file` (start-link premise (h)), so
the `.env` simulation is class level: `stepSim_env_of_cases`
gives `stepSim_stmt .env` from the `EnvCase` arms, `FreeOff0U_stmt` and the `ExtraBound` statements.
`stepSimEnv_inst_of_cases` is the same at one instance of the binders.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf startDraws)

namespace Equiv.Whole.StartLinkStepEnv
open Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-! ## The premises -/

/-- `stepSim_stmt`'s binders after `p m lm file f args o`, as one structure. -/
structure Hyp (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
    (args : M (List Val)) (o : Orc) : Prop where
  inF4 : Equiv.Fragment.InF4 p
  sp : Equiv.Corr.scalarParamsD p = true
  corr : Equiv.Corr.CorrP p m
  run : GlueF4.RunHypF4 p
  fileOk : StartLink.StartFileOk file
  gep : UBFreeOracleIndep.NoWrapGep p
  refusal : Start.refusal? m = none
  link : Start.link m = .ok lm
  start : startL m file = some (f, args)
  lib : LibOk m file o

/-- **O2, unlinked side**: every acting `free` of the unlinked run at `o` (option (4): the unlinked
oracle is `o` itself) frees a pointer at offset 0. -/
def FreeOff0U (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∀ xU, ReachL m f args o xU →
    UBFreeOracleIndepAStepAlloc.FreeArgOff0 m xU

/-- **`FreeOff0U` at `stepSim_stmt`'s binders plus `GlueF3.ArgcFileOk m file`** (start-link premise
(h), in `startLinkCore_stmt`'s position after `NoWrapGep`).
`UBFreeOracleIndepARootOffFnAssembly.freeArgOff0` needs `UBFreeF4.Setting`, whose fifth conjunct is
`ArgcFileOk`; `stepSim_stmt` carries (h), so `stepSim_env_of_free` discharges it there. -/
def FreeOff0U_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    GlueF3.ArgcFileOk m file → Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    FreeOff0U m lm file f args o

/-- The pair predicate of `stepSim_stmt` with `ExtraBound` on the linked side. -/
def PairEB (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc)
    (xU xL : MCfg) : Prop :=
  ReachPair m lm f args o (withStart (startOf m lm file) o) xU xL ∧
    ExtraBound m lm xL

/-- The oracles of `stepSim_stmt`. Option (4): the unlinked oracle is `o` itself (`orcOf_none`). -/
abbrev oU (_m _lm : Module) (_file : String) (o : Orc) : Orc := o
abbrev oL (m lm : Module) (file : String) (o : Orc) : Orc := withStart (startOf m lm file) o

/-- **`StepSim .env` at one instance, with `ExtraBound`**: the core this file proves. -/
def StepSimEnvAt (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  StepSim m lm (oU m lm file o) (oL m lm file o)
    (Cut.ofLink m lm) (Off.ofLink m lm file) (Start.startFn lm) (PairEB m lm file f args o) .env

/-! ## The cases -/

/-- **One case of an environment step**: `StepSim`'s conclusion at an unlinked configuration running
the environment frame `e` with `Q m e`. -/
def EnvCase (Q : Module → EnvFrame → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
    FreeOff0U m lm file f args o →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg)
    (e : EnvFrame) (st : List CallFrame),
    PairEB m lm file f args o xU xL → InMain xU → xU.1 = .exec (.env e) st → Q m e →
    OrcRel (Off.ofLink m lm file) (oU m lm file o) (oL m lm file o) →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    (∀ l yU, machineT {} m (oU m lm file o) xU = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm (oL m lm file o) xL = .ret l (.inl yL) ∧
        Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z' (Start.startFn lm) sf yU yL) ∧
    (∀ l r, machineT {} m (oU m lm file o) xU = .ret l (.inr r) →
      ∃ r', machineT {} lm (oL m lm file o) xL = .ret l (.inr r') ∧
        r'.1 = r.1.map (renRet (Cut.ofLink m lm).ren)) ∧
    (∀ d, machineT {} m (oU m lm file o) xU = .div d → machineT {} lm (oL m lm file o) xL = .div d)

/-- Exit processing. -/
def QExit (_ : Module) (e : EnvFrame) : Prop := e.exit ≠ none

/-- No declaration at `e.decl` (ill-formed on both sides). -/
def QNoDecl (m : Module) (e : EnvFrame) : Prop := e.exit = none ∧ m.decls[e.decl]? = none

/-- A built-in whose call is already running (`Libc.Res.hang`'s silent steps). -/
def QStarted (m : Module) (e : EnvFrame) : Prop :=
  e.exit = none ∧ e.started = true ∧ ∃ dc fn, m.decls[e.decl]? = some dc ∧ dc.builtin? = some fn

/-- A first step of the built-in `fn`. -/
def QFn (fn : Libc.Fn) (m : Module) (e : EnvFrame) : Prop :=
  e.exit = none ∧ e.started = false ∧ ∃ dc, m.decls[e.decl]? = some dc ∧ dc.builtin? = some fn

theorem instCls_ne_env (i : Inst) : instCls i ≠ .env := by
  unfold instCls
  split
  all_goals first
    | (intro h; cases h)
    | (split <;> (intro h; cases h))

/-- A configuration of class `.env` runs an environment frame. -/
theorem exec_env_of_clsOf {m : Module} {x : MCfg} (h : clsOf m x = .env) :
    ∃ e st, x.1 = .exec (.env e) st := by
  obtain ⟨mc, s⟩ := x
  cases mc with
  | call c st => simp [clsOf] at h
  | ret r st => simp [clsOf] at h
  | exec fr st =>
    cases fr with
    | env e => exact ⟨e, st, rfl⟩
    | fn fr =>
      exfalso
      simp only [clsOf] at h
      split at h
      · split at h
        · split at h
          · exact instCls_ne_env _ h
          · cases h
        · cases h
      · cases h

/-- **The case split**: the six cases give `StepSimEnvAt`. -/
theorem stepSimEnvAt_of_cases (hX : EnvCase QExit) (hN : EnvCase QNoDecl)
    (hS : EnvCase QStarted) (hMa : EnvCase (QFn .malloc)) (hFr : EnvCase (QFn .free))
    (hPu : EnvCase (QFn .puts)) (hPc : EnvCase (QFn .putchar))
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file)
    (hF : FreeOff0U m lm file f args o) :
    StepSimEnvAt m lm file f args o := by
  intro δ Z sf xU xL hP hIn hcls hO hR
  obtain ⟨e, st, hx⟩ := exec_env_of_clsOf hcls
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr h.corr.1 (Equiv.Corr.lower_F4 p h.inF4)
  cases hex : e.exit with
  | some how =>
    exact hX p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx (by simp [QExit, hex]) hO hR
  | none =>
    cases hd : m.decls[e.decl]? with
    | none => exact hN p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx ⟨hex, hd⟩ hO hR
    | some dc =>
      obtain ⟨fn, hb, hfn⟩ := hdb _ _ hd
      cases hst : e.started with
      | true =>
        exact hS p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx
          ⟨hex, hst, dc, fn, hd, hb⟩ hO hR
      | false =>
        rcases hfn with rfl | rfl | rfl | rfl
        · exact hMa p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx ⟨hex, hst, dc, hd, hb⟩ hO hR
        · exact hFr p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx ⟨hex, hst, dc, hd, hb⟩ hO hR
        · exact hPu p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx ⟨hex, hst, dc, hd, hb⟩ hO hR
        · exact hPc p m lm file f args o h hA hF δ Z sf xU xL e st hP hIn hx ⟨hex, hst, dc, hd, hb⟩ hO hR

/-! ## Removing `ExtraBound` -/

/-- **The `.env` step simulation at one instance** (the assembly's form): `stepSim_stmt .env`'s
conclusion at an instance of its binders (`Hyp`) where `FreeOff0U` holds. `ExtraBound` holds at
every reachable linked configuration (`extraBound_reach`), so the strengthened pair predicate is the
plain one. -/
theorem stepSimEnv_inst (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAt : StepSimEnvAt m lm file f args o) :
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) .env := by
  intro δ Z sf xU xL hP hIn hcls hO hR
  exact hAt δ Z sf xU xL
    ⟨hP, extraBound_reach hI hS h.inF4 h.sp h.corr h.run h.fileOk h.gep h.refusal h.link h.start
      h.lib hP.2⟩ hIn hcls hO hR

/-- **`stepSim_stmt .env`, class level**, from the instance form and `FreeOff0U_stmt`:
`stepSim_stmt` carries `GlueF3.ArgcFileOk m file` (start-link premise (h)), which is
exactly what `FreeOff0U_stmt` needs. -/
theorem stepSim_env_of_free (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    (hAt : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      FreeOff0U m lm file f args o → StepSimEnvAt m lm file f args o)
    (hF : FreeOff0U_stmt) :
    stepSim_stmt .env := by
  intro p m lm file f args o h1 h2 h3 h4 h5 h6 hA h7 h8 h9 h10
  have h : Hyp p m lm file f args o := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact stepSimEnv_inst hI hS h
    (hAt p m lm file f args o h hA (hF p m lm file f args o h1 h2 h3 h4 h5 h6 hA h7 h8 h9 h10))

/-- **The instance form from the cases** (the arms still open are the `EnvCase` premises), with
`FreeOff0U_stmt` (it needs `ArgcFileOk m file`, which the assembly has). -/
theorem stepSimEnv_inst_of_cases (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    (hF : FreeOff0U_stmt)
    (hX : EnvCase QExit) (hN : EnvCase QNoDecl)
    (hSt : EnvCase QStarted) (hMa : EnvCase (QFn .malloc)) (hFr : EnvCase (QFn .free))
    (hPu : EnvCase (QFn .puts)) (hPc : EnvCase (QFn .putchar))
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hA : GlueF3.ArgcFileOk m file) :
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) .env :=
  stepSimEnv_inst hI hS h
    (stepSimEnvAt_of_cases hX hN hSt hMa hFr hPu hPc h hA
      (hF p m lm file f args o h.inF4 h.sp h.corr h.run h.fileOk h.gep hA h.refusal h.link h.start
        h.lib))

/-- **`stepSim_stmt .env` from the cases**, class level (the arms still open are the `EnvCase`
premises; `FreeOff0U_stmt` is proved, `StartLinkFreeOff0.freeOff0U`). -/
theorem stepSim_env_of_cases (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    (hF : FreeOff0U_stmt)
    (hX : EnvCase QExit) (hN : EnvCase QNoDecl)
    (hSt : EnvCase QStarted) (hMa : EnvCase (QFn .malloc)) (hFr : EnvCase (QFn .free))
    (hPu : EnvCase (QFn .puts)) (hPc : EnvCase (QFn .putchar)) :
    stepSim_stmt .env :=
  stepSim_env_of_free hI hS
    (fun _ _ _ _ _ _ _ h hA hF' => stepSimEnvAt_of_cases hX hN hSt hMa hFr hPu hPc h hA hF') hF

end Equiv.Whole.StartLinkStepEnv
