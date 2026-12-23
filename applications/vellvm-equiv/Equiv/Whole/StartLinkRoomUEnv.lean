import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.StartLinkMallocRoomUEnv

/-!
# Case 6 (env/decl): the L-side core

Case 6 of the RoomU chain `ChainF4` (`StartLinkRoomUChain`) is
`ArgvStrEq.chainStep6_of` (`ArgvStrChainEnv.lean`) at an arbitrary oracle `o` with
`LibOk m file o`. This file has the part of it that does not mention Vellvm: the machine steps of
case 6 and the pending call's run (`EnvPending`), with the env-arm conjunct `Fresh`.

* `EnvL m o c s0 d l e s`: the L half of the env arm: the pending call `c` of declaration `d` made
  at `s0` is so far the trace `l` followed by the environment frame `e`'s activation from `s`
  (`EnvPending`), and `Fresh`: an environment frame that has not acted (not started, no pending
  system call, not in exit processing) is the frame `init` made, at the call's state, with no
  event (`l = []`, `s = s0`, `e = envOf c d dc`; `ExtractMalloc4` reads it).
* `handlers_of_setting`: no exit handler at a reached configuration of the run at any `o` with
  `LibOk` (`UBFreeOracleIndepAEnvFacts.handlers_of_reach`).
* `init_env4`: the pending call of a declaration steps, with no event and at the same state, to
  its environment frame, and `EnvL` holds there with `l = []`.
* `acting_env4`: an environment frame with `EnvL` steps (no exit handler, `DeclsBuiltin`) to an
  environment frame with `EnvL` (trace extended; `Fresh` kept vacuously, `fresh_conj_step`), or
  returns `r` above the same stack, and then `Module.call {} m c` at `s0` returned `r` at the
  new state with the whole trace (`envPending_ret`): the input of the
  `RetF4OfCallDecl` hand-off (the per-built-in resume arms).
* exit processing and the return into an environment frame are `exitEnv_step` and
  `exitEnv_resume`, which are generic in `m` and `o` and are used as they are.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.StartLinkRoomUEnv

open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL)

set_option autoImplicit false

/-- **The env-arm conjunct**: the declaration exists,
and an environment frame that has not acted is `init`'s frame at the call's state, with no event. -/
def Fresh (m : Module) (c : CallTarget) (s0 : St) (d : DeclId) (l : List Event) (e : EnvFrame)
    (s : St) : Prop :=
  ∃ dc, m.decls[d]? = some dc ∧
    (e.started = false → e.exit = none → e.sys = none → l = [] ∧ s = s0 ∧ e = envOf c d dc)

/-- **The L half of case 6's env arm**: the pending call `c` of declaration `d` made at `s0`, its run
so far (`EnvPending`) and `Fresh`. -/
def EnvL (m : Module) (o : Orc) (c : CallTarget) (s0 : St) (d : DeclId) (l : List Event)
    (e : EnvFrame) (s : St) : Prop :=
  c.code = .decl d ∧ EnvPending m o c s0 l e s ∧ Fresh m c s0 d l e s

/-- **No exit handler at a reached configuration** of the F4 run of `main` at any oracle `o` with
`LibOk` (`UBFreeOracleIndepAEnvFacts.handlers_of_reach` at `InSetting`). -/
theorem handlers_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (hS : UBFreeF4.Setting p m file)
    (hst : Equiv.Whole.startL m file = some (f, args)) (hL : LibOk m file o) {x : MCfg}
    (hx : ReachL m f args o x) : x.2.atexit.handlers = [] :=
  UBFreeOracleIndepAEnvFacts.handlers_of_reach ⟨p, file, hS, hst, hL⟩ hx

/-- `DeclsBuiltin` from the F4 setting (`Corr.declsBuiltin_of_corr`). -/
theorem declsBuiltin_of_setting {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hS : UBFreeF4.Setting p m file) : Equiv.Corr.DeclsBuiltin m :=
  Equiv.Corr.declsBuiltin_of_corr hS.2.2.1.1 (Equiv.Corr.lower_F4 p hS.1)

/-- **The pending call of a declaration** (case 6, `init`): the step is to `init`'s environment frame
above the same stack, with no event and at the same state, and `EnvL` holds there with `l = []`. -/
theorem init_env4 {m : Module} {o : Orc} {c : CallTarget} {d : DeclId} {st : List CallFrame}
    {s : St} {l : List Event} {y' : MCfg} (hc : c.code = .decl d)
    (h : machineT {} m o (.call c st, s) = .ret l (.inl y')) :
    ∃ dc, m.decls[d]? = some dc ∧ l = [] ∧ y' = (.exec (.env (envOf c d dc)) st, s) ∧
      EnvL m o c s d [] (envOf c d dc) s := by
  obtain ⟨dc, hd, rfl, rfl⟩ := machineT_init_decl_inv hc h
  exact ⟨dc, hd, rfl, rfl, hc, envPending_init hc hd s, dc, hd, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- **An acting environment frame's step** (case 6): with no exit handler and `DeclsBuiltin`, the
step from `.exec (.env e) st` with `EnvL` is
* to an environment frame `e'` above the same stack, with `EnvL` at the extended trace; or
* to a return `.ret r st` above the same stack, where the pending call `c` at `s0` returned `r` at
  the new state with the whole trace (the input of the per-built-in resume arms). -/
theorem acting_env4 {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc} {c : CallTarget}
    {s0 s : St} {d : DeclId} {l l' : List Event} {e : EnvFrame} {st : List CallFrame} {y' : MCfg}
    (hs : s.atexit.handlers = []) (hE : EnvL m o c s0 d l e s)
    (h : machineT {} m o (.exec (.env e) st, s) = .ret l' (.inl y')) :
    (∃ e', y'.1 = .exec (.env e') st ∧ EnvL m o c s0 d (l ++ l') e' y'.2) ∨
      (∃ r, y'.1 = .ret r st ∧
        (haveI : Who := Who.main; (Module.call {} m c : M Ret)).run o s0 = .ret (l ++ l') (.ok r, y'.2)) := by
  obtain ⟨hc, hP, dc, hd, -⟩ := hE
  obtain ⟨y, hy, ⟨e', rfl, h1⟩ | ⟨r, rfl, h1⟩⟩ := envStep_stack_nh hdb hs h
  · exact .inl ⟨e', h1, hc, envPending_step hP hy, dc, hd,
      StartLinkMallocRoomUEnv.fresh_conj_step hdb hy _⟩
  · exact .inr ⟨r, h1, envPending_ret hP hy⟩

/-- **Exit processing** (case 6): F6's `exitEnv_step`, generic in `m` and `o`. -/
theorem exit_env4 {m : Module} {o : Orc} {e : EnvFrame} {s : St} {x' : MCfg} {l : List Event}
    (hex : e.exit.isSome) (hs : s.atexit.handlers = [])
    (h : machineT {} m o (.exec (.env e) [], s) = .ret l (.inl x')) :
    l = [] ∧ x'.2 = s ∧ ∃ r, x'.1 = .ret r [] :=
  exitEnv_step hex hs h

/-- **A return into the bottom environment frame in exit processing** (case 6): F6's
`exitEnv_resume`. -/
theorem resume_env4 {m : Module} {o : Orc} {e : EnvFrame} {r : Ret} {s : St} {x' : MCfg}
    {l : List Event} (hex : e.exit.isSome)
    (h : machineT {} m o (.ret r [.env e], s) = .ret l (.inl x')) :
    (∃ e', x'.1 = .exec (.env e') [] ∧ e'.exit.isSome) ∨ (∃ r', x'.1 = .ret r' []) :=
  exitEnv_resume hex h

/-- `Fresh` at `init`'s frame (the unacted case is the only one with content). -/
theorem fresh_init (m : Module) {c : CallTarget} {d : DeclId} {dc : Decl} (s0 : St)
    (hd : m.decls[d]? = some dc) : Fresh m c s0 d [] (envOf c d dc) s0 :=
  ⟨dc, hd, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- **`Fresh` read at an unacted frame** (what `ExtractMalloc4` consumes): the frame is `init`'s, at
the call's state, with no event so far. -/
theorem fresh_unacted {m : Module} {c : CallTarget} {s0 s : St} {d : DeclId} {l : List Event}
    {e : EnvFrame} (h : Fresh m c s0 d l e s) (h1 : e.started = false) (h2 : e.exit = none)
    (h3 : e.sys = none) : ∃ dc, m.decls[d]? = some dc ∧ l = [] ∧ s = s0 ∧ e = envOf c d dc := by
  obtain ⟨dc, hd, hf⟩ := h
  obtain ⟨hl, hs, he⟩ := hf h1 h2 h3
  exact ⟨dc, hd, hl, hs, he⟩

end Equiv.Whole.StartLinkRoomUEnv
