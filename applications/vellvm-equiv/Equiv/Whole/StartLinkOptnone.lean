import Equiv.Whole.LibOkExact
import Equiv.Corr.FragmentF4
import Equiv.Whole.F6
import LLVM2Lean.IR.Sem.Libc.Start

/-! # startlink (c): `Addrs.allOptnone` is irrelevant on F4/F5

`s.addrs.allOptnone` is read only by `StG.exposureStands` (Resolve.lean:212), inside
`StG.exposedRes` (:222), and only when the pointer's `inttoptr` stamp `st` is `some`
(`st.any …`, :228). Stamps are made only by `PPtr.stampR`/`stampIn`, i.e. by an `inttoptr`
(Operand.lean:693-694) or by `syscall()`'s `rawPointer` (Sys/Raw.lean:69). F4 and F5 have
neither. Their casts are `trunc`/`zext`/`sext` (FragmentF4 `instL4` :646). No call of theirs reaches
`syscall`: an F4 call has a non-variadic type (`callL4`, `!c.fty.varargs`), while `syscall`'s
built-in type is variadic (Builtin.lean:524), and `Decl.builtin?` requires the declaration to have
that type. `Callee.resolve` (Step.lean:230) enters a callee of type `t` only if
`t == c.fty || c.knrOk …`, and `FnTy.knrCompatible` (Call.lean:77) requires `call.varargs`.
The start function calls the start built-ins at their non-variadic types (`opCall`) and `main` as a
definition (`mainCall`). So every `PPtr.noprov` of an F4 run, for example a `load ptr` of integer
bytes (Operand.lean:588), carries `st = none`, and `exposedRes` is `none` for every value of the
flag.

The linked module always has `allOptnone = false`, because `startFunc` builds
`__llvm2lean.start` with default attributes and `linkWith` appends it to `funcs`. The unlinked
`runL` uses `m.allOptnone`. This module shows that the difference cannot be observed on F4/F5.
**F6 is not covered here.** F6 has `inttoptr`/`ptrtoint`, so stamped pointers exist. Under the run
hypotheses, no reached use resolves one: accesses are excluded by `NoWildAccess` (RunHypF6 clause 3)
and `free`/`realloc` by `FreeOk`. The F6 variant (c6) is stated separately over those premises. Out of
premise, the `optnone` twin of `wild_i2p_contrib.ll` tells the linked and unlinked runs
apart: it gives `ret 2` unlinked and *unsupported* linked at the same oracle. It is `BadWild` (F6.lean:383), so `NoWildAccess`
(`RunHypF6` clause 3) excludes it.

**(c6)** (`allOptnone_step6_stmt`) is the step form at the configurations the unlinked run of an F6
program reaches, under `InF6`, `CorrP` and `RunHypF6`. It adds no `m.allOptnone = false` premise,
because -O0 code is all-`optnone`. The flag is read only where a stamped `noprov` pointer is used:
* an access (`load`/`store`/atomics, `resolveR`);
* a memory intrinsic (`resolveP`, `call := false`);
* `free`/`realloc`.
`NoWildAccess`, `BadIntrAccess`/`BadFree` (`RunHypF4At`) and `FreeOk` exclude every such use reached.
A call's resolution (`call := true`) does not consult exposure.

**What startlink consumes.** Every startlink statement (`startLinkCore_stmt`, `startLink_stmt`,
`e1okLinked_stmt`) is `InF4` only, so only **(c4)** (`allOptnone_step4_stmt`) is on its critical
path: the step form at the configurations `runL`'s machine reaches, under `InF4` and `CorrP`.
**(c5)** (`allOptnone_step_stmt`, `noExposed_init_stmt`: any `NoStamp` configuration of a
`LinkedL4` module) and **(c6)** (`allOptnone_step6_stmt`) are kept as statements, unproved, for a
future F5/F6 startlink variant. -/

open LLVM2Lean.IR

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

/-- No `inttoptr` stamp in a value (`PPtr.noprov`'s `st = none`). -/
def Val.noStamp : Val → Bool
  | .ptr (.noprov _ _ _ st) => st.isNone
  | .vec ls => ls.attach.all fun ⟨v, _⟩ => Val.noStamp v
  | .agg es => es.attach.all fun ⟨v, _⟩ => Val.noStamp v
  | _ => true

/-- The flag set to `b` (`s.setAddrs {s.addrs with allOptnone := b}`). -/
def withOpt (b : Bool) (s : St) : St := s.setAddrs { s.addrs with allOptnone := b }

/-- `withOpt` on a step's result: on the state of a configuration or of an end. -/
def withOptR (b : Bool) : MCfg ⊕ MEnd → MCfg ⊕ MEnd
  | .inl (c, s) => .inl (c, withOpt b s)
  | .inr (r, s) => .inr (r, withOpt b s)

/-- The values a configuration holds outside memory. Memory holds `Byte`s, and a pointer byte is a
`Ptr` fragment (`Byte.frag`), so memory holds no `PPtr.noprov`. -/
def cfgVals : FVM.MState CallTarget CallFrame Ret → List Val
  | .call c st => c.args ++ st.flatMap frameVals
  | .exec fr st => frameVals fr ++ st.flatMap frameVals
  | .ret r st => retVal r :: st.flatMap frameVals
where
  frameVals : CallFrame → List Val
    | .fn f => f.env.toList ++ f.callArgs ++ f.calleeLate.retd.filterMap (·.2)
    | .env e => e.args
  retVal : Ret → Val
    | .ret v => v
    | .unwind v => v

/-- **The invariant**: no stamped `noprov` pointer is held, neither in the configuration nor in the
state's exit handlers. -/
def NoStamp (x : MCfg) : Prop :=
  (∀ v ∈ cfgVals x.1, Val.noStamp v = true) ∧
  (∀ h ∈ x.2.atexit.handlers, Val.noStamp h.1 = true ∧ Val.noStamp h.2 = true)

/-- **The linked module's definitions**: every
definition but the last is in F4's body fragment (`funcL4 false`), and the last is a start function
(`Start.startFunc`, which `Start.linkWith` appends). The start function is one block of start
built-in calls, `envp` stores and the call of `main`, with no cast, so it is not required to be
`funcL4` itself. The main lemma discharges this from `Start.link m0 = .ok m` and `bodyL4? false m0`
(`Start.link_funcs`). -/
def LinkedL4 (m : Module) : Prop :=
  (∀ (i : Nat) (fn : Func), m.funcs[i]? = some fn → i + 1 < m.funcs.size →
      Equiv.Corr.funcL4 false fn = true) ∧
  ∃ (n : Nat) (f : FnId) (main : Func) (ops : List Libc.StartFn) (envs : List GlobalId)
    (st : Func), m.funcs.back? = some st ∧ Start.startFunc n f main ops envs = some st

/-- **(c4), step form at the reached configurations** (the form the startlink main lemma consumes;
step preservation is applied only at reachable states): for an F4 program `p` and
its counterpart `m`, at every configuration `x` that `runL m f args`'s machine reaches
(`ReachL`, from `startL m file`) at any oracle `o`, a machine step from the state with the flag set
to `b` is the step from `x` with the flag set to `b` in the result. Every definition of `m` is
`funcL4 false` (`InF4`, `CorrP`), and its declarations are the built-ins `CorrP` admits
(`declsBuiltin_of_corr`): no `inttoptr`, no `syscall`, so no reached value carries a stamp and every
`exposedRes` is `none` (module docstring). No `NoStamp` premise: it is derived from `ReachL`. -/
def allOptnone_step4_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val)),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Equiv.Whole.startL m file = some (f, args) →
    ∀ (o : FVM.Orc) (x : MCfg) (b : Bool), ReachL m f args o x →
      machineT {} m o (x.1, withOpt b x.2) = (withOptR b) <$> machineT {} m o x

/-- **(c5)** (for a future F5/F6 startlink variant, not consumed by any startlink
statement, which are all `InF4`; unproved): the any-configuration step form (F4/F5 bodies plus a
start function, `LinkedL4`). At a `NoStamp`
configuration, a machine step from the state with the flag set to `b` is the step from the original
state, with the flag set to `b` in the result. The result is again `NoStamp`. -/
def allOptnone_step_stmt : Prop :=
  ∀ (m : Module) (o : FVM.Orc) (x : MCfg) (b : Bool),
    LinkedL4 m → NoStamp x →
    machineT {} m o (x.1, withOpt b x.2) = (withOptR b) <$> machineT {} m o x ∧
    ∀ l x', machineT {} m o x = .ret l (.inl x') → NoStamp x'

/-- **(c5), the start** (with `allOptnone_step_stmt`; unproved): `NoStamp` holds
at the configuration `initModule` and the setup give. -/
def noExposed_init_stmt : Prop :=
  ∀ (m : Module) (f : FnId) (args : M (List Val)) (o : FVM.Orc) (l : List Event)
    (c : CallTarget) (s : St),
    (∀ l' vs s', args.run o s' = .ret l' (.ok vs, s') → ∀ v ∈ vs, Val.noStamp v = true) →
    (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
    NoStamp (.call c rootStack, s)

/-- **(c6), step form** (for a future F6 startlink variant, not consumed by any
startlink statement, which are all `InF4`; unproved) (F6, unlinked configurations): for an F6
program `p` and its translation `m`, under `RunHypF6 p`, at every configuration `x` that
`runL m f args`'s machine reaches at `oracleOf6 p m file` (`ReachL`, from `startL m file`), a
machine step from the state with the flag set to `b` is the step from `x` with the flag set to
`b` in the result. No `NoStamp` here: F6 makes stamped pointers (`inttoptr`), but the run hypotheses
exclude every reached use that would read the flag (see the module docstring). The witness of
necessity is the twin (`BadWild`, clause 3). -/
def allOptnone_step6_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val)),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → Equiv.Whole.F6.RunHypF6 p →
    Equiv.Whole.startL m file = some (f, args) →
    ∀ (x : MCfg) (b : Bool), ReachL m f args (Equiv.Whole.F6.oracleOf6 p m file) x →
      machineT {} m (Equiv.Whole.F6.oracleOf6 p m file) (x.1, withOpt b x.2) =
        (withOptR b) <$> machineT {} m (Equiv.Whole.F6.oracleOf6 p m file) x

end Equiv.Whole.StartLinkOptnone
