import Equiv.Whole.StartLinkRen
import Equiv.Whole.StartLinkOrc
import Equiv.Whole.StartLinkObsDiv
import Equiv.Whole.UBFreeOracleIndep

/-!
# The start link's state relation `R`

**Status: definitions and statements only; nothing here is proved and nothing assumes these
statements.**

`StartLink.startLinkCore_stmt` compares `runLinked m lm file o` (the executable's run of the linked
module `lm = Start.link m`, from its start function `Start.startFn lm`, at
`withStart (startOf m lm file) o`) with `runL m f args o'` (the unlinked run of `main`). In the
address-free form the unlinked
oracle is `o` itself: `withStart`'s `skipOwn` already hands the program's draws `o`'s answers at the
program's indices, and the two runs' addresses need not agree. This file states the relation between
the two machines while `main` runs, and the per-step simulation over it.

## The block renaming (`Cut`, `Cut.ren`)

`initModule` (Run.lean:147-175) places, after the null block `0`: the globals, the functions' code
blocks (`allocCode`), the declarations' code blocks, then the label blocks function by function.
The link (`linkWith`, Start.lean:389-393) appends to each list, so the linked layout is

| unlinked                         | linked                                                   |
|----------------------------------|----------------------------------------------------------|
| `1 ..< 1+g` globals              | the same, then `e` link globals (errno, …)               |
| `f` function code blocks         | the same, then the start function's code block           |
| `d` declaration code blocks      | the same, then `s` start declarations' code blocks       |
| `lab` label blocks of `m`'s fns  | the same, then the start function's `sl` label blocks    |
| `argv` string and array (if any) | `startVec`'s string and array (Start.lean:113-146)       |
| the run's blocks                 | the run's blocks                                         |

`Cut.ren` is the piecewise shift between the two columns; every linked block that is no image is an
extra (`Cut.extra`): alive, never freed, never in a frame (`StartLinkRen.MemRen`). The extras'
positions are exactly the link's own draws `StartLink.startDraws` (StartLink.lean:90-100), each
block of `initModule` reading one internal answer (`chooseInt`). In F4 the start ops are `[]` or
`[argc, argv]` (`StartLinkWfLink`'s `Shape`), so no `envp` block follows the argv pair. The `argv`
row is no separate part of `Cut`: both sides make exactly its 2 blocks after initialisation
(`argvSetupL`, LCfg.lean:623; `startVec`), so they fall in the last arm of `Cut.ren`, and its 2
draws are no own draws (`startDraws` lists only `envp`'s), so `Off.kI` covers them.

## Addresses (address-free)

Values and bytes carry block ids only (`renVal`, `renByte`), so a program value is the unlinked one
renamed. The two runs' **addresses are not related**: `MemRen`'s `meta` field relates each block's
metadata only up to the address (`AddrRel`: equal size, alignment, kind, liveness), so each side
places its blocks on its own (independent `Mem.place` answers; no residual set `X`, no placement map
`StartLinkOrc.placed`, no `orcPrime`). The facts a step needs about addresses are per side: each
memory is `Mem.Placed` (live blocks pairwise disjoint, null and base, marks), the unlinked one from
`wf_of_reach` and the linked one from `StartLinkLinkedWf` (modulo `linkedStack_stmt`); see
`StartLinkRelPlaced`, e.g. `memcpy`'s no-overlap verdict is decided per side. F4's steps are
blind to addresses only under **`UBFreeOracleIndep.NoWrapGep p`** (`stepSim_stmt`'s premise,
StartLink): a `nusw`/`nuw` `gep` without `inbounds` off its object reads `blockAddr?` (LLVM2Lean
Sem/Gep.lean), so with differing addresses the two runs could differ (poison vs pointer;
witness `StartLinkNoWrapGepWitness`, x1g.ll).

## The configurations (`Rel`)

* the stack: unlinked `pre ++ rootStack`, linked `pre.map renCallFrame ++ .fn sf :: rootStack`,
  `sf` the suspended start function (`StackRel`); a frame, call target or result is renamed by
  `renCallFrame`, `renCallTarget` (up to `CallRel`), `renRet`;
* the state (`StRen`): `MemRen` on the memory; the internal and environment counters at fixed
  offsets (`Off`); the addresses renamed, the linked `errno` (if any) an extra, the linked `allOptnone`
  false (the unlinked one is `m.allOptnone`; the step lemma compares at `withOpt`, StartLinkOptnone
  (`allOptnone_step4_stmt`); one more activation (the start function's) at the bottom of
  `active`/`acts`; the other fields renamed or equal.

## The statements

* `StepSim m lm oU oL P cls`: the lock-step simulation of one unlinked step of class `cls`
  (`clsOf`) while `main` runs (`InMain`): same events, related successors or the same outcome.
  The events are literally equal: F4's calls admit only the built-ins `malloc`, `free`, `puts`,
  `putchar` (`StartLinkWfLink`'s `Shape`, `declsBuiltin_of_corr5`), which emit no `extCall` event, so
  no event carries a (shifted) pointer.
* `stepSim_stmt cls`: `StepSim` at the start link's oracles and reachable pairs: `.mem` and
  `.env` (memory operations, memory intrinsics, the built-ins' environment frames), `.ctl`,
  `.call`, `.ret`.
* The place lemma (`place_init_stmt`, `place_step_stmt`) paired the
  linked placements with the unlinked oracle, which the address-free form does not need.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf startDraws)

namespace Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-! ## The block renaming -/

/-- **The counts of the link's parts** (module docstring): `g` globals, `e` link globals, `f`
functions, `d` declarations, `s` start declarations, `lab` label blocks of `m`'s functions, `sl`
label blocks of the start function. -/
structure Cut where
  g : Nat
  e : Nat
  f : Nat
  d : Nat
  s : Nat
  lab : Nat
  sl : Nat
  /-- **`main` takes `argv`** (shape B): `m`'s `main` has type `i32 (i32, ptr)`, the test of
  `mainArgsL` (Defs.lean:62) and of `StartLinkWfLink.tyB`. Only then does the set-up make the `argv`
  pair, so only then can `Z` be non-empty (`StRen.zArgv`). -/
  argv : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The `Cut` of the start link `lm` of `m` (`linkWith` appends to each list, Start.lean:389-393;
the start function is `lm`'s last, Start.lean:417). -/
def Cut.ofLink (m lm : Module) : Cut where
  g := m.globals.size
  e := lm.globals.size - m.globals.size
  f := m.funcs.size
  d := m.decls.size
  s := lm.decls.size - m.decls.size
  lab := (m.funcs.toList.map Func.addrCount).sum
  sl := (lm.funcs.back?.map Func.addrCount).getD 0
  argv := match Start.mainOf? m with
    | some (_, fn) => fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩
    | none => false

/-- **The renaming** of an unlinked block id to the linked one: the piecewise shift of the module
docstring's table (null and globals kept; each later part shifted by the link's parts before it). -/
def Cut.ren (c : Cut) (b : BlockId) : BlockId :=
  if b ≤ c.g then b
  else if b ≤ c.g + c.f then b + c.e
  else if b ≤ c.g + c.f + c.d then b + c.e + 1
  else if b ≤ c.g + c.f + c.d + c.lab then b + c.e + 1 + c.s
  else b + c.e + 1 + c.s + c.sl

/-- The number of unlinked blocks after `initModule m` (null included); every later unlinked block
id, and every heap mark of `main`'s run, is at least this (`Cut.ren` is the run-block shift there). -/
def Cut.initU (c : Cut) : Nat := 1 + c.g + c.f + c.d + c.lab

/-- The number of linked blocks after `initModule lm` (null included). -/
def Cut.initL (c : Cut) : Nat := 1 + c.g + c.e + c.f + 1 + c.d + c.s + c.lab + c.sl

/-- **The extras**: the linked blocks of the initialisation that are no image of an unlinked one
(the link's globals, the start function's code and label blocks, the start declarations'). -/
def Cut.extra (c : Cut) (b' : BlockId) : Prop := b' < c.initL ∧ ∀ b, c.ren b ≠ b'

/-- **The counter offsets**: linked internal counter = unlinked + `kI`, linked environment counter =
unlinked + `kE` (the link's own draws, `startDraws`; the start answers' slice of `withStart`). The
oracles agree from `i0`/`e0` on (`OrcRel`). -/
structure Off where
  kI : Nat
  kE : Nat
  i0 : Nat
  e0 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The offsets of the start link (after initialisation and the start prologue): every own draw is
an initialisation draw in F4 (no `envp`), and the environment slice is `startAnswers`. The internal
answers are related from `i0` = the unlinked initialisation's draws (one per block `b ≥ 1`,
`Cut.initU - 1`) on: there every own position is below `t + kI`, so the offset is the plain `kI`;
`main`'s `argv` draws sit at `i0`, `i0 + 1`. -/
def Off.ofLink (m lm : Module) (file : String) : Off where
  kI := (startDraws m lm).length
  kE := (StartLink.startAnswers file lm).length
  i0 := (Cut.ofLink m lm).initU - 1
  e0 := lm.declaredBytes

/-! ## Renaming the machine -/

/-- A pending call's late claims, their argument values renamed. -/
def renLate (ren : BlockId → BlockId) (l : CalleeLate) : CalleeLate :=
  { l with retd := l.retd.map fun x => (x.1, x.2.map (renVal ren)) }

/-- A defined function's frame renamed: its scope, the pending call's arguments and claims. -/
def renFnFrame (ren : BlockId → BlockId) (fr : FnFrame) : FnFrame :=
  { fr with env := fr.env.map (renVal ren), callArgs := fr.callArgs.map (renVal ren),
            calleeLate := renLate ren fr.calleeLate }

/-- An environment frame renamed: its arguments (`sys` is `none` in F4: no POSIX entry). -/
def renEnvFrame (ren : BlockId → BlockId) (e : EnvFrame) : EnvFrame :=
  { e with args := e.args.map (renVal ren) }

/-- A machine frame renamed. -/
def renCallFrame (ren : BlockId → BlockId) : CallFrame → CallFrame
  | .fn fr => .fn (renFnFrame ren fr)
  | .env e => .env (renEnvFrame ren e)

/-- A call target renamed (function and declaration ids are kept: the link appends). -/
def renCallTarget (ren : BlockId → BlockId) (c : CallTarget) : CallTarget :=
  { c with args := c.args.map (renVal ren) }

/-- **Two call targets related**: the same code and site attributes, the arguments renamed, and the
same site argument types unless the callee is a defined function. `argTys` is read only by an
environment frame (`EnvFrame.argTys`, Frame.lean:1513). The linked call of `main` comes from the
start function's call instruction, which fills it (Step.lean:882), while the unlinked set-up
`mainSetupG` (Defs.lean:79) leaves it `[]`. -/
def CallRel (ren : BlockId → BlockId) (c c' : CallTarget) : Prop :=
  c'.code = c.code ∧ c'.args = c.args.map (renVal ren) ∧ c'.site = c.site ∧
    (match c.code with
     | .fn _ => True
     | _ => c'.argTys = c.argTys)

/-- A frame's result renamed. -/
def renRet (ren : BlockId → BlockId) : Ret → Ret
  | .ret v => .ret (renVal ren v)
  | .unwind e => .unwind (renVal ren e)

/-- **The stacks**: the linked one is the unlinked one renamed, with the suspended start function
`sf` between `main`'s frames and the start frame (`rootStack`, Run.lean:180). -/
def StackRel (ren : BlockId → BlockId) (sf : FnFrame) (stU stL : List CallFrame) : Prop :=
  ∃ pre : List CallFrame, stU = pre ++ rootStack ∧
    stL = pre.map (renCallFrame ren) ++ CallFrame.fn sf :: rootStack

/-- **The machine states**: the same constructor, the payload renamed (a call target up to
`CallRel`), the stacks `StackRel`. -/
def MRel (ren : BlockId → BlockId) (sf : FnFrame) :
    MState CallTarget CallFrame Ret → MState CallTarget CallFrame Ret → Prop
  | .call c st, .call c' st' => CallRel ren c c' ∧ StackRel ren sf st st'
  | .exec fr st, .exec fr' st' => fr' = renCallFrame ren fr ∧ StackRel ren sf st st'
  | .ret r st, .ret r' st' => r' = renRet ren r ∧ StackRel ren sf st st'
  | _, _ => False

/-! ## Renaming the state -/

/-- An activation renamed: its heap mark (a block count, `Act.mark`), its parameter shadows'
blocks, its written intervals' blocks, its `va_list` records, its external limits, its late
claims. -/
def renAct (ren : BlockId → BlockId) (a : Act) : Act :=
  { a with
    mark := ren a.mark
    params := a.params.map fun p => { p with blk := ren p.blk }
    written := a.written.map fun w => (ren w.1, w.2)
    va := a.va.map fun r => { r with save := renPtr ren r.save, over := renPtr ren r.over }
    vaLive := a.vaLive.map fun v => (ren v.1, v.2)
    ext := a.ext.map fun x => { x with mark := ren x.mark, objs := x.objs.map ren }
    cbLate := renLate ren a.cbLate }

/-- **The `argv` array's exception cells**: bytes `8 ..< 16` of block `b`, the array's second cell
(the terminator: zero bits on the unlinked side, a null-pointer fragment on the linked side,
`StartLinkPrologue.argvMem`). -/
def argvZ (b : BlockId) : List (BlockId × Nat) := (List.range 8).map fun i => (b, 8 + i)

/-- **The unlinked `argv` array block**: `argvSetupL` (LCfg.lean:623) allocates the string at
`Cut.initU`, then the array, right after `initModule`. -/
def Cut.argvArr (c : Cut) : BlockId := c.initU + 1

/-- **`Cut.argv` is `main`'s shape** : with `main` found by `Start.mainOf?` (the
`startL`/`Start.link` search), `argv` is `mainArgsL`'s test `main.ty == i32 (i32, ptr)`. -/
theorem Cut.argv_ofLink {m : Module} (lm : Module) {f : FnId} {main : Func}
    (h : Start.mainOf? m = some (f, main)) :
    (Cut.ofLink m lm).argv = (main.ty == ⟨[.int 32, .ptr], .int 32, false⟩) := by
  simp only [Cut.ofLink, h]

/-- **Shape B gives `c.argv = true`** (`main.ty = StartLinkWfLink.tyB`, written out), for
R-init's shape-B branch. -/
theorem Cut.argv_of_tyB {m : Module} (lm : Module) {f : FnId} {main : Func}
    (h : Start.mainOf? m = some (f, main)) (ht : main.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    (Cut.ofLink m lm).argv = true := by
  rw [Cut.argv_ofLink lm h, ht]; rfl

/-- **Shape A gives `c.argv = false`** (`main.ty = StartLinkWfLink.tyA`, written out): R-init's
shape-A branch must then set `Z = []`. -/
theorem Cut.argv_of_tyA {m : Module} (lm : Module) {f : FnId} {main : Func}
    (h : Start.mainOf? m = some (f, main)) (ht : main.ty = ⟨[], .int 32, false⟩) :
    (Cut.ofLink m lm).argv = false := by
  rw [Cut.argv_ofLink lm h, ht]; rfl

/-- **`Cut.argv` and the unlinked set-up** : at `startL`'s `main` (index `f`, function `fn`),
`Cut.argv` is the test by which `mainArgsL file fn` makes the `argv` pair (`argvSetupL`). -/
theorem Cut.argv_of_startL {m : Module} (lm : Module) {file : String} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) {fn : Func}
    (hfn : m.funcs[f]? = some fn) :
    (Cut.ofLink m lm).argv = (fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩) := by
  have hmi : mainIdx m = some f := by
    unfold startL at hs
    cases h : mainIdx m with
    | none => simp [h] at hs
    | some g =>
      simp only [h, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hs
      obtain ⟨fn', -, h2⟩ := hs
      split at h2
      · cases h2; rfl
      · cases h2
  have hmo : Start.mainOf? m = some (f, fn) := by
    unfold mainIdx at hmi
    unfold Start.mainOf?
    simp [hmi, hfn]
  exact Cut.argv_ofLink lm hmo

/-- `Cut.argv` does not depend on the linked module. -/
theorem Cut.argv_ofLink_eq (m lm lm' : Module) : (Cut.ofLink m lm).argv = (Cut.ofLink m lm').argv :=
  rfl

/-- **The states** (module docstring). `startFn` is the linked start function's id; `sa` its
activation. -/
structure StRen (c : Cut) (k : Off) (δ : Nat) (Z : List (BlockId × Nat))
    (startFn : FnId) (sU sL : St) : Prop where
  mem : MemRen c.ren δ c.extra Z sU.mem sL.mem
  /-- Every exception cell is an `argv` terminator cell: a proved invariant, set
  at R-init (`Z = argvZ c.argvArr` in shape B, `[]` in shape A) and kept because every law's `Z'` is
  a sublist of `Z`. `byteReadReach`'s `offZ` reads it. `c.argv = true`: a
  non-empty `Z` only in shape B, where the unlinked `argv` array is block `c.argvArr`; in shape A
  `Z = []`. -/
  zArgv : ∀ x ∈ Z, c.argv = true ∧ x ∈ argvZ c.argvArr
  tickI : sL.ticks.int = sU.ticks.int + k.kI
  tickE : sL.ticks.env = sU.ticks.env + k.kE
  globals : sL.addrs.globals.toList.take c.g = sU.addrs.globals.toList.map (renPtr c.ren)
  funcs : sL.addrs.funcs.toList.take c.f = sU.addrs.funcs.toList.map (renPtr c.ren)
  decls : sL.addrs.decls.toList.take c.d = sU.addrs.decls.toList.map (renPtr c.ren)
  blocks : ∃ sb, sL.addrs.blocks = sb ++ sU.addrs.blocks.map fun x => (x.1, renPtr c.ren x.2)
  named : ∀ b, c.ren b ∈ sL.addrs.named ↔ b ∈ sU.addrs.named
  named_extra : ∀ b' ∈ sL.addrs.named, (∃ b, c.ren b = b') ∨ c.extra b'
  optL : sL.addrs.allOptnone = false
  errnoU : sU.addrs.errno = none
  /-- The linked `errno` object, when the link adds one (`Start.needsErrno m`, Start.lean:258-260,
  302), is an extra: an F4 program declaring only `free`, or nothing, has none. -/
  errnoL : ∀ q, sL.addrs.errno = some q → c.extra q.blk
  active : sL.active = sU.active ++ [startFn]
  acts : ∃ sa, sL.acts = sU.acts.map (renAct c.ren) ++ [sa]
  /-- Every heap mark (a block count) of an unlinked activation is a run count, so `c.ren` of it is
  the linked count. -/
  mark_ge : ∀ a ∈ sU.acts, c.initU ≤ a.mark ∧ ∀ x ∈ a.ext, c.initU ≤ x.mark
  eh : sL.eh = sU.eh.map (renPtr c.ren)
  atexit : sL.atexit =
    { sU.atexit with handlers := sU.atexit.handlers.map fun h => (renVal c.ren h.1, renVal c.ren h.2) }
  nextAct : sL.nextAct = sU.nextAct
  tagged : sL.tagged = sU.tagged
  envHeld : sL.envHeld = sU.envHeld.map fun h => (c.ren h.1, h.2)
  envKept : sL.envKept = sU.envKept.map fun h => (c.ren h.1, h.2)
  deferWhy : sL.deferWhy = sU.deferWhy
  spawned : sL.spawned = sU.spawned
  os : sL.os = sU.os

/-- `zArgv` is kept by a law whose new exception cells are a subset of the old ones. -/
theorem zArgv_mono {c : Cut} {Z Z' : List (BlockId × Nat)}
    (h : ∀ x ∈ Z, c.argv = true ∧ x ∈ argvZ c.argvArr)
    (hsub : ∀ x ∈ Z', x ∈ Z) : ∀ x ∈ Z', c.argv = true ∧ x ∈ argvZ c.argvArr :=
  fun x hx => h x (hsub x hx)

/-- **R**: the linked configuration `xL` and the unlinked one `xU` while `main` runs. -/
structure Rel (c : Cut) (k : Off) (δ : Nat) (Z : List (BlockId × Nat))
    (startFn : FnId) (sf : FnFrame) (xU xL : MCfg) : Prop where
  st : StRen c k δ Z startFn xU.2 xL.2
  cfg : MRel c.ren sf xU.1 xL.1

/-! ## The oracles -/

/-- **The oracles agree** (address-free form): the environment
answers from `e0` on at offset `kE`, and the internal answers from `i0` on at offset `kI`. There is no
placement map: the unlinked oracle is `o` itself (`StartLinkOrc.orcOf o (fun _ => none)`,
`orcOf_none`), since `MemRen` relates the two memories up to addresses (`AddrRel`) and each side
carries its own `Placed`. -/
def OrcRel (k : Off) (oU oL : Orc) : Prop :=
  (∀ t, k.e0 ≤ t → oL.env (t + k.kE) = oU.env t) ∧
  (∀ t, k.i0 ≤ t → oL.int (t + k.kI) = oU.int t)

/-- The address-free unlinked oracle is `o`: `orcOf` with no placements answers `o`'s. -/
theorem orcOf_none (o : Orc) : StartLinkOrc.orcOf o (fun _ => none) = o := rfl

/-! ## The step classes -/

/-- The classes of steps, split between owners (module docstring). -/
inductive Cls where
  | mem | ctl | call | ret | env
  deriving DecidableEq, Repr, Inhabited

/-- The class of an instruction: memory operations and intrinsic calls `.mem`, other calls
`.call`, the rest `.ctl`. -/
def instCls : Inst → Cls
  | .alloca .. | .load .. | .store .. | .cmpxchg .. | .atomicrmw .. | .fence .. => .mem
  | .call c => match c.callee with
    | .intrinsic _ => .mem
    | _ => .call
  | _ => .ctl

/-- **The class of a configuration's step**: setting up a callee `.call`, a frame's end `.ret`, an
environment frame `.env`, a defined function's frame by its next instruction (`.ctl` at a
terminator). -/
def clsOf (m : Module) : MCfg → Cls
  | (.call _ _, _) => .call
  | (.ret _ _, _) => .ret
  | (.exec (.env _) _, _) => .env
  | (.exec (.fn fr) _, _) =>
    match m.funcs[fr.fn]? with
    | some fn => match fn.blocks[fr.blk]? with
      | some b => match b.insts[fr.pc]? with
        | some i => instCls i
        | none => .ctl
      | none => .ctl
    | none => .ctl

/-- **`main` is running**: the unlinked configuration is not the start frame's (`rootStack`'s
environment frame running, or a result returned into it). There the linked run takes the start
function's epilogue first. -/
def InMain (x : MCfg) : Prop :=
  match x.1 with
  | .call _ _ => True
  | .exec _ st => st ≠ []
  | .ret _ st => 1 < st.length

/-! ## The per-step simulation -/

/-- **The lock-step simulation of one unlinked step of class `cls`** while `main` runs, from
`Rel`-related configurations of a pair satisfying `P`: the linked step emits the same events and
reaches a related configuration (for some new exception cells `Z'`; there is no address set), or ends
with the same outcome (the result renamed), or diverges alike. Address facts an arm needs (e.g.
`memcpy_ren`'s per-side no-overlap `hoU`/`hoL`, the uses of the dropped `hwm_le`/`mark_le`) come
per side from `Mem.Placed`: `StartLinkRelPlaced.placedU_stmt` on the unlinked run and
`placedL_stmt` on the linked one, via `P`'s reachability. -/
def StepSim (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off)
    (startFn : FnId) (P : MCfg → MCfg → Prop) (cls : Cls) : Prop :=
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
    P xU xL → InMain xU → clsOf m xU = cls → OrcRel k oU oL →
    Rel c k δ Z startFn sf xU xL →
    (∀ l yU, machineT {} m oU xU = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL xL = .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r, machineT {} m oU xU = .ret l (.inr r) →
      ∃ r', machineT {} lm oL xL = .ret l (.inr r') ∧ r'.1 = r.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU xU = .div d → machineT {} lm oL xL = .div d)

/-- **The reachable pairs**: the unlinked configuration reachable in `runL m f args oU`, the
linked one in `runLinked m lm file o` (both `ReachL`, LibOkExact.lean:57). -/
def ReachPair (m lm : Module) (f : FnId) (args : M (List Val)) (oU oL : Orc) (xU xL : MCfg) :
    Prop :=
  ReachL m f args oU xU ∧ ReachL lm (Start.startFn lm) (pure []) oL xL

/-- **The step simulation of class `cls` at the start link** (`startLinkCore_stmt`'s premises, the
oracles `o` and `withStart (startOf m lm file) o`, the reachable pairs). Address-free form (option
(4)): the unlinked oracle is `o` itself (no `orcPrime`, no placement map). `GlueF3.ArgcFileOk m file`
is `startLink_stmt`'s premise (h): the `.mem`/`.env` arms read it, so they are
cases of `stepSim_stmt cls`, not instance-only. A `Prop`; nothing assumes it. Owners in the module
docstring. -/
def stepSim_stmt (cls : Cls) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    GlueF3.ArgcFileOk m file →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) cls

end Equiv.Whole.StartLinkRel
