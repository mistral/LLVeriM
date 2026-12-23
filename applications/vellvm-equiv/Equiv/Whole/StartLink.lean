import Equiv.Whole.LibOkExact
import Equiv.Whole.GlueF4
import Equiv.Corr.FragmentF4
import Equiv.FragmentXMono
import Equiv.Whole.StartLinkRefusal
import Equiv.Whole.UBFreeOracleIndep
import LLVM2Lean

/-!
# The start link vs v0.3.1's `startL`/`mainArgsL`: statements

**Status:** proved, as `StartLinkPieces.startLink` and `StartLinkE1Ok.e1okLinked`.

The executable (`llvm2lean-run`, `Interp.prepare`,
../../llvm2lean/Interp.lean:976-1000)
does not run `main` of the module `m` directly: it links `m` with the start file first
(`Start.link`, LLVM2Lean/IR/Sem/Libc/Start.lean:399-411) and runs the linked module `lm`'s start
function `Start.startFn lm` (Start.lean:417), which calls `main` with `argc`/`argv` read from the
environment. The headlines E1/E1ok/E2/E3 (`Whole/Defs.lean`) are stated over v0.3.1's unlinked entry,
with `startL` (Defs.lean:100) and `mainArgsL` (:62) set up `main`'s arguments, and `runL`
(:91) runs `main` of `m` itself. This file states the **forward transfer** from the unlinked run to the
linked run (`runLinked`): `startLinkCore_stmt` (with the opaque `Start.refusal? m = none` as a premise)
and the stated result `startLink_stmt`, whose premises are all named and whose `refusal?` premise is
discharged by `StartLinkRefusal.refusal_none_of_F6fr_stmt` (`startLink_of_core`).

## The stated result and its premises

`startLink_stmt` : `InF4 p` → `scalarParamsD p` → `CorrP p m` → `RunHypF4 p` (`equiv_F4`'s premises)
→ (a) `StartFileOk file` → (g) `NoWrapGep p` → (h) `ArgcFileOk m file` → (A) `reservedGD p`
→ (e1) `noReservedDefs p`
→ (e2) `noLibcSingleDef p` → the link succeeds, `startL m file = some (f, args)`, and
`∀ o, LibOk m file o → ∃ o', LibOk m file o' ∧ ObsSame (ObsL (runLinked m lm file o)) (ObsL (runL m f args o'))`.

* (a) **`StartFileOk file`**: the file name has no NUL byte and `utf8ByteSize + 17 ≤ Libc.startLimit = 2^21`
  (`Libc.startVec`, Start.lean:113-121, with one string: `size = len + 1`, `size + 8·2 ≤ 2^21`; a NUL
  byte `0` is read back as `startByte 0 = 1`, Start.lean:93 and `startVecAnswers` :148). FileOk's 2^32
  bound is weaker, so this is a real narrowing. It is needed only when `main` is `i32 (i32, ptr)`
  (for `i32 ()` the start function calls no `argv`); it is kept unconditional, for simplicity.
* (g) **`UBFreeOracleIndep.NoWrapGep p`** (UBFreeOracleIndep.lean:150, syntactic and decidable): no
  `getelementptr` with `nusw` or `nuw` and without `inbounds`. Off its object such a `gep` reads the
  block's address (`blockAddr?`, `addrOk (a + off)`, LLVM2Lean/IR/Sem/Gep.lean),
  and the link may place a block at a different address than the unlinked run (the align-1 corner at
  address `1`, `StartLinkOrc.place_zero_align1`, the set `X` of `StartLinkRel`), so the poison verdict
  may differ. `RunHypF4`'s `InboundsInObject` excludes the out-of-object case on Vellvm's run only.
  The same premise as
  `UBFreeOracleIndepACor.equiv_F4_of_ubfreeZ_stmt`'s. Not needed by `linkedInit_noOom_stmt`. Rule-6
  witness: `StartLinkNoWrapGepWitness` (`x1g.ll`: linked UB at `x1o`, unlinked returns 7).
* (h) **`GlueF3.ArgcFileOk m file`** (GlueF3.lean:1355: if `main` is `i32 (i32, ptr)`, the file is
  `"todo"`): the same premise `equiv_F4` takes (F4.lean:86), so the composed E1/E1ok result narrows
  nothing beyond it. Needed for `free`'s argument at offset 0 on the unlinked side (the `.env` arm of
  `StartLinkRel.stepSim_stmt`: `free` tests its argument's address against 0, LLVM2Lean
  `deallocArg`, LLVM2Lean/IR/Sem/Libc/Base.lean; at offset 0 an `X` block's address is
  nonzero on both sides), which comes from `UBFreeOracleIndepARootOffFnAssembly.freeArgOff0` under
  `UBFreeF4.Setting` (UBFreeF4.lean:320, whose fifth conjunct is `ArgcFileOk`).
* (A) **`reservedGD p`**: no global or declaration named `__llvm2lean.…` (refusal? Start.lean:203).
  Option (A)'s fragment clause (`FragX.reservedFree`) is the same Boolean.
* (e1) **`noReservedDefs p`**: no definition named `__llvm2lean.…` (refusal? Start.lean:203, the `funcs`
  disjunct; not excluded by InF4..F6 under option (A)). Under (B) it is discharged by `InF4`.
* (e2) **`noLibcSingleDef p`**: every global named `__libc_single_threaded` is `private`/`internal`
  (refusal? Start.lean:209-211; D-0058; witness `StartLinkRefusal.witness_refusal`).

## Obligations (proved, not assumed)

* link success (`Start.link m = .ok lm`): `refusal? m = none` (`StartLinkRefusal`), `mainOf?`,
  `startFunc` and the linked module's wf: `Equiv.Whole.StartLinkWf.linkWith_check`
  (FVM has only `link_wf`, Start.lean:446, in the other direction).
* (b) no `oom` from the link's extra blocks: `linkedInit_noOom_stmt` here for
  `initModule lm`; the run's later allocations are part of the main proof (the link adds at most
  the `errno` object, 4 bytes, and the start function's blocks, within `PlaceOk.bound_ok`'s slack).
* (c) `Addrs.allOptnone` (always `false` on `lm`, `startFunc`'s default attributes): `StartLinkOptnone`
  (F4/F5 only; F6 is premise-scoped there).
* (d) the `errno` object and the library state: `StartLinkErrno`.
* the main simulation and the `ObsSame` transfer.

## What is not transferred

**E2 and E3 are not transferred** (the converse is not proved). The conclusion is `∀ o ∃ o'`: it
carries E1 and E1ok (`e1okLinked_stmt`), not E2, which is about `Orc.zero`. The link moves the bump
floor, so the linked run at `Orc.zero`, or at the link's compensation of it (`placeOwn`), is not
`runL` at `Orc.zero` (F6q-600, F6d-1972: h = 0x102020 / 0x202090 against 64 / 272).

## The pinned start answers

`runLinked` runs at `withStart {env := startAnswers file lm, skip := lm.declaredBytes,
own := startDraws m lm} o`, as `Prepared.run` does (Interp.lean:1014-1015, with `prepare`'s
`start`, :998-999): the start function's environment reads are `Start.answers lm [file] []`
(argc = 1, argv = [file]) by construction, whatever `o`, and the program's own answers are `o`'s.
The configuration is `{}`, as `runL`'s (its docstring: the executable's `Opts.cfg` is restated per
fragment), and the link's `signedChar` is the default `false` (`Opts.ctypeSignedChar`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Fragment

namespace Equiv.Whole.StartLink
set_option autoImplicit false

/-! ## Literal copies of the executable's start state (Interp.lean:591-638)

`Equiv` does not import `EquivHarness`, so these are copied; `EquivHarness/Interp.lean` has the
same text. -/

/-- `Interp.startAnswers` (Interp.lean:591). -/
def startAnswers (file : String) (lm : Module) : List Nat := Start.answers lm [file] []

/-- `Interp.startDraws` (Interp.lean:601-610): the internal positions of the link's own placements. -/
def startDraws (m lm : Module) : List Nat :=
  let g := lm.globals.size
  let f := lm.funcs.size
  let d := lm.decls.size
  let init := g + f + d + (lm.funcs.toList.map Func.addrCount).sum
  let labels := (lm.funcs.back?.map Func.addrCount).getD 0
  let ops := lm.decls.toList.filterMap fun dc => Libc.StartFn.ofName? dc.name
  let argv := if ops.contains .argv then 2 else 0
  List.range' m.globals.size (g - m.globals.size) ++ [g + f - 1] ++
    List.range' (g + f + m.decls.size) (d - m.decls.size) ++ List.range' (init - labels) labels ++
    (if ops.contains .envp then [init + argv, init + argv + 1] else [])

/-- `Interp.StartState` (Interp.lean:615-618). -/
structure StartState where
  env : List Nat := []
  skip : Nat := 0
  own : List Nat := []

/-- `Interp.skipOwn` (Interp.lean:622-623). -/
def skipOwn (own : List Nat) (o : Oracle) : Oracle := fun i =>
  if own.contains i then 0 else o (i - (own.filter (· < i)).length)

/-- `Interp.withStart` (Interp.lean:633-638). -/
def withStart (st : StartState) (o : Orc) : Orc :=
  { int := skipOwn st.own o.int,
    env := fun i =>
      if i < st.skip then o.env i
      else if i - st.skip < st.env.length then st.env.getD (i - st.skip) 0
      else o.env (i - st.env.length) }

/-- The start state `prepare` gives the linked module `lm` of `m` and the file `file`
(Interp.lean:998-999). -/
def startOf (m lm : Module) (file : String) : StartState :=
  { env := startAnswers file lm, skip := lm.declaredBytes, own := startDraws m lm }

/-- **The executable's run** of the linked module `lm` of `m`, at oracle `o`: `Prepared.run`
(Interp.lean:1014) at the configuration `{}`, i.e. `runL`'s shape with `lm`, its start function and
no arguments, at `withStart (startOf m lm file) o`. -/
def runLinked (m lm : Module) (file : String) (o : Orc) : T Event (Except Outcome Ret × St) :=
  Exec.finish <$>
    (runSetup {} lm (mainSetupG lm (Start.startFn lm) (pure []))).run
      (withStart (startOf m lm file) o) St.init

/-! ## Premises -/

/-- **(a) The file name the start function can give as `argv[0]`**: no NUL byte (a NUL is read
back as byte 1, `Libc.startByte`, Start.lean:93) and at most `2^21 - 17` bytes (`Libc.startVec`,
Start.lean:113-121: `startLimit < size + 8 * (n + 1)` is `unsupported`, with `n = 1`,
`size = len + 1`). FileOk's 2^32 bound is weaker, so this is a real narrowing. -/
def StartFileOk (file : String) : Prop :=
  (∀ b ∈ file.toUTF8.toList, b ≠ 0) ∧ file.utf8ByteSize + 17 ≤ Libc.startLimit

/-! ## Observations -/

/-- **The same LLVM2Lean observation**: the same output and the same end, or both diverge with the
same in-scope status and the same output limit (`Out.SameLimit`). It transfers `Agree` (both
sides of E1/E1ok). -/
def ObsSame {V : Type} : Obs V → Obs V → Prop
  | .fin o e, .fin o' e' => o = o' ∧ e = e'
  | .div c, .div c' =>
    ((∀ k, ∃ o, c k = .ok o) ↔ (∀ k, ∃ o, c' k = .ok o)) ∧ Out.SameLimit c c'
  | _, _ => False

/-! ## The statements -/

/-- **The core forward transfer** (with the opaque `refusal?` premise): for an F4 program's
counterpart `m` under `equiv_F4`'s premises and (a), the start link succeeds, `startL` starts `m`,
and every `LibOk` run of the linked module is observed as some `LibOk` run of `runL`. -/
def startLinkCore_stmt : Prop :=
  ∀ (p : Prog) (m : Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m → GlueF4.RunHypF4 p →
    StartFileOk file → UBFreeOracleIndep.NoWrapGep p → GlueF3.ArgcFileOk m file →
    Start.refusal? m = none →
    ∃ lm f args, Start.link m = .ok lm ∧ startL m file = some (f, args) ∧
      ∀ o, LibOk m file o → ∃ o', LibOk m file o' ∧
        ObsSame (ObsL (runLinked m lm file o)) (ObsL (runL m f args o'))

/-- **The stated start-link result**: `startLinkCore_stmt` with `refusal?` replaced by the named
premises (A) `reservedGD`, (e1) `noReservedDefs` and (e2) `noLibcSingleDef` (`StartLinkRefusal`). -/
def startLink_stmt : Prop :=
  ∀ (p : Prog) (m : Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m → GlueF4.RunHypF4 p →
    StartFileOk file → UBFreeOracleIndep.NoWrapGep p → GlueF3.ArgcFileOk m file →
    StartLinkRefusal.reservedGD p = true → StartLinkRefusal.noReservedDefs p = true →
    StartLinkRefusal.noLibcSingleDef p = true →
    ∃ lm f args, Start.link m = .ok lm ∧ startL m file = some (f, args) ∧
      ∀ o, LibOk m file o → ∃ o', LibOk m file o' ∧
        ObsSame (ObsL (runLinked m lm file o)) (ObsL (runL m f args o'))

/-- `refusal?` is discharged by the corresponding lemma (via `InF4 ⊆ InF5 ⊆ InF6 ⊆ InF6fr`). -/
theorem startLink_of_core (hcore : startLinkCore_stmt)
    (href : StartLinkRefusal.refusal_none_of_F6fr_stmt) : startLink_stmt :=
  fun p m file hp hi hc hrun hf hg ha hgd hd hs =>
    hcore p m file hp hi hc hrun hf hg ha (href p m hp.inF5.inF6.inF6fr hc hgd hd hs)

/-- **(b), the start**: the linked module's `initModule` does not run out of memory (the link adds
at most the `errno` object, 4 bytes aligned 4, to `m`'s globals, plus the start function's and the
start built-ins' code blocks), at every oracle. -/
def linkedInit_noOom_stmt : Prop :=
  ∀ (p : Prog) (m lm : Module) (o : Orc),
    InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∃ s, (haveI : Who := Who.main; (initModule lm : M Unit).run o St.init) = .ret [] (.ok (), s)

/-- **E1ok for the executable's (linked) run.** -/
def E1okLinked (ι : Equiv.Bridge.PtrMap) (p : Prog) (m : Module) (file : String) : Prop :=
  ∃ lm, Start.link m = .ok lm ∧
    ∃ oV, ObsV (runV p) oV ∧ ∀ o, LibOk m file o → Agree (RetRel ι) oV (ObsL (runLinked m lm file o))

/-- **The headline consumer**: `equiv_F4`'s `E1ok` transfers to the linked run, under the stated
result's extra premises (a), (g), (h), (A), (e1), (e2). Only this direction: E2 and E3 are not transferred. -/
def e1okLinked_stmt : Prop :=
  ∀ (ι : Equiv.Bridge.PtrMap) (p : Prog) (m : Module) (file : String),
    InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m → GlueF4.RunHypF4 p →
    StartFileOk file → UBFreeOracleIndep.NoWrapGep p → GlueF3.ArgcFileOk m file →
    StartLinkRefusal.reservedGD p = true → StartLinkRefusal.noReservedDefs p = true →
    StartLinkRefusal.noLibcSingleDef p = true →
    E1ok ι p m file → E1okLinked ι p m file

end Equiv.Whole.StartLink
