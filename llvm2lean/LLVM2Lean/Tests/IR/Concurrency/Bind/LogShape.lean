import LLVM2Lean.Tests.IR.Concurrency.Bind.Whole
import LLVM2Lean.Tests.IR.Sem.Abi
import LLVM2Lean.IR.Concurrency.Bind.LogShape

/-!
# Tests of the operations LLVM's steps append (`IR/Concurrency/Bind/LogShape.lean`)

* **The shapes** compose as the step's shape asks: reads then writes are a step's shape, writes
  then reads are not, and two steps' shapes are not one (`Shp.seq`); what is left of a step's
  shape after reads is a step's shape, after one update writes (`Shp.res`).
* **The arguments' passes**: the check pass reads every source, so two `byval` copies (reads, then
  writes) have the shape, and a call passing two `byval` arguments is `callArgsOk`; a `writable`
  argument's store-back reads, then writes, in the write pass (`gStoreBack`), so two store-backs in
  turn, or a copy's write before a store-back, do not (`OpsShape`, `argsShp`), and a call with two
  `writable` arguments, or a `byval` argument before a `writable` one, is not `callArgsOk`. A
  `byval` argument with a result that asks `dereferenceable` bytes is not either (`callResOk`). The
  check runs against every callee the module declares (`declH`), a variadic one at its parameter
  count (`declW`, `declV`), and Clang's module that passes an `sret` argument, then a `byval` one,
  satisfies `ModOk` (`LLVM2Lean/Tests/IR/Sem/Abi.lean`).
* **An `initializes` parameter is admitted** (`mutexInits`): the effect check writes nothing and
  a read writes the unmarked bytes' poison after it, so `ModOk` no longer excludes it. That gains
  the log shape and the bridges for the runs that stop before the parameter is finalized, and no
  threaded safety claim: over the guessing heap a normal return through the parameter's shadow is
  `unsupported`, and `Module.SafeThreads` excludes the module (`Module.noForeignLimits`).
* **On `mutex_counter`'s module** (`LLVM2Lean/Tests/IR/Concurrency/Bind/Whole.lean`, `mutexMod`): the
  module predicate holds (`Module.logOk`, `#guard`), and the bridge between the whole-run and the
  in-order judgements under SC and RC11 holds with the steps' shape proved
  (`llvmSC_reports_stop_whole_iff_logShape`, `llvmRC11_reports_stop_whole_iff_logShape`): the
  hypotheses left are the closure under facet re-orderings of whole moves and the race conditions on the
  graphs. Its setup, the module's initialisation, writes only (`entrySetup_appends`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.LogShape

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Whole (mutexMod bSC)

/-! ## The shapes -/

example : Shp.rd.seq Shp.wr = Shp.sh := by decide
example : Shp.wr.seq Shp.rd = Shp.top := by decide
example : Shp.sh.seq Shp.sh = Shp.top := by decide
example : Shp.sh.seq Shp.wr = Shp.sh := by decide
example : Shp.sh.res Shp.rd = Shp.sh := by decide
example : Shp.sh.res Shp.sh = Shp.wr := by decide
example : (Shp.rd.sup Shp.wr) = Shp.sh := by decide

/-! ## The arguments' write pass

A `byval` copy's source is read in the check pass, the copy written in the write pass; a
`writable` argument's store-back reads the bytes it stores back, then writes them, both in the
write pass (`gStoreBack`). -/

/-- A read of four bytes: a store-back's load. -/
def rdOp : BOp := .read .na 0 { blk := 0, off := 0, size := 4 } []
/-- A write of four bytes: the store-back's store, or a copy's write. -/
def wrOp : BOp := .write .na 1 { blk := 0, off := 0, size := 4 } [] []

/-- **One store-back has a step's shape** (`OpsShape`). -/
example : OpsShape [rdOp, wrOp] := Shp.Has.opsShape ⟨by decide, by decide⟩

/-- **Two in turn do not**, nor a copy's write before a store-back. -/
example : ¬ Shp.sh.Has [rdOp, wrOp, rdOp, wrOp] := fun h => absurd h.1 (by decide)
example : ¬ Shp.sh.Has [wrOp, rdOp, wrOp] := fun h => absurd h.1 (by decide)

/-- A `byval` argument. -/
def byvalArg : Arg := { ty := .ptr, val := .loc 0, attrs := { byval := some (.int 32), align := some 4 } }
/-- A `writable` argument of four dereferenceable bytes. -/
def writableArg : Arg := { ty := .ptr, val := .loc 0, attrs := { writable := true, deref := 4 } }
/-- A plain argument. -/
def plainArg : Arg := { ty := .ptr, val := .loc 0 }

/-- **The two passes of two copies have a step's shape**: reads, then writes. -/
example : OpsShape [rdOp, rdOp, wrOp, wrOp] := Shp.Has.opsShape ⟨by decide, by decide⟩

example : argsShp [] 0 [plainArg, byvalArg, plainArg] = Shp.wr := by decide
example : argsShp [] 0 [byvalArg, byvalArg] = Shp.wr := by decide
example : argsShp [] 0 [writableArg, byvalArg] = Shp.sh := by decide
example : argsShp [] 0 [byvalArg, writableArg] = Shp.top := by decide
example : argsShp [] 0 [writableArg, writableArg] = Shp.top := by decide

/-- A call of function `0` with the arguments `args`. -/
def callOf (args : List Arg) : Call :=
  { callee := .defined 0, fty := ⟨[.ptr, .ptr], .void, false⟩, args }

/-- A call of function `0` with a `byval` argument whose result asks `dereferenceable` bytes. -/
def call1d : Call :=
  { callOf [byvalArg, plainArg] with retAttrs := { deref := 8 } }

/-- **A call with two `writable` arguments, or a `byval` argument before a `writable` one, is not
admitted; two `byval` arguments, or a `writable` one before a `byval` one, are** (against a module
that declares no function, so no callee's attributes); **one with a `byval` argument and a
`dereferenceable` result is not**: its return frees the copy, then reads the result's liveness
bytes. -/
example : callArgsOk {} (callOf [writableArg, writableArg]) = false := by decide
example : callArgsOk {} (callOf [byvalArg, writableArg]) = false := by decide
example : callArgsOk {} (callOf [byvalArg, byvalArg]) = true := by decide
example : callArgsOk {} (callOf [writableArg, byvalArg]) = true := by decide
example : callArgsOk {} (callOf [byvalArg, plainArg]) = true := by decide
example : callArgsOk {} call1d = false := by decide

/-- The declaration `name` of type `ty` with the parameter attributes `ps`. -/
def declOf (name : String) (ty : FnTy) (ps : List ParamAttrs) : Decl :=
  { name, ty, paramAttrs := ps }

/-- A module that declares `h(ptr, ptr writable dereferenceable(4))`. -/
def declH : Module :=
  { decls := #[declOf "h" ⟨[.ptr, .ptr], .void, false⟩ [{}, { writable := true, deref := 4 }]] }

/-- **The arguments are checked against every callee the module declares**: a call passing a
`byval` argument, then a plain one, is admitted in a module that declares no function (above), and
excluded once the module declares a function whose second parameter is `writable`, whatever the
call's own callee. -/
example : callArgsOk declH (callOf [byvalArg, plainArg]) = false := by decide

/-- A module that declares the variadic `w(ptr writable dereferenceable(4), ...)`. -/
def declW : Module :=
  { decls := #[declOf "w" ⟨[.ptr], .void, true⟩ [{ writable := true, deref := 4 }]] }

/-- A module that declares the variadic `v(ptr byval(i32) align 4, ...)`. -/
def declV : Module :=
  { decls := #[declOf "v" ⟨[.ptr], .void, true⟩ [{ byval := some (.int 32), align := some 4 }]] }

/-- A call of declaration `0`, variadic after one `ptr`, with the arguments `args`. -/
def callVar (args : List Arg) : Call :=
  { callee := .external 0, fty := ⟨[.ptr], .void, true⟩, args }

/-- **A variadic callee is checked at its parameter count** (`Module.varargCounts`,
`varargSources`: an extra argument's source is its own `byval`): a `byval` extra argument after a
`writable` parameter is admitted, a `writable` extra argument after a `byval` parameter is not. -/
example : declW.varargCounts = [1] := by decide
example : callArgsOk declW (callVar [writableArg, byvalArg]) = true := by decide
example : callArgsOk declV (callVar [byvalArg, writableArg]) = false := by decide

/-! ## On a Clang module that passes and returns a struct by value

`LLVM2Lean/Tests/IR/Sem/Abi.lean`'s first program at `-O0` and at `-O2`: `twice` takes an `sret` (so
`writable`) argument, then a `byval` one, the form Clang emits for a C++ function that returns and
takes a class by value. -/

#guard match Frontend.elaborateText Tests.IR.Sem.Abi.bigO0 with
  | .ok m => m.logOk
  | .error _ => false
#guard match Frontend.elaborateText Tests.IR.Sem.Abi.bigO2 with
  | .ok m => m.logOk
  | .error _ => false

/-! ## On `mutex_counter`'s module -/

-- The module predicate holds of `mutex_counter`: no `byval` argument.
#guard mutexMod.logOk

/-- `mutex_counter` with an `initializes` parameter on its first function. -/
def mutexInits : Module :=
  { mutexMod with
    funcs := mutexMod.funcs.modify 0 fun fn =>
      { fn with paramAttrs := [{ initializes := [(0, 4)] }] } }

-- **An `initializes` parameter is no exclusion** (the effect check writes nothing, and neither
-- does the read site: the read's mask gives the unmarked bytes' poison): the module predicate
-- still holds.
#guard (mutexInits.funcs[0]!.paramAttrs.map (·.initializes)) == [[(0, 4)]]
#guard mutexInits.logOk

/-- **`mutex_counter`'s setup, its initialisation and entry call, writes only.** -/
example (pick : Pick) : LogS Shp.sh (entrySetup (H := GMem pick) mutexMod 0 []) :=
  (entrySetup_appends mutexMod 0 []).mono (by decide)

/-- **The two judgements on `mutex_counter` under SC with the steps' shape proved**
(`llvmSC_reports_stop_whole_iff_logShape`): from its initialisation and entry call, given the
module predicate (decided above), the closure under facet re-orderings of whole moves and no
read-modify-write racing with what it reads at a later byte. -/
example (pick : Pick) {po : POrc} (hok : mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])))
      (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])))
    (hfree : LlvmStopGraphs llvmSCModel RaceRule.none (fun _ : Event => (none : Option Empty)) pick {}
      mutexMod po (entrySetup mutexMod 0 []) fun G => UpdRaceFree G ((RC11.hb RC11.rs20).den G)) :
    PostUB.Reports (ε := Outcome) .stop bSC.wholeModel (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb bSC.runModel (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])) :=
  llvmSC_reports_stop_whole_iff_logShape rs20_ok.back (Module.logOk_iff.mp hok)
    ((entrySetup_appends mutexMod 0 []).mono (by decide)) hcl hfree

/-- **And under RC11** (C++20 release sequence), with its two race conditions. -/
example (pick : Pick) {po : POrc} (hok : mutexMod.logOk = true)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pick) {} mutexMod) po
        (gThreadsInit pick (entrySetup mutexMod 0 [])))
      (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])))
    (hfree : LlvmStopGraphs (llvmRC11Model RC11.rs20) RaceRule.none (fun _ : Event => (none : Option Empty))
      pick {} mutexMod po (entrySetup mutexMod 0 []) fun G =>
        UpdRaceFree G ((RC11.hb RC11.rs20).den G) ∧ JointFirstRaceFree G ((RC11.hb RC11.rs20).den G)) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).wholeModel
        (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11 (O := Empty) RC11.rs20 (fun _ => none)).runModel
        (tprogG (H := GMem pick) {} mutexMod) po (gThreadsInit pick (entrySetup mutexMod 0 [])) :=
  llvmRC11_reports_stop_whole_iff_logShape RC11.rs20 rs20_ok.back (Module.logOk_iff.mp hok)
    ((entrySetup_appends mutexMod 0 []).mono (by decide)) hcl hfree

/-- **The steps' shape on the controls and states the runs reach, for `mutex_counter`**
(`llvmLogShapeOn`). -/
example (pick : Pick) (hok : mutexMod.logOk = true) : LlvmLogShapeOn pick {} mutexMod :=
  llvmLogShapeOn (Module.logOk_iff.mp hok)

/-! ## `LlvmLogShape` as stated is false of every module

It quantifies over every control, and a setup control (`TCtlG.init`) carries any computation: one
that writes, then reads, appends a write before a read. Shown here for the module that declares
nothing; the setup runs first in every module's step. -/

/-- **A setup that writes, then reads.** -/
def wrRd (pick : Pick) : MG (GMem pick) CallTarget := do
  issue pick (.write .na 0 { blk := 0, off := 0, size := 1 } [Byte.poison])
  let _ ← issue pick (.read .na 1 { blk := 0, off := 0, size := 1 })
  return ⟨.fn 0, [], [], {}⟩

/-- Operations with the shape take the automaton from `rd` to `wr` at most (the converse of
`opsShape_of_run`). -/
theorem run_of_opsShape {ops : List BOp} (h : OpsShape ops) : OpPh.run .rd ops ≤ .wr := by
  obtain ⟨rs, u, ws, rfl, hu, hr, hw⟩ := h
  have h1 : OpPh.run .rd rs = .rd := by
    clear hu hw
    induction rs with
    | nil => rfl
    | cons o rs ih =>
      rw [OpPh.run_cons]
      simp only [OpPh.next, hr o (List.mem_cons_self ..), Bool.cond_true]
      exact ih fun o' h' => hr o' (List.mem_cons_of_mem _ h')
  have h2 : OpPh.run .rd (rs ++ u) ≤ .wr := by
    rw [OpPh.run_append, h1]
    match u, hu with
    | [], _ => decide
    | [o], _ =>
      show OpPh.next .rd o ≤ .wr
      simp only [OpPh.next]
      cases o.noLeave <;> decide
  have h3 : ∀ p, p ≤ OpPh.wr → OpPh.run p ws ≤ .wr := by
    clear h1 h2 hr
    induction ws with
    | nil => intro p hp; exact hp
    | cons o ws ih =>
      intro p hp
      rw [OpPh.run_cons]
      refine ih (fun o' h' => hw o' (List.mem_cons_of_mem _ h')) _ ?_
      have ho := hw o (List.mem_cons_self ..)
      cases p with
      | rd => show OpPh.next .rd o ≤ .wr; simp only [OpPh.next]; cases o.noLeave <;> decide
      | wr => show OpPh.next .wr o ≤ .wr; simp only [OpPh.next, ho, Bool.cond_true]; decide
      | bad => exact absurd hp (by decide)
  rw [OpPh.run_append]
  exact h3 _ h2

/-- **`LlvmLogShape` fails for the module that declares nothing**, from the setup that writes then
reads: the same holds of every module (the setup is the first thing a step runs). -/
theorem not_llvmLogShape_empty (pick : Pick) (cfg : SemCfg) : ¬ LlvmLogShape pick cfg {} := by
  intro h
  obtain ⟨hsh, -⟩ := h .root (.init (wrRd pick)) Orc.zero { mem := GMem.empty pick } _ _ _ rfl
  have key : ∀ x, x = OpPh.bad → ¬ x ≤ OpPh.wr := by intro x hx; subst hx; decide
  exact key _ (by rfl) (run_of_opsShape hsh)

end LLVM2Lean.Tests.IR.Concurrency.Bind.LogShape
