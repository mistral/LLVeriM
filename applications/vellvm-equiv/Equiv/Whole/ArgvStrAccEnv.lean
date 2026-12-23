import Equiv.Whole.ArgvStrLock

/-!
# F3.env reduced to the call site

`StrAcc.env` (`ArgvStrLock`, F3 at an environment frame) asks that an acting `free` or `puts`
frame's first argument is a pointer with provenance off the `argv` blocks, poison, null, or a
pointer without provenance at address `0` (`FreeArgOk`: `AccOffP`, and the `noprov 0` case).
An environment
frame's arguments are the arguments its call site evaluated (`init`: `args := c.args` of the call
target that `beginCall` returned to `fnStep`), and no environment step changes them (`envStep`,
`EnvFrame.resume`). So F3.env follows from F3 at the call site, stated on the raw operand value
(`StrAccCall`), in two halves:

* `EnvArgsCallSiteStmt`: at every reached acting `free`/`puts` frame, the frame below
  it is the caller, suspended at its call instruction; the caller was reached at that instruction
  (`fr0`, state `s0`), the call's callee is `.external e.decl`, and its `beginCall` at `s0` returned
  the target whose arguments are `e.args`. A `ReachL` induction (`fnStep`'s `.call` case, `init`'s
  `.decl` case; `envStep` and `EnvFrame.resume` keep `args`).
* `CallArgKeepStmt`: at a reached call of `free` or `puts`, when the raw value
  of the first operand is `FreeArgOk` (a pointer with provenance off `argv`, poison, null, or
  `noprov` at `0`), so is the first argument `beginCall` returns (`evalCallArgs` at plain attributes
  returns the pointer or poison; `CorrP` gives plain attributes).

`strAccEnv_of_call_of` composes them (proved here): `StrAccCall` on every reached configuration
gives `StrAccEnvStmt`, which is `StrAcc.env` verbatim, the premise `ArgvStrLinkV`
cites. Definitions and statements, plus the composition; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **F3 at an external call of `free` or `puts`** (the call-head obligation of the
correspondence): at a function frame whose head instruction calls declaration `d`, named `free` or
`puts`, the raw value of the first operand is `FreeArgOk`: a pointer with provenance off the `argv`
blocks, poison, null, or a pointer without provenance at address `0`. -/
def StrAccCall (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ fr st c d dc, x.1 = .exec (.fn fr) st → headInst m fr = some (.call c) →
    c.callee = .external d → m.decls[d]? = some dc → (dc.name = "free" ∨ dc.name = "puts") →
    ∀ a v, c.args.head? = some a → OpdVal o x.2 fr.env a.val v →
      FreeArgOk sb v

/-- `StrAcc.env`'s body at one configuration, verbatim. -/
def StrAccEnvAt (m : Module) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc →
    (dc.name = "free" ∨ dc.name = "puts") → ∀ v, e.args.head? = some v → FreeArgOk sb v

/-- **F3.env on every reached configuration**: `StrAcc.env` (binder). -/
def StrAccEnvStmt : Prop := OnReach fun _ m _ sb x => StrAccEnvAt m sb x

/-- **The reduction**: F3 at external call heads on every reached configuration gives F3.env. -/
def StrAccEnvOfCallStmt : Prop :=
  OnReach (fun _ m o sb x => StrAccCall m o sb x) → StrAccEnvStmt

/-- `beginCall` of call `c` in function `fn` with registers `ρ`, run at `o` from `s`, returned the
call target `tgt` (the main thread's, as `OpdVal`). -/
def BeginCallTo (m : Module) (fn : Func) (ρ : Env) (c : Call) (o : Orc) (s : St)
    (tgt : CallTarget) : Prop :=
  ∃ l s', (letI : Who := Who.main; (beginCall {} m fn ρ c : M (CallTarget ⊕ Val))).run o s =
    .ret l (.ok (.inl tgt), s')

/-- **The call site of an acting environment frame** at configuration `x` of the `"todo"` run: the
frame below it is a function frame `fr` (the caller, suspended); the caller was reached at its call
instruction as `fr0` (same function, block, position and registers as `fr`) at state `s0`; the
call's callee is `.external e.decl`; and its `beginCall` at `s0` returned a target whose arguments
are the frame's. -/
def EnvCallSite (m : Module) (f : FnId) (o : Orc) (e : EnvFrame) (st : List CallFrame) : Prop :=
  ∃ fr st' fr0 s0 c fn tgt, st = .fn fr :: st' ∧
    ReachL m f (argcArgsL "todo") o (.exec (.fn fr0) st', s0) ∧
    fr0.fn = fr.fn ∧ fr0.blk = fr.blk ∧ fr0.pc = fr.pc ∧ fr0.env = fr.env ∧
    headInst m fr0 = some (.call c) ∧ c.callee = .external e.decl ∧
    m.funcs[fr0.fn]? = some fn ∧ BeginCallTo m fn fr0.env c o s0 tgt ∧ tgt.args = e.args

/-- **Lemma 2 (`envArgs_callSite`)**: every reached acting environment frame of the
`"todo"` run for `free` or `puts` has its call site (`EnvCallSite`). Restricted to those frames:
`free` and `puts` are built-ins in F6, whose `envStep` keeps `e.args`; a frame of
a non-built-in declaration replaces them by `checkArgs`'s output on its first step
(`EnvFrame.firstChecks`). -/
def EnvArgsCallSiteStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 → ∀ x,
    ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
      ∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc →
        (dc.name = "free" ∨ dc.name = "puts") →
        EnvCallSite m f (oracleOf6 p m "todo") e st

/-- **Trap (a) (`callArgKeep`)**: at a reached call of `free` or `puts` (declaration `d`)
whose `beginCall` returned `tgt`, `tgt`'s first argument `v` comes from the call's first operand,
whose raw value `w` is `FreeArgOk` (a pointer with provenance off the `argv` blocks, poison, null, or
`noprov` at `0`) only if `v` is (`evalCallArgs` at plain attributes returns the pointer or poison, which
needs no mappedness). -/
def CallArgKeepStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 → ∀ fr0 st s0,
    ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") (.exec (.fn fr0) st, s0) →
    ∀ c d dc fnc tgt, headInst m fr0 = some (.call c) → c.callee = .external d →
      m.decls[d]? = some dc → (dc.name = "free" ∨ dc.name = "puts") →
      m.funcs[fr0.fn]? = some fnc →
      BeginCallTo m fnc fr0.env c (oracleOf6 p m "todo") s0 tgt →
      ∀ v, tgt.args.head? = some v →
        ∃ a w, c.args.head? = some a ∧ OpdVal (oracleOf6 p m "todo") s0 fr0.env a.val w ∧
          (FreeArgOk s1.mem.blocks.size w → FreeArgOk s1.mem.blocks.size v)

/-- **`strAccEnv_of_call` from the two halves**: the composition (proved). -/
theorem strAccEnv_of_call_of (hE : EnvArgsCallSiteStmt) (hK : CallArgKeepStmt) :
    StrAccEnvOfCallStmt := by
  intro hC p m f fn l s1 hctx x hx e st dc hxe hex hdc hname v hv
  obtain ⟨fr, st', fr0, s0, c, fnc, tgt, rfl, hr0, -, -, -, -, hh, hcal, hfn, hbc, hargs⟩ :=
    hE p m f fn l s1 hctx x hx e st dc hxe hex hdc hname
  obtain ⟨a, w, ha, hw, hwv⟩ := hK p m f fn l s1 hctx fr0 st' s0 hr0 c e.decl dc fnc tgt hh hcal
    hdc hname hfn hbc v (by rw [hargs]; exact hv)
  have hacc := hC p m f fn l s1 hctx _ hr0 fr0 st' c e.decl dc rfl hh hcal hdc hname a w ha hw
  exact hwv hacc

end Equiv.Whole.ArgvStrEq
