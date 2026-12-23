import Equiv.Whole.ArgvStrLock

/-!
# The L-side half of the `argv` lock

`ArgvStrLock` states `StrLinkLStmt`: at every `ReachL` configuration `x` of the `"todo"` run,
`StrLockL m sb x` holds (F1 `regs`, F2 `mem`, F5 `low`, F6 `addrs`, F7 `stack`), given the
Vellvm-derived fields `StrLockV` (F3 `acc`, F4 `place`) at every reached configuration. This file
proves F1, F2, F6 and F7 by induction on `ReachL`, for one invariant `StrAvAt` that holds at the
set-up and that each continuing machine step keeps. F5 (`StrLow`) is given by `StrLowStmt` and
`ArgvStrLock`; `strLinkL_of` assembles `StrLinkLStmt` from both, with F8 (`StrShapeStmt`) for the
cases.

The proof follows the A route's `EnvAvoidReach`/`NoFragReach` (`UBFreeOracleIndepAEnvAvoid`,
`UBFreeOracleIndepANoFrag*`), with three F6 differences:
* `inttoptr` makes `.noprov` pointers. `PPtrOff` allows them, but constrains the recorded contributor
  (`provPick` takes it from the `.val` contributors of the slice, which avoid `A`).
* loads and stores at `ptr` type move pointer fragments through memory. F2 keeps every byte outside
  `sb + 1` off `A`, and F3 keeps every access off `A`, so a load never reads `sb + 1`'s fragment
  of `sb`.
* `malloc`/`free` and `ptrtoint` (`expose`): a fresh block is not in `A` (`sb + 1` is below the
  block count), and escaping or exposing a block needs a pointer to it in a register or an
  environment argument, which F1 excludes.

**The cases.** One generic step-case shape, `StepAt P`: a continuing machine step from a reached
configuration that satisfies `StrAvAt` and the selector `P` gives `StrAvAt`. The selectors are the
machine's: a call starting, a function frame at a head of each instruction kind (call, `alloca`,
load, store, any other instruction, terminator), an environment frame, a result returning to a
function frame or to an environment frame. `strAvAt_reach` assembles them.

Status: definitions and statements; the case Props are named premises (no `sorry`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)

/-! ## The invariant -/

/-- **The invariant of the induction**: both `argv` blocks are allocated (so a fresh block is not
one of them), and F1, F2, F6, F7. -/
structure StrAvAt (m : Module) (sb : BlockId) (x : MCfg) : Prop where
  bound : sb + 1 < x.2.mem.blocks.size
  regs : StrRegs m sb x
  mem : StrMem sb x.2.mem
  addrs : StrAddrs sb x.2.addrs
  stack : StrStack sb x.2.mem

/-- **The setting of a case**: `StrCtx` at the `"todo"` oracle `o` and string block `sb`, with the
Vellvm-derived fields at every reached configuration (`StrLinkLStmt`'s premise), and the F6 shape
(F8, `StrShapeStmt`) and F5 (`StrLowStmt`) there too: the cases then see only
`puts`/`putchar`/`malloc`/`free` acting, no unwinding and no
callback result.

State outside the frames that holds pointers (`s.eh`, `s.atexit.handlers`, the activation records'
`va` areas and parameters, `FnFrame.calleeLate`, `envHeld`) is not in `StrAvAt`: in F6 it is empty
or never flows into a register (`calleeLate.retd` is only compared), which the cases take from
`StrCtx` and `ReachL` where they need it. -/
def AvCtx (m : Module) (f : FnId) (o : Orc) (sb : BlockId) : Prop :=
  ∃ p fn l s1, StrCtx p m f fn l s1 ∧ o = oracleOf6 p m "todo" ∧ sb = s1.mem.blocks.size ∧
    ∀ x, ReachL m f (argcArgsL "todo") o x →
      StrLockV m o sb x ∧ StrShape m x ∧ StrLow sb x.2.mem

/-! ## The cases -/

/-- **The set-up**: the call `mainSetupG` returns, above the start frame. -/
def StartCase : Prop :=
  ∀ m f o sb, AvCtx m f o sb → ∀ l c s,
    (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s) →
      StrAvAt m sb (.call c rootStack, s)

/-- **A continuing machine step from a reached configuration selected by `P`** keeps `StrAvAt`.
`P` sees the module and the configuration. -/
def StepAt (P : Module → MCfg → Prop) : Prop :=
  ∀ m f o sb, AvCtx m f o sb → ∀ x, ReachL m f (argcArgsL "todo") o x → StrAvAt m sb x →
    P m x → ∀ l x', machineT {} m o x = .ret l (.inl x') → StrAvAt m sb x'

/-- A call about to start (`init`). -/
def SelCall (_ : Module) (x : MCfg) : Prop := ∃ c st, x.1 = .call c st

/-- A function frame whose head (`headInst`: the instruction at `pc`, or `none` past the last one)
satisfies `Q`. -/
def SelFn (Q : Option Inst → Prop) (m : Module) (x : MCfg) : Prop :=
  ∃ fr st, x.1 = .exec (.fn fr) st ∧ Q (headInst m fr)

/-- An acting or exiting environment frame (`envStep`). -/
def SelEnv (_ : Module) (x : MCfg) : Prop := ∃ e st, x.1 = .exec (.env e) st

/-- A result returning to a function frame (`fnResume`). -/
def SelFnResume (_ : Module) (x : MCfg) : Prop := ∃ r fr st, x.1 = .ret r (.fn fr :: st)

/-- A result returning to an environment frame (`EnvFrame.resume`). -/
def SelEnvResume (_ : Module) (x : MCfg) : Prop := ∃ r e st, x.1 = .ret r (.env e :: st)

/-- Arm: a call instruction (defined callee, declaration or intrinsic: `memcpy`/`memmove`/`memset`
write memory). -/
def CallCase : Prop := StepAt (SelFn fun i => ∃ c, i = some (.call c))

/-- Arm: an `alloca` (a fresh block, `≥ sb + 2`, pushed on the current memory frame). -/
def AllocaCase : Prop := StepAt (SelFn fun i => ∃ t cw n al sd, i = some (.alloca t cw n al sd))

/-- Arm: a load (F3: the address is off `A`; F2: the bytes read are off `A`). -/
def LoadCase : Prop :=
  StepAt (SelFn fun i => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp))

/-- Arm: a store (F3: the address is off `A`, so `sb + 1` is never written; F1: the value
stored is off `A`). -/
def StoreCase : Prop :=
  StepAt (SelFn fun i => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp))

/-- Arm: any other instruction (arithmetic, `getelementptr`, casts including `inttoptr` and
`ptrtoint`, comparisons, `select`, `freeze`, aggregates). -/
def OpCase : Prop :=
  StepAt (SelFn fun i => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
    (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
    (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
    (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp))

/-- Arm: the terminator (or no head instruction). -/
def TermCase : Prop := StepAt (SelFn fun i => i = none)

/-- An environment frame's step (`puts`, `putchar`, `malloc`, `free`, exit processing). -/
def EnvStepCase : Prop := StepAt SelEnv

/-- A call starts (`init`: `initFn` binds the arguments; a declaration gets an environment
frame). -/
def InitCase : Prop := StepAt SelCall

/-- A result comes back to a defined function's frame. -/
def FnResumeCase : Prop := StepAt SelFnResume

/-- A result comes back to an environment frame. -/
def EnvResumeCase : Prop := StepAt SelEnvResume

/-! ## The assembly -/

/-- **The function frame's step from its arms**: every head is one of the six arms. -/
theorem fnStepAt_of (hC : CallCase) (hA : AllocaCase) (hL : LoadCase) (hS : StoreCase)
    (hO : OpCase) (hT : TermCase) : StepAt (SelFn fun _ => True) := by
  intro m f o sb hc x hx hI ⟨fr, st, hfr, _⟩ l x' hm
  cases hi : headInst m fr with
  | none => exact hT m f o sb hc x hx hI ⟨fr, st, hfr, hi⟩ l x' hm
  | some i =>
    cases i with
    | call c => exact hC m f o sb hc x hx hI ⟨fr, st, hfr, hi ▸ ⟨c, rfl⟩⟩ l x' hm
    | alloca t cw n al sd =>
      exact hA m f o sb hc x hx hI ⟨fr, st, hfr, hi ▸ ⟨t, cw, n, al, sd, rfl⟩⟩ l x' hm
    | load t p al vol md atm sp =>
      exact hL m f o sb hc x hx hI ⟨fr, st, hfr, hi ▸ ⟨t, p, al, vol, md, atm, sp, rfl⟩⟩ l x' hm
    | store t v p al vol atm sp =>
      exact hS m f o sb hc x hx hI ⟨fr, st, hfr, hi ▸ ⟨t, v, p, al, vol, atm, sp, rfl⟩⟩ l x' hm
    | _ =>
      refine hO m f o sb hc x hx hI ⟨fr, st, hfr, ?_⟩ l x' hm
      rw [hi]
      exact ⟨_, rfl, fun _ h => Inst.noConfusion h, fun _ _ _ _ _ h => Inst.noConfusion h,
        fun _ _ _ _ _ _ _ h => Inst.noConfusion h, fun _ _ _ _ _ _ _ h => Inst.noConfusion h⟩

/-- **Every continuing step keeps `StrAvAt`**, from the five machine cases. A `.ret r []`
configuration does not continue (`mstep` returns `.inr r`). -/
theorem stepAt_all (hI : InitCase) (hF : StepAt (SelFn fun _ => True)) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) : StepAt fun _ _ => True := by
  intro m f o sb hc x hx hA _ l x' hm
  obtain ⟨c, s⟩ := x
  match c, hx, hA, hm with
  | .call cc st, hx, hA, hm => exact hI m f o sb hc _ hx hA ⟨cc, st, rfl⟩ l x' hm
  | .exec (.fn fr) st, hx, hA, hm => exact hF m f o sb hc _ hx hA ⟨fr, st, rfl, trivial⟩ l x' hm
  | .exec (.env e) st, hx, hA, hm => exact hE m f o sb hc _ hx hA ⟨e, st, rfl⟩ l x' hm
  | .ret r [], _, _, hm =>
    simp [machineT, SemM.cstep, mstep, SemM.run_pure] at hm
    rw [T.map_ret] at hm
    injection hm with _ hm
    simp [route] at hm
  | .ret r (.fn fr :: st), hx, hA, hm => exact hR m f o sb hc _ hx hA ⟨r, fr, st, rfl⟩ l x' hm
  | .ret r (.env e :: st), hx, hA, hm => exact hER m f o sb hc _ hx hA ⟨r, e, st, rfl⟩ l x' hm

/-- **`StrAvAt` at every reached configuration**, by induction on `ReachL`. -/
theorem strAvAt_reach (hS : StartCase) (hStep : StepAt fun _ _ => True) {m : Module} {f : FnId}
    {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb) {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) : StrAvAt m sb x := by
  induction hx with
  | start h => exact hS m f o sb hc _ _ _ h
  | step hx hm ih => exact hStep m f o sb hc _ hx ih trivial _ _ hm

/-- **The L-side half of the link** from the cases and F5. -/
theorem strLinkL_of (hS : StartCase) (hI : InitCase) (hC : CallCase) (hA : AllocaCase)
    (hL : LoadCase) (hSt : StoreCase) (hO : OpCase) (hT : TermCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) (hLow : StrLowStmt) (hSh : StrShapeStmt) :
    StrLinkLStmt := by
  intro p m f fn l s1 hc hV x hx
  have hA' := strAvAt_reach hS (stepAt_all hI (fnStepAt_of hC hA hL hSt hO hT) hE hR hER)
    ⟨p, fn, l, s1, hc, rfl, rfl, fun y hy =>
      ⟨hV y hy, hSh p m f fn l s1 hc y hy, hLow p m f fn l s1 hc hV y hy⟩⟩ hx
  exact ⟨hA'.regs, hA'.mem, hLow p m f fn l s1 hc hV x hx, hA'.addrs, hA'.stack⟩

end Equiv.Whole.ArgvStrEq
