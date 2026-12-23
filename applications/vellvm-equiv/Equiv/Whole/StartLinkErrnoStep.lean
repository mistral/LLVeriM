import Equiv.Whole.StartLinkErrnoStdio

/-!
# (d3) `errno_step_stmt`: the assembly

This file states the remaining pieces of (d3) as `Prop`s and proves
`errno_step_stmt` (StartLinkErrno.lean:63-75) from them (`errno_step_of`).

* `envStepGA_stmt` (StartLinkErrnoEnvStep.lean): `envStep`'s built-in arm commutes with
  `withErrno (some q)` at the good answers when the call's `memory(...)` pushes an activation with
  full rights (`e.attrs.mem.uniform?.getD .readwrite = .readwrite`; then `GA` holds throughout and
  the leaves of StartLinkErrnoLeaves/StartLinkErrnoStdio apply).
* `envStepSlow_stmt` (StartLinkErrnoStepSlow.lean): the same when it does not
  (`uniform? = some a`, `a ≠ readwrite`): `a ∈ {none, read}` is `Libc.prelude`'s UB on both sides
  (`coversWrites`: the four built-ins write `inaccessiblemem`); at `a = write`, `checkEffect` takes
  its slow path, whose verdict reads `addrs.errno` only through `errnoAt` of the accessed block,
  which is not `q.blk` on either side.
* `transfer_stmt`, `patch_agree_stmt`, `patch_ok_stmt` (StartLinkErrnoStepOrc.lean):
  a step is the same at two oracles that agree below its final counters (`mstep_tickRead`), and
  the patched oracle `patchOrc` (the D-0047 answers made good at the step's counters) agrees with
  `o` below them under `LibChoiceOk`, and answers well.

The route: from the run at `o`, the run at `o' := patchOrc o dc (tick s .int) (tick s .env)` is the
same (`transfer_stmt`, `patch_agree_stmt`); at `o'` the step commutes with `withErrno (some q)`
(`envStepGA_stmt` or `envStepSlow_stmt`, by `machineT_comm`); the run from `withErrno (some q) s`
at `o'` ends with the same counters, so it is the run at `o` (`transfer_stmt` again).

No piece has a premise beyond `errno_step_stmt`'s binders: the guard `G` is the binders' facts on
`s` and the counters. In particular neither `PlainAttrs e.attrs` nor `dc.paramAttrs = {}` is used:
the attributes are split by `uniform?` instead.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.Step
set_option autoImplicit false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves

/-- **The guard of the step** at `q` and counters `Ni` (internal) and `Ne` (environment): the
facts `errno_step_stmt`'s binders give of the state. -/
def G (q : Ptr) (Ni Ne : Nat) (t : St) : Prop :=
  t.addrs.errno = none ∧ t.accessFree = true ∧ Equiv.Ops.HeapSite.PlainActs t.acts ∧
    q.blk < t.mem.blocks.size ∧ HasTicks.tick t .int = Ni ∧ HasTicks.tick t .env = Ne

/-- The facts of the call that the commutation uses, beside its attributes: `errno_step_stmt`'s
binders on the module, the frame and the arguments, and the good answers at the counters `Ni`
and `Ne` (`malloc`'s allocation succeeds; an output built-in's write succeeds). -/
structure CallOk (m : Module) (o : Orc) (e : EnvFrame) (dc : Decl) (q : Ptr) (Ni Ne : Nat) :
    Prop where
  builtin : Equiv.Corr.DeclsBuiltin m
  decl : m.decls[e.decl]? = some dc
  exit : e.exit = none
  started : e.started = false
  args : ∀ p : Ptr, Val.ptr (.val p) ∈ e.args → p.blk ≠ q.blk
  maxAlloc : ∀ w : BitVec 64, dc.builtin? = some .malloc → e.args.head? = some (.int 64 (.val w)) →
    w.toNat < Mem.maxAlloc
  intOk : dc.builtin? = some .malloc → o.int Ni ≠ 1
  envOk : (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) → o.env (Ne + 1) % 2 = 0

/-- **The step commutes, full rights**: the activation the call pushes
(`FnAttrs.envAct`) has every right `readwrite`. -/
def envStepGA_stmt : Prop :=
  ∀ (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (dc : Decl) (q : Ptr) (Ni Ne : Nat),
    CallOk m o e dc q Ni Ne → e.attrs.mem.uniform?.getD .readwrite = .readwrite →
    CommAt (withErrno (some q)) o (G q Ni Ne) (stepM m (.exec (.env e) st))

/-- **The step commutes, restricted rights**: the activation the call pushes has a
uniform right other than `readwrite`. -/
def envStepSlow_stmt : Prop :=
  ∀ (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (dc : Decl) (q : Ptr) (Ni Ne : Nat),
    CallOk m o e dc q Ni Ne → e.attrs.mem.uniform?.getD .readwrite ≠ .readwrite →
    CommAt (withErrno (some q)) o (G q Ni Ne) (stepM m (.exec (.env e) st))

/-- **The patched oracle**: `o` with the D-0047 answers of a step of built-in `dc` made good, at
the internal counter `Ni` (`malloc`: an answer `1`, a failing allocation, becomes `0`) and at the
environment counter `Ne + 1` (`puts`/`putchar`: an odd answer, a failing write, becomes `0`). -/
def patchOrc (o : Orc) (dc : Decl) (Ni Ne : Nat) : Orc :=
  match dc.builtin? with
  | some .malloc => { o with int := fun n => if n = Ni ∧ o.int n = 1 then 0 else o.int n }
  | some .puts | some .putchar =>
      { o with env := fun n => if n = Ne + 1 ∧ o.env n % 2 = 1 then 0 else o.env n }
  | _ => o

/-- **A step is the same at an oracle that agrees below its final counters.** -/
def transfer_stmt : Prop :=
  ∀ (m : Module) (o o' : Orc) (x : MCfg) (l : List Event) (z : MCfg ⊕ MEnd),
    machineT {} m o x = .ret l z →
    (∀ kd n, n < (HasTicks.ticks (postSt z)).get kd → o.get kd n = o'.get kd n) →
    machineT {} m o' x = .ret l z

/-- **The patched oracle agrees with `o` below the step's final counters** when the
step takes no failing answer (`LibChoiceOk`). -/
def patch_agree_stmt : Prop :=
  ∀ (o : Orc) (e : EnvFrame) (dc : Decl) (s s' : St), LibChoiceOk o e dc s s' →
    ∀ kd n, n < (HasTicks.ticks s').get kd →
      o.get kd n = (patchOrc o dc (HasTicks.tick s .int) (HasTicks.tick s .env)).get kd n

/-- **The patched oracle answers well** at the counters it patches. -/
def patch_ok_stmt : Prop :=
  ∀ (o : Orc) (dc : Decl) (Ni Ne : Nat),
    (dc.builtin? = some .malloc → (patchOrc o dc Ni Ne).int Ni ≠ 1) ∧
    ((dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) →
      (patchOrc o dc Ni Ne).env (Ne + 1) % 2 = 0)

theorem mapCfg_eq (q : Option Ptr) (y : MCfg ⊕ MEnd) :
    mapCfg (withErrno q) y = postWithErrno q y := by
  rcases y with ⟨c, s⟩ | ⟨r, s⟩ <;> rfl

theorem ticks_postWithErrno (q : Option Ptr) (y : MCfg ⊕ MEnd) :
    HasTicks.ticks (postSt (postWithErrno q y)) = HasTicks.ticks (postSt y) := by
  rcases y with ⟨c, s⟩ | ⟨r, s⟩ <;> rfl

/-- **(d3) from its pieces.** -/
theorem errno_step_of (hGA : envStepGA_stmt) (hSlow : envStepSlow_stmt) (hT : transfer_stmt)
    (hA : patch_agree_stmt) (hP : patch_ok_stmt) : errno_step_stmt := by
  intro m o e st s dc q hB hd hx hs h0 haf hpl hq hargs hmax l y hrun hok
  let Ni := HasTicks.tick s .int
  let Ne := HasTicks.tick s .env
  let o' := patchOrc o dc Ni Ne
  have hag := hA o e dc s (postSt y) hok
  -- the run at the patched oracle
  have hrun' : machineT {} m o' (.exec (.env e) st, s) = .ret l y := hT m o o' _ l y hrun hag
  have hc : CallOk m o' e dc q Ni Ne :=
    ⟨hB, hd, hx, hs, hargs, hmax, (hP o dc Ni Ne).1, (hP o dc Ni Ne).2⟩
  have hcomm : CommAt (withErrno (some q)) o' (G q Ni Ne) (stepM m (.exec (.env e) st)) := by
    by_cases he : e.attrs.mem.uniform?.getD .readwrite = .readwrite
    · exact hGA m o' e st dc q Ni Ne hc he
    · exact hSlow m o' e st dc q Ni Ne hc he
  have hG : G q Ni Ne s := ⟨h0, haf, hpl, hq, rfl, rfl⟩
  have hW : machineT {} m o' (.exec (.env e) st, withErrno (some q) s) =
      .ret l (postWithErrno (some q) y) := by
    rw [machineT_comm hcomm hG, hrun', T.map_ret, mapCfg_eq]
  -- back to `o`: the run from `withErrno (some q) s` ends with `y`'s counters
  refine hT m o' o _ l _ hW fun kd n hn => ?_
  rw [ticks_postWithErrno] at hn
  exact (hag kd n hn).symm

end Equiv.Whole.StartLinkErrno.Step
