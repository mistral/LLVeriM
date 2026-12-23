import Equiv.Whole.ArgvStrAccessFreeLeave

/-!
# Rule 6 for `keepsFree_leave` and `keepsFree_vaNoteCall`

Concrete runs, which the kernel evaluates, of LLVM2Lean's `leave` and `vaNoteCall`, starting from
the fast path (`St.init`, `accessFree = true`).

**Instances.**
- `enterLeave_ok` / `enterLeave_free`: an activation and a memory frame are pushed (as `initFn`
  does), then `leave` returns. The run ends with a value, on the fast path, with no activation
  left. So the pop is exercised, and `keepsFree_leave_run` reads the lemma at the run of `leave`
  from the entry's state.
- `noteRun_ok` / `noteRun_free`: a call to a variadic definition notes its extra argument on the
  caller's activation (`vaCall` is set), and the run stays on the fast path;
  `keepsFree_vaNoteCall_run` reads the lemma at the run of `vaNoteCall` from the caller's state.
- `armB_pre` / `leaveI_ok` / `keepsFree_leaveI_run`: a callee with an `initializes` pointer
  parameter whose shadow has exit gaps, so `leave` goes through `exitParams`' `finalizeInit` and
  `checkFinalize`'s activation rewrite (the arm that needs `FixesFrom`).

**Mutations** (which lemma each targets).
- `not_keepsFree_pushRead` (targets `KeepsFree` itself, not `leave`/`vaNoteCall`): pushing a
  `memory(read)` activation (`pushAct`, which `initFn` runs at a callee's attributes met with the
  site's) leaves the fast path. So `KeepsFree` is not trivial, and `leave`'s pop and `vaNoteCall`'s
  `vaCall` write are the steps that keep it.
- `not_fixes_afProj_leave` (targets `keepsFree_leave`): `leave` changes what `accessFree` reads (the
  activations), so it does not `Fixes afProj`. The lemma needs `KeepsFree` (from a state on the fast
  path), not the state-blind form.
- `leave_restores` (targets `keepsFree_leave`): from a state off the fast path (a `memory(read)`
  activation on top), `leave` pops it and ends on the fast path. So `leave` writes the activations,
  and `KeepsFree` is a statement about runs that start on the fast path.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.LeaveExamples

open Equiv.Ops

local instance : Who := Who.main

/-- Whether a run that ends, ends on the fast path (`true` for a diverging run). -/
def afAfter? {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (_, s) => s.accessFree
  | _ => true

/-- Whether a run ended with a value. -/
def okAfter? {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (.ok _, _) => true
  | _ => false

/-- The number of activations at the end of a run. -/
def actsLen? {α : Type} : T Event (Except Outcome α × St) → Nat
  | .ret _ (_, s) => s.acts.length
  | _ => 0

/-- `KeepsFree` read at one run. -/
theorem afAfter_of_keepsFree {α : Type} {x : M α} (h : KeepsFree x) {o : Orc} {s : St}
    (hs : s.accessFree = true) : afAfter? (x.run o s) = true := by
  cases hr : x.run o s with
  | div _ => rfl
  | ret l p => obtain ⟨r, s'⟩ := p; exact h o s l r s' hs hr

theorem init_free : St.init.accessFree = true := by decide

/-- A function with no attributes. -/
def f0 : Func := { name := "f", ty := { ret := .void, params := [] }, blocks := #[] }

def ρ0 : Env := Env.jump #[] 0 []

/-! ## Instances -/

/-- The entry's activation and frame, which `leave` pops. -/
def enter0 : M Unit := do
  pushAct {}
  LHeap.access Who.main (.pushFrame {} 0)

def enterLeave : M StepRes := do
  enter0
  leave f0 ρ0 (.ret .unit)

def enterLeaveRun : T Event (Except Outcome StepRes × St) := enterLeave.run Orc.zero St.init

theorem enterLeave_ok : okAfter? enterLeaveRun = true := by decide +kernel
theorem enterLeave_free : afAfter? enterLeaveRun = true := by decide +kernel
theorem enterLeave_popped : actsLen? enterLeaveRun = 0 := by decide +kernel

/-- A variadic callee type with no fixed parameter. -/
def vaTy : FnTy := { ret := .void, params := [], varargs := true }

def noteCall : M Unit := do
  pushAct {}
  vaNoteCall vaTy (.fn 0) [{ ty := .int 32, val := default }]

def noteRun : T Event (Except Outcome Unit × St) := noteCall.run Orc.zero St.init

/-- Whether the innermost activation carries a noted call. -/
def noted? : T Event (Except Outcome Unit × St) → Bool
  | .ret _ (_, s) => (s.acts.head?.bind (·.vaCall)).isSome
  | _ => false

theorem noteRun_ok : okAfter? noteRun = true := by decide +kernel
theorem noteRun_noted : noted? noteRun = true := by decide +kernel
theorem noteRun_free : afAfter? noteRun = true := by decide +kernel

/-- The caller's state: one activation, on the fast path. -/
def callerSt : St :=
  match ((pushAct {} : M Unit).run Orc.zero St.init) with | .ret _ (_, s) => s | _ => St.init

theorem callerSt_free : callerSt.accessFree = true := by decide +kernel

/-- **The lemma at the run**: `keepsFree_vaNoteCall` from the caller's state. -/
theorem keepsFree_vaNoteCall_run :
    afAfter? ((vaNoteCall vaTy (.fn 0) [{ ty := .int 32, val := default }] : M Unit).run
      Orc.zero callerSt) = true :=
  afAfter_of_keepsFree (keepsFree_vaNoteCall _ _ _) callerSt_free

/-! ## Mutations -/

/-- `memory(read)`, uniform. -/
def memRead : MemEffects :=
  { argmem := .read, inaccessiblemem := .read, errnomem := .read, other := .read }

def pushRead : M Unit := pushAct { mem := memRead }

theorem pushRead_off : afAfter? (pushRead.run Orc.zero St.init) = false := by decide +kernel

/-- **Mutation: a `memory(read)` activation leaves the fast path.** -/
theorem not_keepsFree_pushRead : ¬ KeepsFree pushRead := fun h => by
  have := afAfter_of_keepsFree h (o := Orc.zero) init_free
  rw [pushRead_off] at this
  cases this

/-- After the entry, `leave` changes the activations. -/
def leaveAfter : T Event (Except Outcome StepRes × St) :=
  (leave f0 ρ0 (.ret .unit) : M StepRes).run Orc.zero
    (match (enter0.run Orc.zero St.init) with | .ret _ (_, s) => s | _ => St.init)

theorem enter0_acts : actsLen? (enter0.run Orc.zero St.init) = 1 := by decide +kernel

/-- The state after the entry is on the fast path. -/
theorem enter0_free :
    (match (enter0.run Orc.zero St.init) with | .ret _ (_, s) => s | _ => St.init).accessFree
      = true := by decide +kernel

/-- **The lemma at the run**: from the entry's state (on the fast path, one activation),
`keepsFree_leave` keeps the fast path across the pop. -/
theorem keepsFree_leave_run : afAfter? leaveAfter = true :=
  afAfter_of_keepsFree (keepsFree_leave f0 ρ0 (.ret .unit)) enter0_free

/-- **Mutation: `leave` does not `Fixes afProj`.** -/
theorem not_fixes_afProj_leave : ¬ Fixes afProj (leave f0 ρ0 (.ret .unit) : M StepRes) := by
  intro h
  have h1 := enter0_acts
  have h2 : actsLen? leaveAfter = 0 := by decide +kernel
  have hok : okAfter? leaveAfter = true := by decide +kernel
  revert h1 h2 hok
  unfold leaveAfter
  cases he : enter0.run Orc.zero St.init with
  | div _ => intro h1; cases h1
  | ret l p =>
    obtain ⟨r, s⟩ := p
    intro h1
    cases hr : (leave f0 ρ0 (.ret .unit) : M StepRes).run Orc.zero s with
    | div _ => intro _ hok; cases hok
    | ret l' p' =>
      obtain ⟨r', s'⟩ := p'
      intro h2 _
      have := congrArg Prod.snd (h.run hr)
      simp only [afProj] at this
      simp only [actsLen?] at h1 h2
      rw [(Prod.mk.inj this).1] at h2
      omega

/-- From off the fast path (a `memory(read)` activation on top), `leave` pops it and ends on the
fast path. -/
def offLeave : M StepRes := do
  pushAct {}
  LHeap.access Who.main (.pushFrame {} 0)
  pushRead
  LHeap.access Who.main (.pushFrame {} 0)
  leave f0 ρ0 (.ret .unit)

theorem leave_restores : okAfter? (offLeave.run Orc.zero St.init) = true ∧
    afAfter? (offLeave.run Orc.zero St.init) = true ∧
    afAfter? ((do pushAct {}; LHeap.access Who.main (.pushFrame {} 0); pushRead : M Unit).run
      Orc.zero St.init) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Instance through `exitParams`' `initializes` arm (`checkFinalize`)

`f0` has no parameters, so the runs above never enter `exitParams`. Here the callee `fI` has one
pointer parameter with `initializes((0, 8))`, the caller `malloc`s 8 bytes and passes them, and
the callee's activation records the parameter's shadow with nothing written (`prI`). At `leave`,
`checkFinalize`'s guards pass (`armB_pre`: the block is live, the shadow has exit gaps, the exit
check is a write, two activations, fast path), so its `exitView` / `unexit` rewrite of the
activations runs: the arm for which `keepsFree_checkFinalize` needs `FixesFrom`, not
`Fixes afProj`. -/

/-- A callee with one `initializes((0, 8))` pointer parameter. -/
def fI : Func :=
  { toDecl := { name := "g", ty := { ret := .void, params := [.ptr] },
                paramAttrs := [{ initializes := [(0, 8)] }] },
    blocks := #[] }

/-- The parameter's shadow: index 0, the caller's block, nothing written yet. -/
def prI (b : BlockId) : ParamShadow := { idx := 0, blk := b, inits := [(0, 8)] }

/-- Caller entry, `malloc(8)`, callee entry with the parameter's shadow. -/
def preI : M Ptr := do
  enter0
  let p ← LHeap.access Who.main (.malloc .malloc 8 8 true 0)
  enter0
  modify fun s => s.setActs (match s.acts with
    | a :: r => { a with params := [prI p.blk] } :: r
    | [] => [])
  return p

def preIRun : T Event (Except Outcome Ptr × St) := preI.run Orc.zero St.init

/-- The state and pointer before `leave`. -/
def preISt : St := match preIRun with | .ret _ (_, s) => s | _ => St.init
def preIP : Ptr := match preIRun with | .ret _ (.ok p, _) => p | _ => default

/-- `checkFinalize`'s guards at the state before `leave`. -/
def armB : T Event (Except Outcome Ptr × St) → Bool
  | .ret _ (.ok p, s) =>
    match HeapReg.recsOf s.mem p.blk with
    | some k => !(k.live == .freed) && !((prI p.blk).exitGaps k.size).isEmpty &&
        (match s.exitAt (prI p.blk) (some (.ptr (.val p))) with | .write => true | _ => false) &&
        s.acts.length == 2 && s.accessFree
    | none => false
  | _ => false

theorem armB_pre : armB preIRun = true := by decide +kernel

theorem preISt_free : preISt.accessFree = true := by decide +kernel

def leaveIRun : T Event (Except Outcome StepRes × St) :=
  (leave fI #[.ptr (.val preIP)] (.ret .unit) : M StepRes).run Orc.zero preISt

theorem leaveI_ok : okAfter? leaveIRun = true := by decide +kernel
theorem leaveI_popped : actsLen? leaveIRun = 1 := by decide +kernel

/-- **The lemma at the run through `checkFinalize`.** -/
theorem keepsFree_leaveI_run : afAfter? leaveIRun = true :=
  afAfter_of_keepsFree (keepsFree_leave fI _ (.ret .unit)) preISt_free

/-- The run's end, decided independently of the lemma. -/
theorem leaveI_free : afAfter? leaveIRun = true := by decide +kernel

end Equiv.Whole.ArgvStrEq.LeaveExamples
