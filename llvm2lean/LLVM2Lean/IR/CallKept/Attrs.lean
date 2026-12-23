import LLVM2Lean.IR.CallKept.Ops
import LLVM2Lean.IR.CallKept.VaList

/-!
# Attribute checks and the ends of arguments keep `CallKept`

The boundary checks of a call (`checkAttrsAll`, `checkDeref`, `checkAbi`, `abiCheck`,
`storeBackRead`, `checkEffect`), its arguments' passes (`checkCallArgs`, `checkStoreBacks`,
`makeCopies`) and a built-in's (`checkArgs`), the end of its
arguments (`argAtExit`: a `byval` copy freed, `dead_on_*` memory poisoned), a function's parameters
at its exit (`exitParams`) and the result's checks (`callResult`) read the memory, write bytes,
create a `byval` copy (a fresh block owned by no frame) or free one: each keeps `CallKept`, with
the memory lemmas of `IR/CallKept/Mem.lean`. Shared by the `fnStep`, `fnResume` and `envStep`
obligations.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## Effect checks and the store-back -/

theorem keeps_checkEffect {p : PPtr} {n : Nat} {write defer : Bool} :
    Keeps (checkEffect p n write defer) := by
  unfold checkEffect
  simp only [checkForeign_mem, pure_bind]
  repeat' (first
    | keeps_struct
    | ((with_reducible refine Keeps.memWrite ?_) <;>
        (intro mm mm' h; cases h; exact callKept_poisonBytes _ _ _ _))
    | ck_keeps_leaf)

/-- The effect check of a read (`checkRead`): the state, then `checkEffect`. -/
theorem keeps_checkRead {p : PPtr} {n : Nat} : Keeps (checkRead p n) := by
  unfold checkRead
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEffect
    | ck_keeps_leaf)

/-- After a read, its unmarked `initializes` bytes (`poisonInits`): nothing is written. -/
theorem keeps_poisonInits {z : Option InitPz} : Keeps (poisonInits z) := by
  unfold poisonInits
  repeat' (first | keeps_struct | ck_keeps_leaf)

/-- The effect check of a write (`checkWrite`). -/
theorem keeps_checkWrite {p : PPtr} {n : Nat} : Keeps (checkWrite p n) := by
  unfold checkWrite
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEffect.map
    | with_reducible exact keeps_checkEffect
    | ck_keeps_leaf)

/-- The effect check of a `cmpxchg`'s read (`checkRmw`). -/
theorem keeps_checkRmw {p : PPtr} {n : Nat} : Keeps (checkRmw p n) := by
  unfold checkRmw
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_poisonInits
    | ck_keeps_leaf)

/-- The effect check of an `atomicrmw` (`checkAtomicRmw`). -/
theorem keeps_checkAtomicRmw {p : PPtr} {n : Nat} : Keeps (checkAtomicRmw p n) := by
  unfold checkAtomicRmw
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_checkEffect.map
    | with_reducible exact keeps_checkEffect
    | ck_keeps_leaf)

/-- The effect check of an atomic write (`checkAtomicWrite`). -/
theorem keeps_checkAtomicWrite {p : PPtr} {n : Nat} : Keeps (checkAtomicWrite p n) := by
  unfold checkAtomicWrite
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkWrite
    | ck_keeps_leaf)

theorem keeps_storeBackRead {p : Ptr} {n : Nat} : Keeps (storeBackRead p n) := by
  unfold storeBackRead
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_poisonInits
    | ck_keeps_leaf)

/-- A `byval` copy's read the caller's rights forbid (`byvalForbidden`): reads, then an error. -/
theorem keeps_byvalForbidden {p : Ptr} {n al : Nat} :
    Keeps (byvalForbidden p n al) := by
  unfold byvalForbidden
  simp only [checkForeign_mem]
  repeat' (first
    | keeps_struct
    | ck_keeps_leaf)

theorem keeps_abiCheck {what : String} {as : List ParamAttrs} {need : Nat} {p : Ptr} :
    Keeps (abiCheck what as need p) := by
  unfold abiCheck
  simp only [access_mem, memAccess_byvalBytes]
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_byvalForbidden
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_poisonInits
    | with_reducible exact keeps_storeBackRead
    | with_reducible exact Keeps.memRead.map
    | ck_keeps_leaf)

theorem keeps_checkDeref {what : String} {deref orNull : Nat} {v : Val} {as : List ParamAttrs}
    {pend : Bool} : Keeps (checkDeref what deref orNull v as pend) := by
  unfold checkDeref
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkDerefBytes _ _ _ _
    | ck_keeps_leaf)

theorem keeps_checkAttrsAll {what : String} {as : List ParamAttrs} {md : ValMd} {v : Val}
    {pend : Bool} : Keeps (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_applyPoison _ _
    | with_reducible exact keeps_checkDeref
    | ck_keeps_leaf)

/-- The arguments of a built-in (`checkArgs`, `IR/Sem/Libc/Base.lean`): each checked once. -/
theorem keeps_checkArgs {what : String} {f : ParamAttrs → ParamAttrs} {ps : List ParamAttrs}
    {args : List Val} : Keeps (checkArgs what f ps args) := by
  unfold checkArgs
  exact Keeps.mapM_list fun _ _ => keeps_checkAttrs _ _ _

theorem keeps_checkAbi {what : String} {as : List ParamAttrs} {v : Val} :
    Keeps (checkAbi what as v) := by
  unfold checkAbi
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_abiCheck
    | ck_keeps_leaf)

theorem keeps_checkArg {what : String} {as : List ParamAttrs} {v : Val} :
    Keeps (checkArg what as v) := by
  unfold checkArg
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkAttrsAll
    | with_reducible exact keeps_checkAbi
    | ck_keeps_leaf)

/-- **The check pass of a call's arguments** (`checkCallArgs`): each is read and checked once
(`checkArg`). -/
theorem keeps_checkCallArgs {ρ : Env} {ps : List ParamAttrs} :
    ∀ (i : Nat) (as : List Arg), Keeps (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; ck_keeps
  | i, ⟨_, _, _⟩ :: as => by
    unfold checkCallArgs
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_opdEval
      | with_reducible exact keeps_checkArg
      | with_reducible exact keeps_checkCallArgs (i + 1) as
      | ck_keeps_leaf)

/-- The store-backs' write checks (`checkStoreBacks`). -/
theorem keeps_checkStoreBacks : ∀ xs : List ArgPre, Keeps (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; ck_keeps
  | x :: xs => by
    cases x <;> unfold checkStoreBacks <;> repeat' (first
      | keeps_struct
      | with_reducible exact keeps_checkEffect
      | with_reducible exact keeps_checkRead
      | with_reducible exact keeps_poisonInits
      | with_reducible exact keeps_checkEffect.map
      | with_reducible exact keeps_checkStoreBacks xs
      | ck_keeps_leaf)

/-- **The refusal of an argument the check pass refused** (`raiseRefused`): nothing, or an error. -/
theorem keeps_raiseRefused {pend : Option String} : ∀ xs : List ArgPre, Keeps (raiseRefused pend xs)
  | [] => by unfold raiseRefused; repeat' (first | keeps_struct | ck_keeps_leaf)
  | x :: xs => by
    cases x <;> unfold raiseRefused <;> repeat' (first
      | keeps_struct
      | with_reducible exact keeps_raiseRefused xs
      | ck_keeps_leaf)

/-- **The write pass of a call's arguments** (`makeCopies`): the `byval` copies, fresh blocks owned
by no frame (`callKept_allocCopy`), and the store-backs (`callKept_maskUnread`). -/
theorem keeps_makeCopies (pre : List ArgPre) : ∀ xs : List ArgPre, Keeps (makeCopies pre xs)
  | [] => by unfold makeCopies; ck_keeps
  | x :: xs => by
    cases x <;> unfold makeCopies <;> (try simp only [access_mem, memAccess_allocCopy,
      memAccess_storeBack, stackWrite_noteCopy]) <;> repeat' (first
      | keeps_struct
      | with_reducible exact Keeps.chooseInt
      | with_reducible exact keeps_makeCopies pre xs
      | with_reducible exact keeps_poisonInits
      | ((with_reducible refine Keeps.liftMem ?_) <;> (intro mm a mm' h; exact callKept_allocCopy h))
      | ((with_reducible refine Keeps.memWrite ?_) <;>
          (intro mm mm' h; cases h; exact callKept_maskUnread _ _ _))
      | ((with_reducible refine Keeps.memWrite ?_) <;>
          (intro mm mm' h; cases h; exact callKept_setCopies _ _))
      | ck_keeps_leaf)

/-- **The arguments of a call that makes no copy** (`evalCallArgs` with no charge, an
intrinsic's): its passes. A charge moves `used`, which `CallKept` requires unchanged, so the
charging form is split around the charge: `fnKept_evalCallArgs`, and `kt_evalCallArgs_by`
(`CallKeptBy n`). -/
theorem keeps_evalCallArgs {cfg : SemCfg} {ρ : Env} {ps : List ParamAttrs} (i : Nat)
    (as : List Arg) {pend : Option String} : Keeps (evalCallArgs cfg 0 ρ ps i as pend) := by
  unfold evalCallArgs
  simp only [chargeCopies_zero]
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkCallArgs i as
    | with_reducible exact keeps_checkStoreBacks _
    | with_reducible exact keeps_raiseRefused _
    | with_reducible exact keeps_makeCopies _ _
    | ck_keeps_leaf)

/-! ## The ends of arguments and parameters -/

theorem keeps_freeCopyM {v : Val} : Keeps (IR.freeCopy v) := by
  unfold IR.freeCopy
  rw [stackWrite_dropCopy]
  exact (show Keeps (memWrite fun mm => .ok (mm.freeCopy v)) from
    Keeps.memWrite fun mm mm' h => by cases h; exact callKept_freeCopy _ _).bind fun _ =>
    Keeps.memWrite fun mm mm' h => by cases h; exact callKept_setCopies _ _

theorem keeps_poisonArgM {n : Option Nat} {v : Val} : Keeps (IR.poisonArg n v) :=
  show Keeps (memWrite fun mm => .ok (mm.poisonArg n v)) from
  Keeps.memWrite fun mm mm' h => by cases h; exact callKept_poisonArg _ _ _

theorem keeps_argAtExit {a : ParamAttrs} {unwind : Bool} {x : Val} :
    Keeps (argAtExit a unwind x) := by
  unfold argAtExit
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_freeCopyM
    | with_reducible exact keeps_poisonArgM
    | ck_keeps_leaf)

theorem keeps_checkReturnedArgs {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (xs : List Val), Keeps (checkReturnedArgs ret v args xs)
  | [], _ => by unfold checkReturnedArgs; ck_keeps
  | _ :: _, [] => by unfold checkReturnedArgs; ck_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold checkReturnedArgs
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_argAtExit
      | with_reducible exact keeps_checkReturnedArgs as xs
      | ck_keeps_leaf)

theorem keeps_poisonDead {a : ParamAttrs} {u : Bool} {x : Val} : Keeps (poisonDead a u x) := by
  unfold poisonDead
  split
  · exact keeps_poisonArgM
  · ck_keeps

theorem keeps_unwindArgs : ∀ (args : List Arg) (xs : List Val), Keeps (unwindArgs args xs)
  | [], _ => by unfold unwindArgs; ck_keeps
  | _ :: _, [] => by unfold unwindArgs; ck_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold unwindArgs
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_poisonDead
      | with_reducible exact keeps_unwindArgs as xs
      | ck_keeps_leaf)

theorem keeps_unwindCopies : ∀ (args : List Arg) (xs : List Val), Keeps (unwindCopies args xs)
  | [], _ => by unfold unwindCopies; ck_keeps
  | _ :: _, [] => by unfold unwindCopies; ck_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    unfold unwindCopies
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_argAtExit
      | with_reducible exact keeps_unwindCopies as xs
      | ck_keeps_leaf)

theorem keeps_callResult {c : Call} {callee : ParamAttrs} {args : List Val} {v : Val}
    {late : CalleeLate} : Keeps (callResult c callee args v late) := by
  unfold callResult
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkReturnedArgs _ _
    | with_reducible exact keeps_checkAttrsAll
    | ck_keeps_leaf)

theorem keeps_checkFinalize {pr : ParamShadow} {x : Option Val} : Keeps (checkFinalize pr x) := by
  unfold checkFinalize
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkEffect
    | ck_keeps_leaf)

theorem keeps_finalizeInit {i : Nat} {x : Option Val} : Keeps (finalizeInit i x) := by
  unfold finalizeInit
  simp only [access_mem, memAccess_finalize]
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_checkFinalize
    | ((with_reducible refine Keeps.memWrite ?_) <;> (intro mm mm' h; cases h; exact callKept_finalize _ _))
    | ck_keeps_leaf)

theorem keeps_poisonParam {a : ParamAttrs} {unwind : Bool} {x : Option Val} :
    Keeps (poisonParam a unwind x) :=
  show Keeps (memWrite fun mm => .ok (a.poisonMem unwind x mm)) from
  Keeps.memWrite fun mm mm' h => by
    cases h
    unfold ParamAttrs.poisonMem
    split
    · exact callKept_poisonArg _ _ _
    · exact CallKept.refl _

theorem keeps_poisonRecorded {i : Nat} {a : ParamAttrs} {unwind : Bool} {x : Option Val} :
    Keeps (poisonRecorded i a unwind x) := by
  unfold poisonRecorded
  ck_keeps
  all_goals exact keeps_poisonArgM

theorem keeps_exitParams {fin unwind : Bool} {arg : Nat → Option Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), Keeps (exitParams fin unwind arg ps i)
  | [], _ => by unfold exitParams; ck_keeps
  | _ :: ps, i => by
    unfold exitParams
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_poisonParam
      | with_reducible exact keeps_poisonRecorded
      | with_reducible exact keeps_finalizeInit
      | with_reducible exact keeps_exitParams ps (i + 1)
      | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
