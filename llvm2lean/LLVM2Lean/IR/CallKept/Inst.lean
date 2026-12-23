import LLVM2Lean.IR.CallKept.Attrs
import LLVM2Lean.IR.CallKept.Float

/-!
# Instructions keep `CallKept`

A non-call, non-`alloca` instruction (`Inst.exec`, `IR/Sem/Inst.lean`) and its effect check
(`checkInstEffect`, `IR/Sem/Step.lean`) read operands, the memory and the address table, draw
internal choices (`freeze`), mark a block escaped (`ptrtoint`), write bytes (`store`, a load's
poisoned bytes in `checkEffect`) or throw: none moves the frames, `used` or a `hidden` flag, so
each keeps `CallKept` from the state it starts in (`Keeps`). The two constructors `Inst.exec`
does not run, `alloca` and `call`, are ill-formed there (they are the frame step's,
`allocaStep`/`beginCall`), so they keep it too. The value operations it runs are
`IR/CallKept/Ops.lean`'s. Part of the `fnStep` obligation (`KeepSteps`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-- A read-modify-write keeps `CallKept`: its memory is the one before or a `store`'s. -/
theorem callKept_rmw {mm mm' : Mem} {t : Ty} {p : PPtr} {a : Nat}
    {f : Mem.RmwUpd} {r : Val} (h : mm.rmw t p a f = .ok (r, mm')) :
    CallKept (globOf mm) (globOf mm') := by
  rcases Mem.rmw_mem h with rfl | ⟨x, hs⟩
  · exact CallKept.refl _
  · exact callKept_store hs

theorem keeps_rmw {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} :
    Keeps (IR.liftMem (·.rmw t p a f)) :=
  Keeps.liftMem fun _ _ _ h => callKept_rmw h

/-- The `nosync` check of an atomic access reads the state and may throw. -/
theorem keeps_syncCheck (a : Atomic) : Keeps (syncCheck a) := by
  unfold syncCheck; ck_keeps

/-- The module's `nosync` check at the end of an instruction's step (`nosyncLate`) reads the state,
notes a deferred reason or throws. -/
theorem keeps_nosyncLate (m : Module) (i : Inst) : Keeps (nosyncLate m i) := by
  unfold nosyncLate; ck_keeps

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_nosyncLate _ _)

/-- **A load's or store's effect check keeps `CallKept`**: it reads the state and, when an
activation restricts memory, poisons bytes (`checkEffect`). -/
theorem checkInstEffect_keeps (ρ : Env) (i : Inst) : Keeps (checkInstEffect ρ i) := by
  unfold checkInstEffect
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_checkEffect
    | with_reducible exact keeps_checkRead
    | with_reducible exact keeps_checkWrite
    | with_reducible exact keeps_checkRmw
    | with_reducible exact keeps_checkAtomicRmw
    | with_reducible exact keeps_checkAtomicWrite
    | with_reducible exact keeps_poisonInits
    | with_reducible exact keeps_syncCheck _
    | ck_keeps_leaf)

/-- **A `cmpxchg`'s write check after it** (`checkCasWrite`) keeps `CallKept`: it reads the state
and, when an activation restricts memory, notes the write (`checkEffect`). -/
theorem keeps_checkCasWrite (ρ : Env) (i : Inst) (v : Val) : Keeps (checkCasWrite ρ i v) := by
  unfold checkCasWrite
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_checkWrite
    | ck_keeps_leaf)

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_checkCasWrite _ _ _)

/-- A volatile access's checks (`volatilePre`) keep `CallKept`: state reads, a record check, an
event, an environment answer. -/
theorem keeps_volatilePre {okTy : Bool} {what : String} {p : PPtr} {n a : Nat}
    {acc : Mem.Access} : Keeps (volatilePre okTy what p n a acc) := by
  unfold volatilePre
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.emit _
    | with_reducible exact Keeps.chooseEnv
    | ck_keeps_leaf)

/-- **A non-call, non-`alloca` instruction keeps `CallKept`**: every constructor of `Inst.exec`,
`alloca` and `call` included (ill-formed there). -/
theorem inst_exec_keeps (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Keeps (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_fbinCVal _ _ _ _ _ _ _ _
    | with_reducible exact keeps_fnegVal _ _ _ _
    | with_reducible exact keeps_fcmpVal _ _ _ _ _
    | with_reducible exact keeps_fcastVal _ _ _ _ _ _ _
    | with_reducible exact keeps_binOp
    | with_reducible exact keeps_icmpVal
    | with_reducible exact keeps_castVal
    | with_reducible exact keeps_select
    | with_reducible exact keeps_freezeVal
    | with_reducible exact keeps_extractValue _ _
    | with_reducible exact keeps_insertValue _ _ _
    | with_reducible exact keeps_extractElement
    | with_reducible exact keeps_insertElement
    | with_reducible exact keeps_shuffle
    | with_reducible exact keeps_bitextractVal
    | with_reducible exact keeps_bitinsertVal
    | with_reducible exact keeps_volatilePre
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_valMdApply
    | with_reducible exact keeps_gep
    | with_reducible exact Keeps.chooseInt
    | with_reducible exact keeps_rmw
    | with_reducible exact keeps_cmpxchgCapture
    | with_reducible exact Keeps.emit _
    | ((with_reducible refine Keeps.memWrite ?_) <;>
        (intro _ _ h; first | exact callKept_store h | exact callKept_storeVia h))
    | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
