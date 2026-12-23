import LLVM2Lean.IR.Refine.Reloc.Kit

/-!
# Calls and returns are relocatable (docs: refinement, "Calls refine")

The first and third hypotheses of `Module.reloc_call` (`IR/Refine/Frame.lean`), at the whole memory
(`H = Mem`) and for every thread: `reloc_init` (the set-up of every call target) and
`reloc_resume` (resuming either kind of frame with a callee's result). One lemma per definition,
bottom-up, each by unfolding the definition and walking its body (`rwalk`,
`IR/Refine/Reloc/Kit.lean`); each is registered for the walks above it. On the way: the attribute
checks, the roots bound to arguments, variable arguments, the exits of parameters (`exitParams`),
landing pads (`Eh.landing?`), the access check `checkEffect`, and operand evaluation down to `gep`,
`castVal` and the mutual recursion of `Const.eval`.

A definition whose body changes re-runs its lemma unchanged; a new monadic definition gets its
lemma here, or in the walk of its family, beside its `TickRead` one (`TicksSem.lean`).
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

variable {w : Who}

/-! ## Lookups and value checks -/

@[semwalk] theorem reloc_decl? (m : Module) (d : DeclId) : Reloc (m.decl? d : M Decl) := by
  unfold Module.decl?; semwalk

@[semwalk] theorem reloc_fixedR (p : PPtr) : Reloc (p.fixedR : M (Option Fixed)) := by
  unfold PPtr.fixedR; semwalk

@[semwalk] theorem reloc_applyLeaf (md : ValMd) (v : Val) : Reloc (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; semwalk

@[semwalk] theorem reloc_applyPoison (md : ValMd) (v : Val) :
    Reloc (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; semwalk

@[semwalk] theorem reloc_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Reloc (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; semwalk

@[semwalk] theorem reloc_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Reloc (checkAttrs what a v : M Val) := by
  unfold checkAttrs; semwalk

/-! ## Roots and variable arguments -/

@[semwalk] theorem reloc_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) : Reloc (bindRoots cfg eff ps args : M (List Val)) := by
  unfold bindRoots; rwalk

@[semwalk] theorem reloc_vaTakeCall :
    Reloc (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; rwalk

@[semwalk] theorem reloc_vaPrep (fn : Func) (args : List Val)
    (ins : List (Ty × Option (Nat × Nat))) : Reloc (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; semwalk

/-! ## Entering a function; `init` -/

@[semwalk] theorem reloc_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (site : FnAttrs) : Reloc (initFn cfg m f args site : M FnFrame) := by
  unfold initFn; semwalk

@[semwalk] theorem reloc_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (site : FnAttrs) : Reloc (vaInit cfg m f args site : M FnFrame) := by
  unfold vaInit; semwalk (disch := rfl)

/-- **The set-up of every call target is relocatable**: `Module.reloc_call`'s first hypothesis. -/
theorem reloc_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Reloc ((sem cfg m).init c : M CallFrame) := by
  show Reloc (init cfg m c : M CallFrame)
  unfold init; semwalk

/-! ## Resuming a defined function's frame -/

@[semwalk] theorem reloc_block? (fn : Func) (l : Label) : Reloc (fn.block? l : M Block) := by
  unfold Func.block?; rwalk

/-! ## Operand evaluation (the arithmetic family's leaf, after `TicksSem.lean`'s order) -/

section Operands

@[semwalk] theorem reloc_asInt (w' v) : Reloc (Val.asInt (m := M) w' v) := by unfold Val.asInt; rwalk
@[semwalk] theorem reloc_asIntLanes (w' v) : Reloc (Val.asIntLanes (m := M) w' v) := by
  unfold Val.asIntLanes; rwalk
@[semwalk] theorem reloc_asPtrM (v) : Reloc (Val.asPtr (m := M) v) := by unfold Val.asPtr; rwalk
@[semwalk] theorem reloc_asBytes (v) : Reloc (Val.asBytes (m := M) v) := by unfold Val.asBytes; rwalk
@[semwalk] theorem reloc_cast (op fl n v a) : Reloc (Val.cast (m := M) op fl n v a) := by
  unfold Val.cast; rwalk
@[semwalk] theorem reloc_asVec (v) : Reloc (Val.asVec (m := M) v) := by unfold Val.asVec; rwalk
@[semwalk] theorem reloc_ibinRun (op fl n) (x y : PVal n) : Reloc (IBinOp.run (m := M) op fl x y) := by
  unfold IBinOp.run; rwalk
@[semwalk] theorem reloc_ibinRunLanes (op fl n) (xs ys : List (PVal n)) :
    Reloc (IBinOp.runLanes (m := M) op fl xs ys) := by unfold IBinOp.runLanes; rwalk
@[semwalk] theorem reloc_getDefined (why n) (x : PVal n) : Reloc (PVal.getDefined (m := M) why x) := by
  unfold PVal.getDefined; rwalk
@[semwalk] theorem reloc_binOp (op fl n a b) : Reloc (Val.binOp (m := M) op fl n a b) := by
  unfold Val.binOp; rwalk
@[semwalk] theorem reloc_gepWalk (a0 a1) : Reloc (gepWalk (H := Mem) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => unfold gepWalk; rwalk
  | cons i is ih => cases a0 <;> unfold gepWalk <;> rwalk <;> exact ih _
@[semwalk] theorem reloc_gepTerms (srcTy x) : Reloc (gepTerms (H := Mem) srcTy x) := by
  unfold gepTerms; rwalk
@[semwalk] theorem reloc_blockSize? (b) : Reloc (blockSize? (H := Mem) b) := by
  unfold blockSize?; rwalk
@[semwalk] theorem reloc_blockAddr? (b) : Reloc (blockAddr? (H := Mem) b) := by
  unfold blockAddr?; rwalk
@[semwalk] theorem reloc_gep (fl srcTy base idxs as) : Reloc (gep (H := Mem) fl srcTy base idxs as) := by
  unfold gep; rwalk
@[semwalk] theorem reloc_bitLanes (n x) : Reloc (Val.bitLanes (H := Mem) n x) := by
  unfold Val.bitLanes; rwalk
@[semwalk] theorem reloc_byteResolveR (b) : Reloc (Byte.resolveR (H := Mem) b) := by
  unfold Byte.resolveR; rwalk
@[semwalk] theorem reloc_bytesResolveR (bs) : Reloc (Bytes.resolveR (H := Mem) bs) := by
  unfold Bytes.resolveR; rwalk
@[semwalk] theorem reloc_bytesCastR (t bs) : Reloc (Bytes.castR (H := Mem) t bs) := by
  unfold Bytes.castR; rwalk
@[semwalk] theorem reloc_bitcastLanesVal (src dst v) : Reloc (bitcastLanesVal (H := Mem) src dst v) := by
  unfold bitcastLanesVal; rwalk
@[semwalk] theorem reloc_bitcastVal (src dst v) : Reloc (bitcastVal (H := Mem) src dst v) := by
  unfold bitcastVal; rwalk
@[semwalk] theorem reloc_checkR (p n a acc) : Reloc (checkR (H := Mem) p n a acc) := by
  unfold checkR; rwalk
@[semwalk] theorem reloc_exposeR (q) : Reloc (exposeR (H := Mem) q) := by unfold exposeR; rwalk
@[semwalk] theorem reloc_castR (d p) : Reloc (PPtr.castR (H := Mem) d p) := by
  unfold PPtr.castR; rwalk
@[semwalk] theorem reloc_addrR (p) : Reloc (PPtr.addrR (H := Mem) p) := by unfold PPtr.addrR; rwalk
@[semwalk] theorem reloc_toIntR (b p) : Reloc (PPtr.toIntR (H := Mem) b p) := by
  unfold PPtr.toIntR; rwalk
/-- `inttoptr`'s stamp of the blocks exposed by now (`PPtr.stampR`, new since the design): its state
read passes the whole state to `PPtr.stampIn`, which ignores the internal counter. -/
@[semwalk] theorem reloc_stampR (p) : Reloc (PPtr.stampR (H := Mem) p) := by
  unfold PPtr.stampR; rwalk
@[semwalk] theorem reloc_castVal (op fl src dst v) : Reloc (castVal (H := Mem) op fl src dst v) := by
  unfold castVal; rwalk
@[semwalk] theorem reloc_asIdx (x) : Reloc (Val.asIdx (H := Mem) x) := by unfold Val.asIdx; rwalk
@[semwalk] theorem reloc_addrOf (what x) : Reloc (addrOf (H := Mem) what x) := by unfold addrOf; rwalk
@[semwalk] theorem reloc_provRes (ρ sl v) : Reloc (provRes (H := Mem) ρ sl v) := by
  unfold provRes; rwalk

mutual
@[semwalk] theorem reloc_constEval : (c : Const) → Reloc (Const.eval (H := Mem) c)
  | .vec _ cs => by have := reloc_constEvalList cs; unfold Const.eval; rwalk
  | .arr _ cs => by have := reloc_constEvalList cs; unfold Const.eval; rwalk
  | .struct _ cs => by have := reloc_constEvalList cs; unfold Const.eval; rwalk
  | .bin _ _ _ a b => by
    have := reloc_constEval a; have := reloc_constEval b; unfold Const.eval; rwalk
  | .cast _ _ _ _ c => by have := reloc_constEval c; unfold Const.eval; rwalk
  | .gep _ _ b cs => by
    have := reloc_constEval b; have := reloc_constEvalList cs; unfold Const.eval; rwalk
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by unfold Const.eval; rwalk
@[semwalk] theorem reloc_constEvalList : (cs : List Const) → Reloc (Const.evalList (H := Mem) cs)
  | [] => by unfold Const.evalList; rwalk
  | c :: cs => by
    have := reloc_constEval c; have := reloc_constEvalList cs; unfold Const.evalList; rwalk
end

@[semwalk] theorem reloc_opdEval (ρ : Env) (o : Opd) : Reloc (o.eval ρ : M Val) := by
  unfold Opd.eval; rwalk

end Operands

@[semwalk] theorem reloc_evalList (ρ : Env) (os : List Opd) :
    Reloc (Opd.evalList ρ os : M (List Val)) := by
  unfold Opd.evalList; exact reloc_mapM (fun o => reloc_opdEval ρ o) os

@[semwalk] theorem reloc_takeJump (fn : Func) (fr : FnFrame) (ρ : Env)
    (visible pushed : List Val) (j : Jump) :
    Reloc (takeJump fn fr ρ visible pushed j : M CallFrame) := by
  unfold takeJump; rwalk

@[semwalk] theorem reloc_markNoModRef (h : Bool) : Reloc (markNoModRef h : M Unit) := by
  unfold markNoModRef; rwalk

@[semwalk] theorem reloc_hideByval (fn : Func) (ρ : Env) (h : Bool) :
    Reloc (hideByval fn ρ h : M Unit) := by
  unfold hideByval; rwalk

@[semwalk] theorem reloc_hideFrame (fn : Func) (ρ : Env) (h : Bool) :
    Reloc (hideFrame fn ρ h : M Unit) := by
  unfold hideFrame; rwalk

@[semwalk] theorem reloc_poisonArg (n : Option Nat) (v : Val) : Reloc (poisonArg n v : M Unit) := by
  unfold poisonArg; exact reloc_access _

/-- A write of the thread's stack is, at `Mem`, a write of the memory (`stackWrite_mem`). -/
@[semwalk] theorem reloc_stackWrite (f : Stack → Except Outcome Stack) :
    Reloc (stackWrite f : M Unit) := by
  rw [stackWrite_mem]; exact reloc_memWrite _

@[semwalk] theorem reloc_asPtr (v : Val) : Reloc (Val.asPtr v : M PPtr) := by
  unfold Val.asPtr; rwalk

@[semwalk] theorem reloc_checkDeref (what : String) (deref orNull : Nat) (v : Val)
    (as : List ParamAttrs) (pend : Bool) : Reloc (checkDeref what deref orNull v as pend : M Val) := by
  unfold checkDeref; rwalk

@[semwalk] theorem reloc_poisonDead (a : ParamAttrs) (unwind : Bool) (x : Val) :
    Reloc (poisonDead a unwind x : M Unit) := by
  unfold poisonDead; rwalk

@[semwalk] theorem reloc_freeCopy (v : Val) : Reloc (freeCopy v : M Unit) := by
  unfold freeCopy; rwalk

@[semwalk] theorem reloc_argAtExit (a : ParamAttrs) (unwind : Bool) (x : Val) :
    Reloc (argAtExit a unwind x : M Unit) := by
  unfold argAtExit; rwalk

@[semwalk] theorem reloc_checkReturnedArgs (ret : Ty) (v : Val) (as : List Arg) (xs : List Val) :
    Reloc (checkReturnedArgs ret v as xs : M Unit) := by
  induction as generalizing xs with
  | nil => unfold checkReturnedArgs; rwalk
  | cons a as ih => cases xs <;> unfold checkReturnedArgs <;> rwalk <;> exact ih _

@[semwalk] theorem reloc_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd)
    (v : Val) (pend : Bool) : Reloc (checkAttrsAll what as md v pend : M Val) := by
  unfold checkAttrsAll; rwalk

@[semwalk] theorem reloc_callResult (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Reloc (callResult c callee args v late : M Val) := by
  unfold callResult; rwalk

@[semwalk] theorem reloc_unwindArgs (as : List Arg) (xs : List Val) :
    Reloc (unwindArgs as xs : M Unit) := by
  induction as generalizing xs with
  | nil => unfold unwindArgs; rwalk
  | cons a as ih => cases xs <;> unfold unwindArgs <;> rwalk <;> exact ih _

@[semwalk] theorem reloc_unwindCopies (as : List Arg) (xs : List Val) :
    Reloc (unwindCopies as xs : M Unit) := by
  induction as generalizing xs with
  | nil => unfold unwindCopies; rwalk
  | cons a as ih => cases xs <;> unfold unwindCopies <;> rwalk <;> exact ih _

@[semwalk] theorem reloc_getField (p : Ptr) (o : Nat) (t : Ty) : Reloc (Eh.getField p o t : M Val) := by
  unfold Eh.getField; exact reloc_access _

@[semwalk] theorem reloc_setField (p : Ptr) (o : Nat) (t : Ty) (v : Val) :
    Reloc (Eh.setField p o t v : M Unit) := by
  unfold Eh.setField; rwalk

@[semwalk] theorem reloc_getPtrField (what : String) (p : Ptr) (o : Nat) :
    Reloc (Eh.getPtrField what p o : M Ptr) := by
  unfold Eh.getPtrField; rwalk

@[semwalk] theorem reloc_catches (m : Module) (h t : GlobalId) : Reloc (Eh.catches m h t : M Bool) := by
  unfold Eh.catches; rwalk

@[semwalk] theorem reloc_firstCatch (m : Module) (t : GlobalId) (cs : List CatchClause) :
    Reloc (Eh.firstCatch m t cs : M (Option CatchClause)) := by
  induction cs with
  | nil => unfold Eh.firstCatch; rwalk
  | cons c cs ih => cases c <;> simp only [Eh.firstCatch] <;> rwalk <;> exact ih

@[semwalk] theorem reloc_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Reloc (Eh.adjustedFor m p c : M Val) := by
  unfold Eh.adjustedFor; rwalk

@[semwalk] theorem reloc_excBlock (what : String) (v : Val) : Reloc (Eh.excBlock what v : M Ptr) := by
  unfold Eh.excBlock; rwalk

@[semwalk] theorem reloc_thrownType (what : String) (p : Ptr) :
    Reloc (Eh.thrownType what p : M GlobalId) := by
  unfold Eh.thrownType; rwalk

@[semwalk] theorem reloc_landing (m : Module) (lp : LandingPad) (e : Val) :
    Reloc (Eh.landing? m lp e : M _) := by
  unfold Eh.landing?; rwalk

@[semwalk] theorem reloc_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Reloc (padFor m fn k e : M (Option (Jump × Val))) := by
  unfold padFor; rwalk

@[semwalk] theorem reloc_vaExit (fn : Func) : Reloc (vaExit fn : M Unit) := by
  unfold vaExit; rwalk

/-- The other threads' check of an access is nothing at `Mem` (`checkForeign_mem`). -/
@[semwalk] theorem reloc_checkForeign (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w now : Bool) : Reloc (checkForeign s b x cands n w now : M Unit) := by
  rw [checkForeign_mem]; exact reloc_pure _

/-- The access check (`checkEffect`, the memory family's leaf): its state read feeds the whole
state to `accessVerdict`, `checkForeign` and `rootSets`, which ignore the internal counter by `rfl`. -/
@[semwalk] theorem reloc_checkEffect (p : PPtr) (n : Nat) (write defer : Bool) :
    Reloc (checkEffect p n write defer : M (List Nat)) := by
  unfold checkEffect; rwalk

@[semwalk] theorem reloc_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Reloc (checkFinalize pr x : M Unit) := by
  unfold checkFinalize; rwalk

@[semwalk] theorem reloc_finalizeInit (i : Nat) (x : Option Val) :
    Reloc (finalizeInit i x : M Unit) := by
  unfold finalizeInit; rwalk

@[semwalk] theorem reloc_poisonParam (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    Reloc (poisonParam a unwind x : M Unit) := by
  unfold poisonParam; rwalk

@[semwalk] theorem reloc_poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool)
    (x : Option Val) : Reloc (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded; rwalk

@[semwalk] theorem reloc_exitParams (fin unwind : Bool) (arg : Nat → Option Val)
    (ps : List ParamAttrs) (i : Nat) : Reloc (exitParams fin unwind arg ps i : M Unit) := by
  induction ps generalizing i with
  | nil => unfold exitParams; rwalk
  | cons a as ih => unfold exitParams; rwalk; all_goals exact ih _

/-- **Resuming a defined function's frame is relocatable**: the `.fn` half of
`Module.reloc_call`'s third hypothesis. -/
theorem reloc_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Reloc (fnResume m fr r : M (CallFrame ⊕ Ret)) := by
  unfold fnResume; rwalk

/-- **Resuming an environment frame is relocatable** (the `.env` half of the third hypothesis): the
callback's result handed to the environment, over the whole memory (`wholeMem_mem`). -/
theorem reloc_envResume (e : EnvFrame) (r : Ret) :
    Reloc (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  cases r <;> simp only [EnvFrame.resume, wholeMem_mem] <;> rwalk

/-- **Resuming a frame with a callee's result is relocatable**, for both kinds of frame:
`Module.reloc_call`'s third hypothesis. -/
theorem reloc_resume (cfg : SemCfg) (m : Module) (f : CallFrame) (r : Ret) :
    Reloc ((sem cfg m).resume f r : M (CallFrame ⊕ Ret)) := by
  cases f with
  | fn fr => exact reloc_fnResume m fr r
  | env e => exact reloc_envResume e r

end LLVM2Lean.IR
