import LLVM2Lean.IR.Sem.Sys.Ops
import Lean
import LLVM2Lean.IR.Concurrency.Thread
import FVM.Core.Effects.TickRead
import FVM.Core.Effects.Rets
import FVM.Core.Effects.TickReadWalk
import FVM.Core.Trace.Step

/-!
# The semantics reads its oracles at its counters

(docs: semantics, "Oracles"; what LLVM2Lean takes from FVM, "Oracles read at a thread's own
counters")

LLVM's thread program reads its oracles at counters of its own on the controls its runs reach
(`tprogG_tickLocalOn`, `IR/Concurrency/Bind/Ticks.lean`) when the frame semantics' three entries
(`init`, `fstep`, `resume` of `sem cfg m`) and the thread library's three steps (`threadCall`,
`answerStep`, `syncStep`) read their oracles only at the counters (`TickRead`,
`FVM/Core/Effects/TickRead.lean`): a run that terminates moves no counter back, and at an oracle
that agrees with its own from the counters it starts with up to those it ends with, it is the same
run. This module proves it, **for every module and configuration, over every heap whose requests and
notes read at the counters** (`HeapTicks`), by an induction over the semantics:

* **one lemma per definition** that runs in the monad, `X_tickRead : TickRead (X ..)`, in the order
  of the semantics' modules (`IR/Value`, `IR/Sem/*`, `IR/Concurrency/{ThreadLib,Thread}.lean`),
  each proved by unfolding `X` and closing the goal with `tick_read`;
* **`tick_read`** is the walker (`semwalk`, `FVM/Core/Effects/TickReadWalk.lean`) on `TickReadAt`
  goals: binds, `tryCatch`, branches (`split`), `for` loops over lists, arrays and ranges, `mapM`,
  `foldlM`, `<$>`, the monad's primitives (`pure`, `throw`, `get`, a `modify` or `set` that keeps
  the counters) and the oracle's (`choose`, `decode`, `either`), and the definitions already
  covered, whose lemmas `X_tickRead` are registered (`@[semwalk]`: one lemma per definition, each
  definition's body unfolded once, in its own lemma); its discharger closes the side goal of a
  `set` or `modify` and applies a hypothesis (the induction hypotheses of the recursive
  definitions);
* **the recursive definitions** (`Const.eval`, `gepWalk`, `chooseInts`, `exitParams`, …) by
  induction on the argument they recurse on, the constructor exposed so that their `match` reduces.

**Why it holds**: the semantics reads the oracles through `choose` only (`chooseInt`, `chooseEnv`,
the decoders `decode` and `either`, `FVM/Core/Choice/Decoders.lean`), and changes the state through
`modify` of its fields other than the counters, the thread step's one `set` (`machStep`) writing
back the state it read after the machine step: no step sets a counter back. The heap's requests are
the heap's (`HeapTicks`: the whole memory's read no oracle, the guessing heap's draw their choices
by `chooseInt`, `IR/Concurrency/Bind/Ticks.lean`).

**Kept in step with the semantics**: a definition added to the semantics that runs in the monad
needs its registered lemma here before the definitions that call it (`tick_read` leaves open a
goal at a head it has no rule for); a change of a definition's body re-runs its one proof.
-/

open Lean Elab Tactic Meta

/- The semantics' lemmas are stated over one heap whose requests read at the counters (the section
variable `[HeapTicks H]`), whether or not the definition issues a request: one statement shape, kept
when a definition starts or stops issuing one. -/
set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
variable {w : Who}

/-! ## The primitives -/

@[semwalk]
theorem liftExcept_tickRead {H : Type} [HeapView H] {α : Type} (x : Except Outcome α) :
    TickRead (liftExcept (H := H) x) := by
  intro s; cases x
  · exact TickReadAt.throw _ _
  · exact TickReadAt.pure _ _

/-- **A heap whose requests and notes read the oracles only at the counters.** -/
class HeapTicks (H : Type) [LShared H] : Prop where
  /-- its content requests -/
  access : ∀ {β : Type} (w : Who) (r : CReq β), TickRead (LHeap.access (H := H) w r)
  /-- its note of frees -/
  freeNote : ∀ fs, TickRead (HeapReg.freeNote (H := H) fs)
  /-- its note of environment steps -/
  envNote : ∀ sync before after, TickRead (HeapReg.envNote (H := H) sync before after)
  /-- its OS requests -/
  osReq : ∀ {β : Type} (w : Who) (r : OSReq β), TickRead (LHeap.osReq (H := H) w r)

@[semwalk]
theorem _root_.LLVM2Lean.decode_tickRead {ε σ E α : Type} [HasTicks σ] (k : ChoiceKind)
    (dec : Nat → α) : TickRead (FVM.decode k dec : SemM ε σ E α) := by
  intro s; rw [decode_eq_map]; exact (TickReadAt.choose k s).map

@[semwalk]
theorem _root_.LLVM2Lean.chooseBool_tickRead {ε σ E : Type} [HasTicks σ] (k : ChoiceKind) :
    TickRead (FVM.chooseBool k : SemM ε σ E Bool) := LLVM2Lean.decode_tickRead k _

@[semwalk]
theorem _root_.LLVM2Lean.either_tickRead {ε σ E α : Type} [HasTicks σ] (k : ChoiceKind)
    {x y : SemM ε σ E α} (hx : TickRead x) (hy : TickRead y) :
    TickRead (FVM.either k x y) := by
  intro s; unfold FVM.either
  refine (LLVM2Lean.chooseBool_tickRead k s).bind fun _ _ b _ _ => ?_
  cases b
  · exact hy _
  · exact hx _

@[semwalk]
theorem _root_.LLVM2Lean.chooseInt_tickRead {ε σ E : Type} [HasTicks σ] :
    TickRead (FVM.chooseInt : SemM ε σ E Nat) := TickReadAt.choose .int

@[semwalk]
theorem _root_.LLVM2Lean.chooseEnv_tickRead {ε σ E : Type} [HasTicks σ] :
    TickRead (FVM.chooseEnv : SemM ε σ E Nat) := TickReadAt.choose .env

/-! ## The tactic -/

/-- Close the goal by a hypothesis of the form `∀ .., TickRead _` or `∀ .., TickReadAt _ _`
(an induction hypothesis, a computation's assumption), if one applies. -/
def applyHyp (g : MVarId) : TacticM Bool := do
  let found ← g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let concl ← forallTelescope (← instantiateMVars d.type) fun _ b => pure b.getAppFn
      unless concl.isConstOf ``FVM.TickRead || concl.isConstOf ``FVM.TickReadAt do
        continue
      if let some gs ← observing? (g.apply d.toExpr) then return some gs
    return none
  match found with
  | some gs => replaceMainGoal gs; return true
  | none => return false

/-- Apply a hypothesis of the form `∀ .., TickRead _` or `∀ .., TickReadAt _ _` to the goal. -/
elab "tick_read_hyp" : tactic => do
  unless ← applyHyp (← getMainGoal) do throwError "tick_read_hyp: no hypothesis applies"

/-- Close a `TickRead`/`TickReadAt` goal with the walker (`semwalk`,
`FVM/Core/Effects/TickReadWalk.lean`) and the registered lemmas `X_tickRead`. The discharger closes
the side goal of a `set` or `modify` that keeps the counters, and applies a hypothesis (an
induction hypothesis, a computation's assumption). -/
macro "tick_read" : tactic =>
  `(tactic| semwalk (disch := first | exact Nat.le_refl _ | tick_read_hyp))

/-- Prove `TickRead (c ..)` by unfolding `c`. -/
macro "tick_read_def " c:ident : tactic => `(tactic| (intro s; unfold $c:ident; tick_read))

/-! ## The state and the values (over any heap: its stack lens, and the whole memory it holds) -/

section
variable {H : Type} [HeapView H]

@[semwalk]
theorem ub_tickRead {α : Type} (w) : TickRead (ub (H := H) (α := α) w) :=
  fun _ => TickReadAt.throw _ _
@[semwalk]
theorem unsupported_tickRead {α : Type} (w) : TickRead (unsupported (H := H) (α := α) w) :=
  fun _ => TickReadAt.throw _ _
@[semwalk]
theorem getAddrs_tickRead : TickRead (getAddrs (H := H)) := by tick_read_def getAddrs
@[semwalk]
theorem getMem_tickRead [HeapMem H] : TickRead (getMem (H := H)) := by tick_read_def getMem
@[semwalk]
theorem setMem_tickRead [HeapMem H] (m) : TickRead (setMem (H := H) m) := by tick_read_def setMem
@[semwalk]
theorem memRead_tickRead [HeapMem H] {α : Type} (f : Mem → Except Outcome α) :
    TickRead (memRead (H := H) f) := by tick_read_def memRead
@[semwalk]
theorem memWrite_tickRead [HeapMem H] (f) : TickRead (memWrite (H := H) f) := by
  tick_read_def memWrite
@[semwalk]
theorem stackWrite_tickRead (f) : TickRead (stackWrite (H := H) f) := by tick_read_def stackWrite
@[semwalk]
theorem liftMem_tickRead [HeapMem H] {α : Type} (f : Mem → Except Outcome (α × Mem)) :
    TickRead (liftMem (H := H) f) := by tick_read_def liftMem
@[semwalk]
theorem raiseDeferred_tickRead {H : Type} [HeapReg H] {α : Type} (v : α) :
    TickRead (raiseDeferred (H := H) v) := by
  intro s; unfold raiseDeferred fnNofreeAfter; tick_read
@[semwalk]
theorem checkForeign_tickRead {H : Type} [HeapReg H] (s b x c n w d) :
    TickRead (checkForeign (H := H) s b x c n w d) := by
  tick_read_def checkForeign
@[semwalk]
theorem callbacksForbidden_tickRead {H : Type} [HeapReg H] :
    TickRead (callbacksForbidden (H := H)) := by
  tick_read_def callbacksForbidden

@[semwalk]
theorem throwIllFormed_tickRead {α : Type} (w) : TickRead (throwIllFormed (m := MG H) (α := α) w) :=
  fun _ => TickReadAt.throw _ _
@[semwalk]
theorem Val.asInt_tickRead (w v) : TickRead (Val.asInt (m := MG H) w v) := by
  tick_read_def Val.asInt
@[semwalk]
theorem Val.asIntLanes_tickRead (w v) : TickRead (Val.asIntLanes (m := MG H) w v) := by
  tick_read_def Val.asIntLanes
@[semwalk]
theorem Val.asPtr_tickRead (v) : TickRead (Val.asPtr (m := MG H) v) := by tick_read_def Val.asPtr
@[semwalk]
theorem Val.asVec_tickRead (v) : TickRead (Val.asVec (m := MG H) v) := by tick_read_def Val.asVec
@[semwalk]
theorem IBinOp.run_tickRead (op fl w) (x y : PVal w) :
    TickRead (IBinOp.run (m := MG H) op fl x y) := by tick_read_def IBinOp.run
@[semwalk]
theorem IBinOp.runLanes_tickRead (op fl w) (xs ys : List (PVal w)) :
    TickRead (IBinOp.runLanes (m := MG H) op fl xs ys) := by tick_read_def IBinOp.runLanes
@[semwalk]
theorem PVal.getDefined_tickRead (why w) (x : PVal w) :
    TickRead (PVal.getDefined (m := MG H) why x) := by tick_read_def PVal.getDefined
@[semwalk]
theorem Val.binOp_tickRead (op fl w a b) : TickRead (Val.binOp (m := MG H) op fl w a b) := by
  tick_read_def Val.binOp
@[semwalk]
theorem Val.icmp_tickRead (p sg w a b) : TickRead (Val.icmp (m := MG H) p sg w a b) := by
  tick_read_def Val.icmp
@[semwalk]
theorem Val.cast_tickRead (op fl w v a) : TickRead (Val.cast (m := MG H) op fl w v a) := by
  tick_read_def Val.cast
@[semwalk]
theorem Val.select1_tickRead (t c a b) : TickRead (Val.select1 (m := MG H) t c a b) := by
  tick_read_def Val.select1
@[semwalk]
theorem Val.select_tickRead (t c a b) : TickRead (Val.select (m := MG H) t c a b) := by
  tick_read_def Val.select
@[semwalk]
theorem Val.asCond_tickRead (w why c) : TickRead (Val.asCond (m := MG H) w why c) := by
  tick_read_def Val.asCond

end

/-! ## The semantics (over a heap whose requests read at the counters) -/

section
variable {H : Type} [LShared H] [HeapTicks H]

@[semwalk]
theorem LHeap.access_tickRead {β : Type} (w : Who) (r : CReq β) :
    TickRead (LHeap.access (H := H) w r) :=
  HeapTicks.access w r
@[semwalk]
theorem HeapReg.freeNote_tickRead (fs) : TickRead (HeapReg.freeNote (H := H) fs) :=
  HeapTicks.freeNote fs
@[semwalk]
theorem HeapReg.envNote_tickRead (sy b a) : TickRead (HeapReg.envNote (H := H) sy b a) :=
  HeapTicks.envNote sy b a
@[semwalk]
theorem LHeap.osReq_tickRead {β : Type} (w : Who) (r : OSReq β) :
    TickRead (LHeap.osReq (H := H) w r) :=
  HeapTicks.osReq w r
omit [HeapTicks H] in
/-- The plain OS requests (`osReqPlain`, the OS requests of `Mem` and of the guessing heap) read no
oracle and keep the counters. -/
@[semwalk]
theorem osReqPlain_tickRead {β : Type} (r : OSReq β) : TickRead (osReqPlain (H := H) r) := by
  intro s; cases r <;> (simp only [osReqPlain]; tick_read)
/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
@[semwalk]
theorem onMain_tickRead [Who] {α : Type} {x : MG H α} (hx : TickRead x) :
    TickRead (Sys.onMain x) := by
  intro s; unfold Sys.onMain; split
  · exact hx s
  · tick_read
@[semwalk]
theorem fnNofreeAfter_tickRead {α : Type} (why : Option String) (v : α) :
    TickRead (fnNofreeAfter (H := H) why v) := by
  tick_read_def fnNofreeAfter
@[semwalk]
theorem checkFree_tickRead (b via fam) : TickRead (checkFree (H := H) b via fam) := by
  tick_read_def checkFree
@[semwalk]
theorem checkStackFree_tickRead (bs note) : TickRead (checkStackFree (H := H) bs note) := by
  tick_read_def checkStackFree

@[semwalk]
theorem checkEffect_tickRead (p n w d) : TickRead (checkEffect (H := H) p n w d) := by
  tick_read_def checkEffect
@[semwalk]
theorem checkRead_tickRead (p n) : TickRead (checkRead (H := H) p n) := by
  tick_read_def checkRead
@[semwalk]
theorem checkWrite_tickRead (p n) : TickRead (checkWrite (H := H) p n) := by
  tick_read_def checkWrite
@[semwalk]
theorem poisonInits_tickRead (z) : TickRead (poisonInits (H := H) z) := by
  tick_read_def poisonInits
@[semwalk]
theorem checkRmw_tickRead (p n) : TickRead (checkRmw (H := H) p n) := by
  tick_read_def checkRmw
@[semwalk]
theorem checkAtomicRmw_tickRead (p n) : TickRead (checkAtomicRmw (H := H) p n) := by
  tick_read_def checkAtomicRmw
@[semwalk]
theorem checkAtomicWrite_tickRead (p n) : TickRead (checkAtomicWrite (H := H) p n) := by
  tick_read_def checkAtomicWrite
@[semwalk]
theorem checkEnvAccess_tickRead (b runs c w f) :
    TickRead (checkEnvAccess (H := H) b runs c w f) := by
  tick_read_def checkEnvAccess

/-! ### `IR/Value/Aggregate.lean` -/

@[semwalk]
theorem Val.asAgg_tickRead (x) :
    TickRead (Val.asAgg (m := MG H) x) := by tick_read_def Val.asAgg
@[semwalk]
theorem Val.asBytes_tickRead (x) :
    TickRead (Val.asBytes (m := MG H) x) := by tick_read_def Val.asBytes
@[semwalk]
theorem Val.extractElement_tickRead (vt w v idx) :
    TickRead (Val.extractElement (m := MG H) vt w v idx) := by tick_read_def Val.extractElement
@[semwalk]
theorem Val.insertElement_tickRead (vt w v e idx) :
    TickRead (Val.insertElement (m := MG H) vt w v e idx) := by tick_read_def Val.insertElement
@[semwalk]
theorem Val.shuffle_tickRead (t v₁ v₂ mask) :
    TickRead (Val.shuffle (m := MG H) t v₁ v₂ mask) := by tick_read_def Val.shuffle
@[semwalk]
theorem Val.extractValue_tickRead (a0 a1) :
    TickRead (Val.extractValue (m := MG H) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => tick_read_def Val.extractValue
  | cons i is ih => tick_read_def Val.extractValue
@[semwalk]
theorem Val.insertValue_tickRead (a0 a1 a2) :
    TickRead (Val.insertValue (m := MG H) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => tick_read_def Val.insertValue
  | cons i is ih => tick_read_def Val.insertValue

/-! ### `IR/Sem/Gep.lean` -/

@[semwalk]
theorem gepWalk_tickRead (a0 a1) : TickRead (gepWalk (H := H) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => tick_read_def gepWalk
  | cons i is ih => cases a0 <;> tick_read_def gepWalk
@[semwalk]
theorem gepTerms_tickRead (srcTy x) :
    TickRead (gepTerms (H := H) srcTy x) := by tick_read_def gepTerms
@[semwalk]
theorem blockSize?_tickRead (b) :
    TickRead (blockSize? (H := H) b) := by tick_read_def blockSize?
@[semwalk]
theorem blockAddr?_tickRead (b) :
    TickRead (blockAddr? (H := H) b) := by tick_read_def blockAddr?

/-- Both branches of an `if` keep the counters' reads, whatever its condition. -/
theorem TickReadAt.ite_of {ε σ E α : Type} [HasTicks σ] {c : Prop} [Decidable c]
    {a b : SemM ε σ E α} {s : σ} (ha : TickReadAt a s) (hb : TickReadAt b s) :
    TickReadAt (if c then a else b) s := by
  split <;> assumption

/-- `tick_read` taking each `if` by `TickReadAt.ite_of` before any `split`: on a body whose `let`s
the walk inlines, a `split` of an `if` rewrites the whole goal and costs most of the walk. -/
macro "tick_read_ite" : tactic =>
  `(tactic| repeat' (first
    | semwalk_step
    | (refine TickReadAt.ite_of ?_ ?_)
    | assumption
    | split
    | (dsimp only)
    | semwalk_last (disch := first | exact Nat.le_refl _ | tick_read_hyp)
    | exact Nat.le_refl _
    | tick_read_hyp))

@[semwalk]
theorem gep_tickRead (fl srcTy base idxs as) :
    TickRead (gep (H := H) fl srcTy base idxs as) := by
  intro s; unfold gep; tick_read_ite

/-! ### `IR/Sem/Operand.lean` -/

@[semwalk]
theorem Val.bitLanes_tickRead (w x) :
    TickRead (Val.bitLanes (H := H) w x) := by tick_read_def Val.bitLanes
@[semwalk]
theorem Byte.resolveR_tickRead (b) :
    TickRead (Byte.resolveR (H := H) b) := by tick_read_def Byte.resolveR
@[semwalk]
theorem Bytes.resolveR_tickRead (bs) :
    TickRead (Bytes.resolveR (H := H) bs) := by tick_read_def Bytes.resolveR
@[semwalk]
theorem Bytes.castR_tickRead (t bs) :
    TickRead (Bytes.castR (H := H) t bs) := by tick_read_def Bytes.castR
@[semwalk]
theorem bitcastLanesVal_tickRead (src dst v) :
    TickRead (bitcastLanesVal (H := H) src dst v) := by tick_read_def bitcastLanesVal
@[semwalk]
theorem bitcastVal_tickRead (src dst v) :
    TickRead (bitcastVal (H := H) src dst v) := by tick_read_def bitcastVal
@[semwalk]
theorem checkR_tickRead (p n a acc) :
    TickRead (checkR (H := H) p n a acc) := by tick_read_def checkR
@[semwalk]
theorem exposeR_tickRead (q) :
    TickRead (exposeR (H := H) q) := by tick_read_def exposeR
@[semwalk]
theorem PPtr.fixedR_tickRead (p) :
    TickRead (PPtr.fixedR (H := H) p) := by tick_read_def PPtr.fixedR
@[semwalk]
theorem PPtr.castR_tickRead (d p) :
    TickRead (PPtr.castR (H := H) d p) := by tick_read_def PPtr.castR
@[semwalk]
theorem PPtr.addrR_tickRead (p) :
    TickRead (PPtr.addrR (H := H) p) := by tick_read_def PPtr.addrR
@[semwalk]
theorem PPtr.toIntR_tickRead (b p) :
    TickRead (PPtr.toIntR (H := H) b p) := by tick_read_def PPtr.toIntR
@[semwalk]
theorem PPtr.stampR_tickRead (p) :
    TickRead (PPtr.stampR (H := H) p) := by tick_read_def PPtr.stampR
@[semwalk]
theorem castVal_tickRead (op fl src dst v) :
    TickRead (castVal (H := H) op fl src dst v) := by tick_read_def castVal
@[semwalk]
theorem Val.asIdx_tickRead (x) :
    TickRead (Val.asIdx (H := H) x) := by tick_read_def Val.asIdx
@[semwalk]
theorem addrOf_tickRead (what x) :
    TickRead (addrOf (H := H) what x) := by tick_read_def addrOf
@[semwalk]
theorem provRes_tickRead (ρ sl v) :
    TickRead (provRes (H := H) ρ sl v) := by tick_read_def provRes
mutual
@[semwalk]
theorem Const.eval_tickRead : (c : Const) → TickRead (Const.eval (H := H) c)
  | .vec _ cs => by have := Const.evalList_tickRead cs; tick_read_def Const.eval
  | .arr _ cs => by have := Const.evalList_tickRead cs; tick_read_def Const.eval
  | .struct _ cs => by have := Const.evalList_tickRead cs; tick_read_def Const.eval
  | .bin _ _ _ a b => by
    have := Const.eval_tickRead a; have := Const.eval_tickRead b; tick_read_def Const.eval
  | .cast _ _ _ _ c => by have := Const.eval_tickRead c; tick_read_def Const.eval
  | .gep _ _ b cs => by
    have := Const.eval_tickRead b; have := Const.evalList_tickRead cs; tick_read_def Const.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by tick_read_def Const.eval
@[semwalk]
theorem Const.evalList_tickRead : (cs : List Const) → TickRead (Const.evalList (H := H) cs)
  | [] => by tick_read_def Const.evalList
  | c :: cs => by
    have := Const.eval_tickRead c; have := Const.evalList_tickRead cs; tick_read_def Const.evalList
end
@[semwalk]
theorem Opd.eval_tickRead (ρ x) :
    TickRead (Opd.eval (H := H) ρ x) := by tick_read_def Opd.eval
@[semwalk]
theorem Opd.evalList_tickRead (ρ os) :
    TickRead (Opd.evalList (H := H) ρ os) := by tick_read_def Opd.evalList
@[semwalk]
theorem PPtr.resolveR_tickRead (p n al c) :
    TickRead (PPtr.resolveR (H := H) p n al c) := by tick_read_def PPtr.resolveR
@[semwalk]
theorem PPtr.resolveP_tickRead (p n c) :
    TickRead (PPtr.resolveP (H := H) p n c) := by tick_read_def PPtr.resolveP

/-! ### `IR/Sem/Float.lean` -/

@[semwalk]
theorem pick_tickRead {w : Nat} (fp cs) :
    TickRead (pick (H := H) (w := w) fp cs) := by tick_read_def pick
@[semwalk]
theorem fbinVal_tickRead (fp op fl f a b) :
    TickRead (fbinVal (H := H) fp op fl f a b) := by tick_read_def fbinVal
@[semwalk]
theorem fnegVal_tickRead (fp fl f a) :
    TickRead (fnegVal (H := H) fp fl f a) := by tick_read_def fnegVal
@[semwalk]
theorem fcmpVal_tickRead (p fl f a b) :
    TickRead (fcmpVal (H := H) p fl f a b) := by tick_read_def fcmpVal
@[semwalk]
theorem fcastVal_tickRead (fp op fl nneg src dst v) :
    TickRead (fcastVal (H := H) fp op fl nneg src dst v) := by tick_read_def fcastVal
@[semwalk]
theorem fmaVal_tickRead (fp t a b c) :
    TickRead (fmaVal (H := H) fp t a b c) := by tick_read_def fmaVal
@[semwalk]
theorem fmuladdVal_tickRead (fp t a b c) :
    TickRead (fmuladdVal (H := H) fp t a b c) := by tick_read_def fmuladdVal
@[semwalk]
theorem FmaOpd.read_tickRead (nd f ρ o) :
    TickRead (FmaOpd.read (H := H) nd f ρ o) := by tick_read_def FmaOpd.read
@[semwalk]
theorem Contraction.holds_tickRead (ρ c) :
    TickRead (Contraction.holds (H := H) ρ c) := by tick_read_def Contraction.holds
@[semwalk]
theorem Contraction.cands_tickRead (nd f ρ own c) :
    TickRead (Contraction.cands (H := H) nd f ρ own c) := by tick_read_def Contraction.cands
@[semwalk]
theorem pickAlt_tickRead {w : Nat} (alts) :
    TickRead (pickAlt (H := H) (w := w) alts) := by tick_read_def pickAlt
@[semwalk]
theorem fbinCVal_tickRead (fp op fl f cs ρ a b) :
    TickRead (fbinCVal (H := H) fp op fl f cs ρ a b) := by tick_read_def fbinCVal

/-! ### `IR/Sem/Inst.lean` -/

@[semwalk]
theorem ptrIcmp_tickRead (p samesign a b) :
    TickRead (ptrIcmp (H := H) p samesign a b) := by tick_read_def ptrIcmp
@[semwalk]
theorem cmpxchgCapture_tickRead (t c r) :
    TickRead (cmpxchgCapture (H := H) t c r) := by tick_read_def cmpxchgCapture
@[semwalk]
theorem icmpVal_tickRead (p samesign t a b) :
    TickRead (icmpVal (H := H) p samesign t a b) := by tick_read_def icmpVal
@[semwalk]
theorem chooseInts_tickRead (n : Nat) : TickRead (chooseInts (H := H) n) := by
  induction n with
  | zero => tick_read_def chooseInts
  | succ n ih => tick_read_def chooseInts
@[semwalk]
theorem freezeVal_tickRead (v) :
    TickRead (freezeVal (H := H) v) := by tick_read_def freezeVal
@[semwalk]
theorem ValMd.applyLeaf_tickRead (md x) :
    TickRead (ValMd.applyLeaf (H := H) md x) := by tick_read_def ValMd.applyLeaf
@[semwalk]
theorem ValMd.apply_tickRead (md v) :
    TickRead (ValMd.apply (H := H) md v) := by tick_read_def ValMd.apply
@[semwalk]
theorem ValMd.applyPoison_tickRead (md v) :
    TickRead (ValMd.applyPoison (H := H) md v) := by tick_read_def ValMd.applyPoison
@[semwalk]
theorem bitextractVal_tickRead (t src off) :
    TickRead (bitextractVal (H := H) t src off) := by tick_read_def bitextractVal
@[semwalk]
theorem bitinsertVal_tickRead (bt t base v off) :
    TickRead (bitinsertVal (H := H) bt t base v off) := by tick_read_def bitinsertVal
@[semwalk]
theorem volatilePre_tickRead (okTy what p n a acc) :
    TickRead (volatilePre (H := H) okTy what p n a acc) := by tick_read_def volatilePre
@[semwalk]
theorem Inst.exec_tickRead (ρ i ur fp sl tgt) :
    TickRead (Inst.exec (H := H) ρ i ur fp sl tgt) := by tick_read_def Inst.exec

/-! ### `IR/Sem/Eh.lean` -/

@[semwalk]
theorem Eh.excBlock_tickRead (what v) :
    TickRead (Eh.excBlock (H := H) what v) := by tick_read_def Eh.excBlock
@[semwalk]
theorem Eh.getField_tickRead (p o t) :
    TickRead (Eh.getField (H := H) p o t) := by tick_read_def Eh.getField
@[semwalk]
theorem Eh.setField_tickRead (p o t v) :
    TickRead (Eh.setField (H := H) p o t v) := by tick_read_def Eh.setField
@[semwalk]
theorem Eh.getPtrField_tickRead (what p o) :
    TickRead (Eh.getPtrField (H := H) what p o) := by tick_read_def Eh.getPtrField
@[semwalk]
theorem Eh.thrownType_tickRead (what p) :
    TickRead (Eh.thrownType (H := H) what p) := by tick_read_def Eh.thrownType
@[semwalk]
theorem Eh.caught_tickRead :
    TickRead (Eh.caught (H := H) ) := by tick_read_def Eh.caught
@[semwalk]
theorem Eh.setCaught_tickRead (e) :
    TickRead (Eh.setCaught (H := H) e) := by tick_read_def Eh.setCaught
@[semwalk]
theorem Eh.allocate_tickRead (n) :
    TickRead (Eh.allocate (H := H) n) := by tick_read_def Eh.allocate
@[semwalk]
theorem Eh.release_tickRead (p) :
    TickRead (Eh.release (H := H) p) := by tick_read_def Eh.release
@[semwalk]
theorem Eh.free_tickRead (obj) :
    TickRead (Eh.free (H := H) obj) := by tick_read_def Eh.free
@[semwalk]
theorem Eh.throw__tickRead (obj tinfo dtor) :
    TickRead (Eh.throw_ (H := H) obj tinfo dtor) := by tick_read_def Eh.throw_
@[semwalk]
theorem Eh.getExceptionPtr_tickRead (exn) :
    TickRead (Eh.getExceptionPtr (H := H) exn) := by tick_read_def Eh.getExceptionPtr
@[semwalk]
theorem Eh.beginCatch_tickRead (exn) :
    TickRead (Eh.beginCatch (H := H) exn) := by tick_read_def Eh.beginCatch
@[semwalk]
theorem Eh.endCatch_tickRead :
    TickRead (Eh.endCatch (H := H) ) := by tick_read_def Eh.endCatch
@[semwalk]
theorem Eh.checkResume_tickRead (e) :
    TickRead (Eh.checkResume (H := H) e) := by tick_read_def Eh.checkResume
@[semwalk]
theorem Eh.atexit_tickRead (dtor obj) :
    TickRead (Eh.atexit (H := H) dtor obj) := by tick_read_def Eh.atexit
@[semwalk]
theorem Eh.typeidFor_tickRead (tinfo) :
    TickRead (Eh.typeidFor (H := H) tinfo) := by tick_read_def Eh.typeidFor
@[semwalk]
theorem Eh.catches_tickRead (m h t) :
    TickRead (Eh.catches (H := H) m h t) := by tick_read_def Eh.catches
@[semwalk]
theorem Eh.firstCatch_tickRead (a0 a1 a2) : TickRead (Eh.firstCatch (H := H) a0 a1 a2) := by
  induction a2 with
  | nil => tick_read_def Eh.firstCatch
  | cons c cs ih => cases c <;> tick_read_def Eh.firstCatch
@[semwalk]
theorem Eh.adjustedFor_tickRead (m p x) :
    TickRead (Eh.adjustedFor (H := H) m p x) := by tick_read_def Eh.adjustedFor
@[semwalk]
theorem Eh.landing?_tickRead (m lp e) :
    TickRead (Eh.landing? (H := H) m lp e) := by tick_read_def Eh.landing?
@[semwalk]
theorem Eh.exec_tickRead (f args) :
    TickRead (Eh.exec (H := H) f args) := by tick_read_def Eh.exec

/-! ### `IR/Sem/Havoc.lean` and `IR/Sem/Sys/Base.lean`: the draws and the start, which the raw
entry reads below the intrinsics -/

@[semwalk]
theorem chooseEnvs_tickRead (n : Nat) : TickRead (chooseEnvs (H := H) n) := by
  induction n with
  | zero => tick_read_def chooseEnvs
  | succ n ih => tick_read_def chooseEnvs
/-- A list's effects, in order (`List.forM`), read the oracles through `choose` only when each
does. -/
@[semwalk]
theorem forM_tickRead {γ : Type} {f : γ → MG H PUnit} (hf : ∀ a, TickRead (f a)) :
    ∀ l : List γ, TickRead (l.forM f)
  | [] => by intro s; show TickReadAt (pure PUnit.unit : MG H PUnit) s; tick_read
  | a :: l => by
    have ih := forM_tickRead hf l
    have ha := hf a
    intro s; show TickReadAt (f a >>= fun _ => l.forM f) s; tick_read
/-- The environment's answer to a question (`Sys.draw`). -/
@[semwalk]
theorem Sys.draw_tickRead (q : OS.Ask) : TickRead (Sys.draw (H := H) q) := by
  intro s; unfold Sys.draw; split <;> tick_read
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
@[semwalk]
theorem Sys.ensureStarted_tickRead (cfg : SemCfg) : TickRead (Sys.ensureStarted (H := H) cfg) := by
  intro s; unfold Sys.ensureStarted Sys.startAnswers; tick_read
/-- The source's word at a point of a call (`Sys.src`). -/
@[semwalk]
theorem Sys.src_tickRead (cfg : SemCfg) (p : Sys.Point) : TickRead (Sys.src (H := H) cfg p) := by
  intro s; unfold Sys.src; split <;> tick_read
/-- The answer to a question (`Sys.answer`): the source's numbers, or the reference draw. -/
@[semwalk]
theorem Sys.answer_tickRead (cfg : SemCfg) (q : OS.Ask) :
    TickRead (Sys.answer (H := H) cfg q) := by
  intro s; unfold Sys.answer; split <;> tick_read

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
@[semwalk]
theorem Sys.rawWords_tickRead (vs : List Val) : TickRead (Sys.rawWords (H := H) vs) := by
  induction vs with
  | nil => tick_read_def Sys.rawWords
  | cons v vs ih => tick_read_def Sys.rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
@[semwalk]
theorem Sys.rawDecode_tickRead (mem : Bool) (num : Val) (args : List Val) :
    TickRead (Sys.rawDecode (H := H) mem num args) := by tick_read_def Sys.rawDecode
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`). -/
@[semwalk]
theorem Sys.rawCopyIn_tickRead (bulk : Option Nat) (p : Val) (n : Nat) :
    TickRead (Sys.rawCopyIn (H := H) bulk p n) := by tick_read_def Sys.rawCopyIn
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`). -/
@[semwalk]
theorem Sys.rawCopyOut_tickRead (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    TickRead (Sys.rawCopyOut (H := H) bulk p bs) := by tick_read_def Sys.rawCopyOut
/-- A kernel critical section run through the raw entry's instance (`OSOps.run` over
`Sys.rawOps`). -/
@[semwalk]
theorem Sys.rawRun_tickRead (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    TickRead ((Sys.rawOps (H := H) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  tick_read
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
@[semwalk]
theorem Sys.quietRun_tickRead (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : TickRead ((Sys.quietOps (H := H) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  tick_read
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
@[semwalk]
theorem Sys.inRun_tickRead (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    TickRead ((Sys.inOps (H := H) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  tick_read
/-- What a section's run gives (`Sys.retOf`). -/
@[semwalk]
theorem Sys.retOf_tickRead (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    TickRead (Sys.retOf (H := H) r) := by tick_read_def Sys.retOf
/-- The section of a phase at the raw entry (`Sys.rawSection`). -/
@[semwalk]
theorem Sys.rawSection_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.rawSection (H := H) cfg c) := by tick_read_def Sys.rawSection
/-- The section of a phase, copying nothing (`Sys.quietSection`). -/
@[semwalk]
theorem Sys.quietSection_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.quietSection (H := H) cfg c) := by tick_read_def Sys.quietSection
/-- The section of a phase, copying in only (`Sys.inSection`). -/
@[semwalk]
theorem Sys.inSection_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.inSection (H := H) cfg c) := by tick_read_def Sys.inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
@[semwalk]
theorem Sys.rawQuiet_tickRead (cfg : SemCfg) (k : Nat) (c : OS.Linux.Call Val) :
    TickRead (Sys.rawQuiet (H := H) cfg k c) := by
  induction k generalizing c with
  | zero => tick_read_def Sys.rawQuiet
  | succ k ih => tick_read_def Sys.rawQuiet
/-- A call's sections after its first copying phase (`Sys.rawCopying`). -/
@[semwalk]
theorem Sys.rawCopying_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.rawCopying (H := H) cfg c) := by tick_read_def Sys.rawCopying
/-- The whole call in one step (`Sys.rawWhole`). -/
@[semwalk]
theorem Sys.rawWhole_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.rawWhole (H := H) cfg c) := by tick_read_def Sys.rawWhole
/-- **A system call through the raw entry, whole in this step** (`Sys.raw`), reads the oracles
through `choose` only. -/
@[semwalk]
theorem Sys.raw_tickRead (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    TickRead (Sys.raw (H := H) cfg mem num args) := by tick_read_def Sys.raw
/-- **A raw call that goes on in a later step** (`Sys.rawResume`). -/
@[semwalk]
theorem Sys.rawResume_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.rawResume (H := H) cfg c) := by tick_read_def Sys.rawResume

/-! ### `IR/Sem/Intrinsic.lean` -/

@[semwalk]
theorem intLanes_tickRead (t v) :
    TickRead (intLanes (H := H) t v) := by tick_read_def intLanes
@[semwalk]
theorem ofLanes_tickRead (w isVec xs) :
    TickRead (ofLanes (H := H) w isVec xs) := by tick_read_def ofLanes
@[semwalk]
theorem lanes1_tickRead (t f a) :
    TickRead (lanes1 (H := H) t f a) := by tick_read_def lanes1
@[semwalk]
theorem lanes2_tickRead (t f a b) :
    TickRead (lanes2 (H := H) t f a b) := by tick_read_def lanes2
@[semwalk]
theorem lanes3_tickRead (t f a b c) :
    TickRead (lanes3 (H := H) t f a b c) := by tick_read_def lanes3
@[semwalk]
theorem immBool_tickRead (v) :
    TickRead (immBool (H := H) v) := by tick_read_def immBool
@[semwalk]
theorem memLen_tickRead (w v) :
    TickRead (memLen (H := H) w v) := by tick_read_def memLen
@[semwalk]
theorem assumeAlignExec_tickRead (aw ow p a o) :
    TickRead (assumeAlignExec (H := H) aw ow p a o) := by tick_read_def assumeAlignExec
@[semwalk]
theorem checkInlineRanges_tickRead (i d s len) :
    TickRead (checkInlineRanges (H := H) i d s len) := by tick_read_def checkInlineRanges
@[semwalk]
theorem vaBuild_tickRead (pr) : TickRead (vaBuild (H := H) pr) := by tick_read_def vaBuild
@[semwalk]
theorem vaFill_tickRead (p bs) : TickRead (vaFill (H := H) p bs) := by tick_read_def vaFill
@[semwalk]
theorem vaAreas_tickRead : TickRead (vaAreas (H := H)) := by tick_read_def vaAreas
@[semwalk]
theorem vaStartExec_tickRead (p) : TickRead (vaStartExec (H := H) p) := by tick_read_def vaStartExec
@[semwalk]
theorem vaEndExec_tickRead (p) : TickRead (vaEndExec (H := H) p) := by tick_read_def vaEndExec
@[semwalk]
theorem vaCopyBytes_tickRead (d s) :
    TickRead (vaCopyBytes (H := H) d s) := by tick_read_def vaCopyBytes
@[semwalk]
theorem vaCopyExec_tickRead (d s) :
    TickRead (vaCopyExec (H := H) d s) := by tick_read_def vaCopyExec
@[semwalk]
theorem copyOverlapUB_tickRead (d s n) :
    TickRead (copyOverlapUB (H := H) d s n) := by tick_read_def copyOverlapUB
@[semwalk]
theorem volatileBulk_tickRead (vol i d s n) :
    TickRead (volatileBulk (H := H) vol i d s n) := by tick_read_def volatileBulk
@[semwalk]
theorem volatileAfter_tickRead (vol) :
    TickRead (volatileAfter (H := H) vol) := by tick_read_def volatileAfter
/-- `Intrinsic.exec_tickRead` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "tick_read_intr" : tactic => `(tactic| (
  intro i; cases i <;> (intro s; delta Intrinsic.exec; simp only; tick_read)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem Intrinsic.exec_tickRead_0 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i [] fty cfg) := by tick_read_intr
theorem Intrinsic.exec_tickRead_1 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i [a] fty cfg) := by tick_read_intr
theorem Intrinsic.exec_tickRead_2 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i [a, b] fty cfg) := by tick_read_intr
theorem Intrinsic.exec_tickRead_3 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i [a, b, c] fty cfg) := by tick_read_intr
theorem Intrinsic.exec_tickRead_4 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i [a, b, c, d] fty cfg) := by tick_read_intr
theorem Intrinsic.exec_tickRead_5 : ∀ i : Intrinsic,
    TickRead (Intrinsic.exec (H := H) i (a :: b :: c :: d :: e :: rest) fty cfg) := by
  tick_read_intr

end IntrShapes

@[semwalk]
theorem Intrinsic.exec_tickRead (a0 a1 a2 a3) :
    TickRead (Intrinsic.exec (H := H) a0 a1 a2 a3) := by
  rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact Intrinsic.exec_tickRead_0 a0
  · exact Intrinsic.exec_tickRead_1 a0
  · exact Intrinsic.exec_tickRead_2 a0
  · exact Intrinsic.exec_tickRead_3 a0
  · exact Intrinsic.exec_tickRead_4 a0
  · exact Intrinsic.exec_tickRead_5 a0

/-! ### `IR/Sem/Frame.lean` -/

@[semwalk]
theorem Module.func?_tickRead (m f) :
    TickRead (Module.func? (H := H) m f) := by tick_read_def Module.func?
@[semwalk]
theorem Module.decl?_tickRead (m d) :
    TickRead (Module.decl? (H := H) m d) := by tick_read_def Module.decl?
@[semwalk]
theorem Func.block?_tickRead (fn l) :
    TickRead (Func.block? (H := H) fn l) := by tick_read_def Func.block?
@[semwalk]
theorem pushAct_tickRead (a) :
    TickRead (pushAct (H := H) a) := by tick_read_def pushAct
@[semwalk]
theorem bindRoots_tickRead (cfg eff ps args) :
    TickRead (bindRoots (H := H) cfg eff ps args) := by tick_read_def bindRoots
@[semwalk]
theorem checkDerefBytes_tickRead (what attr p n) :
    TickRead (checkDerefBytes (H := H) what attr p n) := by tick_read_def checkDerefBytes
@[semwalk]
theorem checkAttrs_tickRead (what a v) :
    TickRead (checkAttrs (H := H) what a v) := by tick_read_def checkAttrs
@[semwalk]
theorem storeBackRead_tickRead (p n) :
    TickRead (storeBackRead (H := H) p n) := by tick_read_def storeBackRead
@[semwalk]
theorem byvalForbidden_tickRead (p n al) :
    TickRead (byvalForbidden (H := H) p n al) := by tick_read_def byvalForbidden
@[semwalk]
theorem abiCheck_tickRead (what as need p) :
    TickRead (abiCheck (H := H) what as need p) := by tick_read_def abiCheck
@[semwalk]
theorem checkDeref_tickRead (what deref orNull v as pend) :
    TickRead (checkDeref (H := H) what deref orNull v as pend) := by tick_read_def checkDeref
@[semwalk]
theorem checkAttrsAll_tickRead (what as md v pend) :
    TickRead (checkAttrsAll (H := H) what as md v pend) := by tick_read_def checkAttrsAll
@[semwalk]
theorem checkAbi_tickRead (what as v) :
    TickRead (checkAbi (H := H) what as v) := by tick_read_def checkAbi
@[semwalk]
theorem checkArg_tickRead (what as v) :
    TickRead (checkArg (H := H) what as v) := by tick_read_def checkArg
@[semwalk]
theorem checkFinalize_tickRead (pr x) :
    TickRead (checkFinalize (H := H) pr x) := by tick_read_def checkFinalize
@[semwalk]
theorem finalizeInit_tickRead (i x) :
    TickRead (finalizeInit (H := H) i x) := by tick_read_def finalizeInit
@[semwalk]
theorem poisonInitializes_tickRead (pr) :
    TickRead (poisonInitializes (H := H) pr) := by tick_read_def poisonInitializes
@[semwalk]
theorem poisonArg_tickRead (n v) :
    TickRead (poisonArg (H := H) n v) := by tick_read_def poisonArg
@[semwalk]
theorem poisonParam_tickRead (a unwind x) :
    TickRead (poisonParam (H := H) a unwind x) := by tick_read_def poisonParam
@[semwalk]
theorem poisonRecorded_tickRead (i a unwind x) :
    TickRead (poisonRecorded (H := H) i a unwind x) := by tick_read_def poisonRecorded
@[semwalk]
theorem exitParams_tickRead (a0 a1 a2 a3 a4) :
    TickRead (exitParams (H := H) a0 a1 a2 a3 a4) := by
  induction a3 generalizing a4 with
  | nil => tick_read_def exitParams
  | cons a as ih => tick_read_def exitParams
@[semwalk]
theorem freeCopy_tickRead (v) :
    TickRead (freeCopy (H := H) v) := by tick_read_def freeCopy
@[semwalk]
theorem poisonDead_tickRead (a unwind x) :
    TickRead (poisonDead (H := H) a unwind x) := by tick_read_def poisonDead
@[semwalk]
theorem argAtExit_tickRead (a unwind x) :
    TickRead (argAtExit (H := H) a unwind x) := by tick_read_def argAtExit
@[semwalk]
theorem enterActive_tickRead (m f) :
    TickRead (enterActive (H := H) m f) := by tick_read_def enterActive
@[semwalk]
theorem initFn_tickRead (cfg m f args site) :
    TickRead (initFn (H := H) cfg m f args site) := by tick_read_def initFn
@[semwalk]
theorem vaTakeCall_tickRead : TickRead (vaTakeCall (H := H)) := by tick_read_def vaTakeCall
@[semwalk]
theorem vaPrep_tickRead (fn args ins) :
    TickRead (vaPrep (H := H) fn args ins) := by tick_read_def vaPrep
@[semwalk]
theorem vaInit_tickRead (cfg m f args site) :
    TickRead (vaInit (H := H) cfg m f args site) := by tick_read_def vaInit
@[semwalk]
theorem init_tickRead (cfg m c) :
    TickRead (init (H := H) cfg m c) := by tick_read_def init

/-! ### `IR/Sem/Step.lean` -/

@[semwalk]
theorem popFrame_tickRead :
    TickRead (popFrame (H := H) ) := by tick_read_def popFrame
@[semwalk]
theorem takeJump_tickRead (fn fr ρ visible pushed j) :
    TickRead (takeJump (H := H) fn fr ρ visible pushed j) := by tick_read_def takeJump
@[semwalk]
theorem codeTy_tickRead (m x) :
    TickRead (codeTy (H := H) m x) := by tick_read_def codeTy
@[semwalk]
theorem Callee.resolve_tickRead (m ρ fty callee) :
    TickRead (Callee.resolve (H := H) m ρ fty callee) := by tick_read_def Callee.resolve
@[semwalk]
theorem Code.paramAttrs_tickRead (m x) :
    TickRead (Code.paramAttrs (H := H) m x) := by tick_read_def Code.paramAttrs
@[semwalk]
theorem Code.retAttrs_tickRead (m x) :
    TickRead (Code.retAttrs (H := H) m x) := by tick_read_def Code.retAttrs
@[semwalk]
theorem CallTarget.retAttrs_tickRead (m t) :
    TickRead (CallTarget.retAttrs (H := H) m t) := by tick_read_def CallTarget.retAttrs
@[semwalk]
theorem checkCallArgs_tickRead (a0 a1 a2 a3) :
    TickRead (checkCallArgs (H := H) a0 a1 a2 a3) := by
  induction a3 generalizing a2 with
  | nil => tick_read_def checkCallArgs
  | cons a as ih => tick_read_def checkCallArgs
@[semwalk]
theorem checkStoreBacks_tickRead (xs) : TickRead (checkStoreBacks (H := H) xs) := by
  induction xs with
  | nil => tick_read_def checkStoreBacks
  | cons x xs ih => cases x <;> tick_read_def checkStoreBacks
@[semwalk]
theorem raiseRefused_tickRead (pend xs) : TickRead (raiseRefused (H := H) pend xs) := by
  induction xs with
  | nil => tick_read_def raiseRefused
  | cons x xs ih => cases x <;> tick_read_def raiseRefused
@[semwalk]
theorem makeCopies_tickRead (pre xs) : TickRead (makeCopies (H := H) pre xs) := by
  induction xs with
  | nil => tick_read_def makeCopies
  | cons x xs ih => cases x <;> tick_read_def makeCopies
@[semwalk]
theorem chargeCopies_tickRead (cfg n) : TickRead (chargeCopies (H := H) cfg n) := by
  tick_read_def chargeCopies
@[semwalk]
theorem releaseCopies_tickRead (n) : TickRead (releaseCopies (H := H) n) := by
  tick_read_def releaseCopies
@[semwalk]
theorem evalCallArgs_tickRead (cfg n a0 a1 a2 a3 pend) :
    TickRead (evalCallArgs (H := H) cfg n a0 a1 a2 a3 pend) := by
  tick_read_def evalCallArgs
@[semwalk]
theorem checkReturnedArgs_tickRead (a0 a1 a2 a3) :
    TickRead (checkReturnedArgs (H := H) a0 a1 a2 a3) := by
  induction a2 generalizing a3 with
  | nil => tick_read_def checkReturnedArgs
  | cons a as ih => cases a3 <;> tick_read_def checkReturnedArgs
@[semwalk]
theorem unwindArgs_tickRead (a0 a1) : TickRead (unwindArgs (H := H) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => tick_read_def unwindArgs
  | cons a as ih => cases a1 <;> tick_read_def unwindArgs
@[semwalk]
theorem unwindCopies_tickRead (a0 a1) : TickRead (unwindCopies (H := H) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => tick_read_def unwindCopies
  | cons a as ih => cases a1 <;> tick_read_def unwindCopies
@[semwalk]
theorem callResult_tickRead (c callee args v late) :
    TickRead (callResult (H := H) c callee args v late) := by tick_read_def callResult
@[semwalk]
theorem hideByval_tickRead (fn ρ h) :
    TickRead (hideByval (H := H) fn ρ h) := by tick_read_def hideByval
@[semwalk]
theorem markNoModRef_tickRead (h) :
    TickRead (markNoModRef (H := H) h) := by tick_read_def markNoModRef
@[semwalk]
theorem hideFrame_tickRead (fn ρ h) :
    TickRead (hideFrame (H := H) fn ρ h) := by tick_read_def hideFrame
@[semwalk]
theorem vaTailTag_tickRead (fn ρ tl i args) :
    TickRead (vaTailTag (H := H) fn ρ tl i args) := by tick_read_def vaTailTag
@[semwalk]
theorem vaNoteCall_tickRead (fty code args) :
    TickRead (vaNoteCall (H := H) fty code args) := by tick_read_def vaNoteCall
@[semwalk]
theorem vaExit_tickRead (fn) : TickRead (vaExit (H := H) fn) := by tick_read_def vaExit
@[semwalk]
theorem beginCall_tickRead (cfg m fn ρ c) :
    TickRead (beginCall (H := H) cfg m fn ρ c) := by tick_read_def beginCall
@[semwalk]
theorem allocaStep_tickRead (cfg ρ static startsDead t cw count align) :
    TickRead (allocaStep (H := H) cfg ρ static startsDead t cw count align) := by
      tick_read_def allocaStep
@[semwalk]
theorem syncCheck_tickRead (a) :
    TickRead (syncCheck (H := H) a) := by tick_read_def syncCheck
@[semwalk]
theorem nosyncLate_tickRead (m i) :
    TickRead (nosyncLate (H := H) m i) := by tick_read_def nosyncLate
@[semwalk]
theorem checkInstEffect_tickRead (ρ x) :
    TickRead (checkInstEffect (H := H) ρ x) := by tick_read_def checkInstEffect
@[semwalk]
theorem checkCasWrite_tickRead (ρ x v) :
    TickRead (checkCasWrite (H := H) ρ x v) := by tick_read_def checkCasWrite
@[semwalk]
theorem leave_tickRead (fn ρ r) :
    TickRead (leave (H := H) fn ρ r) := by tick_read_def leave
@[semwalk]
theorem fnStep_tickRead (cfg m fr) :
    TickRead (fnStep (H := H) cfg m fr) := by tick_read_def fnStep
@[semwalk]
theorem padFor_tickRead (m fn k e) :
    TickRead (padFor (H := H) m fn k e) := by tick_read_def padFor
@[semwalk]
theorem fnResume_tickRead (m fr r) :
    TickRead (fnResume (H := H) m fr r) := by tick_read_def fnResume

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk]
theorem Libc.natArg_tickRead (w v) :
    TickRead (Libc.natArg (H := H) w v) := by tick_read_def Libc.natArg
@[semwalk]
theorem Libc.allocSucceeds_tickRead :
    TickRead (Libc.allocSucceeds (H := H) ) := by tick_read_def Libc.allocSucceeds
@[semwalk]
theorem Libc.heapFits_tickRead (cfg size freed) :
    TickRead (Libc.heapFits (H := H) cfg size freed) := by tick_read_def Libc.heapFits
@[semwalk]
theorem Libc.bulkGuard_tickRead (cfg what n) :
    TickRead (Libc.bulkGuard (H := H) cfg what n) := by tick_read_def Libc.bulkGuard
@[semwalk]
theorem Libc.allocOk_tickRead (cfg size freed) :
    TickRead (Libc.allocOk (H := H) cfg size freed) := by tick_read_def Libc.allocOk
@[semwalk]
theorem Libc.heapAlloc_tickRead (cfg fam size) :
    TickRead (Libc.heapAlloc (H := H) cfg fam size) := by tick_read_def Libc.heapAlloc
@[semwalk]
theorem Libc.newAlloc_tickRead (cfg fam size) :
    TickRead (Libc.newAlloc (H := H) cfg fam size) := by tick_read_def Libc.newAlloc
@[semwalk]
theorem Libc.cArea_tickRead (p n acc) :
    TickRead (Libc.cArea (H := H) p n acc) := by tick_read_def Libc.cArea
@[semwalk]
theorem Libc.cStr_tickRead (p max defer) :
    TickRead (Libc.cStr (H := H) p max defer) := by tick_read_def Libc.cStr
/-! #### S36: the POSIX entry, output through descriptors 1 and 2 -/

/-- Where output on a descriptor goes (`Libc.outTarget`): the OS state, on the main thread. -/
@[semwalk]
theorem Libc.outTarget_tickRead (fd) :
    TickRead (Libc.outTarget (H := H) fd) := by tick_read_def Libc.outTarget
/-- Output to its target (`Libc.emitTo`): an event at most. -/
@[semwalk]
theorem Libc.emitTo_tickRead (to out) :
    TickRead (Libc.emitTo (H := H) to out) := by tick_read_def Libc.emitTo

/-! #### End of S36's output block -/

@[semwalk]
theorem Libc.write_tickRead (out to) :
    TickRead (Libc.write (H := H) out to) := by tick_read_def Libc.write
@[semwalk]
theorem Libc.writeOrFail_tickRead (out fd) :
    TickRead (Libc.writeOrFail (H := H) out fd) := by tick_read_def Libc.writeOrFail
@[semwalk]
theorem Libc.outEnd?_tickRead (e) :
    TickRead (Libc.outEnd? (H := H) e) := by tick_read_def Libc.outEnd?
@[semwalk]
theorem checkArgs_tickRead (what f params args) :
    TickRead (checkArgs (H := H) what f params args) := by tick_read_def checkArgs
@[semwalk]
theorem Libc.prelude_tickRead (f e dc) :
    TickRead (Libc.prelude (H := H) f e dc) := by tick_read_def Libc.prelude
@[semwalk]
theorem Libc.freeGuard_tickRead (dc pa p fam size frees noreturn) :
    TickRead (Libc.freeGuard (H := H) dc pa p fam size frees noreturn) := by tick_read_def Libc.freeGuard
@[semwalk]
theorem Libc.freeChecked_tickRead (dc fam p noreturn) :
    TickRead (Libc.freeChecked (H := H) dc fam p noreturn) := by tick_read_def Libc.freeChecked
@[semwalk]
theorem Libc.deleteChecked_tickRead (dc fam p size noreturn) :
    TickRead (Libc.deleteChecked (H := H) dc fam p size noreturn) := by tick_read_def Libc.deleteChecked
@[semwalk]
theorem Libc.errnoStore_tickRead (code) :
    TickRead (Libc.errnoStore (H := H) code) := by tick_read_def Libc.errnoStore
@[semwalk]
theorem Libc.errnoSet_tickRead (e dc failed code) :
    TickRead (Libc.errnoSet (H := H) e dc failed code) := by tick_read_def Libc.errnoSet
@[semwalk]
theorem Libc.execErrno_tickRead (args) :
    TickRead (Libc.execErrno (H := H) args) := by tick_read_def Libc.execErrno
@[semwalk]
theorem Libc.execAlloc_tickRead (cfg f e dc args) :
    TickRead (Libc.execAlloc (H := H) cfg f e dc args) := by tick_read_def Libc.execAlloc
@[semwalk]
theorem Libc.execEnd_tickRead (f args) :
    TickRead (Libc.execEnd (H := H) f args) := by tick_read_def Libc.execEnd
@[semwalk]
theorem Libc.execStdio_tickRead (cfg f e dc args) :
    TickRead (Libc.execStdio (H := H) cfg f e dc args) := by tick_read_def Libc.execStdio
@[semwalk]
theorem Libc.barCheck_tickRead (p n) :
    TickRead (Libc.barCheck (H := H) p n) := by tick_read_def Libc.barCheck
@[semwalk]
theorem Libc.scan_tickRead (stop q q₂ fuel i) :
    TickRead (Libc.scan (H := H) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => tick_read_def Libc.scan
  | succ n ih => tick_read_def Libc.scan
@[semwalk]
theorem Libc.areaBytes_tickRead (q n ur pz) :
    TickRead (Libc.areaBytes (H := H) q n ur pz) := by tick_read_def Libc.areaBytes
@[semwalk]
theorem Libc.readArea_tickRead (cfg what p n) :
    TickRead (Libc.readArea (H := H) cfg what p n) := by tick_read_def Libc.readArea
@[semwalk]
theorem Libc.derefFirst_tickRead (a b na nb) :
    TickRead (Libc.derefFirst (H := H) a b na nb) := by tick_read_def Libc.derefFirst
@[semwalk]
theorem Libc.readPair_tickRead (cfg what a b n) :
    TickRead (Libc.readPair (H := H) cfg what a b n) := by tick_read_def Libc.readPair
@[semwalk]
theorem Libc.readStr_tickRead (p) :
    TickRead (Libc.readStr (H := H) p) := by tick_read_def Libc.readStr
@[semwalk]
theorem Libc.readStrPair_tickRead (a b) :
    TickRead (Libc.readStrPair (H := H) a b) := by tick_read_def Libc.readStrPair
@[semwalk]
theorem Libc.execStrRead_tickRead (cfg op args) :
    TickRead (Libc.execStrRead (H := H) cfg op args) := by tick_read_def Libc.execStrRead
@[semwalk]
theorem Libc.loadPtr_tickRead (q) :
    TickRead (Libc.loadPtr (H := H) q) := by tick_read_def Libc.loadPtr
@[semwalk]
theorem Libc.envFind_tickRead (name a fuel i) :
    TickRead (Libc.envFind (H := H) name a fuel i) := by
  induction fuel generalizing i with
  | zero => tick_read_def Libc.envFind
  | succ n ih => tick_read_def Libc.envFind
@[semwalk]
theorem Libc.execEnv_tickRead (m op args) :
    TickRead (Libc.execEnv (H := H) m op args) := by tick_read_def Libc.execEnv
@[semwalk]
theorem Libc.overlapUB_tickRead (what d nd s ns) :
    TickRead (Libc.overlapUB (H := H) what d nd s ns) := by tick_read_def Libc.overlapUB
@[semwalk]
theorem Libc.readStrN_tickRead (p n) :
    TickRead (Libc.readStrN (H := H) p n) := by tick_read_def Libc.readStrN
@[semwalk]
theorem Libc.copyArea_tickRead (cfg what dst src n) :
    TickRead (Libc.copyArea (H := H) cfg what dst src n) := by tick_read_def Libc.copyArea
@[semwalk]
theorem Libc.copyNew_tickRead (cfg what dst src n) :
    TickRead (Libc.copyNew (H := H) cfg what dst src n) := by tick_read_def Libc.copyNew
@[semwalk]
theorem Libc.storeBytes_tickRead (d bs) :
    TickRead (Libc.storeBytes (H := H) d bs) := by tick_read_def Libc.storeBytes
@[semwalk]
theorem Libc.putStr_tickRead (cfg what dst src bs m rd) :
    TickRead (Libc.putStr (H := H) cfg what dst src bs m rd) := by tick_read_def Libc.putStr
@[semwalk]
theorem Libc.dupOut_tickRead (cfg e dc what src sq bs m rd) :
    TickRead (Libc.dupOut (H := H) cfg e dc what src sq bs m rd) := by tick_read_def Libc.dupOut
@[semwalk]
theorem Libc.execStrWrite_tickRead (cfg op e dc args) :
    TickRead (Libc.execStrWrite (H := H) cfg op e dc args) := by tick_read_def Libc.execStrWrite
@[semwalk]
theorem Libc.execString_tickRead (cfg f args) :
    TickRead (Libc.execString (H := H) cfg f args) := by tick_read_def Libc.execString
@[semwalk]
theorem Libc.execMath_tickRead (cfg op t args) :
    TickRead (Libc.execMath (H := H) cfg op t args) := by tick_read_def Libc.execMath

/-! ### `IR/Sem/Sys/Ops.lean`: the OS library's instance and one system call -/

/-- The caller's bytes read (`Sys.copyIn`). -/
@[semwalk]
theorem Sys.copyIn_tickRead (cfg : SemCfg) (p : Val) (n : Nat) :
    TickRead (Sys.copyIn (H := H) cfg p n) := by tick_read_def Sys.copyIn
/-- The bytes stored for the caller (`Sys.copyOut`). -/
@[semwalk]
theorem Sys.copyOut_tickRead (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    TickRead (Sys.copyOut (H := H) cfg p bs) := by tick_read_def Sys.copyOut
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
@[semwalk]
theorem Sys.osRun_tickRead (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    TickRead ((Sys.osOps (H := H) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  tick_read
/-- One section of a call (`Sys.runSection`). -/
@[semwalk]
theorem Sys.runSection_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.runSection (H := H) cfg c) := by tick_read_def Sys.runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
@[semwalk]
theorem Sys.resume_tickRead (cfg : SemCfg) (c : OS.Linux.Call Val) :
    TickRead (Sys.resume (H := H) cfg c) := by tick_read_def Sys.resume
/-- **A system call through the kernel's table** (`Sys.exec`) reads the oracles through `choose`
only. -/
@[semwalk]
theorem Sys.exec_tickRead (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    TickRead (Sys.exec (H := H) cfg pointer n args) := by tick_read_def Sys.exec

/-! #### S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/

/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk]
theorem Sys.posixNat_tickRead (args w i) :
    TickRead (Sys.posixNat (H := H) args w i) := by tick_read_def Sys.posixNat
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk]
theorem Sys.posixWords_tickRead (op args) :
    TickRead (Sys.posixWords (H := H) op args) := by tick_read_def Sys.posixWords
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
@[semwalk]
theorem Sys.checkBuffer_tickRead (op dc args) :
    TickRead (Sys.checkBuffer (H := H) op dc args) := by tick_read_def Sys.checkBuffer
/-- What a POSIX entry does after a section (`Sys.posixFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.posixFinish_tickRead (op e dc r) :
    TickRead (Sys.posixFinish (H := H) op e dc r) := by tick_read_def Sys.posixFinish
/-- **A POSIX entry** (`Sys.execPosix`): R2, one section, then `errno`. -/
@[semwalk]
theorem Sys.execPosix_tickRead (cfg op e dc args) :
    TickRead (Sys.execPosix (H := H) cfg op e dc args) := by tick_read_def Sys.execPosix

/-! #### End of S36's POSIX block -/

/-! #### `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- `syscall()`'s first step (`Sys.syscallStart`): its checks, then the raw entry's section. -/
@[semwalk]
theorem Sys.syscallStart_tickRead (cfg tys args) :
    TickRead (Sys.syscallStart (H := H) cfg tys args) := by tick_read_def Sys.syscallStart
/-- What `syscall()` does after a section (`Sys.syscallFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.syscallFinish_tickRead (e dc r) :
    TickRead (Sys.syscallFinish (H := H) e dc r) := by tick_read_def Sys.syscallFinish
/-- **`syscall()`** (`Sys.execSyscall`): one section, then `errno`. -/
@[semwalk]
theorem Sys.execSyscall_tickRead (cfg e dc args) :
    TickRead (Sys.execSyscall (H := H) cfg e dc args) := by tick_read_def Sys.execSyscall

/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector reads)
-/

@[semwalk]
theorem Libc.startVec_tickRead (n ro) :
    TickRead (Libc.startVec (H := H) n ro) := by tick_read_def Libc.startVec
@[semwalk]
theorem Libc.execStart_tickRead (op args) :
    TickRead (Libc.execStart (H := H) op args) := by tick_read_def Libc.execStart
@[semwalk]
theorem Libc.execCtype_tickRead (cfg m op args) :
    TickRead (Libc.execCtype (H := H) cfg m op args) := by tick_read_def Libc.execCtype
@[semwalk]
theorem Libc.convEnd_tickRead (e dc q len k ep code) :
    TickRead (Libc.convEnd (H := H) e dc q len k ep code) := by tick_read_def Libc.convEnd
@[semwalk]
theorem Libc.execConv_tickRead (e dc op args) :
    TickRead (Libc.execConv (H := H) e dc op args) := by tick_read_def Libc.execConv
@[semwalk]
theorem Libc.chkReach_tickRead (op args) :
    TickRead (Libc.chkReach (H := H) op args) := by tick_read_def Libc.chkReach
@[semwalk]
theorem Libc.chkBound_tickRead (op args) :
    TickRead (Libc.chkBound (H := H) op args) := by tick_read_def Libc.chkBound
@[semwalk]
theorem Libc.execChkBase_tickRead (cfg op e dc args) :
    TickRead (Libc.execChkBase (H := H) cfg op e dc args) := by tick_read_def Libc.execChkBase
@[semwalk]
theorem Libc.execChk_tickRead (cfg op e dc args) :
    TickRead (Libc.execChk (H := H) cfg op e dc args) := by tick_read_def Libc.execChk
@[semwalk]
theorem Libc.loadSaved_tickRead (sp) :
    TickRead (Libc.loadSaved (H := H) sp) := by tick_read_def Libc.loadSaved
@[semwalk]
theorem Libc.tokStep_tickRead (s d cell sp) :
    TickRead (Libc.tokStep (H := H) s d cell sp) := by tick_read_def Libc.tokStep
@[semwalk]
theorem Libc.execLibState_tickRead (cfg m op args) :
    TickRead (Libc.execLibState (H := H) cfg m op args) := by tick_read_def Libc.execLibState
@[semwalk]
theorem Libc.exec_tickRead (cfg m f e dc args) :
    TickRead (Libc.exec (H := H) cfg m f e dc args) := by tick_read_def Libc.exec

/-! ### `IR/Sem/Havoc.lean`, continued -/

@[semwalk]
theorem envGuard_tickRead (lim n) :
    TickRead (envGuard (H := H) lim n) := by tick_read_def envGuard
@[semwalk]
theorem envEffects_tickRead [HeapMem H] (a args held frags roots scan frames lim) :
    TickRead (envEffects (H := H) a args held frags roots scan frames lim) := by
  tick_read_def envEffects

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk]
theorem freshEnvBlock_tickRead [HeapMem H] (kind size c align esc z fill) :
    TickRead (freshEnvBlock (H := H) kind size c align esc z fill) := by tick_read_def freshEnvBlock
@[semwalk]
theorem envPtr_tickRead [HeapMem H] :
    TickRead (envPtr (H := H) ) := by tick_read_def envPtr
@[semwalk]
theorem envHold_tickRead (first inits ps args) :
    TickRead (envHold (H := H) first inits ps args) := by tick_read_def envHold
@[semwalk]
theorem envRelease_tickRead (ps args mem) :
    TickRead (envRelease (H := H) ps args mem) := by tick_read_def envRelease
@[semwalk]
theorem envTargets_tickRead [HeapMem H] :
    TickRead (envTargets (H := H)) := by tick_read_def envTargets
@[semwalk]
theorem envVal_tickRead [HeapMem H] (ptrOk a x) :
    TickRead (envVal (H := H) ptrOk a x) := by tick_read_def envVal
@[semwalk]
theorem envResult_tickRead [HeapMem H] (fa args ra x) :
    TickRead (envResult (H := H) fa args ra x) := by tick_read_def envResult
@[semwalk]
theorem checkEnvRead_tickRead (s₁ b size cands full) :
    TickRead (checkEnvRead (H := H) s₁ b size cands full) := by tick_read_def checkEnvRead
@[semwalk]
theorem checkEnvReads_tickRead (s eff params args loads after) :
    TickRead (checkEnvReads (H := H) s eff params args loads after) := by tick_read_def checkEnvReads

/-- A `have` at the head of a `do` block, taken without inlining it: a join point (a function into
the monad) is walked once and then abstract, under the hypothesis that it keeps the counters'
reads; a value is generalized. `dsimp only` would inline each join point into both branches of the
`if` or `match` before it, so that a block of `k` such statements is walked `2^k` times. -/
elab "tick_read_have" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    unless tgt.isAppOfArity ``FVM.TickReadAt 7 do
      throwError "tick_read_have: not a TickReadAt goal"
    let s := tgt.getArg! 6
    let .letE n t v b _ := (tgt.getArg! 5).headBeta | throwError "tick_read_have: no `have`"
    let σ ← inferType s
    let ret (x : Expr) (s : Expr) : MetaM Expr := mkAppM ``FVM.TickReadAt #[x, s]
    let jp? ← observing? do
      let .forallE _ β _ _ := t | throwError "not a function"
      let hyp (f : Expr) : MetaM Expr :=
        withLocalDeclD `x β fun x => withLocalDeclD `s σ fun s' => do
          mkForallFVars #[x, s'] (← ret (mkApp f x) s')
      let hkTy ← hyp v
      let hbTy ← withLocalDeclD n t fun jp => do
        withLocalDeclD `hjp (← hyp jp) fun hjp => do
          mkForallFVars #[jp, hjp] (← ret (b.instantiate1 jp) s)
      pure (hkTy, hbTy)
    match jp? with
    | some (hkTy, hbTy) =>
      let hk ← mkFreshExprSyntheticOpaqueMVar hkTy
      let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
      g.assign (mkApp2 hb v hk)
      replaceMainGoal [(← hk.mvarId!.intros).2, (← hb.mvarId!.intros).2]
    | none =>
      let hbTy ← withLocalDeclD n t fun x => do mkForallFVars #[x] (← ret (b.instantiate1 x) s)
      let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
      g.assign (mkApp hb v)
      replaceMainGoal [(← hb.mvarId!.intros).2]

@[semwalk]
theorem checkEnvStep_tickRead [HeapMem H] (a params args before after) :
    TickRead (checkEnvStep (H := H) a params args before after) := by
  -- `tick_read` with the block's `have`s taken first (`tick_read_have`): its sequence of `if`s
  -- and `match`es, each followed by a join point, is walked once instead of once per path.
  intro s; unfold checkEnvStep
  repeat' (first
    | tick_read_have
    | semwalk_step
    | assumption
    | split
    | (dsimp only)
    | semwalk_last (disch := first | exact Nat.le_refl _ | tick_read_hyp)
    | exact Nat.le_refl _
    | tick_read_hyp)
@[semwalk]
theorem envExcEffects_tickRead [HeapMem H] (a args frags lim) :
    TickRead (envExcEffects (H := H) a args frags lim) := by tick_read_def envExcEffects
@[semwalk]
theorem envErrnoEffect_tickRead [HeapMem H] (a) :
    TickRead (envErrnoEffect (H := H) a) := by tick_read_def envErrnoEffect
@[semwalk]
theorem beginExit_tickRead (e how) :
    TickRead (beginExit (H := H) e how) := by tick_read_def beginExit
@[semwalk]
theorem exitStep_tickRead (m e how) :
    TickRead (exitStep (H := H) m e how) := by tick_read_def exitStep
@[semwalk]
theorem EnvFrame.firstChecks_tickRead (dc e) :
    TickRead (EnvFrame.firstChecks (H := H) dc e) := by tick_read_def EnvFrame.firstChecks
@[semwalk]
theorem EnvFrame.step_tickRead (cfg m dc e) :
    TickRead (EnvFrame.step (H := H) cfg m dc e) := by tick_read_def EnvFrame.step
@[semwalk]
theorem EnvFrame.resume_tickRead (e x) :
    TickRead (EnvFrame.resume (H := H) e x) := by tick_read_def EnvFrame.resume

/-! ### `IR/Sem/Env.lean` -/

@[semwalk]
theorem builtinResult_tickRead (e dc args v) :
    TickRead (builtinResult (H := H) e dc args v) := by tick_read_def builtinResult
@[semwalk]
theorem exitLimits_tickRead (b : Bool) :
    TickRead (exitLimits (H := H) b) := by tick_read_def exitLimits
@[semwalk]
theorem withLimits_tickRead {α : Type} (e : EnvFrame) {x : MG H α} {stays : α → Bool}
    (hx : TickRead x) : TickRead (withLimits e x stays) := by tick_read_def withLimits
@[semwalk]
theorem envStep_tickRead (cfg m e) :
    TickRead (envStep (H := H) cfg m e) := by tick_read_def envStep

/-! ### `IR/Sem/Run.lean` -/

@[semwalk]
theorem allocCode_tickRead (n unnamed) :
    TickRead (allocCode (H := H) n unnamed) := by tick_read_def allocCode
@[semwalk]
theorem initModule_tickRead (m) :
    TickRead (initModule (H := H) m) := by tick_read_def initModule

/-! ### `IR/Concurrency/ThreadLib.lean` -/

@[semwalk]
theorem threadId?_tickRead (t) :
    TickRead (threadId? (H := H) t) := by tick_read_def threadId?
@[semwalk]
theorem threadPrelude_tickRead (f e dc) :
    TickRead (threadPrelude (H := H) f e dc) := by tick_read_def threadPrelude
@[semwalk]
theorem storeArg_tickRead (p t v align) :
    TickRead (storeArg (H := H) p t v align) := by tick_read_def storeArg
@[semwalk]
theorem startCode_tickRead (m start) :
    TickRead (startCode (H := H) m start) := by tick_read_def startCode
@[semwalk]
theorem startPending_tickRead (m code) :
    TickRead (startPending (H := H) m code) := by tick_read_def startPending
@[semwalk]
theorem freeThreadStack_tickRead :
    TickRead (freeThreadStack (H := H) ) := by tick_read_def freeThreadStack
@[semwalk]
theorem errnoNew_tickRead : TickRead (errnoNew (H := H)) := by tick_read_def errnoNew
@[semwalk]
theorem errnoInit_tickRead (p) : TickRead (errnoInit (H := H) p) := by tick_read_def errnoInit
@[semwalk]
theorem errnoEnd_tickRead : TickRead (errnoEnd (H := H)) := by tick_read_def errnoEnd
@[semwalk]
theorem mutexTag_tickRead (q) :
    TickRead (mutexTag (H := H) q) := by tick_read_def mutexTag
@[semwalk]
theorem syncAcc_tickRead (e ρ i) :
    TickRead (syncAcc (H := H) e ρ i) := by tick_read_def syncAcc
@[semwalk]
theorem syncInt_tickRead (w v) :
    TickRead (syncInt (H := H) w v) := by tick_read_def syncInt
@[semwalk]
theorem syncCasRes_tickRead (w x) :
    TickRead (syncCasRes (H := H) w x) := by tick_read_def syncCasRes
@[semwalk]
theorem syncRet_tickRead (m e st v) :
    TickRead (syncRet (H := H) m e st v) := by tick_read_def syncRet
-- The thread library's lemmas (`SyncObjects/{Owner,Run}.lean`, a side library), registered here.
attribute [semwalk] FVM.SyncObjects.ownerWord?_tickRead
  FVM.SyncObjects.Mutex.init_tickRead FVM.SyncObjects.Mutex.destroy_tickRead
  FVM.SyncObjects.Mutex.lockThen_tickRead FVM.SyncObjects.Mutex.lock_tickRead
  FVM.SyncObjects.Mutex.lockByKind_tickRead
  FVM.SyncObjects.Mutex.trylock_tickRead FVM.SyncObjects.Mutex.unlockCheck_tickRead
  FVM.SyncObjects.Mutex.unlock_tickRead FVM.SyncObjects.Cond.init_tickRead
  FVM.SyncObjects.Cond.initRecord_tickRead FVM.SyncObjects.Cond.destroy_tickRead
  FVM.SyncObjects.Cond.signal_tickRead FVM.SyncObjects.Cond.wait_tickRead FVM.SyncObjects.Cond.read_tickRead
  FVM.SyncObjects.Cond.bind_tickRead FVM.SyncObjects.Cond.release_tickRead FVM.SyncObjects.Cond.leave_tickRead
  FVM.SyncObjects.Cond.wake_tickRead FVM.SyncObjects.Cond.waitStatus_tickRead
  FVM.SyncObjects.Mutex.relock_tickRead
  FVM.SyncObjects.Mutex.unlockStatus_tickRead
  FVM.SyncObjects.Guard.check_tickRead FVM.SyncObjects.Guard.claim_tickRead
  FVM.SyncObjects.Guard.release_tickRead FVM.SyncObjects.Guard.abort_tickRead
  FVM.SyncObjects.SyncStep.run_tickRead

/-- **LLVM's accesses for the synchronisation objects read their oracles at the counters**, so the
library's steps over them do (`FVM.SyncObjects.SyncStep.run_tickRead`, and a lemma per call,
registered for the walker above (`@[semwalk]`)). -/
@[semwalk]
theorem syncKindWord_tickRead (q) :
    TickRead (syncKindWord (H := H) q) := by tick_read_def syncKindWord
@[semwalk]
theorem syncMutexKind_tickRead (q) :
    TickRead (syncMutexKind (H := H) q) := by tick_read_def syncMutexKind
@[semwalk]
theorem syncChecksNoOwner_tickRead (q) :
    TickRead (syncChecksNoOwner (H := H) q) := by tick_read_def syncChecksNoOwner

instance syncOps_tickReads (e : EnvFrame) : FVM.SyncObjects.SyncOps.TickReads (syncOps (H := H) e) where
  acc _ := syncAcc_tickRead _ _ _
  int := syncInt_tickRead
  casRes := syncCasRes_tickRead
  tag := mutexTag_tickRead
  mutexKind := syncMutexKind_tickRead
  checksNoOwner := syncChecksNoOwner_tickRead

/-- **The wait queues are read and replaced without an oracle** (`syncQueues`): a read of the
state, a change of its shared heap that keeps the counters, no ghost update, and the plain load
at LLVM's accesses. -/
instance syncQueues_tickReads (e : EnvFrame) (ks : List CondKey) :
    FVM.SyncObjects.QueueOps.TickReads (syncQueues (H := H) e ks) where
  get := by intro s; dsimp only [syncQueues]; tick_read
  set _ := by intro s; dsimp only [syncQueues]; tick_read
  ghost _ := TickRead.pure _
  load _ _ _ _ := by
    dsimp only [syncQueues, FVM.SyncObjects.QueueOps.loadOf]
    exact TickRead.bind ((syncOps_tickReads e).acc _) fun _ => (syncOps_tickReads e).int _ _
@[semwalk]
theorem syncStep_tickRead (m i e st x) :
    TickRead (syncStep (H := H) m i e st x) :=
  FVM.SyncObjects.SyncStep.run_tickRead (fun _ => syncRet_tickRead _ _ _ _) x
@[semwalk]
theorem syncPending_tickRead (m f e args) :
    TickRead (syncPending (H := H) m f e args) := by tick_read_def syncPending
@[semwalk]
theorem syncNoAttr_tickRead (what attr) :
    TickRead (syncNoAttr (H := H) what attr) := by tick_read_def syncNoAttr
@[semwalk]
theorem syncObj_tickRead (what v) :
    TickRead (syncObj (H := H) what v) := by tick_read_def syncObj
@[semwalk]
theorem syncZero_tickRead (k q) :
    TickRead (syncZero (H := H) k q) := by tick_read_def syncZero
@[semwalk]
theorem syncKindWhy_tickRead (name n k q) :
    TickRead (syncKindWhy (H := H) name n k q) := by tick_read_def syncKindWhy
@[semwalk]
theorem syncKindLate_tickRead (k n kind seen) :
    TickRead (syncKindLate (H := H) k n kind seen) := by tick_read_def syncKindLate
@[semwalk]
theorem syncNote_tickRead (name n k q) :
    TickRead (syncNote (H := H) name n k q) := by tick_read_def syncNote
/-- A call's note in the registry of initialised objects reads no oracle (`syncNote`). -/
@[semwalk]
theorem syncOps_note_tickRead (e name n k q) :
    TickRead ((syncOps (H := H) e).note name n k q) := syncNote_tickRead name n k q
@[semwalk]
theorem syncLate_tickRead {α : Type} (m f e args attr) {x : MG H α} (hx : TickRead x) :
    TickRead (syncLate m f e args attr x) := by tick_read_def syncLate
@[semwalk]
theorem syncNoted_tickRead {α : Type} (e f n k q) {x : MG H α} (hx : TickRead x) :
    TickRead (syncNoted e f n k q x) :=
  FVM.SyncObjects.noted_tickRead (syncOps_note_tickRead e _ n k q) hx
@[semwalk]
theorem syncCall_tickRead (m i f args e st) :
    TickRead (syncCall (H := H) m i f args e st) := by tick_read_def syncCall
@[semwalk]
theorem createFailChecks_tickRead (e dc args attrNull) :
    TickRead (createFailChecks (H := H) e dc args attrNull) := by tick_read_def createFailChecks
@[semwalk]
theorem createChecks_tickRead (m e dc args attrNull start) :
    TickRead (createChecks (H := H) m e dc args attrNull start) := by tick_read_def createChecks
@[semwalk]
theorem joinNote_tickRead (t u) : TickRead (joinNote (H := H) t u) := by tick_read_def joinNote
@[semwalk]
theorem joinDone_tickRead (t) : TickRead (joinDone (H := H) t) := by tick_read_def joinDone
@[semwalk]
theorem joinChecks_tickRead (t u e args) :
    TickRead (joinChecks (H := H) t u e args) := by tick_read_def joinChecks
@[semwalk]
theorem failedStore_tickRead (e dc p) :
    TickRead (failedStore (H := H) e dc p) := by tick_read_def failedStore
@[semwalk]
theorem joinedChecks_tickRead (e dc p) :
    TickRead (joinedChecks (H := H) e dc p) := by tick_read_def joinedChecks
@[semwalk]
theorem singleFirst?_tickRead (m) : TickRead (singleFirst? (H := H) m) := by
  tick_read_def singleFirst?
@[semwalk]
theorem singleClear_tickRead (e dc p) :
    TickRead (singleClear (H := H) e dc p) := by tick_read_def singleClear
@[semwalk]
theorem threadCall_tickRead (m t f dc e st) :
    TickRead (threadCall (H := H) m t f dc e st) := by tick_read_def threadCall
@[semwalk]
theorem answerStep_tickRead (m a e st) :
    TickRead (answerStep (H := H) m a e st) := by tick_read_def answerStep

/-! ### `IR/Concurrency/Thread.lean` -/

@[semwalk]
theorem entrySetup_tickRead (m f args) :
    TickRead (entrySetup (H := H) m f args) := by tick_read_def entrySetup

end

end LLVM2Lean.IR
