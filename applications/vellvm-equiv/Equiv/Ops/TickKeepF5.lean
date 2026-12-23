import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Spec.Block
import Equiv.Corr.FragmentF3

/-!
# Tick-free instructions keep LLVM2Lean's internal counter

`AddrsKeep.lean`'s walk (`keeps`, `semwalk`), with the kept projection `StG.addrs` replaced by the
internal choice counter `tint s = s.ticks.int`: each primitive that does no internal `choose` keeps
it. The primitives that do choose (`chooseInt`, `chooseInts`, `pick`, `decode`) are left out, and so
are the instructions that reach them (`tickFreeL`: floating-point operations, `freeze`, `cmpxchg`,
`atomicrmw`, `alloca` and `call`).

`tint_of_instsB_eq` reads the count off a block-step equation (`CodeOk4A`'s last but one
conjunct), as `AddrsKeep.addrs_of_instsB_eq` does at a jump; here at `unreachable`, which raises
UB without a choice. `InstrF5.CodeSim5A.of4A` uses it for `load`, `store`, `getelementptr` and the
operations that are not floating-point (count 0).
-/

open Std.WP Lean.Order

namespace Equiv.Ops.TickKeepF5

open LLVM2Lean LLVM2Lean.IR FVM
variable {w : Who}

/-- The internal counter of a state. -/
def tint {H : Type} (s : StG H) : Nat := s.ticks.int

section Keeps

variable {α β γ : Type}

/-! ### State, memory and outcomes -/

theorem tkeeps_liftExcept (e : Except Outcome α) : Fixes tint (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem tkeeps_ub (why : String) : Fixes tint (ub why : M α) := Fixes.throw' _
theorem tkeeps_unsupported (w : String) : Fixes tint (unsupported w : M α) := Fixes.throw' _
theorem tkeeps_throwIllFormed (w : String) : Fixes tint (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem tkeeps_getMem : Fixes tint getMem := by unfold getMem; keeps
theorem tkeeps_getAddrs : Fixes tint getAddrs := by unfold getAddrs; keeps
theorem tkeeps_setMem (mm : Mem) : Fixes tint (setMem mm) := by unfold setMem; keeps

attribute [semwalk] tkeeps_liftExcept tkeeps_ub tkeeps_unsupported tkeeps_throwIllFormed
attribute [semwalk] tkeeps_getMem
attribute [semwalk] tkeeps_getAddrs tkeeps_setMem

/-- A memory operation changes the memory only (`setMem`). -/
theorem tkeeps_memRead (f : Mem → Except Outcome α) : Fixes tint (memRead f) := by
  unfold memRead; keeps
theorem tkeeps_memWrite (f : Mem → Except Outcome Mem) : Fixes tint (memWrite f) := by
  unfold memWrite; keeps
theorem tkeeps_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes tint (liftMem f) := by
  unfold liftMem; keeps
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem tkeeps_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes tint (stackWrite f : M Unit) := by
  unfold stackWrite; keeps

attribute [semwalk] tkeeps_memRead tkeeps_memWrite tkeeps_liftMem tkeeps_stackWrite

/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem tkeeps_access {β : Type} (r : CReq β) : Fixes tint (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact tkeeps_memRead _ | exact tkeeps_memWrite _ | exact tkeeps_liftMem _
    | exact Fixes.pure' _
    | (split <;> exact tkeeps_memWrite _)

attribute [semwalk] tkeeps_access

/-! ### Activation limits (`Sem/State.lean`) -/

theorem tkeeps_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes tint (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps
theorem tkeeps_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes tint (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keeps
theorem tkeeps_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes tint (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> keeps
attribute [semwalk] tkeeps_checkEffect tkeeps_checkFree tkeeps_fnNofreeAfter
theorem tkeeps_checkRead (p : PPtr) (n : Nat) : Fixes tint (checkRead p n) := by
  unfold checkRead; keeps
theorem tkeeps_poisonInits (z : Option InitPz) : Fixes tint (poisonInits z) := by
  unfold poisonInits; split
  · keeps
  · split <;> keeps
theorem tkeeps_checkWrite (p : PPtr) (n : Nat) : Fixes tint (checkWrite p n) := by
  unfold checkWrite; keeps
attribute [semwalk] tkeeps_checkRead tkeeps_poisonInits tkeeps_checkWrite
theorem tkeeps_checkRmw (p : PPtr) (n : Nat) : Fixes tint (checkRmw p n) := by
  unfold checkRmw; keeps
attribute [semwalk] tkeeps_checkRmw
theorem tkeeps_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes tint (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; keeps
attribute [semwalk] tkeeps_checkAtomicRmw
theorem tkeeps_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes tint (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; keeps
attribute [semwalk] tkeeps_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem tkeeps_asInt (w : Nat) (v : Val) : Fixes tint (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
attribute [semwalk] tkeeps_asInt
theorem tkeeps_asIntLanes (w : Nat) (v : Val) :
    Fixes tint (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keeps
theorem tkeeps_asPtr (v : Val) : Fixes tint (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
theorem tkeeps_asVec (v : Val) : Fixes tint (v.asVec : M (List Val)) := by
  unfold Val.asVec; keeps
theorem tkeeps_asAgg (v : Val) : Fixes tint (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keeps
theorem tkeeps_asBytes (v : Val) : Fixes tint (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keeps
theorem tkeeps_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes tint (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keeps

attribute [semwalk] tkeeps_asIntLanes tkeeps_asPtr tkeeps_asVec tkeeps_asAgg tkeeps_asBytes
  tkeeps_getDefined

theorem tkeeps_asCond (w : Nat) (why : String) (v : Val) :
    Fixes tint (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keeps
theorem tkeeps_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes tint (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keeps
theorem tkeeps_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes tint (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keeps

attribute [semwalk] tkeeps_asCond tkeeps_ibinRun tkeeps_runLanes

theorem tkeeps_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes tint (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keeps
theorem tkeeps_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes tint (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keeps
theorem tkeeps_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes tint (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keeps
theorem tkeeps_select1 (t : Ty) (c a b : Val) : Fixes tint (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keeps
attribute [semwalk] tkeeps_select1
theorem tkeeps_select (t : Ty) (c a b : Val) : Fixes tint (Val.select t c a b : M Val) := by
  unfold Val.select; keeps
theorem tkeeps_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes tint (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keeps
theorem tkeeps_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes tint (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keeps
theorem tkeeps_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes tint (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keeps
theorem tkeeps_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes tint (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keeps
  | v, i :: is => by unfold Val.extractValue; keeps; exact tkeeps_extractValue _ is
theorem tkeeps_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes tint (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keeps
  | v, e, i :: is => by unfold Val.insertValue; keeps; exact tkeeps_insertValue _ e is

attribute [semwalk] tkeeps_binOp tkeeps_icmp tkeeps_cast tkeeps_select tkeeps_extractElement
attribute [semwalk] tkeeps_insertElement tkeeps_shuffle tkeeps_extractValue tkeeps_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem tkeeps_bitLanes (w : Nat) (v : Val) : Fixes tint (v.bitLanes w) := by
  unfold Val.bitLanes; keeps
attribute [semwalk] tkeeps_bitLanes
theorem tkeeps_byteResolveR (b : Byte) : Fixes tint (b.resolveR) := by
  unfold Byte.resolveR; keeps
attribute [semwalk] tkeeps_byteResolveR
theorem tkeeps_bytesResolveR (bs : List Byte) : Fixes tint (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keeps
attribute [semwalk] tkeeps_bytesResolveR
theorem tkeeps_bytesCastR (t : Ty) (bs : List Byte) : Fixes tint (Bytes.castR t bs) := by
  unfold Bytes.castR; keeps
attribute [semwalk] tkeeps_bytesCastR
theorem tkeeps_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes tint (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keeps
attribute [semwalk] tkeeps_bitcastLanesVal
theorem tkeeps_bitcastVal (src dst : Ty) (v : Val) : Fixes tint (bitcastVal src dst v) := by
  unfold bitcastVal; keeps
attribute [semwalk] tkeeps_bitcastVal
theorem tkeeps_fixedR (p : PPtr) : Fixes tint (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [semwalk] tkeeps_fixedR
theorem tkeeps_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes tint (checkR p n a acc) := by
  unfold checkR; keeps
attribute [semwalk] tkeeps_checkR
theorem tkeeps_exposeR (q : Ptr) : Fixes tint (exposeR q : M Unit) := by
  rw [exposeR_mem]; keeps
attribute [semwalk] tkeeps_exposeR
theorem tkeeps_addrR (p : PPtr) : Fixes tint (p.addrR) := by
  unfold PPtr.addrR; keeps
attribute [semwalk] tkeeps_addrR
theorem tkeeps_castR (d : AddrSpace) (p : PPtr) : Fixes tint (p.castR d) := by
  unfold PPtr.castR; keeps
attribute [semwalk] tkeeps_castR
theorem tkeeps_toIntR (b : Nat) (p : PPtr) : Fixes tint (p.toIntR b) := by
  unfold PPtr.toIntR; keeps
attribute [semwalk] tkeeps_toIntR
theorem tkeeps_stampR (p : PPtr) : Fixes tint (p.stampR) := by
  unfold PPtr.stampR; keeps
attribute [semwalk] tkeeps_stampR
theorem tkeeps_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes tint (castVal op fl src dst v) := by
  unfold castVal; keeps
theorem tkeeps_asIdx (v : Val) : Fixes tint v.asIdx := by unfold Val.asIdx; keeps
theorem tkeeps_addrOf (w : String) (p : Option Ptr) : Fixes tint (addrOf w p) := by
  unfold addrOf; keeps

attribute [semwalk] tkeeps_castVal tkeeps_asIdx tkeeps_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem tkeeps_gepWalk (t : Ty) (is : List Int) : Fixes tint (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keeps <;> exact ih _
attribute [semwalk] tkeeps_gepWalk
theorem tkeeps_gepTerms (t : Ty) (is : List Int) : Fixes tint (gepTerms t is) := by
  unfold gepTerms; keeps
theorem tkeeps_blockSize (b : BlockId) : Fixes tint (blockSize? b) := by
  unfold blockSize?; keeps
theorem tkeeps_blockAddr (b : BlockId) : Fixes tint (blockAddr? b) := by
  unfold blockAddr?; keeps
attribute [semwalk] tkeeps_gepTerms tkeeps_blockSize tkeeps_blockAddr
theorem tkeeps_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes tint (gep fl t base idxs as) := by
  unfold gep; keeps
attribute [semwalk] tkeeps_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem tkeeps_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes tint (provRes ρ sl v) := by
  unfold provRes; keeps
attribute [semwalk] tkeeps_provRes

mutual
theorem tkeeps_constEval : ∀ c : Const, Fixes tint c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; keeps
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; keeps
  | .vec _ cs => by rw [Const.eval]; keeps; exact tkeeps_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; keeps; exact tkeeps_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; keeps; exact tkeeps_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (tkeeps_constEval a) fun _ =>
      Fixes.bind (tkeeps_constEval b) fun _ => tkeeps_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (tkeeps_constEval c) fun _ =>
      Fixes.bind (tkeeps_castVal _ _ _ _ _) fun _ => tkeeps_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; keeps
    all_goals first | exact tkeeps_constEval base | exact tkeeps_constEvalList idxs
theorem tkeeps_constEvalList : ∀ cs : List Const, Fixes tint (Const.evalList cs)
  | [] => by rw [Const.evalList]; keeps
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (tkeeps_constEval c) fun _ =>
      Fixes.bind (tkeeps_constEvalList cs) fun _ => Fixes.pure' _
end

theorem tkeeps_opdEval (ρ : Env) (a : Opd) : Fixes tint (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keeps
  | const c => exact tkeeps_constEval c
theorem tkeeps_opdEvalList (ρ : Env) (as : List Opd) : Fixes tint (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => tkeeps_opdEval ρ _)

attribute [semwalk] tkeeps_opdEval tkeeps_opdEvalList

theorem tkeeps_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes tint (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [semwalk] tkeeps_resolveR
theorem tkeeps_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes tint (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
attribute [semwalk] tkeeps_resolveP

/-! ### Instructions -/

theorem tkeeps_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes tint (ptrIcmp p s a b) := by
  unfold ptrIcmp; keeps
attribute [semwalk] tkeeps_ptrIcmp
theorem tkeeps_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes tint (icmpVal p s t a b) := by
  unfold icmpVal; keeps
theorem tkeeps_applyLeaf (md : ValMd) (v : Val) : Fixes tint (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [semwalk] tkeeps_applyLeaf
theorem tkeeps_mdApply (md : ValMd) (v : Val) : Fixes tint (md.apply v) := by
  unfold ValMd.apply; keeps

attribute [semwalk] tkeeps_icmpVal tkeeps_mdApply
theorem tkeeps_mdApplyPoison (md : ValMd) (v : Val) : Fixes tint (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
attribute [semwalk] tkeeps_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem tkeeps_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes tint (fcmpVal p fl f a b) := by unfold fcmpVal; keeps
attribute [semwalk] tkeeps_fcmpVal

theorem tkeeps_bitextractVal (t : Ty) (src off : Val) :
    Fixes tint (bitextractVal t src off) := by
  unfold bitextractVal; keeps
theorem tkeeps_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes tint (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keeps
attribute [semwalk] tkeeps_bitextractVal tkeeps_bitinsertVal

theorem tkeeps_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes tint (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keeps
attribute [semwalk] tkeeps_volatilePre

theorem tkeeps_syncCheck (a : Atomic) : Fixes tint (syncCheck a) := by
  unfold syncCheck; keeps
attribute [semwalk] tkeeps_syncCheck
theorem tkeeps_nosyncLate (m : Module) (i : Inst) : Fixes tint (nosyncLate m i) := by
  unfold nosyncLate; keeps
attribute [semwalk] tkeeps_nosyncLate
theorem tkeeps_checkInstEffect (ρ : Env) (i : Inst) : Fixes tint (checkInstEffect ρ i) := by
  unfold checkInstEffect; keeps
attribute [semwalk] tkeeps_checkInstEffect

/-- **The instructions whose step reads no internal choice**: every one but the floating-point
operations (`pick`), `freeze` (`chooseInts`), `cmpxchg` (a weak one's `chooseInt`), `atomicrmw`
(`fadd`/`fsub`'s `chooseInt`), `alloca` (`allocaStep`'s `chooseInt`) and `call`. -/
def tickFreeL : Inst → Bool
  | .fbin .. | .fneg .. | .fcast .. | .freeze .. | .cmpxchg .. | .atomicrmw .. | .alloca ..
  | .call _ => false
  | _ => true

theorem tkeeps_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) (hi : tickFreeL i = true) : Fixes tint (i.exec ρ ur fp sl tgt) := by
  cases i <;> simp only [tickFreeL, Bool.false_eq_true] at hi <;> unfold Inst.exec <;> keeps

end Keeps

/-! ## A block step at a tick-free instruction keeps the internal counter -/

section Block

/-- The `unreachable` terminator keeps the counter. -/
theorem tkeeps_unreachable [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (f : FnId) (fn : Func) (ρ : Env) :
    Fixes tint (blockStep (termB cfg m call f fn ρ .unreachable)) := by
  simp only [termB, blockStep_lift]
  exact Fixes.bind (Fixes.throw' _) fun _ => Fixes.pure' _

/-- **A tick-free instruction step keeps the counter**, given its continuation does. -/
theorem tkeeps_stepI [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hi : tickFreeL i = true) (hk : ∀ v, Fixes tint (blockStep (k v))) :
    Fixes tint (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases i <;> simp only [tickFreeL, Bool.false_eq_true] at hi <;>
  · simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, blockStep_lift_bind]
    repeat' (first
      | exact hk _
      | exact Fixes.bind (tkeeps_instExec _ _ _ _ _ _ (by rfl)) fun _ => hk _
      | refine Fixes.bind (tkeeps_instExec _ _ _ _ _ _ (by rfl)) fun _ => ?_
      | refine Fixes.bind (tkeeps_checkInstEffect _ _) fun _ => ?_
      | refine Fixes.bind (tkeeps_poisonInits _) fun _ => ?_
      | refine Fixes.bind (tkeeps_nosyncLate _ _) fun _ => ?_
      | split)

/-- **A tick-free step keeps LLVM2Lean's internal counter**, read off a block-step equation at
the `unreachable` terminator (as `AddrsKeep.addrs_of_instsB_eq` for the address table). -/
theorem tint_of_instsB_eq [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hi : tickFreeL iL = true)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  have e := h (fun _ => ub "") .unreachable []
  have hK : Fixes tint
      (blockStep (instsB cfg m (fun _ => ub "") f fn lb .unreachable ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    exact tkeeps_stepI _ _ _ _ _ _ _ _ _ hi fun _ => tkeeps_unreachable _ _ _ _ _ _
  have hr : (blockStep (instsB cfg m (fun _ => ub "") f fn lb .unreachable ρ' [])).run o s' =
      .ret [] (.error (.ub "unreachable"), s') := by
    simp only [instsB, termB, blockStep_lift]; rfl
  rw [← e] at hr
  exact hK.run hr

end Block

end Equiv.Ops.TickKeepF5
