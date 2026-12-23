import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Progress.NoOverflow

/-!
# FVM's rule 2 on the LLVM frames, and no `stackOverflow` without a budget: one walk

(docs: what LLVM2Lean takes from FVM, "Each frame step terminates")

`sem_total : (sem cfg m).PrimsNoDivAll` — at every oracle and from every state, `init`, `fstep` (`fnStep`
on a defined function's frame, `envStep` on an environment frame) and `resume` (`fnResume`,
`EnvFrame.resume` after a callback) end with a result or an outcome, never in divergence
(`SemM.NoDiv`). An environment that spins or calls back does so across machine steps (the frame
continues, or returns a call), so each of its steps still terminates. This is the premise of every
adequacy and classification theorem at fixed oracles (`SemM.machineStep_at`,
`FVM/Core/Effects/Adequacy.lean`, reads the machine at an oracle as a `SemT` machine, whose theorems
are in `FVM/Core/Trace/Adequacy.lean`): with it, the machine at fixed
oracles *is* the run of its step sequence `SemM.machineStep (sem cfg m) o` (`llvm_runM_run_eq`), every
call halts, violates frame-blind `mustprogress` or has an infinite trace (`llvm_callBig_classify`),
and the frame-blind violation is a `wp` (`llvm_callBig_noMP_iff_wp`).

`noSO_mstep`: with `cfg.budget = none`, no machine step of `sem cfg m` raises `stackOverflow`, at
any oracle and from any state; hence no run ends in it (`not_haltsOverflow`,
`Progress/Budget.lean`).

**Why they hold.** The primitives are call-free (a call is *returned*, `StepRes.inr (.inr _)`) and
their loops are bounded: they are plain Lean definitions over `M`, built from `pure`, `bind`,
`throw`, the state, the oracle (`choose`), `emit`, `List.mapM`, `for … in` over lists and
structural recursion (`Const.eval`, `gepWalk`, `chooseInts`, `Val.extractValue`,
`Val.insertValue`, the C++ runtime's clause search `Eh.firstCatch`). The bounded loops are
`for … in` over lists: argument attributes, `initializes` ranges (`bindRoots`, `finalizeInit`,
`poisonInitializes`) and the active call stack (`enterActive`'s `norecurse` check). None uses
`iter`, `partial_fixpoint` or `stuck`, which can produce `T.div`. The outcome `stackOverflow` is
raised by a stack charge only (`Stack.charge`, directly or as `Mem.charge`), and without a budget
it never fails.

**One lemma per definition proves both** (`NoDivSO P x o`, `Progress/NoOverflow.lean`): bottom-up,
each by unfolding the definition and walking it with `nodivso` (the walker `semwalk` of
`FVM/Core/Effects/Walk.lean`), then registered with `@[semwalk]` (or `attribute [semwalk]`) for the
definitions above it; the recursive definitions by induction. The definitions that charge the
budget or reach a charge (`chargeCopies`, `evalCallArgs`, `beginCall`, `allocaStep`, `initFn`,
`init`, `fnStep`) are proved at `P := cfg.budget = none`; every
other one at any `P`. The two headline theorems are projections: `sem_total` of the first
component, `noSO_mstep` of the second. Registration reads a lemma's statement only, so the proofs
of the module elaborate in parallel.

`FrameSem.primsNoDivAll_of_triples` (a total-correctness `vcgen` triple per primitive) would also prove
rule 2; the walk needs no `@[spec]` lemma per helper and no loop invariant for `forIn`/`mapM`.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

section NoDivSO

variable {α β : Type} {P : Prop} {o : Orc}

/-! ## State and memory -/

theorem noDivSO_ub (why : String) : NoDivSO P (ub why : M α) o := noDivSO_throw nofun
theorem noDivSO_unsupported (w : String) : NoDivSO P (unsupported w : M α) o := noDivSO_throw nofun
theorem noDivSO_throwIllFormed (w : String) : NoDivSO P (throwIllFormed w : M α) o :=
  noDivSO_throwThe nofun
theorem noDivSO_getMem : NoDivSO P getMem o := by unfold getMem; nodivso
theorem noDivSO_getAddrs : NoDivSO P getAddrs o := by unfold getAddrs; nodivso
theorem noDivSO_setMem (mm : Mem) : NoDivSO P (setMem mm) o := by unfold setMem; nodivso

attribute [semwalk] noDivSO_ub noDivSO_unsupported noDivSO_throwIllFormed noDivSO_getMem
  noDivSO_getAddrs noDivSO_setMem

/-- An OS request at `Mem` is the plain one (`osReqPlain`): a read or a replacement of the OS
state. -/
theorem noDivSO_osReq {β : Type} (r : OSReq β) : NoDivSO P (LHeap.osReq (H := Mem) w r) o := by
  show NoDivSO P (osReqPlain r : M β) o
  cases r <;> (simp only [osReqPlain]; nodivso)

attribute [semwalk] noDivSO_osReq

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`. -/
theorem noDivSO_onMain [Who] {x : M α} (hx : NoDivSO P x o) : NoDivSO P (Sys.onMain x) o := by
  unfold Sys.onMain; split
  · exact hx
  · exact noDivSO_unsupported _

attribute [semwalk] noDivSO_onMain

/-- The memory wrappers lift an `Except Outcome` computation: they terminate whatever it computes,
and raise no `stackOverflow` if it raises none. The walk leaves that `ExNoSO` goal, under `P`, for
the memory operation's lemma below. -/
theorem noDivSO_memRead {f : Mem → Except Outcome α} (hf : P → ∀ mm, ExNoSO (f mm)) :
    NoDivSO P (memRead f) o := by
  unfold memRead
  exact noDivSO_bind noDivSO_getMem fun mm => noDivSO_liftExcept fun hP => hf hP mm
theorem noDivSO_memWrite {f : Mem → Except Outcome Mem} (hf : P → ∀ mm, ExNoSO (f mm)) :
    NoDivSO P (memWrite f) o := by
  unfold memWrite
  exact noDivSO_bind noDivSO_getMem fun mm =>
    noDivSO_bind (noDivSO_liftExcept fun hP => hf hP mm) fun _ => noDivSO_setMem _
theorem noDivSO_liftMem {f : Mem → Except Outcome (α × Mem)} (hf : P → ∀ mm, ExNoSO (f mm)) :
    NoDivSO P (liftMem f) o := by
  unfold liftMem
  refine noDivSO_bind noDivSO_getMem fun mm =>
    noDivSO_bind (noDivSO_liftExcept fun hP => hf hP mm) fun p => ?_
  obtain ⟨a, m⟩ := p
  exact noDivSO_bind (noDivSO_setMem _) fun _ => noDivSO_pure _

attribute [semwalk] noDivSO_memRead noDivSO_memWrite noDivSO_liftMem


/-! ## Activation limits (`Sem/State.lean`) -/

theorem noDivSO_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    NoDivSO P (checkEffect p n w d) o := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; nodivso
theorem noDivSO_checkEnvAccess (b : BlockId) (runs : List (Nat × Nat)) (cands : List (List Root))
    (w : Bool) (full : List (List Root)) : NoDivSO P (checkEnvAccess b runs cands w full) o := by
  unfold checkEnvAccess; simp only [checkForeign_mem, HeapReg.foreignAccess_mem, pure_bind]; nodivso
theorem noDivSO_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    NoDivSO P (checkFree b via fam) o := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; nodivso
theorem noDivSO_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    NoDivSO P (fnNofreeAfter why v) o := by
  unfold fnNofreeAfter; nodivso
attribute [semwalk] noDivSO_fnNofreeAfter
theorem noDivSO_callbacksForbidden : NoDivSO P callbacksForbidden o := by
  unfold callbacksForbidden; nodivso
attribute [semwalk] noDivSO_checkEffect noDivSO_checkEnvAccess noDivSO_checkFree
  noDivSO_callbacksForbidden
theorem noDivSO_checkRead (p : PPtr) (n : Nat) : NoDivSO P (checkRead p n) o := by
  unfold checkRead; nodivso
theorem noDivSO_poisonInits (z : Option InitPz) : NoDivSO P (poisonInits z) o := by
  unfold poisonInits; nodivso
theorem noDivSO_checkWrite (p : PPtr) (n : Nat) : NoDivSO P (checkWrite p n) o := by
  unfold checkWrite; nodivso
attribute [semwalk] noDivSO_checkRead noDivSO_poisonInits noDivSO_checkWrite
theorem noDivSO_checkRmw (p : PPtr) (n : Nat) : NoDivSO P (checkRmw p n) o := by
  unfold checkRmw; nodivso
attribute [semwalk] noDivSO_checkRmw
theorem noDivSO_checkAtomicRmw (p : PPtr) (n : Nat) : NoDivSO P (checkAtomicRmw p n) o := by
  unfold checkAtomicRmw; nodivso
attribute [semwalk] noDivSO_checkAtomicRmw
theorem noDivSO_checkAtomicWrite (p : PPtr) (n : Nat) : NoDivSO P (checkAtomicWrite p n) o := by
  unfold checkAtomicWrite; nodivso
attribute [semwalk] noDivSO_checkAtomicWrite

/-! ## Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem noDivSO_asInt (w : Nat) (v : Val) : NoDivSO P (v.asInt w : M (PVal w)) o := by
  unfold Val.asInt; nodivso
attribute [semwalk] noDivSO_asInt
theorem noDivSO_asIntLanes (w : Nat) (v : Val) :
    NoDivSO P (v.asIntLanes w : M (List (PVal w))) o := by
  unfold Val.asIntLanes; nodivso
theorem noDivSO_asPtr (v : Val) : NoDivSO P (v.asPtr : M PPtr) o := by unfold Val.asPtr; nodivso
theorem noDivSO_asVec (v : Val) : NoDivSO P (v.asVec : M (List Val)) o := by
  unfold Val.asVec; nodivso
theorem noDivSO_asAgg (v : Val) : NoDivSO P (v.asAgg : M (List Val)) o := by
  unfold Val.asAgg; nodivso
theorem noDivSO_asBytes (v : Val) : NoDivSO P (v.asBytes : M (List Byte)) o := by
  unfold Val.asBytes; nodivso
theorem noDivSO_getDefined {w : Nat} (why : String) (x : PVal w) :
    NoDivSO P (PVal.getDefined why x : M (BitVec w)) o := by
  unfold PVal.getDefined; nodivso

attribute [semwalk] noDivSO_asIntLanes noDivSO_asPtr noDivSO_asVec noDivSO_asAgg noDivSO_asBytes
  noDivSO_getDefined

theorem noDivSO_asCond (w : Nat) (why : String) (v : Val) :
    NoDivSO P (v.asCond w why : M (BitVec w)) o := by
  unfold Val.asCond; nodivso
theorem noDivSO_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    NoDivSO P (op.run fl a b : M (PVal w)) o := by
  unfold IBinOp.run; nodivso
theorem noDivSO_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    NoDivSO P (op.runLanes fl a b : M (List (PVal w))) o := by
  unfold IBinOp.runLanes; nodivso

attribute [semwalk] noDivSO_asCond noDivSO_ibinRun noDivSO_runLanes

theorem noDivSO_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    NoDivSO P (Val.binOp op fl w a b : M Val) o := by
  unfold Val.binOp; nodivso
theorem noDivSO_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    NoDivSO P (Val.icmp p s w a b : M Val) o := by
  unfold Val.icmp; nodivso
theorem noDivSO_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    NoDivSO P (Val.cast op fl w v a : M Val) o := by
  unfold Val.cast; nodivso
theorem noDivSO_select1 (t : Ty) (c a b : Val) : NoDivSO P (Val.select1 t c a b : M Val) o := by
  unfold Val.select1; nodivso
attribute [semwalk] noDivSO_select1
theorem noDivSO_select (t : Ty) (c a b : Val) : NoDivSO P (Val.select t c a b : M Val) o := by
  unfold Val.select; nodivso
theorem noDivSO_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    NoDivSO P (Val.extractElement vt w v i : M Val) o := by
  unfold Val.extractElement; nodivso
theorem noDivSO_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    NoDivSO P (Val.insertElement vt w v e i : M Val) o := by
  unfold Val.insertElement; nodivso
theorem noDivSO_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    NoDivSO P (Val.shuffle t a b mask : M Val) o := by
  unfold Val.shuffle; nodivso
theorem noDivSO_extractValue : ∀ (v : Val) (is : List Nat),
    NoDivSO P (Val.extractValue v is : M Val) o
  | v, [] => by unfold Val.extractValue; nodivso
  | v, i :: is => by unfold Val.extractValue; nodivso; exact noDivSO_extractValue _ is
theorem noDivSO_insertValue : ∀ (v e : Val) (is : List Nat),
    NoDivSO P (Val.insertValue v e is : M Val) o
  | v, e, [] => by unfold Val.insertValue; nodivso
  | v, e, i :: is => by unfold Val.insertValue; nodivso; exact noDivSO_insertValue _ e is

attribute [semwalk] noDivSO_binOp noDivSO_icmp noDivSO_cast noDivSO_select noDivSO_extractElement
  noDivSO_insertElement noDivSO_shuffle noDivSO_extractValue noDivSO_insertValue

/-! ## Conversions, `getelementptr`, constants and operands -/

theorem noDivSO_bitLanes (w : Nat) (v : Val) : NoDivSO P (v.bitLanes w) o := by
  unfold Val.bitLanes; nodivso
attribute [semwalk] noDivSO_bitLanes
theorem noDivSO_byteResolveR (b : Byte) : NoDivSO P (b.resolveR) o := by
  unfold Byte.resolveR; nodivso
attribute [semwalk] noDivSO_byteResolveR
theorem noDivSO_bytesResolveR (bs : List Byte) : NoDivSO P (Bytes.resolveR bs) o := by
  unfold Bytes.resolveR; nodivso
attribute [semwalk] noDivSO_bytesResolveR
theorem noDivSO_bytesCastR (t : Ty) (bs : List Byte) : NoDivSO P (Bytes.castR t bs) o := by
  unfold Bytes.castR; nodivso
attribute [semwalk] noDivSO_bytesCastR
theorem noDivSO_bitcastLanesVal (src dst : Ty) (v : Val) :
    NoDivSO P (bitcastLanesVal src dst v) o := by
  unfold bitcastLanesVal; nodivso
attribute [semwalk] noDivSO_bitcastLanesVal
theorem noDivSO_bitcastVal (src dst : Ty) (v : Val) : NoDivSO P (bitcastVal src dst v) o := by
  unfold bitcastVal; nodivso
attribute [semwalk] noDivSO_bitcastVal
theorem noDivSO_fixedR (p : PPtr) : NoDivSO P (p.fixedR) o := by
  unfold PPtr.fixedR; nodivso
attribute [semwalk] noDivSO_fixedR
theorem noDivSO_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    NoDivSO P (checkR p n a acc) o := by
  unfold checkR; nodivso
attribute [semwalk] noDivSO_checkR
theorem noDivSO_exposeR (q : Ptr) : NoDivSO P (exposeR q) o := by
  unfold exposeR; nodivso
attribute [semwalk] noDivSO_exposeR
theorem noDivSO_castR (d : AddrSpace) (p : PPtr) : NoDivSO P (p.castR d) o := by
  unfold PPtr.castR; nodivso
attribute [semwalk] noDivSO_castR
theorem noDivSO_addrR (p : PPtr) : NoDivSO P (p.addrR) o := by
  unfold PPtr.addrR; nodivso
attribute [semwalk] noDivSO_addrR
theorem noDivSO_toIntR (b : Nat) (p : PPtr) : NoDivSO P (p.toIntR b) o := by
  unfold PPtr.toIntR; nodivso
attribute [semwalk] noDivSO_toIntR
theorem noDivSO_stampR (p : PPtr) : NoDivSO P p.stampR o := by
  unfold PPtr.stampR; nodivso
attribute [semwalk] noDivSO_stampR
theorem noDivSO_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    NoDivSO P (castVal op fl src dst v) o := by
  unfold castVal; nodivso
theorem noDivSO_asIdx (v : Val) : NoDivSO P v.asIdx o := by unfold Val.asIdx; nodivso
theorem noDivSO_addrOf (w : String) (p : Option Ptr) : NoDivSO P (addrOf w p) o := by
  unfold addrOf; nodivso

attribute [semwalk] noDivSO_castVal noDivSO_asIdx noDivSO_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem noDivSO_gepWalk (t : Ty) (is : List Int) : NoDivSO P (gepWalk t is) o := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> nodivso
  | cons i is ih => cases t <;> simp only [gepWalk] <;> nodivso <;> exact ih _
attribute [semwalk] noDivSO_gepWalk
theorem noDivSO_gepTerms (t : Ty) (is : List Int) : NoDivSO P (gepTerms t is) o := by
  unfold gepTerms; nodivso
theorem noDivSO_blockSize (b : BlockId) : NoDivSO P (blockSize? b) o := by
  unfold blockSize?; nodivso
theorem noDivSO_blockAddr (b : BlockId) : NoDivSO P (blockAddr? b) o := by
  unfold blockAddr?; nodivso
attribute [semwalk] noDivSO_gepTerms noDivSO_blockSize noDivSO_blockAddr
theorem noDivSO_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : NoDivSO P (gep fl t base idxs as) o := by
  unfold gep; nodivso
attribute [semwalk] noDivSO_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem noDivSO_provRes (ρ : Env) (sl : I2PSlice) (v : Val) : NoDivSO P (provRes ρ sl v) o := by
  unfold provRes; nodivso
attribute [semwalk] noDivSO_provRes

mutual
theorem noDivSO_constEval : ∀ c : Const, NoDivSO P c.eval o
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; nodivso
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; nodivso
  | .vec _ cs => by rw [Const.eval]; nodivso; exact noDivSO_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; nodivso; exact noDivSO_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; nodivso; exact noDivSO_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact noDivSO_bind (noDivSO_constEval a) fun _ =>
      noDivSO_bind (noDivSO_constEval b) fun _ => noDivSO_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact noDivSO_bind (noDivSO_constEval c) fun _ =>
      noDivSO_bind (noDivSO_castVal _ _ _ _ _) fun _ => noDivSO_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; nodivso
    all_goals first | exact noDivSO_constEval base | exact noDivSO_constEvalList idxs
theorem noDivSO_constEvalList : ∀ cs : List Const, NoDivSO P (Const.evalList cs) o
  | [] => by rw [Const.evalList]; nodivso
  | c :: cs => by
    rw [Const.evalList]
    exact noDivSO_bind (noDivSO_constEval c) fun _ =>
      noDivSO_bind (noDivSO_constEvalList cs) fun _ => noDivSO_pure _
end

theorem noDivSO_opdEval (ρ : Env) (a : Opd) : NoDivSO P (a.eval ρ) o := by
  cases a with
  | loc l => simp only [Opd.eval]; nodivso
  | const c => exact noDivSO_constEval c
theorem noDivSO_opdEvalList (ρ : Env) (as : List Opd) : NoDivSO P (Opd.evalList ρ as) o :=
  noDivSO_mapM (fun _ => noDivSO_opdEval ρ _) as

attribute [semwalk] noDivSO_opdEval noDivSO_opdEvalList

theorem noDivSO_resolveR (p : PPtr) (n al : Nat) (c : Bool) : NoDivSO P (p.resolveR n al c) o := by
  unfold PPtr.resolveR; nodivso
attribute [semwalk] noDivSO_resolveR
theorem noDivSO_resolveP (p : PPtr) (n : Nat) (c : Bool) : NoDivSO P (p.resolveP n c) o := by
  unfold PPtr.resolveP; nodivso
attribute [semwalk] noDivSO_resolveP

/-! ## Instructions -/

theorem noDivSO_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    NoDivSO P (ptrIcmp p s a b) o := by
  unfold ptrIcmp; nodivso
attribute [semwalk] noDivSO_ptrIcmp
theorem noDivSO_cmpxchgCapture (t : Ty) (c r : Val) : NoDivSO P (cmpxchgCapture t c r) o := by
  unfold cmpxchgCapture; nodivso
attribute [semwalk] noDivSO_cmpxchgCapture
theorem noDivSO_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    NoDivSO P (icmpVal p s t a b) o := by
  unfold icmpVal; nodivso
/-- One internal choice per leaf: recursion on the count. -/
theorem noDivSO_chooseInts : ∀ n, NoDivSO P (chooseInts n) o
  | 0 => by rw [chooseInts]; nodivso
  | n + 1 => by
    rw [chooseInts]
    exact noDivSO_bind (noDivSO_choose _) fun _ =>
      noDivSO_bind (noDivSO_chooseInts n) fun _ => noDivSO_pure _
attribute [semwalk] noDivSO_chooseInts
theorem noDivSO_freezeVal (v : Val) : NoDivSO P (freezeVal v) o := by
  unfold freezeVal; nodivso
theorem noDivSO_applyLeaf (md : ValMd) (v : Val) : NoDivSO P (md.applyLeaf v) o := by
  unfold ValMd.applyLeaf; nodivso
attribute [semwalk] noDivSO_applyLeaf
theorem noDivSO_mdApply (md : ValMd) (v : Val) : NoDivSO P (md.apply v) o := by
  unfold ValMd.apply; nodivso

attribute [semwalk] noDivSO_icmpVal noDivSO_freezeVal noDivSO_mdApply
theorem noDivSO_mdApplyPoison (md : ValMd) (v : Val) : NoDivSO P (md.applyPoison v) o := by
  unfold ValMd.applyPoison; nodivso
attribute [semwalk] noDivSO_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem noDivSO_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    NoDivSO P (FVM.decode k dec : M α) o :=
  ⟨fun _ => ⟨_, _, rfl⟩, fun _ _ _ _ _ h => by cases h⟩
attribute [semwalk] noDivSO_decode
theorem noDivSO_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : NoDivSO P (pick fp cs) o := by
  unfold pick; nodivso
attribute [semwalk] noDivSO_pick
theorem noDivSO_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    NoDivSO P (fbinVal fp op fl f a b) o := by unfold fbinVal; nodivso
theorem noDivSO_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    NoDivSO P (fnegVal fp fl f a) o := by unfold fnegVal; nodivso
theorem noDivSO_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    NoDivSO P (fcmpVal p fl f a b) o := by unfold fcmpVal; nodivso
theorem noDivSO_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : NoDivSO P (fcastVal fp op fl nn src dst v) o := by unfold fcastVal; nodivso
theorem noDivSO_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) : NoDivSO P (fmaVal fp t a b c) o := by
  unfold fmaVal; nodivso
theorem noDivSO_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    NoDivSO P (fmuladdVal fp t a b c) o := by
  unfold fmuladdVal FVM.either; nodivso
attribute [semwalk] noDivSO_fbinVal noDivSO_fnegVal noDivSO_fcmpVal noDivSO_fcastVal noDivSO_fmaVal
  noDivSO_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem noDivSO_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : NoDivSO P (fbinCVal fp op fl f cs ρ a b) o := by
  cases cs with
  | nil => exact noDivSO_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    nodivso
attribute [semwalk] noDivSO_fbinCVal

theorem noDivSO_bitextractVal (t : Ty) (src off : Val) : NoDivSO P (bitextractVal t src off) o := by
  unfold bitextractVal; nodivso
theorem noDivSO_bitinsertVal (bt t : Ty) (base v off : Val) :
    NoDivSO P (bitinsertVal bt t base v off) o := by
  unfold bitinsertVal; nodivso
attribute [semwalk] noDivSO_bitextractVal noDivSO_bitinsertVal

theorem noDivSO_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : NoDivSO P (volatilePre okTy what p n a acc) o := by
  unfold volatilePre; nodivso
attribute [semwalk] noDivSO_volatilePre

theorem noDivSO_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    NoDivSO P (i.exec ρ ur fp sl tgt) o := by
  unfold Inst.exec; nodivso
attribute [semwalk] noDivSO_instExec

/-! ## C++ exception runtime (`Sem/Eh.lean`) -/

theorem noDivSO_excBlock (what : String) (v : Val) : NoDivSO P (Eh.excBlock what v) o := by
  unfold Eh.excBlock; nodivso
theorem noDivSO_getField (p : Ptr) (off : Nat) (t : Ty) : NoDivSO P (Eh.getField p off t) o := by
  unfold Eh.getField; nodivso
theorem noDivSO_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    NoDivSO P (Eh.setField p off t v) o := by
  unfold Eh.setField; nodivso
attribute [semwalk] noDivSO_excBlock noDivSO_getField noDivSO_setField
theorem noDivSO_getPtrField (what : String) (p : Ptr) (off : Nat) :
    NoDivSO P (Eh.getPtrField what p off) o := by
  unfold Eh.getPtrField; nodivso
attribute [semwalk] noDivSO_getPtrField
theorem noDivSO_thrownType (what : String) (p : Ptr) : NoDivSO P (Eh.thrownType what p) o := by
  unfold Eh.thrownType; nodivso
theorem noDivSO_caught : NoDivSO P Eh.caught o := by unfold Eh.caught; nodivso
theorem noDivSO_setCaught (e : List Ptr) : NoDivSO P (Eh.setCaught e) o := by
  unfold Eh.setCaught; nodivso
theorem noDivSO_release (p : Ptr) : NoDivSO P (Eh.release p) o := by unfold Eh.release; nodivso
attribute [semwalk] noDivSO_thrownType noDivSO_caught noDivSO_setCaught noDivSO_release
theorem noDivSO_allocate (n : Nat) : NoDivSO P (Eh.allocate n) o := by unfold Eh.allocate; nodivso
theorem noDivSO_free (obj : Val) : NoDivSO P (Eh.free obj) o := by unfold Eh.free; nodivso
theorem noDivSO_throw_ (obj tinfo dtor : Val) : NoDivSO P (Eh.throw_ obj tinfo dtor) o := by
  unfold Eh.throw_; nodivso
theorem noDivSO_getExceptionPtr (exn : Val) : NoDivSO P (Eh.getExceptionPtr exn) o := by
  unfold Eh.getExceptionPtr; nodivso
theorem noDivSO_beginCatch (exn : Val) : NoDivSO P (Eh.beginCatch exn) o := by
  unfold Eh.beginCatch; nodivso
theorem noDivSO_endCatch : NoDivSO P Eh.endCatch o := by unfold Eh.endCatch; nodivso
attribute [semwalk] noDivSO_allocate noDivSO_free noDivSO_throw_ noDivSO_getExceptionPtr
  noDivSO_beginCatch noDivSO_endCatch
theorem noDivSO_typeidFor (tinfo : Val) : NoDivSO P (Eh.typeidFor tinfo) o := by
  unfold Eh.typeidFor; nodivso
theorem noDivSO_catches (m : Module) (h t : GlobalId) : NoDivSO P (Eh.catches m h t) o := by
  unfold Eh.catches; nodivso
attribute [semwalk] noDivSO_typeidFor noDivSO_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem noDivSO_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, NoDivSO P (Eh.firstCatch m t cs) o
  | [] => by rw [Eh.firstCatch]; nodivso
  | .all :: _ => by rw [Eh.firstCatch]; nodivso
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact noDivSO_bind (noDivSO_catches m g t) fun b => by
      cases b
      · exact noDivSO_firstCatch m t cs
      · exact noDivSO_pure _
attribute [semwalk] noDivSO_firstCatch
theorem noDivSO_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    NoDivSO P (Eh.adjustedFor m p c) o := by
  cases c <;> simp only [Eh.adjustedFor] <;> nodivso
attribute [semwalk] noDivSO_adjustedFor
theorem noDivSO_landing? (m : Module) (lp : LandingPad) (e : Val) :
    NoDivSO P (Eh.landing? m lp e) o := by
  unfold Eh.landing?; nodivso
theorem noDivSO_checkResume (e : Val) : NoDivSO P (Eh.checkResume e) o := by
  unfold Eh.checkResume; nodivso
theorem noDivSO_ehAtexit (dtor obj : Val) : NoDivSO P (Eh.atexit dtor obj) o := by
  unfold Eh.atexit; nodivso
attribute [semwalk] noDivSO_checkResume noDivSO_ehAtexit
theorem noDivSO_ehExec (f : Eh.Fn) (args : List Val) : NoDivSO P (Eh.exec f args) o := by
  unfold Eh.exec; nodivso
attribute [semwalk] noDivSO_landing? noDivSO_ehExec

/-! ## Intrinsics -/

theorem noDivSO_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    NoDivSO P (assumeAlignExec aw ow p a off) o := by
  unfold assumeAlignExec; nodivso
attribute [semwalk] noDivSO_assumeAlignExec

theorem noDivSO_intLanes (t : Ty) (v : Val) : NoDivSO P (intLanes t v) o := by
  unfold intLanes; nodivso
theorem noDivSO_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    NoDivSO P (ofLanes w b xs) o := by
  unfold ofLanes; nodivso
attribute [semwalk] noDivSO_intLanes noDivSO_ofLanes
theorem noDivSO_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    NoDivSO P (lanes1 t f a) o := by
  unfold lanes1; nodivso
theorem noDivSO_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    NoDivSO P (lanes2 t f a b) o := by
  unfold lanes2; nodivso
theorem noDivSO_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    NoDivSO P (lanes3 t f a b c) o := by
  unfold lanes3; nodivso
theorem noDivSO_immBool (v : Val) : NoDivSO P (immBool v) o := by unfold immBool; nodivso
theorem noDivSO_memLen (w : Nat) (v : Val) : NoDivSO P (memLen w v) o := by unfold memLen; nodivso

attribute [semwalk] noDivSO_lanes1 noDivSO_lanes2 noDivSO_lanes3 noDivSO_immBool noDivSO_memLen
theorem noDivSO_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    NoDivSO P (checkInlineRanges i d s n) o := by unfold checkInlineRanges; nodivso
attribute [semwalk] noDivSO_checkInlineRanges
theorem noDivSO_copyOverlapUB (d s : PPtr) (n : Nat) :
    NoDivSO P (copyOverlapUB d s n) o := by unfold copyOverlapUB; nodivso
attribute [semwalk] noDivSO_copyOverlapUB
theorem noDivSO_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    NoDivSO P (volatileBulk vol i d s n) o := by unfold volatileBulk; nodivso
attribute [semwalk] noDivSO_volatileBulk

theorem noDivSO_volatileAfter (vol : Bool) : NoDivSO P (volatileAfter vol) o := by
  unfold volatileAfter; nodivso
attribute [semwalk] noDivSO_volatileAfter

/-- The variable argument intrinsics (`Sem/VaList.lean`): no charge, no loop; the
first `va_start`'s areas (`vaBuild`) charge nothing. -/
theorem noDivSO_vaBuild (pr : VaPrep) : NoDivSO P (vaBuild pr : M VaRec) o := by
  unfold vaBuild; nodivso
attribute [semwalk] noDivSO_vaBuild
theorem noDivSO_vaAreas : NoDivSO P (vaAreas : M (VaRec × Option VaPrep)) o := by
  unfold vaAreas; nodivso
/-- A write over a whole block (`Mem.initGlobal`; a module's initialisers, a variadic definition's
areas): `unsupported` or `illFormed`, never `stackOverflow`. -/
theorem exNoSO_initGlobal (m : Mem) (b : BlockId) (t : Ty) (v : Val) :
    ExNoSO (m.initGlobal b t v) := by
  intro e he hso
  have hso' : e = Outcome.stackOverflow := hso
  subst hso'
  unfold Mem.initGlobal at he
  repeat' (first | split at he | cases he)
attribute [semwalk] exNoSO_initGlobal
theorem noDivSO_vaFill (p : Ptr) (bs : List Byte) : NoDivSO P (vaFill p bs : M Unit) o := by
  unfold vaFill; nodivso
attribute [semwalk] noDivSO_vaAreas noDivSO_vaFill
theorem noDivSO_vaStartExec (p : Val) : NoDivSO P (vaStartExec p : M Unit) o := by
  unfold vaStartExec; nodivso
theorem noDivSO_vaEndExec (p : Val) : NoDivSO P (vaEndExec p : M Unit) o := by
  unfold vaEndExec; nodivso
theorem noDivSO_vaCopyBytes (d s : PPtr) : NoDivSO P (vaCopyBytes d s : M Val) o := by
  unfold vaCopyBytes; nodivso
attribute [semwalk] noDivSO_vaCopyBytes
theorem noDivSO_vaCopyExec (d s : Val) : NoDivSO P (vaCopyExec d s : M Unit) o := by
  unfold vaCopyExec; nodivso
attribute [semwalk] noDivSO_vaStartExec noDivSO_vaEndExec noDivSO_vaCopyExec

/-! ### `Sem/Havoc.lean` and `Sem/Sys/Base.lean`: the draws and the start, which the raw entry
reads below the intrinsics -/

/-- One answer per byte: recursion on the count. -/
theorem noDivSO_chooseEnvs : ∀ n, NoDivSO P (chooseEnvs n) o
  | 0 => by rw [chooseEnvs]; nodivso
  | n + 1 => by
    rw [chooseEnvs]
    exact noDivSO_bind (noDivSO_choose _) fun _ =>
      noDivSO_bind (noDivSO_chooseEnvs n) fun _ => noDivSO_pure _
attribute [semwalk] noDivSO_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem noDivSO_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, NoDivSO P (f a) o) :
    ∀ l : List γ, NoDivSO P (l.forM f) o
  | [] => noDivSO_pure _
  | a :: l => noDivSO_bind (hf a) fun _ => noDivSO_forM hf l
attribute [semwalk] noDivSO_forM
/-- The environment's answer to a question (`Sys.draw`): none, or `chooseEnvs`' answers. -/
theorem noDivSO_draw (q : OS.Ask) : NoDivSO P (Sys.draw q : M OS.Answer) o := by
  unfold Sys.draw; split <;> nodivso
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem noDivSO_ensureStarted [Who] (cfg : SemCfg) :
    NoDivSO P (Sys.ensureStarted cfg : M Unit) o := by
  unfold Sys.ensureStarted Sys.startAnswers; nodivso
attribute [semwalk] noDivSO_draw noDivSO_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem noDivSO_src [Who] (cfg : SemCfg) (p : Sys.Point) :
    NoDivSO P (Sys.src cfg p : M (Option (List Nat))) o := by
  unfold Sys.src; split <;> nodivso
attribute [semwalk] noDivSO_src
/-- The answer to a question (`Sys.answer`). -/
theorem noDivSO_answer [Who] (cfg : SemCfg) (q : OS.Ask) :
    NoDivSO P (Sys.answer cfg q : M OS.Answer) o := by
  unfold Sys.answer; split <;> nodivso
attribute [semwalk] noDivSO_answer

/-! ### IR/Sem/Sys/Raw.lean: the raw entry

The raw entry's copies are the intrinsics' checked accesses, its instances the C library's but for
the copies, and its loops structural recursions: on the registers (`rawWords`) and on the fuel of
the quiet sections (`rawQuiet`). -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem noDivSO_rawWords : ∀ vs : List Val, NoDivSO P (Sys.rawWords vs : M (List Nat)) o
  | [] => by rw [Sys.rawWords]; nodivso
  | _ :: vs => by rw [Sys.rawWords]; nodivso; exact noDivSO_rawWords vs
attribute [semwalk] noDivSO_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem noDivSO_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    NoDivSO P (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) o := by
  unfold Sys.rawDecode; nodivso
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`). -/
theorem noDivSO_rawCopyIn [Who] (bulk : Option Nat) (p : Val) (n : Nat) :
    NoDivSO P (Sys.rawCopyIn bulk p n : M (List UInt8)) o := by
  unfold Sys.rawCopyIn; nodivso
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`). -/
theorem noDivSO_rawCopyOut [Who] (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    NoDivSO P (Sys.rawCopyOut bulk p bs : M Unit) o := by
  unfold Sys.rawCopyOut; nodivso
attribute [semwalk] noDivSO_rawDecode noDivSO_rawCopyIn noDivSO_rawCopyOut
/-- A kernel critical section run through the raw entry's instance (`OSOps.run` over
`Sys.rawOps`). -/
theorem noDivSO_rawRun [Who] (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : NoDivSO P ((Sys.rawOps cfg).run sp a : M (Option R)) o := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  nodivso
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem noDivSO_quietRun [Who] (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : NoDivSO P ((Sys.quietOps cfg).run sp a : M (Option R)) o := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  nodivso
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem noDivSO_inRun [Who] (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : NoDivSO P ((Sys.inOps cfg).run sp a : M (Option R)) o := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  nodivso
/-- What a section's run gives (`Sys.retOf`). -/
theorem noDivSO_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    NoDivSO P (Sys.retOf r : M Sys.Ret) o := by
  unfold Sys.retOf; nodivso
attribute [semwalk] noDivSO_rawRun noDivSO_quietRun noDivSO_inRun noDivSO_retOf
/-- The section of a phase at the raw entry (`Sys.rawSection`). -/
theorem noDivSO_rawSection [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.rawSection cfg c : M Sys.Ret) o := by
  unfold Sys.rawSection; nodivso
/-- The section of a phase, copying nothing (`Sys.quietSection`). -/
theorem noDivSO_quietSection [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.quietSection cfg c : M Sys.Ret) o := by
  unfold Sys.quietSection; nodivso
/-- The section of a phase, copying in only (`Sys.inSection`). -/
theorem noDivSO_inSection [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.inSection cfg c : M Sys.Ret) o := by
  unfold Sys.inSection; nodivso
attribute [semwalk] noDivSO_rawSection noDivSO_quietSection noDivSO_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem noDivSO_rawQuiet [Who] (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), NoDivSO P (Sys.rawQuiet cfg k c : M Sys.Ret) o
  | 0, _ => by rw [Sys.rawQuiet]; nodivso
  | k + 1, _ => by rw [Sys.rawQuiet]; nodivso; all_goals exact noDivSO_rawQuiet cfg k _
attribute [semwalk] noDivSO_rawQuiet
/-- A call's sections after its first copying phase (`Sys.rawCopying`). -/
theorem noDivSO_rawCopying [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.rawCopying cfg c : M Sys.Ret) o := by
  unfold Sys.rawCopying; nodivso
attribute [semwalk] noDivSO_rawCopying
/-- The whole call in one step (`Sys.rawWhole`). -/
theorem noDivSO_rawWhole [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.rawWhole cfg c : M Sys.Ret) o := by
  unfold Sys.rawWhole; nodivso
attribute [semwalk] noDivSO_rawWhole
/-- **A system call through the raw entry, whole in this step** (`Sys.raw`) terminates and raises
no `stackOverflow`. -/
theorem noDivSO_sysRaw [Who] (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    NoDivSO P (Sys.raw cfg mem num args : M Sys.Ret) o := by
  unfold Sys.raw; nodivso
/-- **A raw call that goes on in a later step** (`Sys.rawResume`). -/
theorem noDivSO_rawResume [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.rawResume cfg c : M Sys.Ret) o := by
  unfold Sys.rawResume; nodivso
attribute [semwalk] noDivSO_sysRaw noDivSO_rawResume

/-- `noDivSO_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "nodivso_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; nodivso)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem noDivSO_intrinsicExec_0 : ∀ i : Intrinsic,
    NoDivSO P (i.exec [] fty cfg) o := by nodivso_intr
theorem noDivSO_intrinsicExec_1 : ∀ i : Intrinsic,
    NoDivSO P (i.exec [a] fty cfg) o := by nodivso_intr
theorem noDivSO_intrinsicExec_2 : ∀ i : Intrinsic,
    NoDivSO P (i.exec [a, b] fty cfg) o := by nodivso_intr
theorem noDivSO_intrinsicExec_3 : ∀ i : Intrinsic,
    NoDivSO P (i.exec [a, b, c] fty cfg) o := by nodivso_intr
theorem noDivSO_intrinsicExec_4 : ∀ i : Intrinsic,
    NoDivSO P (i.exec [a, b, c, d] fty cfg) o := by nodivso_intr
theorem noDivSO_intrinsicExec_5 : ∀ i : Intrinsic,
    NoDivSO P (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) o := by nodivso_intr

end IntrShapes

theorem noDivSO_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : NoDivSO P (i.exec args fty cfg) o := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact noDivSO_intrinsicExec_0 i
  · exact noDivSO_intrinsicExec_1 i
  · exact noDivSO_intrinsicExec_2 i
  · exact noDivSO_intrinsicExec_3 i
  · exact noDivSO_intrinsicExec_4 i
  · exact noDivSO_intrinsicExec_5 i
attribute [semwalk] noDivSO_intrinsicExec

/-! ## Setting up frames: `init` -/

theorem noDivSO_func? (m : Module) (f : FnId) : NoDivSO P (m.func? f) o := by
  unfold Module.func?; nodivso
theorem noDivSO_decl? (m : Module) (d : DeclId) : NoDivSO P (m.decl? d) o := by
  unfold Module.decl?; nodivso
theorem noDivSO_block? (fn : Func) (l : Label) : NoDivSO P (fn.block? l) o := by
  unfold Func.block?; nodivso
attribute [semwalk] noDivSO_func? noDivSO_decl? noDivSO_block?
theorem noDivSO_codeTy (m : Module) (c : Code) : NoDivSO P (codeTy m c) o := by
  unfold codeTy; nodivso
attribute [semwalk] noDivSO_codeTy
theorem noDivSO_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    NoDivSO P (checkDerefBytes what attr p n) o := by
  unfold checkDerefBytes
  refine noDivSO_bind (by nodivso) fun k => noDivSO_bind (by nodivso) fun l =>
    noDivSO_liftExcept fun _ =>
      SemM.exNoThrow_mapError (SemM.exNoThrow_exceptMap _ (exNoSO_checkRec k l _ _ _ _)) ?_
  intro e he
  split
  · exact nofun
  · exact he
attribute [semwalk] noDivSO_checkDerefBytes
theorem noDivSO_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    NoDivSO P (checkAttrs what a v) o := by
  unfold checkAttrs; nodivso
attribute [semwalk] noDivSO_checkAttrs
theorem noDivSO_storeBackRead (p : Ptr) (n : Nat) : NoDivSO P (storeBackRead p n) o := by
  unfold storeBackRead; nodivso
attribute [semwalk] noDivSO_storeBackRead
theorem noDivSO_byvalForbidden (p : Ptr) (n al : Nat) :
    NoDivSO P (byvalForbidden p n al) o := by
  unfold byvalForbidden; simp only [checkForeign_mem]; nodivso
attribute [semwalk] noDivSO_byvalForbidden
theorem noDivSO_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    NoDivSO P (abiCheck what as need p) o := by
  unfold abiCheck; nodivso
attribute [semwalk] noDivSO_abiCheck
theorem noDivSO_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : NoDivSO P (checkDeref what d n v as pend) o := by
  unfold checkDeref; nodivso
attribute [semwalk] noDivSO_checkDeref
theorem noDivSO_poisonArg (n : Option Nat) (v : Val) : NoDivSO P (poisonArg n v) o := by
  unfold poisonArg; nodivso
attribute [semwalk] noDivSO_poisonArg
theorem noDivSO_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    NoDivSO P (poisonParam a u x) o := by
  unfold poisonParam; nodivso
attribute [semwalk] noDivSO_poisonParam
theorem noDivSO_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    NoDivSO P (poisonRecorded i a u x) o := by
  unfold poisonRecorded; nodivso
attribute [semwalk] noDivSO_poisonRecorded
theorem noDivSO_freeCopy (v : Val) : NoDivSO P (freeCopy v) o := by
  unfold freeCopy; simp only [stackWrite_dropCopy]; nodivso
attribute [semwalk] noDivSO_freeCopy
theorem noDivSO_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    NoDivSO P (poisonDead a u x) o := by
  unfold poisonDead; nodivso
attribute [semwalk] noDivSO_poisonDead
theorem noDivSO_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    NoDivSO P (argAtExit a u x) o := by
  unfold argAtExit; nodivso
attribute [semwalk] noDivSO_argAtExit
theorem noDivSO_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : NoDivSO P (checkAttrsAll what as md v pend) o := by
  unfold checkAttrsAll
  refine noDivSO_bind (noDivSO_forIn (fun _ _ => by nodivso) _ _) fun _ => ?_
  refine noDivSO_bind (noDivSO_foldlM (fun _ _ => by nodivso) _ _) fun _ => ?_
  nodivso
attribute [semwalk] noDivSO_checkAttrsAll
theorem noDivSO_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    NoDivSO P (checkAbi what as v) o := by
  unfold checkAbi; nodivso
attribute [semwalk] noDivSO_checkAbi
theorem noDivSO_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    NoDivSO P (checkArg what as v) o := by
  unfold checkArg; nodivso
attribute [semwalk] noDivSO_checkArg
theorem noDivSO_pushAct (a : FnAttrs) : NoDivSO P (pushAct a) o := by
  unfold pushAct; nodivso
attribute [semwalk] noDivSO_pushAct
theorem noDivSO_poisonInitializes (pr : ParamShadow) :
    NoDivSO P (poisonInitializes pr) o := by
  unfold poisonInitializes; nodivso
theorem noDivSO_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    NoDivSO P (bindRoots cfg eff ps args) o := by
  unfold bindRoots; nodivso
theorem noDivSO_checkFinalize (pr : ParamShadow) (x : Option Val) :
    NoDivSO P (checkFinalize pr x) o := by
  unfold checkFinalize; nodivso
attribute [semwalk] noDivSO_checkFinalize
theorem noDivSO_finalizeInit (i : Nat) (x : Option Val) : NoDivSO P (finalizeInit i x) o := by
  unfold finalizeInit; nodivso
attribute [semwalk] noDivSO_bindRoots noDivSO_finalizeInit
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem noDivSO_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), NoDivSO P (exitParams fin u arg ps i) o
  | [], _ => by rw [exitParams]; nodivso
  | _ :: ps, i => by
    rw [exitParams]
    have := noDivSO_exitParams fin u arg ps (i + 1)
    nodivso
attribute [semwalk] noDivSO_exitParams
theorem noDivSO_enterActive (m : Module) (f : FnId) : NoDivSO P (enterActive m f) o := by
  unfold enterActive; nodivso
attribute [semwalk] noDivSO_poisonInitializes noDivSO_enterActive
theorem noDivSO_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    NoDivSO (cfg.budget = none) (initFn cfg m f args site) o := by
  unfold initFn; nodivso
attribute [semwalk] noDivSO_initFn
/-- A variadic definition's entry (`vaInit`): `initFn`, the layout recorded. -/
theorem noDivSO_vaTakeCall :
    NoDivSO P (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) o := by
  unfold vaTakeCall; nodivso
theorem noDivSO_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    NoDivSO P (vaPrep fn args ins : M VaPrep) o := by
  unfold vaPrep; nodivso
attribute [semwalk] noDivSO_vaTakeCall noDivSO_vaPrep
theorem noDivSO_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    NoDivSO (cfg.budget = none) (vaInit cfg m f args site) o := by
  unfold vaInit; nodivso
attribute [semwalk] noDivSO_vaInit
/-- **`init` terminates, and raises no `stackOverflow` without a budget**: its frame push cannot
fail. -/
theorem noDivSO_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    NoDivSO (cfg.budget = none) (init cfg m c) o := by
  unfold init; nodivso

/-! ### The C library's functions on the memory (`Sem/Libc.lean`) -/

theorem exNoSO_readCStrGo (mem : Mem) (q : Ptr) (left : Nat) :
    ∀ (fuel i : Nat) (acc : Array UInt8), ExNoSO (Mem.readCStr.go mem q left fuel i acc)
  | 0, _, _ => by unfold Mem.readCStr.go; nodivso
  | fuel + 1, i, acc => by
    have ih := exNoSO_readCStrGo mem q left fuel
    unfold Mem.readCStr.go; nodivso
    all_goals exact ih _ _
attribute [semwalk] exNoSO_readCStrGo
theorem exNoSO_readCStr (mem : Mem) (p : PPtr) (max : Option Nat) :
    ExNoSO (Mem.readCStr mem p max) := by
  unfold Mem.readCStr; nodivso
theorem exNoSO_parseSpec (cs : List Char) : ExNoSO (Libc.parseSpec cs) := by
  unfold Libc.parseSpec; nodivso
theorem exNoSO_wrongTy : ExNoSO (Libc.wrongTy : Except Outcome α) := by
  unfold Libc.wrongTy; nodivso
attribute [semwalk] exNoSO_readCStr exNoSO_parseSpec exNoSO_wrongTy
theorem exNoSO_intArg (len : Libc.Len) (a : Libc.Arg) : ExNoSO (Libc.intArg len a) := by
  unfold Libc.intArg; nodivso
theorem exNoSO_ptrVal (v : Val) : ExNoSO (Libc.ptrVal v) := by unfold Libc.ptrVal; nodivso
attribute [semwalk] exNoSO_intArg exNoSO_ptrVal
theorem exNoSO_ptrArg (a : Libc.Arg) : ExNoSO (Libc.ptrArg a) := by unfold Libc.ptrArg; nodivso
theorem exNoSO_doubleArg (a : Libc.Arg) : ExNoSO (Libc.doubleArg a) := by
  unfold Libc.doubleArg; nodivso
attribute [semwalk] exNoSO_ptrArg exNoSO_doubleArg
set_option maxHeartbeats 2000000 in
/-- `conv`'s three flag checks are `have`s used inside the conversions' branches; `split` takes
every `if` before any `match`, so they are abstracted first (otherwise the conversion `match` is
split eight times over). -/
theorem exNoSO_conv (mem : Mem) (sp : Libc.Spec) (a : Libc.Arg) :
    ExNoSO (Libc.conv mem sp a) := by
  unfold Libc.conv
  generalize hA : (if sp.alt = true then Mem.ub s!"printf: `#` flag with %{sp.conv}" else pure () :
    Except Outcome Unit) = noAlt
  generalize hZ : (if sp.zero = true then Mem.ub s!"printf: `0` flag with %{sp.conv}" else pure () :
    Except Outcome Unit) = noZero
  generalize hP : (if sp.prec.isSome = true then Mem.ub s!"printf: a precision with %{sp.conv}"
    else pure () : Except Outcome Unit) = noPrec
  have h₁ : ExNoSO noAlt := by rw [← hA]; nodivso
  have h₂ : ExNoSO noZero := by rw [← hZ]; nodivso
  have h₃ : ExNoSO noPrec := by rw [← hP]; nodivso
  clear hA hZ hP
  generalize sp.conv = c
  nodivso
theorem exNoSO_storeCount (mem : Mem) (sp : Libc.Spec) (a : Libc.Arg) (n : Nat) :
    ExNoSO (Libc.storeCount mem sp a n) := by
  unfold Libc.storeCount; nodivso
theorem exNoSO_strKind (sp : Libc.Spec) (a : Libc.Arg) : ExNoSO (Libc.strKind sp a) := by
  unfold Libc.strKind; nodivso
attribute [semwalk] exNoSO_conv exNoSO_storeCount exNoSO_strKind
theorem exNoSO_convAt (mem : Mem) (sp : Libc.Spec) (a : Libc.Arg) (blind : Bool)
    (bulk : Option Nat) : ExNoSO (Libc.convAt mem sp a blind bulk) := by
  unfold Libc.convAt; nodivso
attribute [semwalk] exNoSO_convAt
theorem exNoSO_formatGo (bulk : Option Nat) :
    ∀ (n : Nat) (fmt : List Char) (args : List Libc.Arg) (out : Array Char) (mem : Mem)
      (acc : List Libc.Acc) (dfr blind : Bool),
      ExNoSO (Libc.format.go bulk n fmt args out mem acc dfr blind)
  | 0, _, _, _, _, _, _, _ => by unfold Libc.format.go; nodivso
  | n + 1, fmt, args, out, mem, acc, dfr, blind => by
    have ih := exNoSO_formatGo bulk n
    unfold Libc.format.go; nodivso
    all_goals
      have hn : n = _ := Nat.succ.inj ‹_›
      subst hn
      exact ih _ _ _ _ _ _ _
attribute [semwalk] exNoSO_formatGo
theorem exNoSO_format (mem : Mem) (fmt : List Char) (args : List Libc.Arg) (bulk : Option Nat) :
    ExNoSO (Libc.format mem fmt args bulk) := by
  unfold Libc.format; nodivso
theorem exNoSO_putsOut (mem : Mem) (v : Val) : ExNoSO (Libc.putsOut mem v) := by
  unfold Libc.putsOut; nodivso
attribute [semwalk] exNoSO_format exNoSO_putsOut

/-! ### The environment's escape closure (`Sem/Havoc.lean`) -/

theorem exNoSO_closeFrom {live : Nat → Bool} (fuel : Nat) :
    ∀ (m : Mem) (lim : Option Nat) (work : List BlockId),
      ExNoSO (m.closeFrom live lim fuel work) := by
  induction fuel with
  | zero => intro m lim work; cases work <;> simp only [Mem.closeFrom] <;> nodivso
  | succ n ih =>
    intro m lim work
    cases work <;> simp only [Mem.closeFrom] <;> nodivso <;> exact ih _ _ _
theorem exNoSO_envEscape (m : Mem) (live : Nat → Bool) (lim : Option Nat)
    (roots scan : List BlockId) :
    ExNoSO (m.envEscape live lim roots scan) := by
  unfold Mem.envEscape; exact exNoSO_closeFrom _ _ _ _
attribute [semwalk] exNoSO_closeFrom exNoSO_envEscape

/-! ## Library built-ins and environment frames: `envStep` -/

theorem noDivSO_natArg (w : Nat) (v : Val) : NoDivSO P (Libc.natArg w v) o := by
  unfold Libc.natArg; nodivso
theorem noDivSO_allocSucceeds : NoDivSO P Libc.allocSucceeds o := by
  unfold Libc.allocSucceeds; nodivso
attribute [semwalk] noDivSO_natArg noDivSO_allocSucceeds
theorem noDivSO_heapFits (cfg : SemCfg) (size freed : Nat) :
    NoDivSO P (Libc.heapFits cfg size freed) o := by
  unfold Libc.heapFits; nodivso
theorem noDivSO_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    NoDivSO P (Libc.bulkGuard cfg what n) o := by
  unfold Libc.bulkGuard; nodivso
attribute [semwalk] noDivSO_heapFits noDivSO_bulkGuard
theorem noDivSO_allocOk (cfg : SemCfg) (size freed : Nat) :
    NoDivSO P (Libc.allocOk cfg size freed) o := by
  unfold Libc.allocOk; nodivso
attribute [semwalk] noDivSO_allocOk
theorem noDivSO_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) :
    NoDivSO P (Libc.heapAlloc cfg fam n) o := by
  unfold Libc.heapAlloc; nodivso
theorem noDivSO_newAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) :
    NoDivSO P (Libc.newAlloc cfg fam n) o := by
  unfold Libc.newAlloc; nodivso
theorem noDivSO_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    NoDivSO P (Libc.cArea p n acc) o := by
  unfold Libc.cArea; nodivso
/-! S36: the POSIX entry, output through descriptors 1 and 2 -/
theorem noDivSO_outTarget (fd : Nat) : NoDivSO P (Libc.outTarget fd) o := by
  unfold Libc.outTarget; nodivso
theorem noDivSO_emitTo (to : Libc.OutTo) (out : List UInt8) :
    NoDivSO P (Libc.emitTo to out) o := by
  unfold Libc.emitTo; nodivso
attribute [semwalk] noDivSO_outTarget noDivSO_emitTo
/-! End of S36's output block -/
theorem noDivSO_write (out : Array Char) (to : Libc.OutTo) : NoDivSO P (Libc.write out to) o := by
  unfold Libc.write; nodivso
attribute [semwalk] noDivSO_heapAlloc noDivSO_newAlloc noDivSO_cArea noDivSO_write
theorem noDivSO_writeOrFail (out : Array Char) (fd : Nat) :
    NoDivSO P (Libc.writeOrFail out fd) o := by
  unfold Libc.writeOrFail; nodivso
theorem noDivSO_outEnd? (e : EnvFrame) : NoDivSO P (Libc.outEnd? e) o := by
  unfold Libc.outEnd?; nodivso
theorem noDivSO_checkArgs (what : String) (f : ParamAttrs → ParamAttrs) (ps : List ParamAttrs)
    (args : List Val) : NoDivSO P (checkArgs what f ps args) o := by
  unfold checkArgs; nodivso
attribute [semwalk] noDivSO_writeOrFail noDivSO_outEnd? noDivSO_checkArgs
theorem noDivSO_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    NoDivSO P (Libc.freeGuard dc pa p fam size frees noreturn) o := by
  unfold Libc.freeGuard; nodivso
attribute [semwalk] noDivSO_freeGuard
theorem noDivSO_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (noreturn : Bool) :
    NoDivSO P (Libc.freeChecked dc fam p noreturn) o := by
  unfold Libc.freeChecked; nodivso
theorem noDivSO_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    NoDivSO P (Libc.prelude f e dc) o := by
  unfold Libc.prelude; nodivso
attribute [semwalk] noDivSO_freeChecked
theorem noDivSO_deleteChecked (dc : Decl) (fam : Fam) (p : PPtr) (size : Option Nat)
    (noreturn : Bool) :
    NoDivSO P (Libc.deleteChecked dc fam p size noreturn) o := by
  unfold Libc.deleteChecked; nodivso
theorem noDivSO_errnoStore (code : Option Nat) : NoDivSO P (Libc.errnoStore code) o := by
  unfold Libc.errnoStore; simp only [checkForeign_mem, pure_bind]; nodivso
attribute [semwalk] noDivSO_errnoStore
theorem noDivSO_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    NoDivSO P (Libc.errnoSet e dc failed code) o := by
  unfold Libc.errnoSet; nodivso
attribute [semwalk] noDivSO_deleteChecked noDivSO_errnoSet
theorem noDivSO_cStr (p : PPtr) (max : Option Nat) {defer : Bool} :
    NoDivSO P (Libc.cStr p max defer) o := by
  unfold Libc.cStr; nodivso
attribute [semwalk] noDivSO_cStr noDivSO_prelude
theorem noDivSO_scan (stop : UInt8 → UInt8 → Bool) (q : Ptr) (q₂ : Option Ptr) :
    ∀ (fuel i : Nat), NoDivSO P (Libc.scan stop q q₂ fuel i) o
  | 0, _ => by unfold Libc.scan; nodivso
  | fuel + 1, _ => by
    have ih := noDivSO_scan stop q q₂ fuel
    unfold Libc.scan; nodivso
    all_goals exact ih _
attribute [semwalk] noDivSO_scan
theorem noDivSO_barCheck (p : PPtr) (n : Nat) :
    NoDivSO P (Libc.barCheck p n) o := by
  unfold Libc.barCheck; nodivso
attribute [semwalk] noDivSO_barCheck
theorem noDivSO_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    NoDivSO P (Libc.areaBytes q n ur pz) o := by
  unfold Libc.areaBytes; nodivso
attribute [semwalk] noDivSO_areaBytes
theorem noDivSO_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    NoDivSO P (Libc.readArea cfg what p n) o := by
  unfold Libc.readArea; nodivso
attribute [semwalk] noDivSO_readArea
theorem noDivSO_derefFirst (a b : Val) (na nb : Nat) :
    NoDivSO P (Libc.derefFirst a b na nb) o := by
  unfold Libc.derefFirst; nodivso
attribute [semwalk] noDivSO_derefFirst
theorem noDivSO_readPair (cfg : SemCfg) (what : String) (a b : Val) (n : Nat) :
    NoDivSO P (Libc.readPair cfg what a b n) o := by
  unfold Libc.readPair; nodivso
attribute [semwalk] noDivSO_readPair
theorem noDivSO_readStr (p : Val) :
    NoDivSO P (Libc.readStr p) o := by
  unfold Libc.readStr; nodivso
attribute [semwalk] noDivSO_readStr
theorem noDivSO_readStrPair (a b : Val) :
    NoDivSO P (Libc.readStrPair a b) o := by
  unfold Libc.readStrPair; nodivso
attribute [semwalk] noDivSO_readStrPair
/-- The C-library built-ins, family by family: `printf`'s formatting and `strlen`'s scan are
`Except Outcome` functions on the memory (`exNoSO_format`, `exNoSO_readCStr`), lifted by
`liftExcept`. -/
theorem noDivSO_libcAlloc (cfg : SemCfg) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : NoDivSO P (Libc.execAlloc cfg f e dc args) o := by
  unfold Libc.execAlloc; nodivso
theorem noDivSO_libcEnd (f : Libc.Fn) (args : List Val) :
    NoDivSO P (Libc.execEnd f args) o := by
  unfold Libc.execEnd; nodivso
theorem noDivSO_libcStdio (cfg : SemCfg) (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : NoDivSO P (Libc.execStdio cfg f e dc args) o := by
  unfold Libc.execStdio; simp only [wholeMem_mem]; nodivso
theorem noDivSO_libcString (cfg : SemCfg) (f : Libc.Fn) (args : List Val) :
    NoDivSO P (Libc.execString cfg f args) o := by
  unfold Libc.execString; nodivso
theorem noDivSO_libcMath (cfg : SemCfg) (op : LibmFn) (t : FTy) (args : List Val) :
    NoDivSO P (Libc.execMath cfg op t args) o := by
  unfold Libc.execMath; nodivso
theorem noDivSO_libcStrRead (cfg : SemCfg) (op : Libc.StrReadFn) (args : List Val) :
    NoDivSO P (Libc.execStrRead cfg op args) o := by
  unfold Libc.execStrRead; nodivso
theorem noDivSO_overlapUB (what : String) (d : Ptr) (nd : Nat) (s : Ptr) (ns : Nat) :
    NoDivSO P (Libc.overlapUB what d nd s ns) o := by
  unfold Libc.overlapUB; nodivso
attribute [semwalk] noDivSO_overlapUB
theorem noDivSO_readStrN (p : Val) (n : Nat) :
    NoDivSO P (Libc.readStrN p n) o := by
  unfold Libc.readStrN; nodivso
attribute [semwalk] noDivSO_readStrN
theorem noDivSO_copyArea (cfg : SemCfg) (what : String) (dst src : Val) (n : Nat) :
    NoDivSO P (Libc.copyArea cfg what dst src n) o := by
  unfold Libc.copyArea; nodivso
attribute [semwalk] noDivSO_copyArea
theorem noDivSO_copyNew (cfg : SemCfg) (what : String) (dst src : Val) (n : Nat) :
    NoDivSO P (Libc.copyNew cfg what dst src n) o := by
  unfold Libc.copyNew; nodivso
attribute [semwalk] noDivSO_copyNew
theorem noDivSO_storeBytes (d : PPtr) (bs : List UInt8) :
    NoDivSO P (Libc.storeBytes d bs) o := by
  unfold Libc.storeBytes; nodivso
attribute [semwalk] noDivSO_storeBytes
theorem noDivSO_putStr (cfg : SemCfg) (what : String) (dst src : Val) (bs : List UInt8) (m rd : Nat) :
    NoDivSO P (Libc.putStr cfg what dst src bs m rd) o := by
  unfold Libc.putStr; nodivso
attribute [semwalk] noDivSO_putStr
theorem noDivSO_dupOut (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (what : String) (src : Val) (sq : Ptr) (bs : List UInt8) (m rd : Nat) :
    NoDivSO P (Libc.dupOut cfg e dc what src sq bs m rd) o := by
  unfold Libc.dupOut; nodivso
attribute [semwalk] noDivSO_dupOut
theorem noDivSO_libcStrWrite (cfg : SemCfg) (op : Libc.StrWriteFn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    NoDivSO P (Libc.execStrWrite cfg op e dc args) o := by
  unfold Libc.execStrWrite; nodivso
attribute [semwalk] noDivSO_libcStrWrite
attribute [semwalk] noDivSO_libcAlloc noDivSO_libcEnd noDivSO_libcStdio noDivSO_libcString
  noDivSO_libcMath noDivSO_libcStrRead
/-- The environment's searches (`Libc.execEnv`): a pointer load, then the search, by recursion on
its fuel. -/
theorem noDivSO_loadPtr (q : Ptr) : NoDivSO P (Libc.loadPtr q) o := by
  unfold Libc.loadPtr; nodivso
attribute [semwalk] noDivSO_loadPtr
theorem noDivSO_envFind (name : List UInt8) (a : Ptr) :
    ∀ (fuel i : Nat), NoDivSO P (Libc.envFind name a fuel i) o
  | 0, _ => by unfold Libc.envFind; nodivso
  | fuel + 1, _ => by
    have ih := noDivSO_envFind name a fuel
    unfold Libc.envFind; nodivso
    all_goals exact ih _
attribute [semwalk] noDivSO_envFind
theorem noDivSO_libcEnv (m : Module) (op : Libc.EnvFn) (args : List Val) :
    NoDivSO P (Libc.execEnv m op args) o := by
  unfold Libc.execEnv; nodivso
attribute [semwalk] noDivSO_libcEnv

/-! ## The environment's memory effect and actions (`Sem/Havoc.lean`, `Sem/Callback.lean`)

The escape closure `Mem.envEscape` is a fuelled worklist, but a pure `Except Outcome Mem`
function: lifted by `liftExcept`, it cannot diverge, whatever its fuel, and it fails only with
`unsupported` (`exNoSO_envEscape`). -/

/-! ### The OS library's instance and one system call (`Sem/Sys/Ops.lean`)

The instance's touches are OS requests (`noDivSO_osReq`), its copies the C library's checked reads
and stores, its answers environment draws (`chooseEnvs`); a section's runner (`OSOps.run`) is
straight-line code over them and the section's lists, and a call runs one section per step
(`Sys.runSection`). -/

/-- The caller's bytes read (`Sys.copyIn`, `Libc.readArea`). -/
theorem noDivSO_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    NoDivSO P (Sys.copyIn cfg p n : M (List UInt8)) o := by
  unfold Sys.copyIn; nodivso
/-- The bytes stored for the caller (`Sys.copyOut`, `Libc.storeBytes`). -/
theorem noDivSO_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    NoDivSO P (Sys.copyOut cfg p bs : M Unit) o := by
  unfold Sys.copyOut; nodivso
attribute [semwalk] noDivSO_copyIn noDivSO_copyOut
/-- **A kernel critical section run through the instance** (`OSOps.run` over `Sys.osOps`). -/
theorem noDivSO_osRun [Who] (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    NoDivSO P ((Sys.osOps cfg).run sp a : M (Option R)) o := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  nodivso
attribute [semwalk] noDivSO_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem noDivSO_runSection [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.runSection cfg c : M Sys.Ret) o := by
  unfold Sys.runSection; nodivso
attribute [semwalk] noDivSO_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem noDivSO_sysResume [Who] (cfg : SemCfg) (c : OS.Linux.Call Val) :
    NoDivSO P (Sys.resume cfg c : M Sys.Ret) o := by
  unfold Sys.resume; nodivso
attribute [semwalk] noDivSO_sysResume
/-- **A system call through the kernel's table** (`Sys.exec`) terminates and raises no
`stackOverflow`. -/
theorem noDivSO_sysExec [Who] (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    NoDivSO P (Sys.exec cfg pointer n args : M Sys.Ret) o := by
  unfold Sys.exec; nodivso
attribute [semwalk] noDivSO_sysExec

/-! S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/
/-- R2's message on a check's UB (`Sys.r2Tag`) keeps every other outcome. -/
theorem exNoSO_r2Tag {α : Type} (dc : Decl) {x : Except Outcome α} (h : ExNoSO x) :
    ExNoSO (Sys.r2Tag dc x) := by
  intro e he hso
  unfold Sys.r2Tag at he
  split at he
  · cases he; exact absurd hso (by simp)
  · exact h e he hso
attribute [semwalk] exNoSO_r2Tag
theorem noDivSO_posixNat [Who] (args : List Val) (w i : Nat) :
    NoDivSO P (Sys.posixNat args w i : M Nat) o := by
  unfold Sys.posixNat; nodivso
attribute [semwalk] noDivSO_posixNat
theorem noDivSO_posixWords [Who] (op : Libc.PosixFn) (args : List Val) :
    NoDivSO P (Sys.posixWords op args : M (List Nat)) o := by
  unfold Sys.posixWords; nodivso
attribute [semwalk] noDivSO_posixWords
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
theorem noDivSO_checkBuffer [Who] (op : Libc.PosixFn) (dc : Decl) (args : List Val) :
    NoDivSO P (Sys.checkBuffer op dc args : M Unit) o := by
  unfold Sys.checkBuffer; nodivso
attribute [semwalk] noDivSO_checkBuffer
theorem noDivSO_posixFinish [Who] (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl) (r : Sys.Ret) :
    NoDivSO P (Sys.posixFinish op e dc r : M Libc.Res) o := by
  unfold Sys.posixFinish; nodivso
attribute [semwalk] noDivSO_posixFinish
/-- **A POSIX entry** (`Sys.execPosix`) terminates and raises no `stackOverflow`. -/
theorem noDivSO_execPosix [Who] (cfg : SemCfg) (op : Libc.PosixFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) : NoDivSO P (Sys.execPosix cfg op e dc args : M Libc.Res) o := by
  unfold Sys.execPosix; nodivso
attribute [semwalk] noDivSO_execPosix
/-! End of S36's POSIX block -/
/-! `syscall()` (`IR/Sem/Sys/Posix.lean`) -/
/-- `syscall()`'s register of an argument (`Sys.syscallReg`): UB or `unsupported` at most. -/
theorem exNoSO_syscallReg (mk : Nat → Val) (n i : Nat) (k : Sys.SysParam) (a : Ty × Val) :
    ExNoSO (Sys.syscallReg mk n i k a) := by
  unfold Sys.syscallReg; nodivso
/-- `syscall()`'s registers (`Sys.syscallRegs`): recursion on the parameters. -/
theorem exNoSO_syscallRegs (mk : Nat → Val) (n : Nat) :
    ∀ (i : Nat) (ks : List Sys.SysParam) (as : List (Ty × Val)),
      ExNoSO (Sys.syscallRegs mk n i ks as)
  | i, k :: ks, a :: as => by
    have := exNoSO_syscallRegs mk n (i + 1) ks as
    have := exNoSO_syscallReg mk n i k a
    simp only [Sys.syscallRegs]; nodivso
  | _, [], _ => by simp only [Sys.syscallRegs]; nodivso
  | _, _ :: _, [] => by simp only [Sys.syscallRegs]; nodivso
attribute [semwalk] exNoSO_syscallReg exNoSO_syscallRegs
/-- `syscall()`'s first step (`Sys.syscallStart`): its checks, then the raw entry's section. -/
theorem noDivSO_syscallStart [Who] (cfg : SemCfg) (tys : List Ty) (args : List Val) :
    NoDivSO P (Sys.syscallStart cfg tys args : M Sys.Ret) o := by
  unfold Sys.syscallStart; nodivso
theorem noDivSO_syscallFinish [Who] (e : EnvFrame) (dc : Decl) (r : Sys.Ret) :
    NoDivSO P (Sys.syscallFinish e dc r : M Libc.Res) o := by
  unfold Sys.syscallFinish; nodivso
attribute [semwalk] noDivSO_syscallStart noDivSO_syscallFinish
/-- **`syscall()`** (`Sys.execSyscall`) terminates and raises no `stackOverflow`. -/
theorem noDivSO_execSyscall [Who] (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    NoDivSO P (Sys.execSyscall cfg e dc args : M Libc.Res) o := by
  unfold Sys.execSyscall; nodivso
attribute [semwalk] noDivSO_execSyscall
/-- The start built-ins (`Libc.execStart`), after `chooseEnvs`, which a start vector reads, then
the dispatch over the families. -/
theorem noDivSO_startVec (n : Nat) (ro : Bool) : NoDivSO P (Libc.startVec n ro) o := by
  unfold Libc.startVec; nodivso
attribute [semwalk] noDivSO_startVec
theorem noDivSO_libcStart (op : Libc.StartFn) (args : List Val) :
    NoDivSO P (Libc.execStart op args) o := by
  unfold Libc.execStart; nodivso
attribute [semwalk] noDivSO_libcStart
theorem noDivSO_libcErrno (args : List Val) : NoDivSO P (Libc.execErrno args) o := by
  unfold Libc.execErrno; nodivso
attribute [semwalk] noDivSO_libcErrno
theorem noDivSO_libcCtype (cfg : SemCfg) (m : Module) (op : Libc.CtypeFn) (args : List Val) :
    NoDivSO P (Libc.execCtype cfg m op args) o := by
  unfold Libc.execCtype; nodivso
attribute [semwalk] noDivSO_libcCtype
theorem noDivSO_convEnd (e : EnvFrame) (dc : Decl) (q : Ptr) (len k : Nat) (ep : Val)
    (code : Option Nat) : NoDivSO P (Libc.convEnd e dc q len k ep code) o := by
  unfold Libc.convEnd; nodivso
attribute [semwalk] noDivSO_convEnd
theorem noDivSO_libcConv (e : EnvFrame) (dc : Decl) (op : Libc.ConvFn) (args : List Val) :
    NoDivSO P (Libc.execConv e dc op args) o := by
  unfold Libc.execConv; nodivso
attribute [semwalk] noDivSO_libcConv
theorem noDivSO_chkReach (op : Libc.ChkFn) (args : List Val) :
    NoDivSO P (Libc.chkReach op args) o := by
  unfold Libc.chkReach; nodivso
attribute [semwalk] noDivSO_chkReach
theorem noDivSO_chkBound (op : Libc.ChkFn) (args : List Val) :
    NoDivSO P (Libc.chkBound op args) o := by
  unfold Libc.chkBound; nodivso
attribute [semwalk] noDivSO_chkBound
theorem noDivSO_execChkBase (cfg : SemCfg) (op : Libc.ChkFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) :
    NoDivSO P (Libc.execChkBase cfg op e dc args) o := by
  unfold Libc.execChkBase; nodivso
attribute [semwalk] noDivSO_execChkBase
theorem noDivSO_libcChk (cfg : SemCfg) (op : Libc.ChkFn) (e : EnvFrame) (dc : Decl)
    (args : List Val) :
    NoDivSO P (Libc.execChk cfg op e dc args) o := by
  unfold Libc.execChk; nodivso
attribute [semwalk] noDivSO_libcChk
/-- The C library's state (`Libc.execLibState`): a search of `strtok` (`Libc.tokStep`), then the
dispatch. -/
theorem noDivSO_loadSaved (sp : Val) : NoDivSO P (Libc.loadSaved sp) o := by
  unfold Libc.loadSaved; nodivso
attribute [semwalk] noDivSO_loadSaved
theorem noDivSO_tokStep (s d : Val) (cell : Option Ptr) (sp : Val) :
    NoDivSO P (Libc.tokStep s d cell sp) o := by
  unfold Libc.tokStep; simp only [wholeMem_mem]; nodivso
attribute [semwalk] noDivSO_tokStep
theorem noDivSO_libcLibState (cfg : SemCfg) (m : Module) (op : Libc.LibStateFn)
    (args : List Val) : NoDivSO P (Libc.execLibState cfg m op args) o := by
  unfold Libc.execLibState; nodivso
attribute [semwalk] noDivSO_libcLibState
theorem noDivSO_libcExec (cfg : SemCfg) (m : Module) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (args : List Val) :
    NoDivSO P (Libc.exec cfg m f e dc args) o := by
  unfold Libc.exec; nodivso
attribute [semwalk] noDivSO_libcExec
theorem noDivSO_envGuard (lim : Option Nat) (n : Nat) : NoDivSO P (envGuard lim n) o := by
  unfold envGuard; nodivso
attribute [semwalk] noDivSO_envGuard
theorem noDivSO_envEffects (a : FnAttrs) (args held frags roots scan : List BlockId)
    (live : Nat → Bool) (lim : Option Nat) :
    NoDivSO P (envEffects a args held frags roots scan live lim) o := by
  unfold envEffects; nodivso
attribute [semwalk] noDivSO_envEffects
theorem noDivSO_envHold (first inits : Bool) (ps : List ParamAttrs) (args : List Val) :
    NoDivSO P (envHold first inits ps args : M Unit) o := by
  unfold envHold; nodivso
theorem noDivSO_envRelease (ps : List ParamAttrs) (args : List Val) (mem : MemEffects) :
    NoDivSO P (envRelease ps args mem : M Unit) o := by
  unfold envRelease; nodivso
theorem noDivSO_envTargets : NoDivSO P (envTargets : M (List FnId)) o := by
  unfold envTargets; nodivso
attribute [semwalk] noDivSO_envHold noDivSO_envRelease noDivSO_envTargets
theorem noDivSO_freshEnvBlock (kind size c al : Nat) (esc z : Bool) (fill : Option Nat) :
    NoDivSO P (freshEnvBlock kind size c al esc z fill) o := by
  unfold freshEnvBlock; nodivso
attribute [semwalk] noDivSO_freshEnvBlock
theorem noDivSO_envPtr : NoDivSO P envPtr o := by unfold envPtr; nodivso
attribute [semwalk] noDivSO_envPtr
theorem noDivSO_envVal (ptrOk : Bool) (a : ParamAttrs) (t : Ty) :
    NoDivSO P (envVal ptrOk a t) o := by
  cases t <;> simp only [envVal] <;> nodivso
attribute [semwalk] noDivSO_envVal
theorem noDivSO_envResult (fa : FnAttrs) (args : List Val) (ra : ParamAttrs) (t : Ty) :
    NoDivSO P (envResult fa args ra t) o := by
  unfold envResult; split <;> nodivso
attribute [semwalk] noDivSO_envResult
theorem noDivSO_checkEnvRead (s₁ : St) (b : BlockId) (size : Nat) (cands full : List (List Root)) :
    NoDivSO P (checkEnvRead s₁ b size cands full) o := by
  unfold checkEnvRead; simp only [checkForeign_mem]; nodivso
attribute [semwalk] noDivSO_checkEnvRead
theorem noDivSO_checkEnvReads (s : St) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val)
    (loads : List Ptr) (after : Mem) : NoDivSO P (checkEnvReads s eff ps args loads after) o := by
  unfold checkEnvReads; nodivso
attribute [semwalk] noDivSO_checkEnvReads
theorem noDivSO_checkEnvStep (a : FnAttrs) (ps : List ParamAttrs) (args : List Val)
    (before after : Mem) : NoDivSO P (checkEnvStep a ps args before after) o := by
  unfold checkEnvStep
  simp only [HeapReg.freeNote_mem, HeapReg.envNote_mem, pure_bind]; nodivso
theorem noDivSO_envExcEffects (a : FnAttrs) (args frags : List BlockId) (lim : Option Nat) :
    NoDivSO P (envExcEffects a args frags lim) o := by
  unfold envExcEffects; nodivso
theorem noDivSO_envErrnoEffect (a : FnAttrs) : NoDivSO P (envErrnoEffect a) o := by
  unfold envErrnoEffect; nodivso
attribute [semwalk] noDivSO_checkEnvStep noDivSO_envExcEffects noDivSO_envErrnoEffect
theorem noDivSO_beginExit (e : EnvFrame) (how : EnvExit) : NoDivSO P (beginExit e how) o := by
  unfold beginExit; nodivso
theorem noDivSO_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    NoDivSO P (exitStep m e how) o := by
  unfold exitStep; nodivso
  all_goals exact noDivSO_throw (handlerRefusal_ne_stackOverflow _)
attribute [semwalk] noDivSO_beginExit noDivSO_exitStep
/-- **One environment action terminates and raises no `stackOverflow`**: an environment that
spins or calls back does so as further machine steps (`.inl (.env e)`, a returned call), never
inside the step, and a callback's frame push is the next machine step's. -/
theorem noDivSO_firstChecks (dc : Decl) (e : EnvFrame) : NoDivSO P (e.firstChecks dc) o := by
  unfold EnvFrame.firstChecks; nodivso
attribute [semwalk] noDivSO_firstChecks
theorem noDivSO_envFrameStep (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    NoDivSO P (EnvFrame.step cfg m dc e) o := by
  unfold EnvFrame.step; simp only [wholeMem_mem]; nodivso
attribute [semwalk] noDivSO_envFrameStep
/-- **Handing a callback's result back to the environment terminates.** -/
theorem noDivSO_envFrameResume (e : EnvFrame) (r : Ret) : NoDivSO P (EnvFrame.resume e r) o := by
  cases r with
  | ret v => simp only [EnvFrame.resume, wholeMem_mem]; nodivso
  | unwind p => simp only [EnvFrame.resume]; nodivso

theorem noDivSO_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    NoDivSO P (builtinResult e dc args v) o := by
  unfold builtinResult; nodivso
theorem noDivSO_exitLimits (b : Bool) : NoDivSO P (exitLimits b : M Unit) o := by
  unfold exitLimits; nodivso
attribute [semwalk] noDivSO_exitLimits
theorem noDivSO_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (hx : NoDivSO P x o) : NoDivSO P (withLimits e x stays) o := by
  unfold withLimits; nodivso
attribute [semwalk] noDivSO_builtinResult noDivSO_withLimits

/-- **An environment frame's step terminates and raises no `stackOverflow`**, whatever the budget:
each environment action (docs: calls, "Environment actions and callbacks") is one terminating step,
spinning and callbacks are further machine steps, and it charges nothing (`envStep` ignores the
budget, `envStep_withBudget`). -/
theorem noDivSO_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    NoDivSO P (envStep cfg m e) o := by
  unfold envStep; nodivso

/-! ## Defined functions' frames: `fnStep`, `fnResume` -/

theorem noDivSO_popFrame : NoDivSO P popFrame o := by rw [popFrame_mem]; nodivso
attribute [semwalk] noDivSO_popFrame
theorem noDivSO_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    NoDivSO P (takeJump fn fr ρ vis pushed j) o := by
  unfold takeJump; nodivso
attribute [semwalk] noDivSO_takeJump
theorem noDivSO_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    NoDivSO P (c.resolve m ρ cl) o := by
  unfold Callee.resolve; nodivso
attribute [semwalk] noDivSO_resolve
theorem noDivSO_codeParamAttrs (m : Module) (c : Code) : NoDivSO P (c.paramAttrs m) o := by
  unfold Code.paramAttrs; nodivso
theorem noDivSO_codeRetAttrs (m : Module) (c : Code) : NoDivSO P (c.retAttrs m) o := by
  unfold Code.retAttrs; nodivso
attribute [semwalk] noDivSO_codeParamAttrs noDivSO_codeRetAttrs
theorem noDivSO_callTargetRetAttrs (m : Module) (t : CallTarget) :
    NoDivSO P (t.retAttrs m) o := by
  unfold CallTarget.retAttrs; nodivso
attribute [semwalk] noDivSO_callTargetRetAttrs
theorem noDivSO_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), NoDivSO P (checkCallArgs ρ ps i as) o
  | _, [] => by unfold checkCallArgs; nodivso
  | i, ⟨_, _, _⟩ :: as => by
    have ih := noDivSO_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; nodivso
theorem noDivSO_checkStoreBacks : ∀ xs : List ArgPre, NoDivSO P (checkStoreBacks xs) o
  | [] => by unfold checkStoreBacks; nodivso
  | .val _ :: xs => by have ih := noDivSO_checkStoreBacks xs; unfold checkStoreBacks; nodivso
  | .copy .. :: xs => by have ih := noDivSO_checkStoreBacks xs; unfold checkStoreBacks; nodivso
  | .storeBack .. :: xs => by have ih := noDivSO_checkStoreBacks xs; unfold checkStoreBacks; nodivso
  | .refused _ :: xs => by have ih := noDivSO_checkStoreBacks xs; unfold checkStoreBacks; nodivso
theorem noDivSO_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, NoDivSO P (raiseRefused pend xs) o
  | [] => by unfold raiseRefused; nodivso
  | .val _ :: xs => by have ih := noDivSO_raiseRefused pend xs; unfold raiseRefused; nodivso
  | .copy .. :: xs => by have ih := noDivSO_raiseRefused pend xs; unfold raiseRefused; nodivso
  | .storeBack .. :: xs => by have ih := noDivSO_raiseRefused pend xs; unfold raiseRefused; nodivso
  | .refused _ :: _ => by unfold raiseRefused; nodivso
theorem noDivSO_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, NoDivSO P (makeCopies pre xs) o
  | [] => by unfold makeCopies; nodivso
  | .val _ :: xs => by have ih := noDivSO_makeCopies pre xs; unfold makeCopies; nodivso
  | .copy .. :: xs => by
    have ih := noDivSO_makeCopies pre xs; unfold makeCopies; simp only [stackWrite_noteCopy]; nodivso
  | .storeBack .. :: xs => by have ih := noDivSO_makeCopies pre xs; unfold makeCopies; nodivso
  | .refused _ :: _ => by unfold makeCopies; nodivso
attribute [semwalk] noDivSO_checkCallArgs noDivSO_checkStoreBacks noDivSO_raiseRefused
  noDivSO_makeCopies
theorem noDivSO_chargeCopies (cfg : SemCfg) (n : Nat) :
    NoDivSO (cfg.budget = none) (chargeCopies cfg n) o := by
  unfold chargeCopies; simp only [stackWrite_charge]; nodivso
theorem noDivSO_releaseCopies (n : Nat) : NoDivSO P (releaseCopies n) o := by
  unfold releaseCopies; simp only [stackWrite_uncharge]; nodivso
attribute [semwalk] noDivSO_chargeCopies noDivSO_releaseCopies
theorem noDivSO_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) :
    NoDivSO (cfg.budget = none) (evalCallArgs cfg n ρ ps i as pend) o := by
  unfold evalCallArgs; nodivso
attribute [semwalk] noDivSO_evalCallArgs
theorem noDivSO_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), NoDivSO P (checkReturnedArgs ret v as xs) o
  | [], _ => by unfold checkReturnedArgs; nodivso
  | _ :: _, [] => by unfold checkReturnedArgs; nodivso
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := noDivSO_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; nodivso
attribute [semwalk] noDivSO_checkReturnedArgs
theorem noDivSO_unwindArgs : ∀ (as : List Arg) (xs : List Val), NoDivSO P (unwindArgs as xs) o
  | [], _ => by unfold unwindArgs; nodivso
  | _ :: _, [] => by unfold unwindArgs; nodivso
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := noDivSO_unwindArgs as xs
    unfold unwindArgs; nodivso
attribute [semwalk] noDivSO_unwindArgs
theorem noDivSO_unwindCopies : ∀ (as : List Arg) (xs : List Val), NoDivSO P (unwindCopies as xs) o
  | [], _ => by unfold unwindCopies; nodivso
  | _ :: _, [] => by unfold unwindCopies; nodivso
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := noDivSO_unwindCopies as xs
    unfold unwindCopies; nodivso
attribute [semwalk] noDivSO_unwindCopies
theorem noDivSO_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : NoDivSO P (callResult c cr args v late) o := by
  unfold callResult; nodivso
attribute [semwalk] noDivSO_callResult
theorem noDivSO_syncCheck (a : Atomic) : NoDivSO P (syncCheck a) o := by
  unfold syncCheck; nodivso
attribute [semwalk] noDivSO_syncCheck
theorem noDivSO_checkInstEffect (ρ : Env) (i : Inst) : NoDivSO P (checkInstEffect ρ i) o := by
  unfold checkInstEffect; nodivso
attribute [semwalk] noDivSO_checkInstEffect
theorem noDivSO_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    NoDivSO P (checkCasWrite ρ i v) o := by
  unfold checkCasWrite; nodivso
attribute [semwalk] noDivSO_checkCasWrite
theorem noDivSO_nosyncLate (m : Module) (i : Inst) : NoDivSO P (nosyncLate m i) o := by
  unfold nosyncLate; nodivso
attribute [semwalk] noDivSO_nosyncLate
theorem noDivSO_hideByval (fn : Func) (ρ : Env) (h : Bool) : NoDivSO P (hideByval fn ρ h) o := by
  unfold hideByval; nodivso
attribute [semwalk] noDivSO_hideByval
theorem noDivSO_markNoModRef (h : Bool) : NoDivSO P (markNoModRef h) o := by
  unfold markNoModRef; nodivso
attribute [semwalk] noDivSO_markNoModRef
theorem noDivSO_hideFrame (fn : Func) (ρ : Env) (h : Bool) : NoDivSO P (hideFrame fn ρ h) o := by
  unfold hideFrame; nodivso
attribute [semwalk] noDivSO_hideFrame
theorem noDivSO_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    NoDivSO P (vaTailTag fn ρ tl i args : M Unit) o := by
  unfold vaTailTag; nodivso
attribute [semwalk] noDivSO_vaTailTag
theorem noDivSO_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    NoDivSO P (vaNoteCall fty code args : M Unit) o := by
  unfold vaNoteCall; nodivso
theorem noDivSO_vaExit (fn : Func) : NoDivSO P (vaExit fn : M Unit) o := by
  unfold vaExit; nodivso
attribute [semwalk] noDivSO_vaNoteCall noDivSO_vaExit
set_option maxHeartbeats 2000000 in
theorem noDivSO_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    NoDivSO (cfg.budget = none) (beginCall cfg m fn ρ c) o := by
  unfold beginCall; nodivso
theorem noDivSO_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat) (n : Opd)
    (al : Nat) : NoDivSO (cfg.budget = none) (allocaStep cfg ρ st sd t cw n al) o := by
  unfold allocaStep; simp only [stackWrite_charge]; nodivso
theorem noDivSO_leave (fn : Func) (ρ : Env) (r : Ret) : NoDivSO P (leave fn ρ r) o := by
  unfold leave; nodivso
attribute [semwalk] noDivSO_beginCall noDivSO_allocaStep noDivSO_leave
/-- **One instruction or terminator terminates, and raises no `stackOverflow` without a
budget**: a call is returned to the machine, never run inside the step (call-freeness), nothing in
the step iterates (loop-freeness), and its only charges are an `alloca`'s and a call's `byval`
copies'. -/
theorem noDivSO_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    NoDivSO (cfg.budget = none) (fnStep cfg m fr) o := by
  unfold fnStep; nodivso
theorem noDivSO_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    NoDivSO P (padFor m fn k e) o := by
  unfold padFor; nodivso
attribute [semwalk] noDivSO_padFor
/-- **Taking a callee's result back terminates.** -/
theorem noDivSO_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    NoDivSO P (fnResume m fr r) o := by
  unfold fnResume; nodivso

/-! ## Every machine step -/

/-- **Every machine step terminates, and without a budget raises no `stackOverflow`**: `init`,
`fstep` and `resume` of `sem cfg m`, wrapped by `mstep`. -/
theorem noDivSO_mstep (cfg : SemCfg) (m : Module) :
    ∀ x : MState CallTarget CallFrame Ret, NoDivSO (cfg.budget = none) (mstep (sem cfg m) x) o
  | .call c _ => by rw [mstep_call]; exact noDivSO_map _ (noDivSO_init cfg m c)
  | .exec (.fn fr) _ => by rw [mstep_exec]; exact noDivSO_map _ (noDivSO_fnStep cfg m fr)
  | .exec (.env e) _ => by rw [mstep_exec]; exact noDivSO_map _ (noDivSO_envStep cfg m e)
  | .ret _ [] => by rw [mstep_ret_nil]; exact noDivSO_pure _
  | .ret r (.fn fr :: _) => by rw [mstep_ret_cons]; exact noDivSO_map _ (noDivSO_fnResume m fr r)
  | .ret r (.env e :: _) => by
    rw [mstep_ret_cons]; exact noDivSO_map _ (noDivSO_envFrameResume e r)

end NoDivSO

/-! ## The two properties, as projections -/

/-- **FVM's rule 2 holds for the LLVM frames** (docs: what LLVM2Lean takes from FVM, "Each frame
step terminates"): for every configuration and module, `init`, `fstep` and `resume` terminate at
every oracle and from every state. -/
theorem sem_total (cfg : SemCfg) (m : Module) : (sem cfg m).PrimsNoDivAll where
  init c _ := (noDivSO_init cfg m c).1
  fstep
    | .fn fr, _ => (noDivSO_fnStep cfg m fr).1
    | .env e, _ => (noDivSO_envStep (P := True) cfg m e).1
  resume
    | .fn fr, r, _ => (noDivSO_fnResume (P := True) m fr r).1
    | .env e, r, _ => (noDivSO_envFrameResume (P := True) e r).1

/-- **Without a budget no machine step raises `stackOverflow`**, at any oracle and from any
state: `init`, `fstep` and `resume` of `sem cfg m`, wrapped by `mstep`. -/
theorem noSO_mstep {cfg : SemCfg} (hcfg : cfg.budget = none) (m : Module) :
    ∀ x : MState CallTarget CallFrame Ret, NoSO (mstep (sem cfg m) x) :=
  fun x => NoSO.of_noSOAt fun o => (noDivSO_mstep (o := o) cfg m x).2 hcfg

/-! ## Consequences of rule 2 -/

open Std.WP

/-- The configuration step of the LLVM machine never diverges (`StepNoDiv`): the executable driver
(`Exec.loop`) never reports `Halt.stuck`. -/
theorem machineT_total (cfg : SemCfg) (m : Module) (o : Orc) : StepNoDiv (machineT cfg m o) := by
  unfold machineT; rw [SemM.cstep_mstep_at]; exact SemT.stepNoDiv_mstep ((sem_total cfg m).at o)

/-- **The executable driver never reports a diverging step** on the LLVM machine: `Halt.stuck`
(rendered `crash` by `llvm2lean-run`) is unreachable, by rule 2. -/
theorem loop_ne_stuck {O : Type} (cfg : SemCfg) (m : Module) (o : Orc)
    (tap : O → MCfg → List Event → O) :
    ∀ (n : Nat) (acc : Array Event) (o₀ : O) (x : MCfg) (evs : Array Event) (o' : O),
      Exec.loop (machineT cfg m o) id tap n acc o₀ x ≠ (.stuck evs, o')
  | 0, _, _, _, _, _ => by simp [Exec.loop]
  | n + 1, acc, o₀, x, evs, o' => by
    obtain ⟨l, y, h⟩ := machineT_total cfg m o x
    simp only [Exec.loop, h]
    rcases y with x' | y
    · exact loop_ne_stuck cfg m o tap n _ _ x' evs o'
    · simp

/-- **The LLVM machine is the run of its step sequence** at fixed oracles (adequacy, docs:
semantics, "The explicit-stack machine"). -/
theorem llvm_runM_run_eq (cfg : SemCfg) (m : Module) (o : Orc)
    (s : MState CallTarget CallFrame Ret) (s₀ : St) :
    (runM (sem cfg m) s).run o s₀ = (SemM.machineStep (sem cfg m) o).run (s, s₀) := by
  rw [SemM.machineStep_at, SemM.run_eq_semB, runM_run_reader]
  exact SemT.runM_run_eq ((sem_total cfg m).at o) s s₀

/-- **The reference semantics of a call is the run of the machine's step sequence.** -/
theorem llvm_callBig_run_eq (cfg : SemCfg) (m : Module) (o : Orc) (c : CallTarget) (s₀ : St) :
    (Module.call cfg m c).run o s₀ = (SemM.machineStep (sem cfg m) o).run (.call c [], s₀) := by
  unfold Module.call; rw [SemM.machineStep_at, SemM.run_eq_semB, callBig_run_reader]
  exact SemT.callBig_run_eq ((sem_total cfg m).at o) c s₀

/-- **Classification of LLVM calls** (docs: semantics, "The explicit-stack machine"): at fixed
oracles every call halts with its trace, or diverges with a finite trace (the frame-blind
`mustprogress` violation), or diverges with an infinite trace. -/
theorem llvm_callBig_classify (cfg : SemCfg) (m : Module) (o : Orc) (c : CallTarget)
    (s₀ : St) :
    (∃ t r, (Module.call cfg m c).run o s₀ = .ret t r ∧
      (SemM.machineStep (sem cfg m) o).Halts (.call c [], s₀) t r) ∨
    (∃ t, (Module.call cfg m c).run o s₀ = .div (Str.ofList t) ∧
      (SemM.machineStep (sem cfg m) o).ReachesSilentDiv (.call c [], s₀)) ∨
    (∃ u, (Module.call cfg m c).run o s₀ = .div u ∧ (∀ n, u n ≠ none) ∧
      ¬ (SemM.machineStep (sem cfg m) o).ReachesSilentDiv (.call c [], s₀)) := by
  unfold Module.call; rw [SemM.machineStep_at, SemM.run_eq_semB, callBig_run_reader]
  exact SemT.callBig_classify ((sem_total cfg m).at o) c s₀

/-- **The frame-blind `mustprogress` violation of an LLVM call is divergence with a finite
trace.** -/
theorem llvm_callBig_mp_iff_finite (cfg : SemCfg) (m : Module) (o : Orc) (c : CallTarget)
    (s₀ : St) : (SemM.machineStep (sem cfg m) o).ReachesSilentDiv (.call c [], s₀) ↔
      ∃ t, (Module.call cfg m c).run o s₀ = .div (Str.ofList t) := by
  unfold Module.call; rw [SemM.machineStep_at, SemM.run_eq_semB, callBig_run_reader]
  exact SemT.callBig_reachesSilentDiv_iff_finite ((sem_total cfg m).at o) c s₀

/-- **No frame-blind violation, as a `wp` on the reference semantics** with divergence
postcondition `DivPost.eventful` (what `vcgen` users prove, with a measure). -/
theorem llvm_callBig_noMP_iff_wp (cfg : SemCfg) (m : Module) (o : Orc) (c : CallTarget)
    (s₀ : St) : ¬ (SemM.machineStep (sem cfg m) o).ReachesSilentDiv (.call c [], s₀) ↔
      wp (callBig (sem cfg m) c) (fun _ _ _ _ => True)
        ((fun _ _ _ => True), DivPost.eventful) o s₀ [] := by
  rw [SemM.machineStep_at, SemT.callBig_not_reachesSilentDiv_iff_wp ((sem_total cfg m).at o),
    ← callBig_run_reader]
  exact Iff.rfl

/-- **An LLVM call diverges iff its step sequence is infinite**: no step hides a divergence, so the
events of a diverging callee are kept. -/
theorem llvm_callBig_div_iff (cfg : SemCfg) (m : Module) (o : Orc) (c : CallTarget) (s₀ : St) :
    (∃ u, (Module.call cfg m c).run o s₀ = .div u) ↔
      (SemM.machineStep (sem cfg m) o).Diverges (.call c [], s₀) := by
  unfold Module.call; rw [SemM.machineStep_at, SemM.run_eq_semB, callBig_run_reader]
  exact SemT.callBig_div_iff ((sem_total cfg m).at o) c s₀

end LLVM2Lean.IR
