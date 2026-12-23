import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Sound.Logic
import LLVM2Lean.IR.Sem.RunSimp
import FVM.Core.Effects.Fixes

/-!
# A defined function's primitives keep the OS state

The first half of the walk `Fixes StG.os` (`IR/Spec/KeepsOs.lean`): the primitives of a defined
function's frame (`init`, `fnStep`, `fnResume`) and module initialisation (`initModule`) keep the
process's OS state, one lemma per definition, each by unfolding the definition and walking its
body with the tactic `keepsOs` (`semwalk`, the side goal of a `modify` closed by `rfl` on the
setters of the other fields). The list and its order are those of the exit-state walk
(`IR/Spec/Run.lean`), at the whole memory (`H = Mem`): the semantics writes the OS state only
through the heap's OS requests (`LHeap.osReq`), which no definition here reaches but the raw
entry, an intrinsic (`Sys.raw`): the lemmas of the intrinsics, of a call's start and of the step
take the hypothesis that the call, or the module (`Module.noOsCalls`), makes no system call.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

section KeepsOs

variable {α β γ : Type}

/-- Prove `Fixes StG.os x` by walking `x` (`semwalk`, `FVM/Core/Effects/Walk.lean`) down to
registered leaves (`@[semwalk]`), state updates (`modify f` and the oracle reads, with the side
goal that they keep the OS state, closed by `rfl` on the setters of the other fields) and
hypotheses. Goals it cannot decompose are left open. -/
macro "keepsOs" : tactic => `(tactic| semwalk (disch := rfl))

/-! ## A defined function's primitives keep the OS state

One lemma per definition, bottom-up, in the order of `IR/Spec/Run.lean`'s exit-state walk. -/

/-! ### State, memory and outcomes -/

theorem keepsOs_liftExcept (e : Except Outcome α) : Fixes StG.os (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keepsOs
theorem keepsOs_ub (why : String) : Fixes StG.os (ub why : M α) := Fixes.throw' _
theorem keepsOs_unsupported (w : String) : Fixes StG.os (unsupported w : M α) := Fixes.throw' _
theorem keepsOs_throwIllFormed (w : String) : Fixes StG.os (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem keepsOs_getMem : Fixes StG.os getMem := by unfold getMem; keepsOs
theorem keepsOs_getAddrs : Fixes StG.os getAddrs := by unfold getAddrs; keepsOs
theorem keepsOs_setMem (mm : Mem) : Fixes StG.os (setMem mm) := by unfold setMem; keepsOs

attribute [semwalk] keepsOs_liftExcept keepsOs_ub keepsOs_unsupported keepsOs_throwIllFormed
  keepsOs_getMem
attribute [semwalk] keepsOs_getAddrs keepsOs_setMem
/-- A memory operation changes the memory only (`setMem`). -/
theorem keepsOs_memRead (f : Mem → Except Outcome α) : Fixes StG.os (memRead f) := by
  unfold memRead; keepsOs
theorem keepsOs_memWrite (f : Mem → Except Outcome Mem) : Fixes StG.os (memWrite f) := by
  unfold memWrite; keepsOs
theorem keepsOs_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes StG.os (liftMem f) := by
  unfold liftMem; keepsOs
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem keepsOs_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes StG.os (stackWrite f : M Unit) := by
  unfold stackWrite; keepsOs

attribute [semwalk] keepsOs_memRead keepsOs_memWrite keepsOs_liftMem keepsOs_stackWrite
/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem keepsOs_access {β : Type} (r : CReq β) : Fixes StG.os (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact keepsOs_memRead _ | exact keepsOs_memWrite _
    | exact keepsOs_liftMem _ | exact Fixes.pure' _
    | (split <;> exact keepsOs_memWrite _)

attribute [semwalk] keepsOs_access

/-- The OS requests that read only keep the OS state (`osReqPlain`, the requests at `Mem`): a read
of the state and a lock-free read of a word, what a built-in that reads where a descriptor leads
issues. The other requests write it. -/
theorem keepsOs_osReqGet : Fixes StG.os (LHeap.osReq (H := Mem) w .get) := by
  show Fixes StG.os (osReqPlain .get); unfold osReqPlain; keepsOs
theorem keepsOs_osReqPeek (x : OS.Word) (o : Memory.WeakModels.C11Ord) :
    Fixes StG.os (LHeap.osReq (H := Mem) w (.peek x o)) := by
  show Fixes StG.os (osReqPlain (.peek x o)); unfold osReqPlain; keepsOs

attribute [semwalk] keepsOs_osReqGet keepsOs_osReqPeek

/-! ### Activation limits (`Sem/State.lean`) -/

theorem keepsOs_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.os (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keepsOs
theorem keepsOs_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes StG.os (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keepsOs
theorem keepsOs_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes StG.os (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> keepsOs
attribute [semwalk] keepsOs_checkEffect keepsOs_checkFree keepsOs_fnNofreeAfter
theorem keepsOs_checkRead (p : PPtr) (n : Nat) : Fixes StG.os (checkRead p n) := by
  unfold checkRead; keepsOs
theorem keepsOs_poisonInits (z : Option InitPz) : Fixes StG.os (poisonInits z) := by
  unfold poisonInits; split
  · keepsOs
  · split <;> keepsOs
theorem keepsOs_checkWrite (p : PPtr) (n : Nat) : Fixes StG.os (checkWrite p n) := by
  unfold checkWrite; keepsOs
attribute [semwalk] keepsOs_checkRead keepsOs_poisonInits keepsOs_checkWrite
theorem keepsOs_checkRmw (p : PPtr) (n : Nat) : Fixes StG.os (checkRmw p n) := by
  unfold checkRmw; keepsOs
attribute [semwalk] keepsOs_checkRmw
theorem keepsOs_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes StG.os (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; keepsOs
attribute [semwalk] keepsOs_checkAtomicRmw
theorem keepsOs_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes StG.os (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; keepsOs
attribute [semwalk] keepsOs_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem keepsOs_asInt (w : Nat) (v : Val) : Fixes StG.os (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keepsOs
attribute [semwalk] keepsOs_asInt
theorem keepsOs_asIntLanes (w : Nat) (v : Val) :
    Fixes StG.os (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keepsOs
theorem keepsOs_asPtr (v : Val) : Fixes StG.os (v.asPtr : M PPtr) := by unfold Val.asPtr; keepsOs
theorem keepsOs_asVec (v : Val) : Fixes StG.os (v.asVec : M (List Val)) := by
  unfold Val.asVec; keepsOs
theorem keepsOs_asAgg (v : Val) : Fixes StG.os (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keepsOs
theorem keepsOs_asBytes (v : Val) : Fixes StG.os (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keepsOs
theorem keepsOs_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes StG.os (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keepsOs

attribute [semwalk] keepsOs_asIntLanes keepsOs_asPtr keepsOs_asVec keepsOs_asAgg keepsOs_asBytes
  keepsOs_getDefined
theorem keepsOs_asCond (w : Nat) (why : String) (v : Val) :
    Fixes StG.os (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keepsOs
theorem keepsOs_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes StG.os (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keepsOs
theorem keepsOs_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes StG.os (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keepsOs

attribute [semwalk] keepsOs_asCond keepsOs_ibinRun keepsOs_runLanes
theorem keepsOs_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes StG.os (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keepsOs
theorem keepsOs_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes StG.os (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keepsOs
theorem keepsOs_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes StG.os (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keepsOs
theorem keepsOs_select1 (t : Ty) (c a b : Val) : Fixes StG.os (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keepsOs
attribute [semwalk] keepsOs_select1
theorem keepsOs_select (t : Ty) (c a b : Val) : Fixes StG.os (Val.select t c a b : M Val) := by
  unfold Val.select; keepsOs
theorem keepsOs_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes StG.os (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keepsOs
theorem keepsOs_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes StG.os (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keepsOs
theorem keepsOs_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes StG.os (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keepsOs
theorem keepsOs_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes StG.os (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keepsOs
  | v, i :: is => by unfold Val.extractValue; keepsOs; exact keepsOs_extractValue _ is
theorem keepsOs_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes StG.os (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keepsOs
  | v, e, i :: is => by unfold Val.insertValue; keepsOs; exact keepsOs_insertValue _ e is

attribute [semwalk] keepsOs_binOp keepsOs_icmp keepsOs_cast keepsOs_select keepsOs_extractElement
attribute [semwalk] keepsOs_insertElement keepsOs_shuffle keepsOs_extractValue keepsOs_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem keepsOs_bitLanes (w : Nat) (v : Val) : Fixes StG.os (v.bitLanes w) := by
  unfold Val.bitLanes; keepsOs
attribute [semwalk] keepsOs_bitLanes
theorem keepsOs_byteResolveR (b : Byte) : Fixes StG.os (b.resolveR) := by
  unfold Byte.resolveR; keepsOs
attribute [semwalk] keepsOs_byteResolveR
theorem keepsOs_bytesResolveR (bs : List Byte) : Fixes StG.os (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keepsOs
attribute [semwalk] keepsOs_bytesResolveR
theorem keepsOs_bytesCastR (t : Ty) (bs : List Byte) : Fixes StG.os (Bytes.castR t bs) := by
  unfold Bytes.castR; keepsOs
attribute [semwalk] keepsOs_bytesCastR
theorem keepsOs_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes StG.os (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keepsOs
attribute [semwalk] keepsOs_bitcastLanesVal
theorem keepsOs_bitcastVal (src dst : Ty) (v : Val) : Fixes StG.os (bitcastVal src dst v) := by
  unfold bitcastVal; keepsOs
attribute [semwalk] keepsOs_bitcastVal
theorem keepsOs_fixedR (p : PPtr) : Fixes StG.os (p.fixedR) := by
  unfold PPtr.fixedR; keepsOs
attribute [semwalk] keepsOs_fixedR
theorem keepsOs_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes StG.os (checkR p n a acc) := by
  unfold checkR; keepsOs
attribute [semwalk] keepsOs_checkR
theorem keepsOs_exposeR (q : Ptr) : Fixes StG.os (exposeR q : M Unit) := by
  rw [exposeR_mem]; keepsOs
attribute [semwalk] keepsOs_exposeR
theorem keepsOs_addrR (p : PPtr) : Fixes StG.os (p.addrR) := by
  unfold PPtr.addrR; keepsOs
attribute [semwalk] keepsOs_addrR
theorem keepsOs_castR (d : AddrSpace) (p : PPtr) : Fixes StG.os (p.castR d) := by
  unfold PPtr.castR; keepsOs
attribute [semwalk] keepsOs_castR
theorem keepsOs_toIntR (b : Nat) (p : PPtr) : Fixes StG.os (p.toIntR b) := by
  unfold PPtr.toIntR; keepsOs
attribute [semwalk] keepsOs_toIntR
theorem keepsOs_stampR (p : PPtr) : Fixes StG.os p.stampR := by
  unfold PPtr.stampR; keepsOs
attribute [semwalk] keepsOs_stampR
theorem keepsOs_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes StG.os (castVal op fl src dst v) := by
  unfold castVal; keepsOs
theorem keepsOs_asIdx (v : Val) : Fixes StG.os v.asIdx := by unfold Val.asIdx; keepsOs
theorem keepsOs_addrOf (w : String) (p : Option Ptr) : Fixes StG.os (addrOf w p) := by
  unfold addrOf; keepsOs

attribute [semwalk] keepsOs_castVal keepsOs_asIdx keepsOs_addrOf
/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem keepsOs_gepWalk (t : Ty) (is : List Int) : Fixes StG.os (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keepsOs
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keepsOs <;> exact ih _
attribute [semwalk] keepsOs_gepWalk
theorem keepsOs_gepTerms (t : Ty) (is : List Int) : Fixes StG.os (gepTerms t is) := by
  unfold gepTerms; keepsOs
theorem keepsOs_blockSize (b : BlockId) : Fixes StG.os (blockSize? b) := by
  unfold blockSize?; keepsOs
theorem keepsOs_blockAddr (b : BlockId) : Fixes StG.os (blockAddr? b) := by
  unfold blockAddr?; keepsOs
attribute [semwalk] keepsOs_gepTerms keepsOs_blockSize keepsOs_blockAddr
theorem keepsOs_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes StG.os (gep fl t base idxs as) := by
  unfold gep; keepsOs
attribute [semwalk] keepsOs_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem keepsOs_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes StG.os (provRes ρ sl v) := by
  unfold provRes; keepsOs
attribute [semwalk] keepsOs_provRes mutual
theorem keepsOs_constEval : ∀ c : Const, Fixes StG.os c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; keepsOs
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; keepsOs
  | .vec _ cs => by rw [Const.eval]; keepsOs; exact keepsOs_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; keepsOs; exact keepsOs_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; keepsOs; exact keepsOs_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (keepsOs_constEval a) fun _ =>
      Fixes.bind (keepsOs_constEval b) fun _ => keepsOs_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (keepsOs_constEval c) fun _ =>
      Fixes.bind (keepsOs_castVal _ _ _ _ _) fun _ => keepsOs_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; keepsOs
    all_goals first | exact keepsOs_constEval base | exact keepsOs_constEvalList idxs
theorem keepsOs_constEvalList : ∀ cs : List Const, Fixes StG.os (Const.evalList cs)
  | [] => by rw [Const.evalList]; keepsOs
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (keepsOs_constEval c) fun _ =>
      Fixes.bind (keepsOs_constEvalList cs) fun _ => Fixes.pure' _
end

theorem keepsOs_opdEval (ρ : Env) (a : Opd) : Fixes StG.os (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keepsOs
  | const c => exact keepsOs_constEval c
theorem keepsOs_opdEvalList (ρ : Env) (as : List Opd) : Fixes StG.os (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => keepsOs_opdEval ρ _)

attribute [semwalk] keepsOs_opdEval keepsOs_opdEvalList
theorem keepsOs_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.os (p.resolveR n al c) := by
  unfold PPtr.resolveR; keepsOs
attribute [semwalk] keepsOs_resolveR
theorem keepsOs_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.os (p.resolveP n c) := by
  unfold PPtr.resolveP; keepsOs
attribute [semwalk] keepsOs_resolveP

/-! ### Instructions -/

theorem keepsOs_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes StG.os (ptrIcmp p s a b) := by
  unfold ptrIcmp; keepsOs
attribute [semwalk] keepsOs_ptrIcmp
theorem keepsOs_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes StG.os (icmpVal p s t a b) := by
  unfold icmpVal; keepsOs
/-- One internal choice per leaf: recursion on the count. -/
theorem keepsOs_chooseInts : ∀ n, Fixes StG.os (chooseInts n)
  | 0 => by rw [chooseInts]; keepsOs
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keepsOs_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] keepsOs_chooseInts

/-! ### The C library's byte copies and the environment's answers

What the OS entry (`Sem/Sys/Ops.lean`) and the C library share: the checked reads and stores of
a buffer, and the environment's answers. The entry itself writes the OS state and is not walked. -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem keepsOs_libcBulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes StG.os (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; keepsOs
attribute [semwalk] keepsOs_libcBulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem keepsOs_libcCArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes StG.os (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; keepsOs
attribute [semwalk] keepsOs_libcCArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem keepsOs_libcAreaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes StG.os (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes; keepsOs
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem keepsOs_libcBarCheck (p : PPtr) (n : Nat) :
    Fixes StG.os (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; keepsOs
attribute [semwalk] keepsOs_libcAreaBytes keepsOs_libcBarCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem keepsOs_libcReadArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes StG.os (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; keepsOs
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem keepsOs_libcStoreBytes (d : PPtr) (bs : List UInt8) :
    Fixes StG.os (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes; keepsOs
attribute [semwalk] keepsOs_libcReadArea keepsOs_libcStoreBytes
/-- Environment answers (`chooseEnvs`): recursion on the count. -/
theorem keepsOs_chooseEnvs : ∀ n, Fixes StG.os (chooseEnvs n : M (List Nat))
  | 0 => by rw [chooseEnvs]; keepsOs
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keepsOs_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] keepsOs_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem keepsOs_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Fixes StG.os (f a)) :
    ∀ l : List γ, Fixes StG.os (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => keepsOs_forM hf l
attribute [semwalk] keepsOs_forM
theorem keepsOs_freezeVal (v : Val) : Fixes StG.os (freezeVal v) := by
  unfold freezeVal; keepsOs
theorem keepsOs_applyLeaf (md : ValMd) (v : Val) : Fixes StG.os (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keepsOs
attribute [semwalk] keepsOs_applyLeaf
theorem keepsOs_mdApply (md : ValMd) (v : Val) : Fixes StG.os (md.apply v) := by
  unfold ValMd.apply; keepsOs

attribute [semwalk] keepsOs_icmpVal keepsOs_freezeVal keepsOs_mdApply
theorem keepsOs_mdApplyPoison (md : ValMd) (v : Val) : Fixes StG.os (md.applyPoison v) := by
  unfold ValMd.applyPoison; keepsOs
attribute [semwalk] keepsOs_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem keepsOs_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes StG.os (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] keepsOs_decode
theorem keepsOs_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes StG.os (pick fp cs) := by
  unfold pick; keepsOs
attribute [semwalk] keepsOs_pick
theorem keepsOs_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.os (fbinVal fp op fl f a b) := by unfold fbinVal; keepsOs
theorem keepsOs_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes StG.os (fnegVal fp fl f a) := by unfold fnegVal; keepsOs
theorem keepsOs_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.os (fcmpVal p fl f a b) := by unfold fcmpVal; keepsOs
theorem keepsOs_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes StG.os (fcastVal fp op fl nn src dst v) := by unfold fcastVal; keepsOs
theorem keepsOs_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.os (fmaVal fp t a b c) := by
  unfold fmaVal; keepsOs
theorem keepsOs_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.os (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; keepsOs
attribute [semwalk] keepsOs_fbinVal keepsOs_fnegVal keepsOs_fcmpVal keepsOs_fcastVal keepsOs_fmaVal
attribute [semwalk] keepsOs_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem keepsOs_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes StG.os (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact keepsOs_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    keepsOs
attribute [semwalk] keepsOs_fbinCVal
theorem keepsOs_bitextractVal (t : Ty) (src off : Val) :
    Fixes StG.os (bitextractVal t src off) := by
  unfold bitextractVal; keepsOs
theorem keepsOs_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes StG.os (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keepsOs
attribute [semwalk] keepsOs_bitextractVal keepsOs_bitinsertVal
theorem keepsOs_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes StG.os (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keepsOs
attribute [semwalk] keepsOs_volatilePre
theorem keepsOs_cmpxchgCapture (t : Ty) (c r : Val) : Fixes StG.os (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; keepsOs
attribute [semwalk] keepsOs_cmpxchgCapture
theorem keepsOs_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes StG.os (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; keepsOs
attribute [semwalk] keepsOs_instExec

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem keepsOs_excBlock (what : String) (v : Val) : Fixes StG.os (Eh.excBlock what v) := by
  unfold Eh.excBlock; keepsOs
theorem keepsOs_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes StG.os (Eh.getField p off t) := by
  unfold Eh.getField; keepsOs
theorem keepsOs_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes StG.os (Eh.setField p off t v) := by
  unfold Eh.setField; keepsOs
attribute [semwalk] keepsOs_excBlock keepsOs_getField keepsOs_setField
theorem keepsOs_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes StG.os (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; keepsOs
attribute [semwalk] keepsOs_getPtrField
theorem keepsOs_thrownType (what : String) (p : Ptr) : Fixes StG.os (Eh.thrownType what p) := by
  unfold Eh.thrownType; keepsOs
theorem keepsOs_caught : Fixes StG.os Eh.caught := by unfold Eh.caught; keepsOs
theorem keepsOs_setCaught (e : List Ptr) : Fixes StG.os (Eh.setCaught e) := by
  unfold Eh.setCaught; keepsOs
theorem keepsOs_release (p : Ptr) : Fixes StG.os (Eh.release p) := by unfold Eh.release; keepsOs
attribute [semwalk] keepsOs_thrownType keepsOs_caught keepsOs_setCaught keepsOs_release
theorem keepsOs_allocate (n : Nat) : Fixes StG.os (Eh.allocate n) := by unfold Eh.allocate; keepsOs
theorem keepsOs_free (obj : Val) : Fixes StG.os (Eh.free obj) := by unfold Eh.free; keepsOs
theorem keepsOs_throw_ (obj tinfo dtor : Val) : Fixes StG.os (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; keepsOs
theorem keepsOs_getExceptionPtr (exn : Val) : Fixes StG.os (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; keepsOs
theorem keepsOs_beginCatch (exn : Val) : Fixes StG.os (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; keepsOs
theorem keepsOs_endCatch : Fixes StG.os Eh.endCatch := by unfold Eh.endCatch; keepsOs
attribute [semwalk] keepsOs_allocate keepsOs_free keepsOs_throw_ keepsOs_getExceptionPtr
  keepsOs_beginCatch
attribute [semwalk] keepsOs_endCatch
theorem keepsOs_typeidFor (tinfo : Val) : Fixes StG.os (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; keepsOs
theorem keepsOs_catches (m : Module) (h t : GlobalId) : Fixes StG.os (Eh.catches m h t) := by
  unfold Eh.catches; keepsOs
attribute [semwalk] keepsOs_typeidFor keepsOs_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem keepsOs_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes StG.os (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; keepsOs
  | .all :: _ => by rw [Eh.firstCatch]; keepsOs
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (keepsOs_catches m g t) fun b => by
      cases b
      · exact keepsOs_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] keepsOs_firstCatch
theorem keepsOs_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes StG.os (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> keepsOs
attribute [semwalk] keepsOs_adjustedFor
theorem keepsOs_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes StG.os (Eh.landing? m lp e) := by
  unfold Eh.landing?; keepsOs
theorem keepsOs_checkResume (e : Val) : Fixes StG.os (Eh.checkResume e) := by
  unfold Eh.checkResume; keepsOs
attribute [semwalk] keepsOs_checkResume keepsOs_landing?

/-! ### Intrinsics -/

theorem keepsOs_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes StG.os (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; keepsOs
attribute [semwalk] keepsOs_assumeAlignExec
theorem keepsOs_intLanes (t : Ty) (v : Val) : Fixes StG.os (intLanes t v) := by
  unfold intLanes; keepsOs
theorem keepsOs_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes StG.os (ofLanes w b xs) := by
  unfold ofLanes; keepsOs
attribute [semwalk] keepsOs_intLanes keepsOs_ofLanes
theorem keepsOs_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes StG.os (lanes1 t f a) := by
  unfold lanes1; keepsOs
theorem keepsOs_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes StG.os (lanes2 t f a b) := by
  unfold lanes2; keepsOs
theorem keepsOs_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w)
    (a b c : Val) :
    Fixes StG.os (lanes3 t f a b c) := by
  unfold lanes3; keepsOs
theorem keepsOs_immBool (v : Val) : Fixes StG.os (immBool v) := by unfold immBool; keepsOs
theorem keepsOs_memLen (w : Nat) (v : Val) : Fixes StG.os (memLen w v) := by unfold memLen; keepsOs

attribute [semwalk] keepsOs_lanes1 keepsOs_lanes2 keepsOs_lanes3 keepsOs_immBool keepsOs_memLen
theorem keepsOs_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes StG.os (checkInlineRanges i d s n) := by unfold checkInlineRanges; keepsOs
attribute [semwalk] keepsOs_checkInlineRanges
theorem keepsOs_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes StG.os (copyOverlapUB d s n) := by unfold copyOverlapUB; keepsOs
attribute [semwalk] keepsOs_copyOverlapUB
theorem keepsOs_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes StG.os (volatileBulk vol i d s n) := by unfold volatileBulk; keepsOs
attribute [semwalk] keepsOs_volatileBulk
theorem keepsOs_volatileAfter (vol : Bool) : Fixes StG.os (volatileAfter vol) := by
  unfold volatileAfter; keepsOs
attribute [semwalk] keepsOs_volatileAfter
/-- The variable argument intrinsics (`Sem/VaList.lean`); the first `va_start` makes
the areas (`vaAreas`, `vaBuild`). -/
theorem keepsOs_vaBuild (pr : VaPrep) : Fixes StG.os (vaBuild pr : M VaRec) := by
  unfold vaBuild; keepsOs
attribute [semwalk] keepsOs_vaBuild
theorem keepsOs_vaAreas : Fixes StG.os (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; keepsOs
theorem keepsOs_vaFill (p : Ptr) (bs : List Byte) : Fixes StG.os (vaFill p bs : M Unit) := by
  unfold vaFill; keepsOs
attribute [semwalk] keepsOs_vaAreas keepsOs_vaFill
theorem keepsOs_vaStartExec (p : Val) : Fixes StG.os (vaStartExec p : M Unit) := by
  unfold vaStartExec; keepsOs
theorem keepsOs_vaEndExec (p : Val) : Fixes StG.os (vaEndExec p : M Unit) := by
  unfold vaEndExec; keepsOs
theorem keepsOs_vaCopyBytes (d s : PPtr) : Fixes StG.os (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; keepsOs
attribute [semwalk] keepsOs_vaCopyBytes
theorem keepsOs_vaCopyExec (d s : Val) : Fixes StG.os (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; keepsOs
attribute [semwalk] keepsOs_vaStartExec keepsOs_vaEndExec keepsOs_vaCopyExec

/-- `keepsOs_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "keepsOs_intr" : tactic => `(tactic| (
  intro i hi; cases i <;>
    (delta Intrinsic.exec; simp only; keepsOs; all_goals simp [Intrinsic.callsOs] at hi)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem keepsOs_intrinsicExec_0 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec [] fty cfg) := by keepsOs_intr
theorem keepsOs_intrinsicExec_1 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec [a] fty cfg) := by keepsOs_intr
theorem keepsOs_intrinsicExec_2 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec [a, b] fty cfg) := by keepsOs_intr
theorem keepsOs_intrinsicExec_3 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec [a, b, c] fty cfg) := by keepsOs_intr
theorem keepsOs_intrinsicExec_4 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec [a, b, c, d] fty cfg) := by keepsOs_intr
theorem keepsOs_intrinsicExec_5 : ∀ i : Intrinsic, i.callsOs = false →
    Fixes StG.os (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by keepsOs_intr

end IntrShapes

/-- **An intrinsic keeps the OS state** unless it makes a system call (`Intrinsic.callsOs`): the
raw entry writes it (`Sys.raw`). -/
theorem keepsOs_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg)
    (hi : i.callsOs = false) : Fixes StG.os (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact keepsOs_intrinsicExec_0 i hi
  · exact keepsOs_intrinsicExec_1 i hi
  · exact keepsOs_intrinsicExec_2 i hi
  · exact keepsOs_intrinsicExec_3 i hi
  · exact keepsOs_intrinsicExec_4 i hi
  · exact keepsOs_intrinsicExec_5 i hi

/-! ### Setting up frames: `init` -/

/-- A computation after the lookup of a function keeps the OS state when it does on each of the
module's functions (a lookup that fails raises `illFormed`). -/
theorem keepsOs_func?_bind {β : Type} (m : Module) (f : FnId) {k : Func → M β}
    (hk : ∀ fn, m.funcs[f]? = some fn → Fixes StG.os (k fn)) :
    Fixes StG.os (m.func? f >>= k) := by
  unfold Module.func?
  split
  · next fn h => simpa only [pure_bind] using hk fn h
  · exact keepsOs_throwIllFormed _
/-- A computation after the lookup of a block keeps the OS state when it does on each of the
function's blocks. -/
theorem keepsOs_block?_bind {β : Type} (fn : Func) (l : Label) {k : Block → M β}
    (hk : ∀ b, fn.blocks[l]? = some b → Fixes StG.os (k b)) :
    Fixes StG.os (fn.block? l >>= k) := by
  unfold Func.block?
  split
  · next b h => simpa only [pure_bind] using hk b h
  · exact keepsOs_throwIllFormed _
/-- A `call` instruction of a module without system calls (`Module.noOsCalls`) calls no intrinsic
that makes one. -/
theorem Module.noOsCalls_call {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    {pc : Nat} {c : Call} (hc : b.insts[pc]? = some (.call c)) : c.callsOs = false := by
  unfold Module.noOsCalls at hm
  rw [Bool.and_eq_true] at hm
  have h := Array.all_eq_true_iff_forall_mem.mp hm.2 fn (Array.mem_of_getElem? hfn)
  have h := Array.all_eq_true_iff_forall_mem.mp h b (Array.mem_of_getElem? hb)
  rw [Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1 _ (List.mem_of_getElem? hc)
/-- An `invoke` of a module without system calls (`Module.noOsCalls`) calls no intrinsic that
makes one. -/
theorem Module.noOsCalls_invoke {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    (hfn : m.funcs[f]? = some fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    {c : Call} {n u : Jump} (ht : b.term = .invoke c n u) : c.callsOs = false := by
  unfold Module.noOsCalls at hm
  rw [Bool.and_eq_true] at hm
  have h := Array.all_eq_true_iff_forall_mem.mp hm.2 fn (Array.mem_of_getElem? hfn)
  have h := (Bool.and_eq_true _ _ ▸ Array.all_eq_true_iff_forall_mem.mp h b
    (Array.mem_of_getElem? hb)).2
  simpa [ht] using h
theorem keepsOs_func? (m : Module) (f : FnId) : Fixes StG.os (m.func? f) := by
  unfold Module.func?; keepsOs
theorem keepsOs_decl? (m : Module) (d : DeclId) : Fixes StG.os (m.decl? d) := by
  unfold Module.decl?; keepsOs
theorem keepsOs_block? (fn : Func) (l : Label) : Fixes StG.os (fn.block? l) := by
  unfold Func.block?; keepsOs
attribute [semwalk] keepsOs_func? keepsOs_decl? keepsOs_block?
theorem keepsOs_codeTy (m : Module) (c : Code) : Fixes StG.os (codeTy m c) := by
  unfold codeTy; keepsOs
attribute [semwalk] keepsOs_codeTy
theorem keepsOs_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.os (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; keepsOs
attribute [semwalk] keepsOs_checkDerefBytes
theorem keepsOs_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.os (checkAttrs what a v) := by
  unfold checkAttrs; keepsOs
attribute [semwalk] keepsOs_checkAttrs
theorem keepsOs_storeBackRead (p : Ptr) (n : Nat) : Fixes StG.os (storeBackRead p n) := by
  unfold storeBackRead; keepsOs
attribute [semwalk] keepsOs_storeBackRead
theorem keepsOs_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes StG.os (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; keepsOs
attribute [semwalk] keepsOs_byvalForbidden
theorem keepsOs_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes StG.os (abiCheck what as need p) := by
  unfold abiCheck; keepsOs
attribute [semwalk] keepsOs_abiCheck
theorem keepsOs_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes StG.os (checkDeref what d n v as pend) := by
  unfold checkDeref; keepsOs
attribute [semwalk] keepsOs_checkDeref
theorem keepsOs_poisonArg (n : Option Nat) (v : Val) : Fixes StG.os (poisonArg n v) := by
  unfold poisonArg; keepsOs
attribute [semwalk] keepsOs_poisonArg
theorem keepsOs_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.os (poisonParam a u x) := by
  unfold poisonParam; keepsOs
attribute [semwalk] keepsOs_poisonParam
theorem keepsOs_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.os (poisonRecorded i a u x) := by
  unfold poisonRecorded; keepsOs
attribute [semwalk] keepsOs_poisonRecorded
theorem keepsOs_freeCopy (v : Val) : Fixes StG.os (freeCopy v) := by
  unfold freeCopy; keepsOs
attribute [semwalk] keepsOs_freeCopy
theorem keepsOs_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.os (poisonDead a u x) := by
  unfold poisonDead; keepsOs
attribute [semwalk] keepsOs_poisonDead
theorem keepsOs_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.os (argAtExit a u x) := by
  unfold argAtExit; keepsOs
attribute [semwalk] keepsOs_argAtExit
/-- `List.foldlM` of steps that keep the OS state. -/
theorem keepsOs_foldlM {γ δ : Type} {f : γ → δ → M γ}
    (hf : ∀ a b, Fixes StG.os (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes StG.os (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => keepsOs_foldlM hf l c
theorem keepsOs_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes StG.os (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by keepsOs)) fun _ => ?_
  refine Fixes.bind (keepsOs_foldlM (fun _ _ => by keepsOs) _ _) fun _ => ?_
  keepsOs
attribute [semwalk] keepsOs_checkAttrsAll
theorem keepsOs_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.os (checkAbi what as v) := by
  unfold checkAbi; keepsOs
attribute [semwalk] keepsOs_checkAbi
theorem keepsOs_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.os (checkArg what as v) := by
  unfold checkArg; keepsOs
attribute [semwalk] keepsOs_checkArg
theorem keepsOs_pushAct (a : FnAttrs) : Fixes StG.os (pushAct a) := by
  unfold pushAct; keepsOs
attribute [semwalk] keepsOs_pushAct
theorem keepsOs_poisonInitializes (pr : ParamShadow) :
    Fixes StG.os (poisonInitializes pr) := by
  unfold poisonInitializes; keepsOs
theorem keepsOs_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    Fixes StG.os (bindRoots cfg eff ps args) := by
  unfold bindRoots; keepsOs
theorem keepsOs_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes StG.os (checkFinalize pr x) := by
  unfold checkFinalize; keepsOs
attribute [semwalk] keepsOs_checkFinalize
theorem keepsOs_finalizeInit (i : Nat) (x : Option Val) : Fixes StG.os (finalizeInit i x) := by
  unfold finalizeInit; keepsOs
attribute [semwalk] keepsOs_bindRoots keepsOs_finalizeInit
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem keepsOs_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes StG.os (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; keepsOs
  | _ :: ps, i => by
    rw [exitParams]
    have := keepsOs_exitParams fin u arg ps (i + 1)
    keepsOs
attribute [semwalk] keepsOs_exitParams
/-- The `norecurse` check walks the (finite) active call stack. -/
theorem keepsOs_enterActive (m : Module) (f : FnId) : Fixes StG.os (enterActive m f) := by
  unfold enterActive; keepsOs
attribute [semwalk] keepsOs_poisonInitializes keepsOs_enterActive
theorem keepsOs_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.os (initFn cfg m f args site) := by
  unfold initFn; keepsOs
attribute [semwalk] keepsOs_initFn
/-- A variadic definition's entry (`vaInit`): the extra arguments taken from the caller's
activation, their layout prepared and recorded. -/
theorem keepsOs_vaTakeCall :
    Fixes StG.os (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; keepsOs
theorem keepsOs_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes StG.os (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; keepsOs
attribute [semwalk] keepsOs_vaTakeCall keepsOs_vaPrep
theorem keepsOs_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.os (vaInit cfg m f args site) := by
  unfold vaInit; keepsOs
attribute [semwalk] keepsOs_vaInit
/-- **Setting up a frame keeps the OS state**: a defined function's activation, or an environment
frame (set up here, run by `envStep`). -/
theorem keepsOs_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes StG.os (init cfg m c) := by
  unfold init; keepsOs

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/

theorem keepsOs_popFrame : Fixes StG.os popFrame := by rw [popFrame_mem]; keepsOs
attribute [semwalk] keepsOs_popFrame
theorem keepsOs_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes StG.os (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; keepsOs
attribute [semwalk] keepsOs_takeJump
theorem keepsOs_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes StG.os (c.resolve m ρ cl) := by
  unfold Callee.resolve; keepsOs
attribute [semwalk] keepsOs_resolve
theorem keepsOs_codeParamAttrs (m : Module) (c : Code) : Fixes StG.os (c.paramAttrs m) := by
  unfold Code.paramAttrs; keepsOs
theorem keepsOs_codeRetAttrs (m : Module) (c : Code) : Fixes StG.os (c.retAttrs m) := by
  unfold Code.retAttrs; keepsOs
attribute [semwalk] keepsOs_codeParamAttrs keepsOs_codeRetAttrs
theorem keepsOs_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes StG.os (t.retAttrs m) := by
  unfold CallTarget.retAttrs; keepsOs
attribute [semwalk] keepsOs_callTargetRetAttrs
theorem keepsOs_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes StG.os (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; keepsOs
  | i, ⟨_, _, _⟩ :: as => by
    have ih := keepsOs_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; keepsOs
theorem keepsOs_checkStoreBacks : ∀ xs : List ArgPre, Fixes StG.os (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; keepsOs
  | .val _ :: xs => by have ih := keepsOs_checkStoreBacks xs; unfold checkStoreBacks; keepsOs
  | .copy .. :: xs => by have ih := keepsOs_checkStoreBacks xs; unfold checkStoreBacks; keepsOs
  | .storeBack .. :: xs => by have ih := keepsOs_checkStoreBacks xs; unfold checkStoreBacks; keepsOs
  | .refused _ :: xs => by have ih := keepsOs_checkStoreBacks xs; unfold checkStoreBacks; keepsOs
theorem keepsOs_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes StG.os (raiseRefused pend xs)
  | [] => by unfold raiseRefused; keepsOs
  | .val _ :: xs => by have ih := keepsOs_raiseRefused pend xs; unfold raiseRefused; keepsOs
  | .copy .. :: xs => by have ih := keepsOs_raiseRefused pend xs; unfold raiseRefused; keepsOs
  | .storeBack .. :: xs => by have ih := keepsOs_raiseRefused pend xs; unfold raiseRefused; keepsOs
  | .refused _ :: _ => by unfold raiseRefused; keepsOs
theorem keepsOs_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes StG.os (makeCopies pre xs)
  | [] => by unfold makeCopies; keepsOs
  | .val _ :: xs => by have ih := keepsOs_makeCopies pre xs; unfold makeCopies; keepsOs
  | .copy .. :: xs => by have ih := keepsOs_makeCopies pre xs; unfold makeCopies; keepsOs
  | .storeBack .. :: xs => by have ih := keepsOs_makeCopies pre xs; unfold makeCopies; keepsOs
  | .refused _ :: _ => by unfold makeCopies; keepsOs
attribute [semwalk] keepsOs_checkCallArgs keepsOs_checkStoreBacks keepsOs_raiseRefused
  keepsOs_makeCopies
theorem keepsOs_chargeCopies (cfg : SemCfg) (n : Nat) :
    Fixes StG.os (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; keepsOs
theorem keepsOs_releaseCopies (n : Nat) : Fixes StG.os (releaseCopies n : M Unit) := by
  unfold releaseCopies; keepsOs
attribute [semwalk] keepsOs_chargeCopies keepsOs_releaseCopies
theorem keepsOs_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes StG.os (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; keepsOs
attribute [semwalk] keepsOs_evalCallArgs
theorem keepsOs_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.os (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; keepsOs
  | _ :: _, [] => by unfold checkReturnedArgs; keepsOs
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsOs_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; keepsOs
attribute [semwalk] keepsOs_checkReturnedArgs
theorem keepsOs_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes StG.os (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; keepsOs
  | _ :: _, [] => by unfold unwindArgs; keepsOs
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsOs_unwindArgs as xs
    unfold unwindArgs; keepsOs
attribute [semwalk] keepsOs_unwindArgs
theorem keepsOs_unwindCopies :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.os (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; keepsOs
  | _ :: _, [] => by unfold unwindCopies; keepsOs
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keepsOs_unwindCopies as xs
    unfold unwindCopies; keepsOs
attribute [semwalk] keepsOs_unwindCopies
theorem keepsOs_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes StG.os (callResult c cr args v late) := by
  unfold callResult; keepsOs
attribute [semwalk] keepsOs_callResult
theorem keepsOs_syncCheck (a : Atomic) : Fixes StG.os (syncCheck a) := by
  unfold syncCheck; keepsOs
attribute [semwalk] keepsOs_syncCheck
theorem keepsOs_nosyncLate (m : Module) (i : Inst) : Fixes StG.os (nosyncLate m i) := by
  unfold nosyncLate; keepsOs
attribute [semwalk] keepsOs_nosyncLate
theorem keepsOs_checkInstEffect (ρ : Env) (i : Inst) : Fixes StG.os (checkInstEffect ρ i) := by
  unfold checkInstEffect; keepsOs
attribute [semwalk] keepsOs_checkInstEffect
theorem keepsOs_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes StG.os (checkCasWrite ρ i v) := by
  unfold checkCasWrite; keepsOs
attribute [semwalk] keepsOs_checkCasWrite
theorem keepsOs_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.os (hideByval fn ρ h) := by
  unfold hideByval; keepsOs
attribute [semwalk] keepsOs_hideByval
theorem keepsOs_markNoModRef (h : Bool) : Fixes StG.os (markNoModRef h) := by
  unfold markNoModRef; keepsOs
attribute [semwalk] keepsOs_markNoModRef
theorem keepsOs_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.os (hideFrame fn ρ h) := by
  unfold hideFrame; keepsOs
attribute [semwalk] keepsOs_hideFrame
theorem keepsOs_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes StG.os (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; keepsOs
attribute [semwalk] keepsOs_vaTailTag
theorem keepsOs_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes StG.os (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; keepsOs
theorem keepsOs_vaExit (fn : Func) : Fixes StG.os (vaExit fn : M Unit) := by
  unfold vaExit; keepsOs
attribute [semwalk] keepsOs_vaNoteCall keepsOs_vaExit
/-- The intrinsic a call without system calls (`Call.callsOs`) calls makes none. -/
theorem Call.callsOs_intrinsic {c : Call} {i : Intrinsic} (hc : c.callsOs = false)
    (h : c.callee = .intrinsic i) : i.callsOs = false := by
  simpa [Call.callsOs, h] using hc
/-- **A call's start keeps the OS state** unless it calls an intrinsic that makes a system call
(`Call.callsOs`). -/
theorem keepsOs_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (hc : c.callsOs = false) : Fixes StG.os (beginCall cfg m fn ρ c) := by
  unfold beginCall; keepsOs
  all_goals exact keepsOs_intrinsicExec _ _ _ _ (Call.callsOs_intrinsic hc ‹_›)
theorem keepsOs_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes StG.os (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; simp only [stackWrite_charge]; keepsOs
theorem keepsOs_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.os (leave fn ρ r) := by
  unfold leave; keepsOs
attribute [semwalk] keepsOs_allocaStep keepsOs_leave
/-- **One instruction or terminator keeps the OS state** in a module without system calls
(`Module.noOsCalls`): no instruction or terminator but a call of the raw entry reaches an OS
request. -/
theorem keepsOs_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) (hm : m.noOsCalls = true) :
    Fixes StG.os (fnStep cfg m fr) := by
  unfold fnStep
  refine keepsOs_func?_bind m fr.fn fun fn hfn => keepsOs_block?_bind fn fr.blk fun b hb => ?_
  keepsOs
  all_goals first
    | exact keepsOs_beginCall _ _ _ _ _ (Module.noOsCalls_call hm hfn hb ‹_›)
    | exact keepsOs_beginCall _ _ _ _ _ (Module.noOsCalls_invoke hm hfn hb ‹_›)
theorem keepsOs_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes StG.os (padFor m fn k e) := by
  unfold padFor; keepsOs
attribute [semwalk] keepsOs_padFor
/-- **Taking a callee's result back keeps the OS state.** -/
theorem keepsOs_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes StG.os (fnResume m fr r) := by
  unfold fnResume; keepsOs

/-! ### Module initialisation -/

/-- `allocCode n u` allocates code blocks: a loop over a range. -/
theorem keepsOs_allocCode (n : Nat) (u : Nat → Bool) : Fixes StG.os (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  keepsOs
attribute [semwalk] keepsOs_allocCode
/-- **Module initialisation keeps the OS state**: it allocates, fills the address table and writes
the initialisers. -/
theorem keepsOs_initModule (m : Module) : Fixes StG.os (initModule m) := by
  unfold initModule
  keepsOs
  -- the initialiser's value: `Const.eval` is no leaf of `keepsOs` (operands are, `keepsOs_opdEval`)
  exact keepsOs_constEval _

end KeepsOs

end LLVM2Lean.IR
