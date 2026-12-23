import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Sound.Logic
import LLVM2Lean.IR.Sem.RunSimp
import FVM.Core.Effects.Fixes

/-!
# The leaves of the walk `Fixes StG.sig`

The first part of the walk (`IR/Spec/KeepsSig.lean`): the leaves a defined function's primitives
share with the OS entry (`IR/Spec/KeepsSig/Sys.lean`), one lemma per definition, each by unfolding
the definition and walking its body with the tactic `keepsSig` (`semwalk`, the side goal of a
`modify` closed by `rfl` on the setters of the other fields). The list and its order are those of
`IR/Spec/KeepsOs/Fn.lean`, which are those of the exit-state walk (`IR/Spec/Run.lean`), at the
whole memory (`H = Mem`). Every OS request at `Mem` (`osReqPlain`) writes the OS state or nothing,
never the thread's signal state, so the requests are leaves too (`keepsSig_osReq`), and no
lemma here takes a hypothesis.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

section KeepsSig

variable {α β γ : Type}

/-- Prove `Fixes StG.sig x` by walking `x` (`semwalk`, `FVM/Core/Effects/Walk.lean`) down to
registered leaves (`@[semwalk]`), state updates (`modify f` and the oracle reads, with the side
goal that they keep the signal state, closed by `rfl` on the setters of the other fields) and
hypotheses. Goals it cannot decompose are left open. -/
macro "keepsSig" : tactic => `(tactic| semwalk (disch := rfl))

/-! ## The leaves keep the signal state

One lemma per definition, bottom-up, in the order of `IR/Spec/Run.lean`'s exit-state walk. -/

/-! ### State, memory and outcomes -/

theorem keepsSig_liftExcept (e : Except Outcome α) : Fixes StG.sig (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keepsSig
theorem keepsSig_ub (why : String) : Fixes StG.sig (ub why : M α) := Fixes.throw' _
theorem keepsSig_unsupported (w : String) : Fixes StG.sig (unsupported w : M α) := Fixes.throw' _
theorem keepsSig_throwIllFormed (w : String) : Fixes StG.sig (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem keepsSig_getMem : Fixes StG.sig getMem := by unfold getMem; keepsSig
theorem keepsSig_getAddrs : Fixes StG.sig getAddrs := by unfold getAddrs; keepsSig
theorem keepsSig_setMem (mm : Mem) : Fixes StG.sig (setMem mm) := by unfold setMem; keepsSig

attribute [semwalk] keepsSig_liftExcept keepsSig_ub keepsSig_unsupported keepsSig_throwIllFormed
  keepsSig_getMem
attribute [semwalk] keepsSig_getAddrs keepsSig_setMem
/-- A memory operation changes the memory only (`setMem`). -/
theorem keepsSig_memRead (f : Mem → Except Outcome α) : Fixes StG.sig (memRead f) := by
  unfold memRead; keepsSig
theorem keepsSig_memWrite (f : Mem → Except Outcome Mem) : Fixes StG.sig (memWrite f) := by
  unfold memWrite; keepsSig
theorem keepsSig_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes StG.sig (liftMem f) := by
  unfold liftMem; keepsSig
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem keepsSig_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes StG.sig (stackWrite f : M Unit) := by
  unfold stackWrite; keepsSig

attribute [semwalk] keepsSig_memRead keepsSig_memWrite keepsSig_liftMem keepsSig_stackWrite
/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem keepsSig_access {β : Type} (r : CReq β) : Fixes StG.sig (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact keepsSig_memRead _ | exact keepsSig_memWrite _
    | exact keepsSig_liftMem _ | exact Fixes.pure' _
    | (split <;> exact keepsSig_memWrite _)

attribute [semwalk] keepsSig_access

/-- **Every OS request keeps the signal state** (`osReqPlain`, the requests at `Mem`): they read
or write the OS state (`StG.setOs`) and nothing else. -/
theorem keepsSig_osReq {β : Type} (r : OSReq β) : Fixes StG.sig (LHeap.osReq (H := Mem) w r) := by
  show Fixes StG.sig (osReqPlain r)
  cases r <;> unfold osReqPlain <;> keepsSig

attribute [semwalk] keepsSig_osReq

/-! ### Activation limits (`Sem/State.lean`) -/

theorem keepsSig_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.sig (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keepsSig
theorem keepsSig_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes StG.sig (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keepsSig
theorem keepsSig_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes StG.sig (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> keepsSig
attribute [semwalk] keepsSig_checkEffect keepsSig_checkFree keepsSig_fnNofreeAfter
theorem keepsSig_checkRead (p : PPtr) (n : Nat) : Fixes StG.sig (checkRead p n) := by
  unfold checkRead; keepsSig
theorem keepsSig_poisonInits (z : Option InitPz) : Fixes StG.sig (poisonInits z) := by
  unfold poisonInits; split
  · keepsSig
  · split <;> keepsSig
theorem keepsSig_checkWrite (p : PPtr) (n : Nat) : Fixes StG.sig (checkWrite p n) := by
  unfold checkWrite; keepsSig
attribute [semwalk] keepsSig_checkRead keepsSig_poisonInits keepsSig_checkWrite
theorem keepsSig_checkRmw (p : PPtr) (n : Nat) : Fixes StG.sig (checkRmw p n) := by
  unfold checkRmw; keepsSig
attribute [semwalk] keepsSig_checkRmw
theorem keepsSig_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes StG.sig (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; keepsSig
attribute [semwalk] keepsSig_checkAtomicRmw
theorem keepsSig_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes StG.sig (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; keepsSig
attribute [semwalk] keepsSig_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem keepsSig_asInt (w : Nat) (v : Val) : Fixes StG.sig (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keepsSig
attribute [semwalk] keepsSig_asInt
theorem keepsSig_asIntLanes (w : Nat) (v : Val) :
    Fixes StG.sig (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keepsSig
theorem keepsSig_asPtr (v : Val) : Fixes StG.sig (v.asPtr : M PPtr) := by unfold Val.asPtr; keepsSig
theorem keepsSig_asVec (v : Val) : Fixes StG.sig (v.asVec : M (List Val)) := by
  unfold Val.asVec; keepsSig
theorem keepsSig_asAgg (v : Val) : Fixes StG.sig (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keepsSig
theorem keepsSig_asBytes (v : Val) : Fixes StG.sig (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keepsSig
theorem keepsSig_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes StG.sig (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keepsSig

attribute [semwalk] keepsSig_asIntLanes keepsSig_asPtr
attribute [semwalk] keepsSig_asVec keepsSig_asAgg keepsSig_asBytes
  keepsSig_getDefined
theorem keepsSig_asCond (w : Nat) (why : String) (v : Val) :
    Fixes StG.sig (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keepsSig
theorem keepsSig_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes StG.sig (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keepsSig
theorem keepsSig_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes StG.sig (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keepsSig

attribute [semwalk] keepsSig_asCond keepsSig_ibinRun keepsSig_runLanes
theorem keepsSig_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes StG.sig (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keepsSig
theorem keepsSig_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes StG.sig (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keepsSig
theorem keepsSig_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes StG.sig (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keepsSig
theorem keepsSig_select1 (t : Ty) (c a b : Val) : Fixes StG.sig (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keepsSig
attribute [semwalk] keepsSig_select1
theorem keepsSig_select (t : Ty) (c a b : Val) : Fixes StG.sig (Val.select t c a b : M Val) := by
  unfold Val.select; keepsSig
theorem keepsSig_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes StG.sig (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keepsSig
theorem keepsSig_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes StG.sig (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keepsSig
theorem keepsSig_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes StG.sig (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keepsSig
theorem keepsSig_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes StG.sig (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keepsSig
  | v, i :: is => by unfold Val.extractValue; keepsSig; exact keepsSig_extractValue _ is
theorem keepsSig_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes StG.sig (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keepsSig
  | v, e, i :: is => by unfold Val.insertValue; keepsSig; exact keepsSig_insertValue _ e is

attribute [semwalk] keepsSig_binOp keepsSig_icmp
attribute [semwalk] keepsSig_cast keepsSig_select keepsSig_extractElement
attribute [semwalk] keepsSig_insertElement keepsSig_shuffle
attribute [semwalk] keepsSig_extractValue keepsSig_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem keepsSig_bitLanes (w : Nat) (v : Val) : Fixes StG.sig (v.bitLanes w) := by
  unfold Val.bitLanes; keepsSig
attribute [semwalk] keepsSig_bitLanes
theorem keepsSig_byteResolveR (b : Byte) : Fixes StG.sig (b.resolveR) := by
  unfold Byte.resolveR; keepsSig
attribute [semwalk] keepsSig_byteResolveR
theorem keepsSig_bytesResolveR (bs : List Byte) : Fixes StG.sig (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keepsSig
attribute [semwalk] keepsSig_bytesResolveR
theorem keepsSig_bytesCastR (t : Ty) (bs : List Byte) : Fixes StG.sig (Bytes.castR t bs) := by
  unfold Bytes.castR; keepsSig
attribute [semwalk] keepsSig_bytesCastR
theorem keepsSig_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes StG.sig (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keepsSig
attribute [semwalk] keepsSig_bitcastLanesVal
theorem keepsSig_bitcastVal (src dst : Ty) (v : Val) : Fixes StG.sig (bitcastVal src dst v) := by
  unfold bitcastVal; keepsSig
attribute [semwalk] keepsSig_bitcastVal
theorem keepsSig_fixedR (p : PPtr) : Fixes StG.sig (p.fixedR) := by
  unfold PPtr.fixedR; keepsSig
attribute [semwalk] keepsSig_fixedR
theorem keepsSig_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes StG.sig (checkR p n a acc) := by
  unfold checkR; keepsSig
attribute [semwalk] keepsSig_checkR
theorem keepsSig_exposeR (q : Ptr) : Fixes StG.sig (exposeR q : M Unit) := by
  rw [exposeR_mem]; keepsSig
attribute [semwalk] keepsSig_exposeR
theorem keepsSig_addrR (p : PPtr) : Fixes StG.sig (p.addrR) := by
  unfold PPtr.addrR; keepsSig
attribute [semwalk] keepsSig_addrR
theorem keepsSig_castR (d : AddrSpace) (p : PPtr) : Fixes StG.sig (p.castR d) := by
  unfold PPtr.castR; keepsSig
attribute [semwalk] keepsSig_castR
theorem keepsSig_toIntR (b : Nat) (p : PPtr) : Fixes StG.sig (p.toIntR b) := by
  unfold PPtr.toIntR; keepsSig
attribute [semwalk] keepsSig_toIntR
theorem keepsSig_stampR (p : PPtr) : Fixes StG.sig p.stampR := by
  unfold PPtr.stampR; keepsSig
attribute [semwalk] keepsSig_stampR
theorem keepsSig_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes StG.sig (castVal op fl src dst v) := by
  unfold castVal; keepsSig
theorem keepsSig_asIdx (v : Val) : Fixes StG.sig v.asIdx := by unfold Val.asIdx; keepsSig
theorem keepsSig_addrOf (w : String) (p : Option Ptr) : Fixes StG.sig (addrOf w p) := by
  unfold addrOf; keepsSig

attribute [semwalk] keepsSig_castVal keepsSig_asIdx keepsSig_addrOf
/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem keepsSig_gepWalk (t : Ty) (is : List Int) : Fixes StG.sig (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keepsSig
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keepsSig <;> exact ih _
attribute [semwalk] keepsSig_gepWalk
theorem keepsSig_gepTerms (t : Ty) (is : List Int) : Fixes StG.sig (gepTerms t is) := by
  unfold gepTerms; keepsSig
theorem keepsSig_blockSize (b : BlockId) : Fixes StG.sig (blockSize? b) := by
  unfold blockSize?; keepsSig
theorem keepsSig_blockAddr (b : BlockId) : Fixes StG.sig (blockAddr? b) := by
  unfold blockAddr?; keepsSig
attribute [semwalk] keepsSig_gepTerms keepsSig_blockSize keepsSig_blockAddr
theorem keepsSig_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes StG.sig (gep fl t base idxs as) := by
  unfold gep; keepsSig
attribute [semwalk] keepsSig_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem keepsSig_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes StG.sig (provRes ρ sl v) := by
  unfold provRes; keepsSig
attribute [semwalk] keepsSig_provRes mutual
theorem keepsSig_constEval : ∀ c : Const, Fixes StG.sig c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; keepsSig
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; keepsSig
  | .vec _ cs => by rw [Const.eval]; keepsSig; exact keepsSig_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; keepsSig; exact keepsSig_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; keepsSig; exact keepsSig_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (keepsSig_constEval a) fun _ =>
      Fixes.bind (keepsSig_constEval b) fun _ => keepsSig_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (keepsSig_constEval c) fun _ =>
      Fixes.bind (keepsSig_castVal _ _ _ _ _) fun _ => keepsSig_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; keepsSig
    all_goals first | exact keepsSig_constEval base | exact keepsSig_constEvalList idxs
theorem keepsSig_constEvalList : ∀ cs : List Const, Fixes StG.sig (Const.evalList cs)
  | [] => by rw [Const.evalList]; keepsSig
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (keepsSig_constEval c) fun _ =>
      Fixes.bind (keepsSig_constEvalList cs) fun _ => Fixes.pure' _
end

theorem keepsSig_opdEval (ρ : Env) (a : Opd) : Fixes StG.sig (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keepsSig
  | const c => exact keepsSig_constEval c
theorem keepsSig_opdEvalList (ρ : Env) (as : List Opd) : Fixes StG.sig (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => keepsSig_opdEval ρ _)

attribute [semwalk] keepsSig_opdEval keepsSig_opdEvalList
theorem keepsSig_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.sig (p.resolveR n al c) := by
  unfold PPtr.resolveR; keepsSig
attribute [semwalk] keepsSig_resolveR
theorem keepsSig_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.sig (p.resolveP n c) := by
  unfold PPtr.resolveP; keepsSig
attribute [semwalk] keepsSig_resolveP

/-! ### Instructions -/

theorem keepsSig_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes StG.sig (ptrIcmp p s a b) := by
  unfold ptrIcmp; keepsSig
attribute [semwalk] keepsSig_ptrIcmp
theorem keepsSig_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes StG.sig (icmpVal p s t a b) := by
  unfold icmpVal; keepsSig
/-- One internal choice per leaf: recursion on the count. -/
theorem keepsSig_chooseInts : ∀ n, Fixes StG.sig (chooseInts n)
  | 0 => by rw [chooseInts]; keepsSig
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keepsSig_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] keepsSig_chooseInts

/-! ### The C library's byte copies and the environment's answers

What the OS entry (`Sem/Sys/Ops.lean`) and the C library share: the checked reads and stores of
a buffer, and the environment's answers. -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem keepsSig_libcBulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes StG.sig (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; keepsSig
attribute [semwalk] keepsSig_libcBulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem keepsSig_libcCArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes StG.sig (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; keepsSig
attribute [semwalk] keepsSig_libcCArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem keepsSig_libcAreaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes StG.sig (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes; keepsSig
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem keepsSig_libcBarCheck (p : PPtr) (n : Nat) :
    Fixes StG.sig (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; keepsSig
attribute [semwalk] keepsSig_libcAreaBytes keepsSig_libcBarCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem keepsSig_libcReadArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes StG.sig (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; keepsSig
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem keepsSig_libcStoreBytes (d : PPtr) (bs : List UInt8) :
    Fixes StG.sig (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes; keepsSig
attribute [semwalk] keepsSig_libcReadArea keepsSig_libcStoreBytes
/-- Environment answers (`chooseEnvs`): recursion on the count. -/
theorem keepsSig_chooseEnvs : ∀ n, Fixes StG.sig (chooseEnvs n : M (List Nat))
  | 0 => by rw [chooseEnvs]; keepsSig
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keepsSig_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] keepsSig_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem keepsSig_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Fixes StG.sig (f a)) :
    ∀ l : List γ, Fixes StG.sig (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => keepsSig_forM hf l
attribute [semwalk] keepsSig_forM
theorem keepsSig_freezeVal (v : Val) : Fixes StG.sig (freezeVal v) := by
  unfold freezeVal; keepsSig
theorem keepsSig_applyLeaf (md : ValMd) (v : Val) : Fixes StG.sig (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keepsSig
attribute [semwalk] keepsSig_applyLeaf
theorem keepsSig_mdApply (md : ValMd) (v : Val) : Fixes StG.sig (md.apply v) := by
  unfold ValMd.apply; keepsSig

attribute [semwalk] keepsSig_icmpVal keepsSig_freezeVal keepsSig_mdApply
theorem keepsSig_mdApplyPoison (md : ValMd) (v : Val) : Fixes StG.sig (md.applyPoison v) := by
  unfold ValMd.applyPoison; keepsSig
attribute [semwalk] keepsSig_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem keepsSig_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes StG.sig (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] keepsSig_decode
theorem keepsSig_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes StG.sig (pick fp cs) := by
  unfold pick; keepsSig
attribute [semwalk] keepsSig_pick
theorem keepsSig_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.sig (fbinVal fp op fl f a b) := by unfold fbinVal; keepsSig
theorem keepsSig_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes StG.sig (fnegVal fp fl f a) := by unfold fnegVal; keepsSig
theorem keepsSig_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.sig (fcmpVal p fl f a b) := by unfold fcmpVal; keepsSig
theorem keepsSig_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes StG.sig (fcastVal fp op fl nn src dst v) := by unfold fcastVal; keepsSig
theorem keepsSig_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.sig (fmaVal fp t a b c) := by
  unfold fmaVal; keepsSig
theorem keepsSig_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.sig (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; keepsSig
attribute [semwalk] keepsSig_fbinVal keepsSig_fnegVal
attribute [semwalk] keepsSig_fcmpVal keepsSig_fcastVal keepsSig_fmaVal
attribute [semwalk] keepsSig_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem keepsSig_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes StG.sig (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact keepsSig_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    keepsSig
attribute [semwalk] keepsSig_fbinCVal
theorem keepsSig_bitextractVal (t : Ty) (src off : Val) :
    Fixes StG.sig (bitextractVal t src off) := by
  unfold bitextractVal; keepsSig
theorem keepsSig_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes StG.sig (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keepsSig
attribute [semwalk] keepsSig_bitextractVal keepsSig_bitinsertVal
theorem keepsSig_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes StG.sig (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keepsSig
attribute [semwalk] keepsSig_volatilePre
theorem keepsSig_cmpxchgCapture (t : Ty) (c r : Val) : Fixes StG.sig (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; keepsSig
attribute [semwalk] keepsSig_cmpxchgCapture
theorem keepsSig_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes StG.sig (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; keepsSig
attribute [semwalk] keepsSig_instExec

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem keepsSig_excBlock (what : String) (v : Val) : Fixes StG.sig (Eh.excBlock what v) := by
  unfold Eh.excBlock; keepsSig
theorem keepsSig_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes StG.sig (Eh.getField p off t) := by
  unfold Eh.getField; keepsSig
theorem keepsSig_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes StG.sig (Eh.setField p off t v) := by
  unfold Eh.setField; keepsSig
attribute [semwalk] keepsSig_excBlock keepsSig_getField keepsSig_setField
theorem keepsSig_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes StG.sig (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; keepsSig
attribute [semwalk] keepsSig_getPtrField
theorem keepsSig_thrownType (what : String) (p : Ptr) : Fixes StG.sig (Eh.thrownType what p) := by
  unfold Eh.thrownType; keepsSig
theorem keepsSig_caught : Fixes StG.sig Eh.caught := by unfold Eh.caught; keepsSig
theorem keepsSig_setCaught (e : List Ptr) : Fixes StG.sig (Eh.setCaught e) := by
  unfold Eh.setCaught; keepsSig
theorem keepsSig_release (p : Ptr) : Fixes StG.sig (Eh.release p) := by unfold Eh.release; keepsSig
attribute [semwalk] keepsSig_thrownType keepsSig_caught keepsSig_setCaught keepsSig_release
theorem keepsSig_allocate (n : Nat) :
    Fixes StG.sig (Eh.allocate n) := by unfold Eh.allocate; keepsSig
theorem keepsSig_free (obj : Val) : Fixes StG.sig (Eh.free obj) := by unfold Eh.free; keepsSig
theorem keepsSig_throw_ (obj tinfo dtor : Val) : Fixes StG.sig (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; keepsSig
theorem keepsSig_getExceptionPtr (exn : Val) : Fixes StG.sig (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; keepsSig
theorem keepsSig_beginCatch (exn : Val) : Fixes StG.sig (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; keepsSig
theorem keepsSig_endCatch : Fixes StG.sig Eh.endCatch := by unfold Eh.endCatch; keepsSig
attribute [semwalk] keepsSig_allocate keepsSig_free keepsSig_throw_ keepsSig_getExceptionPtr
  keepsSig_beginCatch
attribute [semwalk] keepsSig_endCatch
theorem keepsSig_typeidFor (tinfo : Val) : Fixes StG.sig (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; keepsSig
theorem keepsSig_catches (m : Module) (h t : GlobalId) : Fixes StG.sig (Eh.catches m h t) := by
  unfold Eh.catches; keepsSig
attribute [semwalk] keepsSig_typeidFor keepsSig_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem keepsSig_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes StG.sig (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; keepsSig
  | .all :: _ => by rw [Eh.firstCatch]; keepsSig
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (keepsSig_catches m g t) fun b => by
      cases b
      · exact keepsSig_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] keepsSig_firstCatch
theorem keepsSig_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes StG.sig (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> keepsSig
attribute [semwalk] keepsSig_adjustedFor
theorem keepsSig_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes StG.sig (Eh.landing? m lp e) := by
  unfold Eh.landing?; keepsSig
theorem keepsSig_checkResume (e : Val) : Fixes StG.sig (Eh.checkResume e) := by
  unfold Eh.checkResume; keepsSig
attribute [semwalk] keepsSig_checkResume keepsSig_landing?

/-! ### Intrinsics -/

theorem keepsSig_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes StG.sig (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; keepsSig
attribute [semwalk] keepsSig_assumeAlignExec
theorem keepsSig_intLanes (t : Ty) (v : Val) : Fixes StG.sig (intLanes t v) := by
  unfold intLanes; keepsSig
theorem keepsSig_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes StG.sig (ofLanes w b xs) := by
  unfold ofLanes; keepsSig
attribute [semwalk] keepsSig_intLanes keepsSig_ofLanes
theorem keepsSig_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes StG.sig (lanes1 t f a) := by
  unfold lanes1; keepsSig
theorem keepsSig_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes StG.sig (lanes2 t f a b) := by
  unfold lanes2; keepsSig
theorem keepsSig_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w)
    (a b c : Val) :
    Fixes StG.sig (lanes3 t f a b c) := by
  unfold lanes3; keepsSig
theorem keepsSig_immBool (v : Val) : Fixes StG.sig (immBool v) := by unfold immBool; keepsSig
theorem keepsSig_memLen (w : Nat) (v : Val) :
    Fixes StG.sig (memLen w v) := by unfold memLen; keepsSig

attribute [semwalk] keepsSig_lanes1 keepsSig_lanes2 keepsSig_lanes3 keepsSig_immBool keepsSig_memLen
theorem keepsSig_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes StG.sig (checkInlineRanges i d s n) := by unfold checkInlineRanges; keepsSig
attribute [semwalk] keepsSig_checkInlineRanges
theorem keepsSig_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes StG.sig (copyOverlapUB d s n) := by unfold copyOverlapUB; keepsSig
attribute [semwalk] keepsSig_copyOverlapUB
theorem keepsSig_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes StG.sig (volatileBulk vol i d s n) := by unfold volatileBulk; keepsSig
attribute [semwalk] keepsSig_volatileBulk
theorem keepsSig_volatileAfter (vol : Bool) : Fixes StG.sig (volatileAfter vol) := by
  unfold volatileAfter; keepsSig
attribute [semwalk] keepsSig_volatileAfter
/-- The variable argument intrinsics (`Sem/VaList.lean`); the first `va_start` makes
the areas (`vaAreas`, `vaBuild`). -/
theorem keepsSig_vaBuild (pr : VaPrep) : Fixes StG.sig (vaBuild pr : M VaRec) := by
  unfold vaBuild; keepsSig
attribute [semwalk] keepsSig_vaBuild
theorem keepsSig_vaAreas : Fixes StG.sig (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; keepsSig
theorem keepsSig_vaFill (p : Ptr) (bs : List Byte) : Fixes StG.sig (vaFill p bs : M Unit) := by
  unfold vaFill; keepsSig
attribute [semwalk] keepsSig_vaAreas keepsSig_vaFill
theorem keepsSig_vaStartExec (p : Val) : Fixes StG.sig (vaStartExec p : M Unit) := by
  unfold vaStartExec; keepsSig
theorem keepsSig_vaEndExec (p : Val) : Fixes StG.sig (vaEndExec p : M Unit) := by
  unfold vaEndExec; keepsSig
theorem keepsSig_vaCopyBytes (d s : PPtr) : Fixes StG.sig (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; keepsSig
attribute [semwalk] keepsSig_vaCopyBytes
theorem keepsSig_vaCopyExec (d s : Val) : Fixes StG.sig (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; keepsSig
attribute [semwalk] keepsSig_vaStartExec keepsSig_vaEndExec keepsSig_vaCopyExec

end KeepsSig

end LLVM2Lean.IR
