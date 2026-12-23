import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Spec.Block
import Equiv.Corr.FragmentF3

/-!
# Non-call primitives keep the address table (`StG.addrs`)

A copy of LLVM2Lean's `IR/Spec/Run.lean` section `Keeps` (vendored, read-only), with the kept
projection `StG.atexit` replaced by `StG.addrs`: the same walk (`keeps`, `semwalk`) shows that each
primitive of a defined function's step leaves the module's address table unchanged. Only module
initialisation (`initModule`, `allocCode`) writes `addrs`, so those two are left out. Used by
`RelF4Walk.addrs_of_instsB_eq` (the `GlobalsLive4`/`GlobalsInv` upkeep of `walk_step4`).
-/

open Std.WP Lean.Order

namespace Equiv.Ops.AddrsKeep

open LLVM2Lean LLVM2Lean.IR FVM
variable {w : Who}

section Keeps

variable {α β γ : Type}

/-! ### State, memory and outcomes -/

theorem akeeps_liftExcept (e : Except Outcome α) : Fixes StG.addrs (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem akeeps_ub (why : String) : Fixes StG.addrs (ub why : M α) := Fixes.throw' _
theorem akeeps_unsupported (w : String) : Fixes StG.addrs (unsupported w : M α) := Fixes.throw' _
theorem akeeps_throwIllFormed (w : String) : Fixes StG.addrs (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem akeeps_getMem : Fixes StG.addrs getMem := by unfold getMem; keeps
theorem akeeps_getAddrs : Fixes StG.addrs getAddrs := by unfold getAddrs; keeps
theorem akeeps_setMem (mm : Mem) : Fixes StG.addrs (setMem mm) := by unfold setMem; keeps

attribute [semwalk] akeeps_liftExcept akeeps_ub akeeps_unsupported akeeps_throwIllFormed akeeps_getMem
attribute [semwalk] akeeps_getAddrs akeeps_setMem

/-- A memory operation changes the memory only (`setMem`). -/
theorem akeeps_memRead (f : Mem → Except Outcome α) : Fixes StG.addrs (memRead f) := by
  unfold memRead; keeps
theorem akeeps_memWrite (f : Mem → Except Outcome Mem) : Fixes StG.addrs (memWrite f) := by
  unfold memWrite; keeps
theorem akeeps_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes StG.addrs (liftMem f) := by
  unfold liftMem; keeps
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem akeeps_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes StG.addrs (stackWrite f : M Unit) := by
  unfold stackWrite; keeps

attribute [semwalk] akeeps_memRead akeeps_memWrite akeeps_liftMem akeeps_stackWrite

/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem akeeps_access {β : Type} (r : CReq β) : Fixes StG.addrs (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact akeeps_memRead _ | exact akeeps_memWrite _ | exact akeeps_liftMem _ | exact Fixes.pure' _
    | (split <;> exact akeeps_memWrite _)

attribute [semwalk] akeeps_access

/-- An OS request writes the heap, the counters and the OS state only (`LHeapFrame.osReq`). -/
theorem akeeps_osReq {β : Type} (r : OSReq β) : Fixes StG.addrs (LHeap.osReq (H := Mem) w r) :=
  (LHeapFrame.osReq w r).comp StG.addrs

attribute [semwalk] akeeps_osReq

/-- The main-thread gate (`Sys.onMain`) writes nothing beside what the entry writes. -/
theorem akeeps_onMain [Who] {α : Type} {x : M α} (hx : Fixes StG.addrs x) :
    Fixes StG.addrs (Sys.onMain x) :=
  Sys.fixes_onMain hx

attribute [semwalk] akeeps_onMain

/-! ### Activation limits (`Sem/State.lean`) -/

theorem akeeps_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.addrs (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps
theorem akeeps_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes StG.addrs (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keeps
theorem akeeps_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes StG.addrs (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> keeps
attribute [semwalk] akeeps_checkEffect akeeps_checkFree akeeps_fnNofreeAfter
theorem akeeps_checkRead (p : PPtr) (n : Nat) : Fixes StG.addrs (checkRead p n) := by
  unfold checkRead; keeps
theorem akeeps_poisonInits (z : Option InitPz) : Fixes StG.addrs (poisonInits z) := by
  unfold poisonInits; split
  · keeps
  · split <;> keeps
theorem akeeps_checkWrite (p : PPtr) (n : Nat) : Fixes StG.addrs (checkWrite p n) := by
  unfold checkWrite; keeps
attribute [semwalk] akeeps_checkRead akeeps_poisonInits akeeps_checkWrite
theorem akeeps_checkRmw (p : PPtr) (n : Nat) : Fixes StG.addrs (checkRmw p n) := by
  unfold checkRmw; keeps
attribute [semwalk] akeeps_checkRmw
theorem akeeps_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes StG.addrs (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; keeps
attribute [semwalk] akeeps_checkAtomicRmw
theorem akeeps_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes StG.addrs (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; keeps
attribute [semwalk] akeeps_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem akeeps_asInt (w : Nat) (v : Val) : Fixes StG.addrs (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
attribute [semwalk] akeeps_asInt
theorem akeeps_asIntLanes (w : Nat) (v : Val) :
    Fixes StG.addrs (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keeps
theorem akeeps_asPtr (v : Val) : Fixes StG.addrs (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
theorem akeeps_asVec (v : Val) : Fixes StG.addrs (v.asVec : M (List Val)) := by
  unfold Val.asVec; keeps
theorem akeeps_asAgg (v : Val) : Fixes StG.addrs (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keeps
theorem akeeps_asBytes (v : Val) : Fixes StG.addrs (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keeps
theorem akeeps_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes StG.addrs (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keeps

attribute [semwalk] akeeps_asIntLanes akeeps_asPtr akeeps_asVec akeeps_asAgg akeeps_asBytes
  akeeps_getDefined

theorem akeeps_asCond (w : Nat) (why : String) (v : Val) :
    Fixes StG.addrs (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keeps
theorem akeeps_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes StG.addrs (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keeps
theorem akeeps_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes StG.addrs (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keeps

attribute [semwalk] akeeps_asCond akeeps_ibinRun akeeps_runLanes

theorem akeeps_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes StG.addrs (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keeps
theorem akeeps_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes StG.addrs (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keeps
theorem akeeps_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes StG.addrs (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keeps
theorem akeeps_select1 (t : Ty) (c a b : Val) : Fixes StG.addrs (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keeps
attribute [semwalk] akeeps_select1
theorem akeeps_select (t : Ty) (c a b : Val) : Fixes StG.addrs (Val.select t c a b : M Val) := by
  unfold Val.select; keeps
theorem akeeps_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes StG.addrs (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keeps
theorem akeeps_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes StG.addrs (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keeps
theorem akeeps_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes StG.addrs (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keeps
theorem akeeps_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes StG.addrs (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keeps
  | v, i :: is => by unfold Val.extractValue; keeps; exact akeeps_extractValue _ is
theorem akeeps_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes StG.addrs (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keeps
  | v, e, i :: is => by unfold Val.insertValue; keeps; exact akeeps_insertValue _ e is

attribute [semwalk] akeeps_binOp akeeps_icmp akeeps_cast akeeps_select akeeps_extractElement
attribute [semwalk] akeeps_insertElement akeeps_shuffle akeeps_extractValue akeeps_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem akeeps_bitLanes (w : Nat) (v : Val) : Fixes StG.addrs (v.bitLanes w) := by
  unfold Val.bitLanes; keeps
attribute [semwalk] akeeps_bitLanes
theorem akeeps_byteResolveR (b : Byte) : Fixes StG.addrs (b.resolveR) := by
  unfold Byte.resolveR; keeps
attribute [semwalk] akeeps_byteResolveR
theorem akeeps_bytesResolveR (bs : List Byte) : Fixes StG.addrs (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keeps
attribute [semwalk] akeeps_bytesResolveR
theorem akeeps_bytesCastR (t : Ty) (bs : List Byte) : Fixes StG.addrs (Bytes.castR t bs) := by
  unfold Bytes.castR; keeps
attribute [semwalk] akeeps_bytesCastR
theorem akeeps_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes StG.addrs (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keeps
attribute [semwalk] akeeps_bitcastLanesVal
theorem akeeps_bitcastVal (src dst : Ty) (v : Val) : Fixes StG.addrs (bitcastVal src dst v) := by
  unfold bitcastVal; keeps
attribute [semwalk] akeeps_bitcastVal
theorem akeeps_fixedR (p : PPtr) : Fixes StG.addrs (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [semwalk] akeeps_fixedR
theorem akeeps_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes StG.addrs (checkR p n a acc) := by
  unfold checkR; keeps
attribute [semwalk] akeeps_checkR
theorem akeeps_exposeR (q : Ptr) : Fixes StG.addrs (exposeR q : M Unit) := by
  rw [exposeR_mem]; keeps
attribute [semwalk] akeeps_exposeR
theorem akeeps_addrR (p : PPtr) : Fixes StG.addrs (p.addrR) := by
  unfold PPtr.addrR; keeps
attribute [semwalk] akeeps_addrR
theorem akeeps_castR (d : AddrSpace) (p : PPtr) : Fixes StG.addrs (p.castR d) := by
  unfold PPtr.castR; keeps
attribute [semwalk] akeeps_castR
theorem akeeps_toIntR (b : Nat) (p : PPtr) : Fixes StG.addrs (p.toIntR b) := by
  unfold PPtr.toIntR; keeps
attribute [semwalk] akeeps_toIntR
theorem akeeps_stampR (p : PPtr) : Fixes StG.addrs (p.stampR) := by
  unfold PPtr.stampR; keeps
attribute [semwalk] akeeps_stampR
theorem akeeps_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes StG.addrs (castVal op fl src dst v) := by
  unfold castVal; keeps
theorem akeeps_asIdx (v : Val) : Fixes StG.addrs v.asIdx := by unfold Val.asIdx; keeps
theorem akeeps_addrOf (w : String) (p : Option Ptr) : Fixes StG.addrs (addrOf w p) := by
  unfold addrOf; keeps

attribute [semwalk] akeeps_castVal akeeps_asIdx akeeps_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem akeeps_gepWalk (t : Ty) (is : List Int) : Fixes StG.addrs (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keeps <;> exact ih _
attribute [semwalk] akeeps_gepWalk
theorem akeeps_gepTerms (t : Ty) (is : List Int) : Fixes StG.addrs (gepTerms t is) := by
  unfold gepTerms; keeps
theorem akeeps_blockSize (b : BlockId) : Fixes StG.addrs (blockSize? b) := by
  unfold blockSize?; keeps
theorem akeeps_blockAddr (b : BlockId) : Fixes StG.addrs (blockAddr? b) := by
  unfold blockAddr?; keeps
attribute [semwalk] akeeps_gepTerms akeeps_blockSize akeeps_blockAddr
theorem akeeps_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes StG.addrs (gep fl t base idxs as) := by
  unfold gep; keeps
attribute [semwalk] akeeps_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem akeeps_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes StG.addrs (provRes ρ sl v) := by
  unfold provRes; keeps
attribute [semwalk] akeeps_provRes

mutual
theorem akeeps_constEval : ∀ c : Const, Fixes StG.addrs c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; keeps
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; keeps
  | .vec _ cs => by rw [Const.eval]; keeps; exact akeeps_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; keeps; exact akeeps_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; keeps; exact akeeps_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (akeeps_constEval a) fun _ =>
      Fixes.bind (akeeps_constEval b) fun _ => akeeps_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (akeeps_constEval c) fun _ =>
      Fixes.bind (akeeps_castVal _ _ _ _ _) fun _ => akeeps_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; keeps
    all_goals first | exact akeeps_constEval base | exact akeeps_constEvalList idxs
theorem akeeps_constEvalList : ∀ cs : List Const, Fixes StG.addrs (Const.evalList cs)
  | [] => by rw [Const.evalList]; keeps
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (akeeps_constEval c) fun _ =>
      Fixes.bind (akeeps_constEvalList cs) fun _ => Fixes.pure' _
end

theorem akeeps_opdEval (ρ : Env) (a : Opd) : Fixes StG.addrs (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keeps
  | const c => exact akeeps_constEval c
theorem akeeps_opdEvalList (ρ : Env) (as : List Opd) : Fixes StG.addrs (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => akeeps_opdEval ρ _)

attribute [semwalk] akeeps_opdEval akeeps_opdEvalList

theorem akeeps_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.addrs (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [semwalk] akeeps_resolveR
theorem akeeps_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.addrs (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
attribute [semwalk] akeeps_resolveP

/-! ### Instructions -/

theorem akeeps_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes StG.addrs (ptrIcmp p s a b) := by
  unfold ptrIcmp; keeps
attribute [semwalk] akeeps_ptrIcmp
theorem akeeps_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes StG.addrs (icmpVal p s t a b) := by
  unfold icmpVal; keeps
/-- One internal choice per leaf: recursion on the count. -/
theorem akeeps_chooseInts : ∀ n, Fixes StG.addrs (chooseInts n)
  | 0 => by rw [chooseInts]; keeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (akeeps_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] akeeps_chooseInts

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem Sys.akeeps_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes StG.addrs (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; keeps
attribute [semwalk] Sys.akeeps_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem Sys.akeeps_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes StG.addrs (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; keeps
attribute [semwalk] Sys.akeeps_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem Sys.akeeps_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes StG.addrs (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes; keeps
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem Sys.akeeps_barCheck (p : PPtr) (n : Nat) :
    Fixes StG.addrs (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; keeps
attribute [semwalk] Sys.akeeps_areaBytes Sys.akeeps_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem Sys.akeeps_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes StG.addrs (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; keeps
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem Sys.akeeps_storeBytes (d : PPtr) (bs : List UInt8) :
    Fixes StG.addrs (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes; keeps
attribute [semwalk] Sys.akeeps_readArea Sys.akeeps_storeBytes
/-- One environment answer per byte: recursion on the count. -/
theorem akeeps_chooseEnvs : ∀ n, Fixes StG.addrs (chooseEnvs n)
  | 0 => by rw [chooseEnvs]; keeps
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (akeeps_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] akeeps_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem Sys.akeeps_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Fixes StG.addrs (f a)) :
    ∀ l : List γ, Fixes StG.addrs (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => Sys.akeeps_forM hf l
attribute [semwalk] Sys.akeeps_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem Sys.akeeps_draw (q : OS.Ask) : Fixes StG.addrs (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; split <;> keeps
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem Sys.akeeps_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes StG.addrs (Sys.copyIn cfg p n : M (List UInt8)) := by
  unfold Sys.copyIn; keeps
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem Sys.akeeps_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes StG.addrs (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; keeps
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem Sys.akeeps_ensureStarted (cfg : SemCfg) :
    Fixes StG.addrs (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; keeps
attribute [semwalk] Sys.akeeps_draw Sys.akeeps_copyIn Sys.akeeps_copyOut Sys.akeeps_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem Sys.akeeps_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes StG.addrs (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; split <;> keeps
attribute [semwalk] Sys.akeeps_src
/-- The answer to a question (`Sys.answer`). -/
theorem Sys.akeeps_answer (cfg : SemCfg) (q : OS.Ask) :
    Fixes StG.addrs (Sys.answer cfg q : M OS.Answer) := by
  unfold Sys.answer; split <;> keeps
attribute [semwalk] Sys.akeeps_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem Sys.akeeps_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.addrs ((Sys.osOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  keeps
attribute [semwalk] Sys.akeeps_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem Sys.akeeps_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.runSection cfg c : M Sys.Ret) := by
  unfold Sys.runSection; keeps
attribute [semwalk] Sys.akeeps_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem Sys.akeeps_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.resume cfg c : M Sys.Ret) := by
  unfold Sys.resume; keeps
attribute [semwalk] Sys.akeeps_resume
/-- **A system call through the kernel's table** (`Sys.exec`) keeps the exit state. -/
theorem Sys.akeeps_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes StG.addrs (Sys.exec cfg pointer n args : M Sys.Ret) := by
  unfold Sys.exec; keeps
attribute [semwalk] Sys.akeeps_exec
theorem akeeps_freezeVal (v : Val) : Fixes StG.addrs (freezeVal v) := by
  unfold freezeVal; keeps
theorem akeeps_applyLeaf (md : ValMd) (v : Val) : Fixes StG.addrs (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [semwalk] akeeps_applyLeaf
theorem akeeps_mdApply (md : ValMd) (v : Val) : Fixes StG.addrs (md.apply v) := by
  unfold ValMd.apply; keeps

attribute [semwalk] akeeps_icmpVal akeeps_freezeVal akeeps_mdApply
theorem akeeps_mdApplyPoison (md : ValMd) (v : Val) : Fixes StG.addrs (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
attribute [semwalk] akeeps_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem akeeps_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes StG.addrs (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] akeeps_decode
theorem akeeps_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes StG.addrs (pick fp cs) := by
  unfold pick; keeps
attribute [semwalk] akeeps_pick
theorem akeeps_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.addrs (fbinVal fp op fl f a b) := by unfold fbinVal; keeps
theorem akeeps_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes StG.addrs (fnegVal fp fl f a) := by unfold fnegVal; keeps
theorem akeeps_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.addrs (fcmpVal p fl f a b) := by unfold fcmpVal; keeps
theorem akeeps_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes StG.addrs (fcastVal fp op fl nn src dst v) := by unfold fcastVal; keeps
theorem akeeps_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.addrs (fmaVal fp t a b c) := by
  unfold fmaVal; keeps
theorem akeeps_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.addrs (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; keeps
attribute [semwalk] akeeps_fbinVal akeeps_fnegVal akeeps_fcmpVal akeeps_fcastVal akeeps_fmaVal
attribute [semwalk] akeeps_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem akeeps_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes StG.addrs (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact akeeps_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    keeps
attribute [semwalk] akeeps_fbinCVal

theorem akeeps_bitextractVal (t : Ty) (src off : Val) :
    Fixes StG.addrs (bitextractVal t src off) := by
  unfold bitextractVal; keeps
theorem akeeps_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes StG.addrs (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keeps
attribute [semwalk] akeeps_bitextractVal akeeps_bitinsertVal

theorem akeeps_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes StG.addrs (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keeps
attribute [semwalk] akeeps_volatilePre

/-- `cmpxchg`'s capture check (llvm2lean, `cmpxchgCapture`, `IR/Sem/Inst.lean:331`):
two `fixedR`
reads, a state read and `unsupported` (`capBreach`). -/
theorem akeeps_cmpxchgCapture (t : Ty) (cmp res : Val) :
    Fixes StG.addrs (cmpxchgCapture t cmp res) := by
  unfold cmpxchgCapture; keeps
attribute [semwalk] akeeps_cmpxchgCapture

theorem akeeps_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) : Fixes StG.addrs (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; keeps
attribute [semwalk] akeeps_instExec

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem akeeps_excBlock (what : String) (v : Val) : Fixes StG.addrs (Eh.excBlock what v) := by
  unfold Eh.excBlock; keeps
theorem akeeps_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes StG.addrs (Eh.getField p off t) := by
  unfold Eh.getField; keeps
theorem akeeps_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes StG.addrs (Eh.setField p off t v) := by
  unfold Eh.setField; keeps
attribute [semwalk] akeeps_excBlock akeeps_getField akeeps_setField
theorem akeeps_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes StG.addrs (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; keeps
attribute [semwalk] akeeps_getPtrField
theorem akeeps_thrownType (what : String) (p : Ptr) : Fixes StG.addrs (Eh.thrownType what p) := by
  unfold Eh.thrownType; keeps
theorem akeeps_caught : Fixes StG.addrs Eh.caught := by unfold Eh.caught; keeps
theorem akeeps_setCaught (e : List Ptr) : Fixes StG.addrs (Eh.setCaught e) := by
  unfold Eh.setCaught; keeps
theorem akeeps_release (p : Ptr) : Fixes StG.addrs (Eh.release p) := by unfold Eh.release; keeps
attribute [semwalk] akeeps_thrownType akeeps_caught akeeps_setCaught akeeps_release
theorem akeeps_allocate (n : Nat) : Fixes StG.addrs (Eh.allocate n) := by unfold Eh.allocate; keeps
theorem akeeps_free (obj : Val) : Fixes StG.addrs (Eh.free obj) := by unfold Eh.free; keeps
theorem akeeps_throw_ (obj tinfo dtor : Val) : Fixes StG.addrs (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; keeps
theorem akeeps_getExceptionPtr (exn : Val) : Fixes StG.addrs (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; keeps
theorem akeeps_beginCatch (exn : Val) : Fixes StG.addrs (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; keeps
theorem akeeps_endCatch : Fixes StG.addrs Eh.endCatch := by unfold Eh.endCatch; keeps
attribute [semwalk] akeeps_allocate akeeps_free akeeps_throw_ akeeps_getExceptionPtr akeeps_beginCatch
attribute [semwalk] akeeps_endCatch
theorem akeeps_typeidFor (tinfo : Val) : Fixes StG.addrs (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; keeps
theorem akeeps_catches (m : Module) (h t : GlobalId) : Fixes StG.addrs (Eh.catches m h t) := by
  unfold Eh.catches; keeps
attribute [semwalk] akeeps_typeidFor akeeps_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem akeeps_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes StG.addrs (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; keeps
  | .all :: _ => by rw [Eh.firstCatch]; keeps
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (akeeps_catches m g t) fun b => by
      cases b
      · exact akeeps_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] akeeps_firstCatch
theorem akeeps_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes StG.addrs (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> keeps
attribute [semwalk] akeeps_adjustedFor
theorem akeeps_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes StG.addrs (Eh.landing? m lp e) := by
  unfold Eh.landing?; keeps
theorem akeeps_checkResume (e : Val) : Fixes StG.addrs (Eh.checkResume e) := by
  unfold Eh.checkResume; keeps
attribute [semwalk] akeeps_checkResume akeeps_landing?

/-! ### Intrinsics -/

theorem akeeps_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes StG.addrs (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; keeps
attribute [semwalk] akeeps_assumeAlignExec

theorem akeeps_intLanes (t : Ty) (v : Val) : Fixes StG.addrs (intLanes t v) := by
  unfold intLanes; keeps
theorem akeeps_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes StG.addrs (ofLanes w b xs) := by
  unfold ofLanes; keeps
attribute [semwalk] akeeps_intLanes akeeps_ofLanes
theorem akeeps_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes StG.addrs (lanes1 t f a) := by
  unfold lanes1; keeps
theorem akeeps_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes StG.addrs (lanes2 t f a b) := by
  unfold lanes2; keeps
theorem akeeps_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes StG.addrs (lanes3 t f a b c) := by
  unfold lanes3; keeps
theorem akeeps_immBool (v : Val) : Fixes StG.addrs (immBool v) := by unfold immBool; keeps
theorem akeeps_memLen (w : Nat) (v : Val) : Fixes StG.addrs (memLen w v) := by unfold memLen; keeps

attribute [semwalk] akeeps_lanes1 akeeps_lanes2 akeeps_lanes3 akeeps_immBool akeeps_memLen
theorem akeeps_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes StG.addrs (checkInlineRanges i d s n) := by unfold checkInlineRanges; keeps
attribute [semwalk] akeeps_checkInlineRanges
theorem akeeps_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes StG.addrs (copyOverlapUB d s n) := by unfold copyOverlapUB; keeps
attribute [semwalk] akeeps_copyOverlapUB
theorem akeeps_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes StG.addrs (volatileBulk vol i d s n) := by unfold volatileBulk; keeps
attribute [semwalk] akeeps_volatileBulk

theorem akeeps_volatileAfter (vol : Bool) : Fixes StG.addrs (volatileAfter vol) := by
  unfold volatileAfter; keeps
attribute [semwalk] akeeps_volatileAfter

/-- The variable argument intrinsics (`Sem/VaList.lean`); the first `va_start` makes
the areas (`vaAreas`, `vaBuild`). -/
theorem akeeps_vaBuild (pr : VaPrep) : Fixes StG.addrs (vaBuild pr : M VaRec) := by
  unfold vaBuild; keeps
attribute [semwalk] akeeps_vaBuild
theorem akeeps_vaAreas : Fixes StG.addrs (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; keeps
theorem akeeps_vaFill (p : Ptr) (bs : List Byte) : Fixes StG.addrs (vaFill p bs : M Unit) := by
  unfold vaFill; keeps
attribute [semwalk] akeeps_vaAreas akeeps_vaFill
theorem akeeps_vaStartExec (p : Val) : Fixes StG.addrs (vaStartExec p : M Unit) := by
  unfold vaStartExec; keeps
theorem akeeps_vaEndExec (p : Val) : Fixes StG.addrs (vaEndExec p : M Unit) := by
  unfold vaEndExec; keeps
theorem akeeps_vaCopyBytes (d s : PPtr) : Fixes StG.addrs (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; keeps
attribute [semwalk] akeeps_vaCopyBytes
theorem akeeps_vaCopyExec (d s : Val) : Fixes StG.addrs (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; keeps
attribute [semwalk] akeeps_vaStartExec akeeps_vaEndExec akeeps_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem Sys.akeeps_rawWords : ∀ vs : List Val, Fixes StG.addrs (Sys.rawWords vs : M (List Nat))
  | [] => by rw [Sys.rawWords]; keeps
  | v :: vs => by rw [Sys.rawWords]; keeps; exact Sys.akeeps_rawWords vs
attribute [semwalk] Sys.akeeps_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem Sys.akeeps_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.addrs (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; keeps
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem Sys.akeeps_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes StG.addrs (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn; keeps
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem Sys.akeeps_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes StG.addrs (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; keeps
attribute [semwalk] Sys.akeeps_rawDecode Sys.akeeps_rawCopyIn Sys.akeeps_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem Sys.akeeps_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.addrs ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  keeps
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem Sys.akeeps_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.addrs ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  keeps
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem Sys.akeeps_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.addrs ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  keeps
/-- What a section's run gives (`Sys.retOf`). -/
theorem Sys.akeeps_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes StG.addrs (Sys.retOf r : M Sys.Ret) := by
  unfold Sys.retOf; keeps
attribute [semwalk] Sys.akeeps_rawRun Sys.akeeps_quietRun Sys.akeeps_inRun Sys.akeeps_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem Sys.akeeps_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; keeps
theorem Sys.akeeps_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; keeps
theorem Sys.akeeps_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; keeps
attribute [semwalk] Sys.akeeps_rawSection Sys.akeeps_quietSection Sys.akeeps_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem Sys.akeeps_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes StG.addrs (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; keeps
  | k + 1, c => by rw [Sys.rawQuiet]; keeps; exact Sys.akeeps_rawQuiet cfg k _
attribute [semwalk] Sys.akeeps_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem Sys.akeeps_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.rawCopying cfg c : M Sys.Ret) := by
  unfold Sys.rawCopying; keeps
attribute [semwalk] Sys.akeeps_rawCopying
theorem Sys.akeeps_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.rawWhole cfg c : M Sys.Ret) := by
  unfold Sys.rawWhole; keeps
attribute [semwalk] Sys.akeeps_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps
the exit state. -/
theorem Sys.akeeps_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.addrs (Sys.raw cfg mem num args : M Sys.Ret) := by
  unfold Sys.raw; keeps
theorem Sys.akeeps_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.addrs (Sys.rawResume cfg c : M Sys.Ret) := by
  unfold Sys.rawResume; keeps
attribute [semwalk] Sys.akeeps_raw Sys.akeeps_rawResume

/-- `akeeps_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "akeeps_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; keeps)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem akeeps_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec [] fty cfg) := by akeeps_intr
theorem akeeps_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec [a] fty cfg) := by akeeps_intr
theorem akeeps_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec [a, b] fty cfg) := by akeeps_intr
theorem akeeps_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec [a, b, c] fty cfg) := by akeeps_intr
theorem akeeps_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec [a, b, c, d] fty cfg) := by akeeps_intr
theorem akeeps_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes StG.addrs (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by akeeps_intr

end IntrShapes

theorem akeeps_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes StG.addrs (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact akeeps_intrinsicExec_0 i
  · exact akeeps_intrinsicExec_1 i
  · exact akeeps_intrinsicExec_2 i
  · exact akeeps_intrinsicExec_3 i
  · exact akeeps_intrinsicExec_4 i
  · exact akeeps_intrinsicExec_5 i
attribute [semwalk] akeeps_intrinsicExec

/-! ### Setting up frames: `init` -/

theorem akeeps_func? (m : Module) (f : FnId) : Fixes StG.addrs (m.func? f) := by
  unfold Module.func?; keeps
theorem akeeps_decl? (m : Module) (d : DeclId) : Fixes StG.addrs (m.decl? d) := by
  unfold Module.decl?; keeps
theorem akeeps_block? (fn : Func) (l : Label) : Fixes StG.addrs (fn.block? l) := by
  unfold Func.block?; keeps
attribute [semwalk] akeeps_func? akeeps_decl? akeeps_block?
theorem akeeps_codeTy (m : Module) (c : Code) : Fixes StG.addrs (codeTy m c) := by
  unfold codeTy; keeps
attribute [semwalk] akeeps_codeTy
theorem akeeps_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.addrs (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; keeps
attribute [semwalk] akeeps_checkDerefBytes
theorem akeeps_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.addrs (checkAttrs what a v) := by
  unfold checkAttrs; keeps
attribute [semwalk] akeeps_checkAttrs
theorem akeeps_storeBackRead (p : Ptr) (n : Nat) : Fixes StG.addrs (storeBackRead p n) := by
  unfold storeBackRead; keeps
attribute [semwalk] akeeps_storeBackRead
theorem akeeps_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes StG.addrs (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; keeps
attribute [semwalk] akeeps_byvalForbidden
theorem akeeps_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes StG.addrs (abiCheck what as need p) := by
  unfold abiCheck; keeps
attribute [semwalk] akeeps_abiCheck
theorem akeeps_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes StG.addrs (checkDeref what d n v as pend) := by
  unfold checkDeref; keeps
attribute [semwalk] akeeps_checkDeref
theorem akeeps_poisonArg (n : Option Nat) (v : Val) : Fixes StG.addrs (poisonArg n v) := by
  unfold poisonArg; keeps
attribute [semwalk] akeeps_poisonArg
theorem akeeps_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.addrs (poisonParam a u x) := by
  unfold poisonParam; keeps
attribute [semwalk] akeeps_poisonParam
theorem akeeps_freeCopy (v : Val) : Fixes StG.addrs (freeCopy v) := by
  unfold freeCopy; keeps
attribute [semwalk] akeeps_freeCopy
theorem akeeps_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.addrs (poisonDead a u x) := by
  unfold poisonDead; keeps
attribute [semwalk] akeeps_poisonDead
theorem akeeps_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.addrs (argAtExit a u x) := by
  unfold argAtExit; keeps
attribute [semwalk] akeeps_argAtExit
/-- `List.foldlM` of steps that keep the address table. -/
theorem akeeps_foldlM {γ δ : Type} {f : γ → δ → M γ} (hf : ∀ a b, Fixes StG.addrs (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes StG.addrs (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => akeeps_foldlM hf l c
theorem akeeps_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes StG.addrs (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by keeps)) fun _ => ?_
  refine Fixes.bind (akeeps_foldlM (fun _ _ => by keeps) _ _) fun _ => ?_
  keeps
attribute [semwalk] akeeps_checkAttrsAll
theorem akeeps_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.addrs (checkAbi what as v) := by
  unfold checkAbi; keeps
attribute [semwalk] akeeps_checkAbi
theorem akeeps_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.addrs (checkArg what as v) := by
  unfold checkArg; keeps
attribute [semwalk] akeeps_checkArg
theorem akeeps_pushAct (a : FnAttrs) : Fixes StG.addrs (pushAct a) := by
  unfold pushAct; keeps
attribute [semwalk] akeeps_pushAct
theorem akeeps_poisonInitializes (pr : ParamShadow) :
    Fixes StG.addrs (poisonInitializes pr) := by
  unfold poisonInitializes; keeps
theorem akeeps_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes StG.addrs (bindRoots cfg eff ps args) := by
  unfold bindRoots; keeps
theorem akeeps_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes StG.addrs (checkFinalize pr x) := by
  unfold checkFinalize; keeps
attribute [semwalk] akeeps_checkFinalize
theorem akeeps_finalizeInit (i : Nat) (x : Option Val) : Fixes StG.addrs (finalizeInit i x) := by
  unfold finalizeInit; keeps
theorem akeeps_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.addrs (poisonRecorded i a u x) := by
  unfold poisonRecorded; keeps
attribute [semwalk] akeeps_bindRoots akeeps_finalizeInit akeeps_poisonRecorded
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem akeeps_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes StG.addrs (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; keeps
  | _ :: ps, i => by
    rw [exitParams]
    have := akeeps_exitParams fin u arg ps (i + 1)
    keeps
attribute [semwalk] akeeps_exitParams
/-- The `norecurse` check walks the (finite) active call stack. -/
theorem akeeps_enterActive (m : Module) (f : FnId) : Fixes StG.addrs (enterActive m f) := by
  unfold enterActive; keeps
attribute [semwalk] akeeps_poisonInitializes akeeps_enterActive
theorem akeeps_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.addrs (initFn cfg m f args site) := by
  unfold initFn; keeps
attribute [semwalk] akeeps_initFn
/-- A variadic definition's entry (`vaInit`): the extra arguments taken from the caller's
activation, their layout prepared and recorded. -/
theorem akeeps_vaTakeCall :
    Fixes StG.addrs (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; keeps
theorem akeeps_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes StG.addrs (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; keeps
attribute [semwalk] akeeps_vaTakeCall akeeps_vaPrep
theorem akeeps_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.addrs (vaInit cfg m f args site) := by
  unfold vaInit; keeps
attribute [semwalk] akeeps_vaInit
/-- **Setting up a frame keeps the address table**: a defined function's activation, or an environment
frame (set up here, run by `envStep`). -/
theorem akeeps_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes StG.addrs (init cfg m c) := by
  unfold init; keeps

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/

theorem akeeps_popFrame : Fixes StG.addrs popFrame := by rw [popFrame_mem]; keeps
attribute [semwalk] akeeps_popFrame
theorem akeeps_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes StG.addrs (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; keeps
attribute [semwalk] akeeps_takeJump
theorem akeeps_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes StG.addrs (c.resolve m ρ cl) := by
  unfold Callee.resolve; keeps
attribute [semwalk] akeeps_resolve
theorem akeeps_codeParamAttrs (m : Module) (c : Code) : Fixes StG.addrs (c.paramAttrs m) := by
  unfold Code.paramAttrs; keeps
theorem akeeps_codeRetAttrs (m : Module) (c : Code) : Fixes StG.addrs (c.retAttrs m) := by
  unfold Code.retAttrs; keeps
attribute [semwalk] akeeps_codeParamAttrs akeeps_codeRetAttrs
theorem akeeps_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes StG.addrs (t.retAttrs m) := by
  unfold CallTarget.retAttrs; keeps
attribute [semwalk] akeeps_callTargetRetAttrs
theorem akeeps_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes StG.addrs (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; keeps
  | i, ⟨_, _, _⟩ :: as => by
    have ih := akeeps_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; keeps
theorem akeeps_checkStoreBacks : ∀ xs : List ArgPre, Fixes StG.addrs (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; keeps
  | .val _ :: xs => by have ih := akeeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .copy .. :: xs => by have ih := akeeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .storeBack .. :: xs => by have ih := akeeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .refused _ :: xs => by have ih := akeeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
theorem akeeps_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes StG.addrs (raiseRefused pend xs)
  | [] => by unfold raiseRefused; keeps
  | .val _ :: xs => by have ih := akeeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .copy .. :: xs => by have ih := akeeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .storeBack .. :: xs => by have ih := akeeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .refused _ :: _ => by unfold raiseRefused; keeps
theorem akeeps_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes StG.addrs (makeCopies pre xs)
  | [] => by unfold makeCopies; keeps
  | .val _ :: xs => by have ih := akeeps_makeCopies pre xs; unfold makeCopies; keeps
  | .copy .. :: xs => by have ih := akeeps_makeCopies pre xs; unfold makeCopies; keeps
  | .storeBack .. :: xs => by have ih := akeeps_makeCopies pre xs; unfold makeCopies; keeps
  | .refused _ :: _ => by unfold makeCopies; keeps
attribute [semwalk] akeeps_checkCallArgs akeeps_checkStoreBacks akeeps_raiseRefused akeeps_makeCopies
theorem akeeps_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes StG.addrs (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; keeps
theorem akeeps_releaseCopies (n : Nat) : Fixes StG.addrs (releaseCopies n : M Unit) := by
  unfold releaseCopies; keeps
attribute [semwalk] akeeps_chargeCopies akeeps_releaseCopies
theorem akeeps_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes StG.addrs (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; keeps
attribute [semwalk] akeeps_evalCallArgs
theorem akeeps_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.addrs (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; keeps
  | _ :: _, [] => by unfold checkReturnedArgs; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := akeeps_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; keeps
attribute [semwalk] akeeps_checkReturnedArgs
theorem akeeps_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes StG.addrs (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; keeps
  | _ :: _, [] => by unfold unwindArgs; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := akeeps_unwindArgs as xs
    unfold unwindArgs; keeps
attribute [semwalk] akeeps_unwindArgs
theorem akeeps_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes StG.addrs (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; keeps
  | _ :: _, [] => by unfold unwindCopies; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := akeeps_unwindCopies as xs
    unfold unwindCopies; keeps
attribute [semwalk] akeeps_unwindCopies
theorem akeeps_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes StG.addrs (callResult c cr args v late) := by
  unfold callResult; keeps
attribute [semwalk] akeeps_callResult
theorem akeeps_syncCheck (a : Atomic) : Fixes StG.addrs (syncCheck a) := by
  unfold syncCheck; keeps
attribute [semwalk] akeeps_syncCheck
theorem akeeps_nosyncLate (m : Module) (i : Inst) : Fixes StG.addrs (nosyncLate m i) := by
  unfold nosyncLate; keeps
attribute [semwalk] akeeps_nosyncLate
theorem akeeps_checkInstEffect (ρ : Env) (i : Inst) : Fixes StG.addrs (checkInstEffect ρ i) := by
  unfold checkInstEffect; keeps
attribute [semwalk] akeeps_checkInstEffect
theorem akeeps_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes StG.addrs (checkCasWrite ρ i v) := by
  unfold checkCasWrite; keeps
attribute [semwalk] akeeps_checkCasWrite
theorem akeeps_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.addrs (hideByval fn ρ h) := by
  unfold hideByval; keeps
attribute [semwalk] akeeps_hideByval
theorem akeeps_markNoModRef (h : Bool) : Fixes StG.addrs (markNoModRef h) := by
  unfold markNoModRef; keeps
attribute [semwalk] akeeps_markNoModRef
theorem akeeps_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.addrs (hideFrame fn ρ h) := by
  unfold hideFrame; keeps
attribute [semwalk] akeeps_hideFrame
theorem akeeps_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes StG.addrs (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; keeps
attribute [semwalk] akeeps_vaTailTag
theorem akeeps_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes StG.addrs (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; keeps
theorem akeeps_vaExit (fn : Func) : Fixes StG.addrs (vaExit fn : M Unit) := by
  unfold vaExit; keeps
attribute [semwalk] akeeps_vaNoteCall akeeps_vaExit
theorem akeeps_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes StG.addrs (beginCall cfg m fn ρ c) := by
  unfold beginCall; keeps
theorem akeeps_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes StG.addrs (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; simp only [stackWrite_charge]; keeps
theorem akeeps_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.addrs (leave fn ρ r) := by
  unfold leave; keeps
attribute [semwalk] akeeps_beginCall akeeps_allocaStep akeeps_leave
/-- **One instruction or terminator keeps the address table**: no instruction, intrinsic or terminator
writes the address table; only module initialisation does (`initModule`,
`allocCode`). -/
theorem akeeps_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes StG.addrs (fnStep cfg m fr) := by
  unfold fnStep; keeps
theorem akeeps_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes StG.addrs (padFor m fn k e) := by
  unfold padFor; keeps
attribute [semwalk] akeeps_padFor
/-- **Taking a callee's result back keeps the address table.** -/
theorem akeeps_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes StG.addrs (fnResume m fr r) := by
  unfold fnResume; keeps


end Keeps

/-! ## A non-call, non-`alloca` block step keeps the address table -/

section Block

/-- A jump keeps the address table. -/
theorem akeeps_jumpB [Who] (fn : Func) (ρ : Env) (j : Jump) :
    Fixes StG.addrs (blockStep (jumpB fn ρ [] [] j : BMl Ret)) := by
  simp only [jumpB, blockStep_lift_bind, blockStep_jump]
  refine Fixes.bind ?_ fun _ => Fixes.bind (akeeps_opdEvalList _ _) fun _ => Fixes.pure' _
  unfold Func.block?; split
  · exact Fixes.pure' _
  · exact Fixes.throw' _

/-- **A non-call, non-`alloca` instruction step keeps the address table**, given its
continuation does (as `RelF3.keeps_stepI` for `CallKept`). -/
theorem akeeps_stepI [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hc : ∀ c, i ≠ .call c) (ha : Equiv.Corr.isAllocaL i = false)
    (hk : ∀ v, Fixes StG.addrs (blockStep (k v))) :
    Fixes StG.addrs (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp [Equiv.Corr.isAllocaL] at ha
  | _ =>
    simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, LLVM2Lean.IR.execCasK,
      blockStep_lift_bind]
    repeat' (first
      | exact hk _
      | exact Fixes.bind (akeeps_instExec _ _ _ _ _ _) fun _ => hk _
      | refine Fixes.bind (akeeps_instExec _ _ _ _ _ _) fun _ => ?_
      | refine Fixes.bind (akeeps_checkInstEffect _ _) fun _ => ?_
      | refine Fixes.bind (akeeps_poisonInits _) fun _ => ?_
      | refine Fixes.bind (akeeps_nosyncLate _ _) fun _ => ?_
      | refine Fixes.bind (akeeps_checkCasWrite _ _ _) fun _ => ?_
      | split)

/-- **A non-call, non-`alloca` step keeps LLVM2Lean's address table**, read off a block-step
equation at a jump terminator (as `RelF3.frames_of_instsB_eq` for the frames). -/
theorem addrs_of_instsB_eq [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (ha : Equiv.Corr.isAllocaL iL = false)
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    s'.addrs = s.addrs := by
  have e := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  have hK : Fixes StG.addrs
      (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    exact akeeps_stepI _ _ _ _ _ _ _ _ _ hc ha fun _ => akeeps_jumpB _ _ _
  have hr : (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ' [])).run o s' =
      .ret [] (.ok (.inl (lb, Env.jump ρ' b.inherit [])), s') := by
    simp only [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
      Opd.evalList, List.mapM_nil]
    simp
  rw [← e] at hr
  exact hK.run hr

/-- `akeeps_stepI` for `alloca` too: `allocaStep` keeps the address table (`akeeps_allocaStep`). -/
theorem akeeps_stepI' [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hc : ∀ c, i ≠ .call c) (hk : ∀ v, Fixes StG.addrs (blockStep (k v))) :
    Fixes StG.addrs (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases hi : Equiv.Corr.isAllocaL i
  · exact akeeps_stepI cfg m call f fn l ρ k i hc hi hk
  · cases i with
    | alloca =>
      simp only [stepI, blockStep_lift_bind]
      exact Fixes.bind (akeeps_allocaStep _ _ _ _ _ _ _ _) fun _ => hk _
    | _ => simp [Equiv.Corr.isAllocaL] at hi

/-- **A non-call step keeps LLVM2Lean's address table** (`addrs_of_instsB_eq` with `alloca`). -/
theorem addrs_of_instsB_eq' [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c)
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    s'.addrs = s.addrs := by
  have e := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  have hK : Fixes StG.addrs
      (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    exact akeeps_stepI' _ _ _ _ _ _ _ _ _ hc fun _ => akeeps_jumpB _ _ _
  have hr : (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ' [])).run o s' =
      .ret [] (.ok (.inl (lb, Env.jump ρ' b.inherit [])), s') := by
    simp only [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
      Opd.evalList, List.mapM_nil]
    simp
  rw [← e] at hr
  exact hK.run hr

end Block

end Equiv.Ops.AddrsKeep
