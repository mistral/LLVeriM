import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlAddrs

/-!
# No step of the fragment registers an exit handler, and `NoByval` decided

`ctl_atexit_keep`: from a state with no exit handler, a thread step at a control of the kinds the
per-kind lemmas cover (`CtlKind`), the set-up being `entrySetup`'s, ends with none (the field
`WinSigs.atexit_keep`, with the module conditions `m.spawns`, `m.SumFrag`). The exit state
(`StG.atexit`) is kept by a defined function's primitives over the guessing heap (`ax_fnStep`,
`ax_init`, `ax_fnResume`, `ax_initModule`: the walk of `IR/Spec/Run.lean`, at `Mem` there, ported
to `GMem pk`, its leaves the heap's requests and notes of frees, `LHeapFrame`, and the oracle
reads), by the thread library's `pthread_create`, `pthread_join`, `pthread_exit` and answers
(`ax_threadCall`, `ax_answerStep`) and by the thread step's checks (`machStep_hh`). An environment
frame keeps "no handler" (`HH`), not the exit state: exit processing finds no handler to call
(`exitStep_hh`), the start frame's resumption sets `exiting` (`resume_hh`), a started frame of a
thread-library declaration is no C++ runtime function (`ehFn_none_of_threadFn`) and its
environment step refuses off the whole memory (`envStep_hh`); `printf` before it starts never
goes on (`ctl_printf`).

`Module.noByval`, `Module.noByval_spec`: `NoByval` as a Boolean.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

section Walk
variable {pk : Pick} {w : Who} {α β γ : Type}

set_option hygiene false in
local notation "AX" => StG.atexit (H := GMem pk)
set_option hygiene false in
local notation "MX" => MG (GMem pk)

/-- Prove `Fixes AX x` by walking `x` (`semwalk`), the state updates' side goals by `rfl`. -/
local macro "axw" : tactic => `(tactic| semwalk (disch := rfl))

theorem ax_liftExcept (e : Except Outcome α) : Fixes AX (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> axw
theorem ax_ub (why : String) : Fixes AX (ub why : MX α) := Fixes.throw' _
theorem ax_unsupported (w : String) : Fixes AX (unsupported w : MX α) := Fixes.throw' _
theorem ax_throwIllFormed (w : String) : Fixes AX (throwIllFormed w : MX α) :=
  Fixes.throw' _
theorem ax_getAddrs : Fixes AX getAddrs := by unfold getAddrs; axw

attribute [semwalk] ax_liftExcept ax_ub ax_unsupported ax_throwIllFormed ax_getAddrs

theorem ax_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes AX (stackWrite f : MX Unit) := by
  unfold stackWrite; axw

theorem ax_access {β : Type} (r : CReq β) : Fixes AX (LHeap.access (H := GMem pk) w r) :=
  (LHeapFrame.access w r).comp StG.atexit
theorem ax_chooseInt : Fixes AX (chooseInt : MX Nat) := fixes_chooseInt.comp StG.atexit
theorem ax_choose (k : ChoiceKind) : Fixes AX (choose k : MX Nat) := (fixes_choose k).comp StG.atexit
theorem ax_freeNote (fs : List (BlockId × List (Option Ptr))) :
    Fixes AX (HeapReg.freeNote (H := GMem pk) fs) := (LHeapFrame.freeNote fs).comp StG.atexit

attribute [semwalk] ax_stackWrite ax_access ax_chooseInt ax_choose ax_freeNote

theorem ax_osReq {β : Type} (r : OSReq β) : Fixes AX (LHeap.osReq (H := GMem pk) w r) :=
  (LHeapFrame.osReq w r).comp StG.atexit
attribute [semwalk] ax_osReq
theorem ax_onMain [Who] {x : MX α} (hx : Fixes AX x) : Fixes AX (Sys.onMain x) :=
  Sys.fixes_onMain hx
attribute [semwalk] ax_onMain

theorem ax_checkForeign (s : StG (GMem pk)) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w' now : Bool) :
    Fixes AX (checkForeign (H := GMem pk) s b x cands n w' now) := by
  unfold checkForeign; axw
attribute [semwalk] ax_checkForeign

theorem ax_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes AX (checkEffect (H := GMem pk) p n w d) := by
  unfold checkEffect; axw
theorem ax_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes AX (checkFree (H := GMem pk) b via fam) := by
  unfold checkFree; axw
theorem ax_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes AX (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> axw
attribute [semwalk] ax_checkEffect ax_checkFree ax_fnNofreeAfter
theorem ax_checkRead (p : PPtr) (n : Nat) : Fixes AX (checkRead p n) := by
  unfold checkRead; axw
theorem ax_poisonInits (z : Option InitPz) : Fixes AX (poisonInits z) := by
  unfold poisonInits; split
  · axw
  · split <;> axw
theorem ax_checkWrite (p : PPtr) (n : Nat) : Fixes AX (checkWrite p n) := by
  unfold checkWrite; axw
attribute [semwalk] ax_checkRead ax_poisonInits ax_checkWrite
theorem ax_checkRmw (p : PPtr) (n : Nat) : Fixes AX (checkRmw p n) := by
  unfold checkRmw; axw
attribute [semwalk] ax_checkRmw
theorem ax_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes AX (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; axw
attribute [semwalk] ax_checkAtomicRmw
theorem ax_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes AX (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; axw
attribute [semwalk] ax_checkAtomicWrite

theorem ax_asInt (w : Nat) (v : Val) : Fixes AX (v.asInt w : MX (PVal w)) := by
  unfold Val.asInt; axw
attribute [semwalk] ax_asInt
theorem ax_asIntLanes (w : Nat) (v : Val) :
    Fixes AX (v.asIntLanes w : MX (List (PVal w))) := by
  unfold Val.asIntLanes; axw
theorem ax_asPtr (v : Val) : Fixes AX (v.asPtr : MX PPtr) := by unfold Val.asPtr; axw
theorem ax_asVec (v : Val) : Fixes AX (v.asVec : MX (List Val)) := by
  unfold Val.asVec; axw
theorem ax_asAgg (v : Val) : Fixes AX (v.asAgg : MX (List Val)) := by
  unfold Val.asAgg; axw
theorem ax_asBytes (v : Val) : Fixes AX (v.asBytes : MX (List Byte)) := by
  unfold Val.asBytes; axw
theorem ax_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes AX (PVal.getDefined why x : MX (BitVec w)) := by
  unfold PVal.getDefined; axw

attribute [semwalk] ax_asIntLanes ax_asPtr ax_asVec ax_asAgg ax_asBytes
  ax_getDefined

theorem ax_asCond (w : Nat) (why : String) (v : Val) :
    Fixes AX (v.asCond w why : MX (BitVec w)) := by
  unfold Val.asCond; axw
theorem ax_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes AX (op.run fl a b : MX (PVal w)) := by
  unfold IBinOp.run; axw
theorem ax_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes AX (op.runLanes fl a b : MX (List (PVal w))) := by
  unfold IBinOp.runLanes; axw

attribute [semwalk] ax_asCond ax_ibinRun ax_runLanes

theorem ax_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes AX (Val.binOp op fl w a b : MX Val) := by
  unfold Val.binOp; axw
theorem ax_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes AX (Val.icmp p s w a b : MX Val) := by
  unfold Val.icmp; axw
theorem ax_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes AX (Val.cast op fl w v a : MX Val) := by
  unfold Val.cast; axw
theorem ax_select1 (t : Ty) (c a b : Val) : Fixes AX (Val.select1 t c a b : MX Val) := by
  unfold Val.select1; axw
attribute [semwalk] ax_select1
theorem ax_select (t : Ty) (c a b : Val) : Fixes AX (Val.select t c a b : MX Val) := by
  unfold Val.select; axw
theorem ax_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes AX (Val.extractElement vt w v i : MX Val) := by
  unfold Val.extractElement; axw
theorem ax_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes AX (Val.insertElement vt w v e i : MX Val) := by
  unfold Val.insertElement; axw
theorem ax_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes AX (Val.shuffle t a b mask : MX Val) := by
  unfold Val.shuffle; axw
theorem ax_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes AX (Val.extractValue v is : MX Val)
  | v, [] => by unfold Val.extractValue; axw
  | v, i :: is => by unfold Val.extractValue; axw; exact ax_extractValue _ is
theorem ax_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes AX (Val.insertValue v e is : MX Val)
  | v, e, [] => by unfold Val.insertValue; axw
  | v, e, i :: is => by unfold Val.insertValue; axw; exact ax_insertValue _ e is

attribute [semwalk] ax_binOp ax_icmp ax_cast ax_select ax_extractElement
attribute [semwalk] ax_insertElement ax_shuffle ax_extractValue ax_insertValue

theorem ax_bitLanes (w : Nat) (v : Val) : Fixes AX (v.bitLanes w) := by
  unfold Val.bitLanes; axw
attribute [semwalk] ax_bitLanes
theorem ax_byteResolveR (b : Byte) : Fixes AX (b.resolveR) := by
  unfold Byte.resolveR; axw
attribute [semwalk] ax_byteResolveR
theorem ax_bytesResolveR (bs : List Byte) : Fixes AX (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; axw
attribute [semwalk] ax_bytesResolveR
theorem ax_bytesCastR (t : Ty) (bs : List Byte) : Fixes AX (Bytes.castR t bs) := by
  unfold Bytes.castR; axw
attribute [semwalk] ax_bytesCastR
theorem ax_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes AX (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; axw
attribute [semwalk] ax_bitcastLanesVal
theorem ax_bitcastVal (src dst : Ty) (v : Val) : Fixes AX (bitcastVal src dst v) := by
  unfold bitcastVal; axw
attribute [semwalk] ax_bitcastVal
theorem ax_fixedR (p : PPtr) : Fixes AX (p.fixedR) := by
  unfold PPtr.fixedR; axw
attribute [semwalk] ax_fixedR
theorem ax_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes AX (checkR p n a acc) := by
  unfold checkR; axw
attribute [semwalk] ax_checkR
theorem ax_exposeR (q : Ptr) : Fixes AX (exposeR q : MX Unit) := by
  unfold exposeR; axw
attribute [semwalk] ax_exposeR
theorem ax_addrR (p : PPtr) : Fixes AX (p.addrR) := by
  unfold PPtr.addrR; axw
attribute [semwalk] ax_addrR
theorem ax_castR (d : AddrSpace) (p : PPtr) : Fixes AX (p.castR d) := by
  unfold PPtr.castR; axw
attribute [semwalk] ax_castR
theorem ax_toIntR (b : Nat) (p : PPtr) : Fixes AX (p.toIntR b) := by
  unfold PPtr.toIntR; axw
attribute [semwalk] ax_toIntR
theorem ax_stampR (p : PPtr) : Fixes AX p.stampR := by
  unfold PPtr.stampR; axw
attribute [semwalk] ax_stampR
theorem ax_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes AX (castVal op fl src dst v) := by
  unfold castVal; axw
theorem ax_asIdx (v : Val) : Fixes AX v.asIdx := by unfold Val.asIdx; axw
theorem ax_addrOf (w : String) (p : Option Ptr) : Fixes AX (addrOf w p) := by
  unfold addrOf; axw

attribute [semwalk] ax_castVal ax_asIdx ax_addrOf

theorem ax_gepWalk (t : Ty) (is : List Int) : Fixes AX (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> axw
  | cons i is ih => cases t <;> simp only [gepWalk] <;> axw <;> exact ih _
attribute [semwalk] ax_gepWalk
theorem ax_gepTerms (t : Ty) (is : List Int) : Fixes AX (gepTerms t is) := by
  unfold gepTerms; axw
theorem ax_blockSize (b : BlockId) : Fixes AX (blockSize? b) := by
  unfold blockSize?; axw
theorem ax_blockAddr (b : BlockId) : Fixes AX (blockAddr? b) := by
  unfold blockAddr?; axw
attribute [semwalk] ax_gepTerms ax_blockSize ax_blockAddr
theorem ax_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes AX (gep fl t base idxs as) := by
  unfold gep; axw
attribute [semwalk] ax_gep

theorem ax_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes AX (provRes ρ sl v) := by
  unfold provRes; axw
attribute [semwalk] ax_provRes

mutual
theorem ax_constEval : ∀ c : Const, Fixes AX c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; axw
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; axw
  | .vec _ cs => by rw [Const.eval]; axw; exact ax_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; axw; exact ax_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; axw; exact ax_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (ax_constEval a) fun _ =>
      Fixes.bind (ax_constEval b) fun _ => ax_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (ax_constEval c) fun _ =>
      Fixes.bind (ax_castVal _ _ _ _ _) fun _ => ax_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; axw
    all_goals first | exact ax_constEval base | exact ax_constEvalList idxs
theorem ax_constEvalList : ∀ cs : List Const, Fixes AX (Const.evalList cs)
  | [] => by rw [Const.evalList]; axw
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (ax_constEval c) fun _ =>
      Fixes.bind (ax_constEvalList cs) fun _ => Fixes.pure' _
end

theorem ax_opdEval (ρ : Env) (a : Opd) : Fixes AX (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; axw
  | const c => exact ax_constEval c
theorem ax_opdEvalList (ρ : Env) (as : List Opd) : Fixes AX (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => ax_opdEval ρ _)

attribute [semwalk] ax_opdEval ax_opdEvalList

theorem ax_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes AX (p.resolveR n al c) := by
  unfold PPtr.resolveR; axw
attribute [semwalk] ax_resolveR
theorem ax_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes AX (p.resolveP n c) := by
  unfold PPtr.resolveP; axw
attribute [semwalk] ax_resolveP

theorem ax_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes AX (ptrIcmp p s a b) := by
  unfold ptrIcmp; axw
attribute [semwalk] ax_ptrIcmp
theorem ax_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes AX (icmpVal p s t a b) := by
  unfold icmpVal; axw
theorem ax_chooseInts : ∀ n, Fixes AX (chooseInts n)
  | 0 => by rw [chooseInts]; axw
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (ax_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] ax_chooseInts
theorem ax_chooseEnvs : ∀ n, Fixes AX (chooseEnvs n : MX (List Nat))
  | 0 => Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (ax_choose _) fun _ =>
      Fixes.bind (ax_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] ax_chooseEnvs

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem ax_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes AX (Libc.bulkGuard cfg what n : MX Unit) := by
  unfold Libc.bulkGuard; axw
attribute [semwalk] ax_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem ax_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes AX (Libc.cArea p n acc : MX _) := by
  unfold Libc.cArea; axw
attribute [semwalk] ax_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem ax_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes AX (Libc.areaBytes q n ur pz : MX _) := by
  unfold Libc.areaBytes; axw
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem ax_barCheck (p : PPtr) (n : Nat) : Fixes AX (Libc.barCheck p n : MX Unit) := by
  unfold Libc.barCheck; axw
attribute [semwalk] ax_areaBytes ax_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem ax_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes AX (Libc.readArea cfg what p n : MX _) := by
  unfold Libc.readArea; axw
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem ax_storeBytes (d : PPtr) (bs : List UInt8) : Fixes AX (Libc.storeBytes d bs : MX Unit) := by
  unfold Libc.storeBytes; axw
attribute [semwalk] ax_readArea ax_storeBytes
/-- A list's effects, in order (`List.forM`). -/
theorem ax_forM {γ : Type} {f : γ → MX PUnit} (hf : ∀ a, Fixes AX (f a)) :
    ∀ l : List γ, Fixes AX (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => ax_forM hf l
attribute [semwalk] ax_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem ax_draw (q : OS.Ask) : Fixes AX (Sys.draw q : MX OS.Answer) := by
  unfold Sys.draw; split <;> axw
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem ax_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes AX (Sys.copyIn cfg p n : MX (List UInt8)) := by
  unfold Sys.copyIn; axw
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem ax_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.copyOut cfg p bs : MX Unit) := by
  unfold Sys.copyOut; axw
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem ax_ensureStarted (cfg : SemCfg) : Fixes AX (Sys.ensureStarted cfg : MX Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; axw
attribute [semwalk] ax_draw ax_copyIn ax_copyOut ax_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem ax_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes AX (Sys.src cfg p : MX (Option (List Nat))) := by
  unfold Sys.src; split <;> axw
attribute [semwalk] ax_src
/-- The answer to a question (`Sys.answer`). -/
theorem ax_answer (cfg : SemCfg) (q : OS.Ask) : Fixes AX (Sys.answer cfg q : MX OS.Answer) := by
  unfold Sys.answer; split <;> axw
attribute [semwalk] ax_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem ax_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.osOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  axw
attribute [semwalk] ax_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem ax_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.runSection cfg c : MX Sys.Ret) := by
  unfold Sys.runSection; axw
attribute [semwalk] ax_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem ax_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.resume cfg c : MX Sys.Ret) := by
  unfold Sys.resume; axw
attribute [semwalk] ax_resume
/-- **A system call through the kernel's table** (`Sys.exec`) keeps the exit state. -/
theorem ax_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes AX (Sys.exec cfg pointer n args : MX Sys.Ret) := by
  unfold Sys.exec; axw
attribute [semwalk] ax_exec
theorem ax_freezeVal (v : Val) : Fixes AX (freezeVal v) := by
  unfold freezeVal; axw
theorem ax_applyLeaf (md : ValMd) (v : Val) : Fixes AX (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; axw
attribute [semwalk] ax_applyLeaf
theorem ax_mdApply (md : ValMd) (v : Val) : Fixes AX (md.apply v) := by
  unfold ValMd.apply; axw

attribute [semwalk] ax_icmpVal ax_freezeVal ax_mdApply
theorem ax_mdApplyPoison (md : ValMd) (v : Val) : Fixes AX (md.applyPoison v) := by
  unfold ValMd.applyPoison; axw
attribute [semwalk] ax_mdApplyPoison

theorem ax_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes AX (FVM.decode k dec : MX α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] ax_decode
theorem ax_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes AX (pick fp cs) := by
  unfold pick; axw
attribute [semwalk] ax_pick
theorem ax_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fbinVal fp op fl f a b) := by unfold fbinVal; axw
theorem ax_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes AX (fnegVal fp fl f a) := by unfold fnegVal; axw
theorem ax_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes AX (fcmpVal p fl f a b) := by unfold fcmpVal; axw
theorem ax_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes AX (fcastVal fp op fl nn src dst v) := by unfold fcastVal; axw
theorem ax_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmaVal fp t a b c) := by
  unfold fmaVal; axw
theorem ax_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes AX (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; axw
attribute [semwalk] ax_fbinVal ax_fnegVal ax_fcmpVal ax_fcastVal ax_fmaVal
attribute [semwalk] ax_fmuladdVal
theorem ax_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes AX (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact ax_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    axw
attribute [semwalk] ax_fbinCVal

theorem ax_bitextractVal (t : Ty) (src off : Val) :
    Fixes AX (bitextractVal t src off) := by
  unfold bitextractVal; axw
theorem ax_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes AX (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; axw
attribute [semwalk] ax_bitextractVal ax_bitinsertVal

theorem ax_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes AX (volatilePre okTy what p n a acc) := by
  unfold volatilePre; axw
attribute [semwalk] ax_volatilePre

theorem ax_cmpxchgCapture (t : Ty) (c r : Val) : Fixes AX (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; axw
attribute [semwalk] ax_cmpxchgCapture

theorem ax_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes AX (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; axw
attribute [semwalk] ax_instExec

theorem ax_excBlock (what : String) (v : Val) : Fixes AX (Eh.excBlock what v) := by
  unfold Eh.excBlock; axw
theorem ax_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes AX (Eh.getField p off t) := by
  unfold Eh.getField; axw
theorem ax_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes AX (Eh.setField p off t v) := by
  unfold Eh.setField; axw
attribute [semwalk] ax_excBlock ax_getField ax_setField
theorem ax_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes AX (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; axw
attribute [semwalk] ax_getPtrField
theorem ax_thrownType (what : String) (p : Ptr) : Fixes AX (Eh.thrownType what p) := by
  unfold Eh.thrownType; axw
theorem ax_caught : Fixes AX Eh.caught := by unfold Eh.caught; axw
theorem ax_setCaught (e : List Ptr) : Fixes AX (Eh.setCaught e) := by
  unfold Eh.setCaught; axw
theorem ax_release (p : Ptr) : Fixes AX (Eh.release p) := by unfold Eh.release; axw
attribute [semwalk] ax_thrownType ax_caught ax_setCaught ax_release
theorem ax_allocate (n : Nat) : Fixes AX (Eh.allocate n) := by unfold Eh.allocate; axw
theorem ax_free (obj : Val) : Fixes AX (Eh.free obj) := by unfold Eh.free; axw
theorem ax_throw_ (obj tinfo dtor : Val) : Fixes AX (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; axw
theorem ax_getExceptionPtr (exn : Val) : Fixes AX (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; axw
theorem ax_beginCatch (exn : Val) : Fixes AX (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; axw
theorem ax_endCatch : Fixes AX Eh.endCatch := by unfold Eh.endCatch; axw
attribute [semwalk] ax_allocate ax_free ax_throw_ ax_getExceptionPtr ax_beginCatch
attribute [semwalk] ax_endCatch
theorem ax_typeidFor (tinfo : Val) : Fixes AX (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; axw
theorem ax_catches (m : Module) (h t : GlobalId) : Fixes AX (Eh.catches m h t) := by
  unfold Eh.catches; axw
attribute [semwalk] ax_typeidFor ax_catches
theorem ax_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes AX (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; axw
  | .all :: _ => by rw [Eh.firstCatch]; axw
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (ax_catches m g t) fun b => by
      cases b
      · exact ax_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] ax_firstCatch
theorem ax_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes AX (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> axw
attribute [semwalk] ax_adjustedFor
theorem ax_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes AX (Eh.landing? m lp e) := by
  unfold Eh.landing?; axw
theorem ax_checkResume (e : Val) : Fixes AX (Eh.checkResume e) := by
  unfold Eh.checkResume; axw
attribute [semwalk] ax_checkResume ax_landing?

theorem ax_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes AX (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; axw
attribute [semwalk] ax_assumeAlignExec

theorem ax_intLanes (t : Ty) (v : Val) : Fixes AX (intLanes t v) := by
  unfold intLanes; axw
theorem ax_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes AX (ofLanes w b xs) := by
  unfold ofLanes; axw
attribute [semwalk] ax_intLanes ax_ofLanes
theorem ax_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes AX (lanes1 t f a) := by
  unfold lanes1; axw
theorem ax_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes AX (lanes2 t f a b) := by
  unfold lanes2; axw
theorem ax_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes AX (lanes3 t f a b c) := by
  unfold lanes3; axw
theorem ax_immBool (v : Val) : Fixes AX (immBool v) := by unfold immBool; axw
theorem ax_memLen (w : Nat) (v : Val) : Fixes AX (memLen w v) := by unfold memLen; axw

attribute [semwalk] ax_lanes1 ax_lanes2 ax_lanes3 ax_immBool ax_memLen
theorem ax_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes AX (checkInlineRanges i d s n) := by unfold checkInlineRanges; axw
attribute [semwalk] ax_checkInlineRanges
theorem ax_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes AX (copyOverlapUB d s n) := by unfold copyOverlapUB; axw
attribute [semwalk] ax_copyOverlapUB
theorem ax_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes AX (volatileBulk vol i d s n) := by unfold volatileBulk; axw
attribute [semwalk] ax_volatileBulk

theorem ax_volatileAfter (vol : Bool) : Fixes AX (volatileAfter vol) := by
  unfold volatileAfter; axw
attribute [semwalk] ax_volatileAfter

theorem ax_vaBuild (pr : VaPrep) : Fixes AX (vaBuild pr : MX VaRec) := by
  unfold vaBuild; axw
attribute [semwalk] ax_vaBuild
theorem ax_vaAreas : Fixes AX (vaAreas : MX (VaRec × Option VaPrep)) := by
  unfold vaAreas; axw
theorem ax_vaFill (p : Ptr) (bs : List Byte) : Fixes AX (vaFill p bs : MX Unit) := by
  unfold vaFill; axw
attribute [semwalk] ax_vaAreas ax_vaFill
theorem ax_vaStartExec (p : Val) : Fixes AX (vaStartExec p : MX Unit) := by
  unfold vaStartExec; axw
theorem ax_vaEndExec (p : Val) : Fixes AX (vaEndExec p : MX Unit) := by
  unfold vaEndExec; axw
theorem ax_vaCopyBytes (d s : PPtr) : Fixes AX (vaCopyBytes d s : MX Val) := by
  unfold vaCopyBytes; axw
attribute [semwalk] ax_vaCopyBytes
theorem ax_vaCopyExec (d s : Val) : Fixes AX (vaCopyExec d s : MX Unit) := by
  unfold vaCopyExec; axw
attribute [semwalk] ax_vaStartExec ax_vaEndExec ax_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem ax_rawWords : ∀ vs : List Val, Fixes AX (Sys.rawWords vs : MX (List Nat))
  | [] => by rw [Sys.rawWords]; axw
  | v :: vs => by rw [Sys.rawWords]; axw; exact ax_rawWords vs
attribute [semwalk] ax_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem ax_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.rawDecode mem num args : MX (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; axw
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem ax_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes AX (Sys.rawCopyIn bulk p n : MX (List UInt8)) := by
  unfold Sys.rawCopyIn; axw
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem ax_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes AX (Sys.rawCopyOut bulk p bs : MX Unit) := by
  unfold Sys.rawCopyOut; axw
attribute [semwalk] ax_rawDecode ax_rawCopyIn ax_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem ax_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.rawOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  axw
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem ax_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.quietOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  axw
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem ax_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes AX ((Sys.inOps cfg).run sp a : MX (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  axw
/-- What a section's run gives (`Sys.retOf`). -/
theorem ax_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes AX (Sys.retOf r : MX Sys.Ret) := by
  unfold Sys.retOf; axw
attribute [semwalk] ax_rawRun ax_quietRun ax_inRun ax_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem ax_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawSection cfg c : MX Sys.Ret) := by
  unfold Sys.rawSection; axw
theorem ax_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.quietSection cfg c : MX Sys.Ret) := by
  unfold Sys.quietSection; axw
theorem ax_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.inSection cfg c : MX Sys.Ret) := by
  unfold Sys.inSection; axw
attribute [semwalk] ax_rawSection ax_quietSection ax_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem ax_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes AX (Sys.rawQuiet cfg k c : MX Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; axw
  | k + 1, c => by rw [Sys.rawQuiet]; axw; exact ax_rawQuiet cfg k _
attribute [semwalk] ax_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem ax_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawCopying cfg c : MX Sys.Ret) := by
  unfold Sys.rawCopying; axw
attribute [semwalk] ax_rawCopying
theorem ax_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawWhole cfg c : MX Sys.Ret) := by
  unfold Sys.rawWhole; axw
attribute [semwalk] ax_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps
the exit state. -/
theorem ax_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes AX (Sys.raw cfg mem num args : MX Sys.Ret) := by
  unfold Sys.raw; axw
theorem ax_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes AX (Sys.rawResume cfg c : MX Sys.Ret) := by
  unfold Sys.rawResume; axw
attribute [semwalk] ax_raw ax_rawResume

/-- `ax_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
local macro "ax_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; axw)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem ax_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes AX (i.exec [] fty cfg) := by ax_intr
theorem ax_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a] fty cfg) := by ax_intr
theorem ax_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b] fty cfg) := by ax_intr
theorem ax_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c] fty cfg) := by ax_intr
theorem ax_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes AX (i.exec [a, b, c, d] fty cfg) := by ax_intr
theorem ax_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes AX (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by ax_intr

end IntrShapes

theorem ax_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes AX (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact ax_intrinsicExec_0 i
  · exact ax_intrinsicExec_1 i
  · exact ax_intrinsicExec_2 i
  · exact ax_intrinsicExec_3 i
  · exact ax_intrinsicExec_4 i
  · exact ax_intrinsicExec_5 i
attribute [semwalk] ax_intrinsicExec

theorem ax_func? (m : Module) (f : FnId) : Fixes AX (m.func? f) := by
  unfold Module.func?; axw
theorem ax_decl? (m : Module) (d : DeclId) : Fixes AX (m.decl? d) := by
  unfold Module.decl?; axw
theorem ax_block? (fn : Func) (l : Label) : Fixes AX (fn.block? l) := by
  unfold Func.block?; axw
attribute [semwalk] ax_func? ax_decl? ax_block?
theorem ax_codeTy (m : Module) (c : Code) : Fixes AX (codeTy m c) := by
  unfold codeTy; axw
attribute [semwalk] ax_codeTy
theorem ax_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes AX (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; axw
attribute [semwalk] ax_checkDerefBytes
theorem ax_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes AX (checkAttrs what a v) := by
  unfold checkAttrs; axw
attribute [semwalk] ax_checkAttrs
theorem ax_storeBackRead (p : Ptr) (n : Nat) : Fixes AX (storeBackRead p n) := by
  unfold storeBackRead; axw
attribute [semwalk] ax_storeBackRead
theorem ax_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes AX (byvalForbidden p n al) := by
  unfold byvalForbidden; axw
attribute [semwalk] ax_byvalForbidden
theorem ax_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes AX (abiCheck what as need p) := by
  unfold abiCheck; axw
attribute [semwalk] ax_abiCheck
theorem ax_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes AX (checkDeref what d n v as pend) := by
  unfold checkDeref; axw
attribute [semwalk] ax_checkDeref
theorem ax_poisonArg (n : Option Nat) (v : Val) : Fixes AX (poisonArg n v) := by
  unfold poisonArg; axw
attribute [semwalk] ax_poisonArg
theorem ax_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonParam a u x) := by
  unfold poisonParam; axw
attribute [semwalk] ax_poisonParam
theorem ax_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes AX (poisonRecorded i a u x) := by
  unfold poisonRecorded; axw
attribute [semwalk] ax_poisonRecorded
theorem ax_freeCopy (v : Val) : Fixes AX (freeCopy v) := by
  unfold freeCopy; axw
attribute [semwalk] ax_freeCopy
theorem ax_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (poisonDead a u x) := by
  unfold poisonDead; axw
attribute [semwalk] ax_poisonDead
theorem ax_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes AX (argAtExit a u x) := by
  unfold argAtExit; axw
attribute [semwalk] ax_argAtExit
theorem ax_foldlM {γ δ : Type} {f : γ → δ → MX γ} (hf : ∀ a b, Fixes AX (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes AX (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => ax_foldlM hf l c
theorem ax_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes AX (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by axw)) fun _ => ?_
  refine Fixes.bind (ax_foldlM (fun _ _ => by axw) _ _) fun _ => ?_
  axw
attribute [semwalk] ax_checkAttrsAll
theorem ax_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkAbi what as v) := by
  unfold checkAbi; axw
attribute [semwalk] ax_checkAbi
theorem ax_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes AX (checkArg what as v) := by
  unfold checkArg; axw
attribute [semwalk] ax_checkArg
theorem ax_pushAct (a : FnAttrs) : Fixes AX (pushAct a) := by
  unfold pushAct; axw
attribute [semwalk] ax_pushAct
theorem ax_poisonInitializes (pr : ParamShadow) :
    Fixes AX (poisonInitializes pr) := by
  unfold poisonInitializes; axw
theorem ax_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes AX (bindRoots cfg eff ps args) := by
  unfold bindRoots; axw
theorem ax_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes AX (checkFinalize pr x) := by
  unfold checkFinalize; axw
attribute [semwalk] ax_checkFinalize
theorem ax_finalizeInit (i : Nat) (x : Option Val) : Fixes AX (finalizeInit i x) := by
  unfold finalizeInit; axw
attribute [semwalk] ax_bindRoots ax_finalizeInit
theorem ax_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes AX (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; axw
  | _ :: ps, i => by
    rw [exitParams]
    have := ax_exitParams fin u arg ps (i + 1)
    axw
attribute [semwalk] ax_exitParams
theorem ax_enterActive (m : Module) (f : FnId) : Fixes AX (enterActive m f) := by
  unfold enterActive; axw
attribute [semwalk] ax_poisonInitializes ax_enterActive
theorem ax_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes AX (initFn cfg m f args site) := by
  unfold initFn; axw
attribute [semwalk] ax_initFn
theorem ax_vaTakeCall :
    Fixes AX (vaTakeCall : MX (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; axw
theorem ax_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes AX (vaPrep fn args ins : MX VaPrep) := by
  unfold vaPrep; axw
attribute [semwalk] ax_vaTakeCall ax_vaPrep
theorem ax_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes AX (vaInit cfg m f args site) := by
  unfold vaInit; axw
attribute [semwalk] ax_vaInit
theorem ax_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes AX (init cfg m c) := by
  unfold init; axw

theorem ax_popFrame : Fixes AX popFrame := by unfold popFrame; axw
attribute [semwalk] ax_popFrame
theorem ax_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes AX (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; axw
attribute [semwalk] ax_takeJump
theorem ax_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes AX (c.resolve m ρ cl) := by
  unfold Callee.resolve; axw
attribute [semwalk] ax_resolve
theorem ax_codeParamAttrs (m : Module) (c : Code) : Fixes AX (c.paramAttrs m) := by
  unfold Code.paramAttrs; axw
theorem ax_codeRetAttrs (m : Module) (c : Code) : Fixes AX (c.retAttrs m) := by
  unfold Code.retAttrs; axw
attribute [semwalk] ax_codeParamAttrs ax_codeRetAttrs
theorem ax_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes AX (t.retAttrs m) := by
  unfold CallTarget.retAttrs; axw
attribute [semwalk] ax_callTargetRetAttrs
theorem ax_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes AX (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; axw
  | i, ⟨_, _, _⟩ :: as => by
    have ih := ax_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; axw
theorem ax_checkStoreBacks : ∀ xs : List ArgPre, Fixes AX (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; axw
  | .val _ :: xs => by have ih := ax_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .copy .. :: xs => by have ih := ax_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .storeBack .. :: xs => by have ih := ax_checkStoreBacks xs; unfold checkStoreBacks; axw
  | .refused _ :: xs => by have ih := ax_checkStoreBacks xs; unfold checkStoreBacks; axw
theorem ax_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes AX (raiseRefused pend xs)
  | [] => by unfold raiseRefused; axw
  | .val _ :: xs => by have ih := ax_raiseRefused pend xs; unfold raiseRefused; axw
  | .copy .. :: xs => by have ih := ax_raiseRefused pend xs; unfold raiseRefused; axw
  | .storeBack .. :: xs => by have ih := ax_raiseRefused pend xs; unfold raiseRefused; axw
  | .refused _ :: _ => by unfold raiseRefused; axw
theorem ax_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes AX (makeCopies pre xs)
  | [] => by unfold makeCopies; axw
  | .val _ :: xs => by have ih := ax_makeCopies pre xs; unfold makeCopies; axw
  | .copy .. :: xs => by have ih := ax_makeCopies pre xs; unfold makeCopies; axw
  | .storeBack .. :: xs => by have ih := ax_makeCopies pre xs; unfold makeCopies; axw
  | .refused _ :: _ => by unfold makeCopies; axw
attribute [semwalk] ax_checkCallArgs ax_checkStoreBacks ax_raiseRefused ax_makeCopies
theorem ax_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes AX (chargeCopies cfg n : MX Unit) := by
  unfold chargeCopies; axw
theorem ax_releaseCopies (n : Nat) : Fixes AX (releaseCopies n : MX Unit) := by
  unfold releaseCopies; axw
attribute [semwalk] ax_chargeCopies ax_releaseCopies
theorem ax_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes AX (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; axw
attribute [semwalk] ax_evalCallArgs
theorem ax_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes AX (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; axw
  | _ :: _, [] => by unfold checkReturnedArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := ax_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; axw
attribute [semwalk] ax_checkReturnedArgs
theorem ax_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; axw
  | _ :: _, [] => by unfold unwindArgs; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := ax_unwindArgs as xs
    unfold unwindArgs; axw
attribute [semwalk] ax_unwindArgs
theorem ax_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes AX (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; axw
  | _ :: _, [] => by unfold unwindCopies; axw
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := ax_unwindCopies as xs
    unfold unwindCopies; axw
attribute [semwalk] ax_unwindCopies
theorem ax_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes AX (callResult c cr args v late) := by
  unfold callResult; axw
attribute [semwalk] ax_callResult
theorem ax_syncCheck (a : Atomic) : Fixes AX (syncCheck a) := by
  unfold syncCheck; axw
attribute [semwalk] ax_syncCheck
theorem ax_nosyncLate (m : Module) (i : Inst) : Fixes AX (nosyncLate m i) := by
  unfold nosyncLate; axw
attribute [semwalk] ax_nosyncLate
theorem ax_checkInstEffect (ρ : Env) (i : Inst) : Fixes AX (checkInstEffect ρ i) := by
  unfold checkInstEffect; axw
attribute [semwalk] ax_checkInstEffect
theorem ax_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes AX (checkCasWrite ρ i v) := by
  unfold checkCasWrite; axw
attribute [semwalk] ax_checkCasWrite
theorem ax_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideByval fn ρ h) := by
  unfold hideByval; axw
attribute [semwalk] ax_hideByval
theorem ax_markNoModRef (h : Bool) : Fixes AX (markNoModRef h) := by
  unfold markNoModRef; axw
attribute [semwalk] ax_markNoModRef
theorem ax_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes AX (hideFrame fn ρ h) := by
  unfold hideFrame; axw
attribute [semwalk] ax_hideFrame
theorem ax_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes AX (vaTailTag fn ρ tl i args : MX Unit) := by
  unfold vaTailTag; axw
attribute [semwalk] ax_vaTailTag
theorem ax_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes AX (vaNoteCall fty code args : MX Unit) := by
  unfold vaNoteCall; axw
theorem ax_vaExit (fn : Func) : Fixes AX (vaExit fn : MX Unit) := by
  unfold vaExit; axw
attribute [semwalk] ax_vaNoteCall ax_vaExit
theorem ax_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes AX (beginCall cfg m fn ρ c) := by
  unfold beginCall; axw
theorem ax_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes AX (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; axw
theorem ax_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes AX (leave fn ρ r) := by
  unfold leave; axw
attribute [semwalk] ax_beginCall ax_allocaStep ax_leave
theorem ax_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes AX (fnStep cfg m fr) := by
  unfold fnStep; axw
theorem ax_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes AX (padFor m fn k e) := by
  unfold padFor; axw
attribute [semwalk] ax_padFor
theorem ax_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes AX (fnResume m fr r) := by
  unfold fnResume; axw

theorem ax_allocCode (n : Nat) (u : Nat → Bool) : Fixes AX (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  axw
attribute [semwalk] ax_allocCode

theorem ax_initModule (m : Module) : Fixes AX (initModule m) := by
  unfold initModule
  axw

  exact ax_constEval _


/-! ## The thread library and the thread step's checks -/

@[semwalk] theorem ax_storeArg (p : Val) (t : Ty) (v : Val) (al : Nat) :
    Fixes AX (storeArg (H := GMem pk) p t v al) := by
  unfold storeArg; axw
@[semwalk] theorem ax_exitLimits (b : Bool) : Fixes AX (exitLimits (H := GMem pk) b) := by
  unfold exitLimits; axw
@[semwalk] theorem ax_withLimits (e : EnvFrame) {x : MX α} (st : α → Bool) (hx : Fixes AX x) :
    Fixes AX (withLimits (H := GMem pk) e x st) := by
  unfold withLimits; axw
@[semwalk] theorem ax_threadId (t : Tid) : Fixes AX (threadId? (H := GMem pk) t) := by
  unfold threadId?; axw
@[semwalk] theorem ax_failedStore (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes AX (failedStore (H := GMem pk) e dc p) := by
  unfold failedStore; axw
@[semwalk] theorem ax_joinDone (t : Tid) : Fixes AX (joinDone (H := GMem pk) t) := by
  unfold joinDone; axw
@[semwalk] theorem ax_joinedChecks (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes AX (joinedChecks (H := GMem pk) e dc p) := by
  unfold joinedChecks; axw
@[semwalk] theorem ax_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes AX (builtinResult (H := GMem pk) e dc args v) := by
  unfold builtinResult; axw
theorem ax_answerStep (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Fixes AX (answerStep (H := GMem pk) m a e st) := by
  unfold answerStep; axw
@[semwalk] theorem ax_joinNote (t u : Tid) : Fixes AX (joinNote (H := GMem pk) t u) := by
  unfold joinNote; axw
@[semwalk] theorem ax_joinChecks (t u : Tid) (e : EnvFrame) (args : List Val) :
    Fixes AX (joinChecks (H := GMem pk) t u e args) := by
  unfold joinChecks; axw
@[semwalk] theorem ax_threadPrelude (f : ThreadFn) (e : EnvFrame) (dc : Decl) :
    Fixes AX (threadPrelude (H := GMem pk) f e dc) := (fixes_threadPrelude f e dc).comp StG.atexit
@[semwalk] theorem ax_createChecks (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val)
    (an : Bool) (start : Val) : Fixes AX (createChecks (H := GMem pk) m e dc args an start) :=
  haveI : Who := Who.main; (fixes_createChecks m e dc args an start).comp StG.atexit
@[semwalk] theorem ax_createFailChecks (e : EnvFrame) (dc : Decl) (args : List Val) (an : Bool) :
    Fixes AX (createFailChecks (H := GMem pk) e dc args an) :=
  haveI : Who := Who.main; (fixes_createFailChecks e dc args an).comp StG.atexit
@[semwalk] theorem ax_checkStackFree (bs : Stack → List BlockId) (note : Bool) :
    Fixes AX (checkStackFree (H := GMem pk) bs note) := by
  unfold checkStackFree; axw
@[semwalk] theorem ax_freeThreadStack : Fixes AX (freeThreadStack (H := GMem pk)) := by
  unfold freeThreadStack; axw
/-- The release of a thread's own `errno` block keeps the exit state. -/
@[semwalk] theorem ax_errnoEnd : Fixes AX (errnoEnd (H := GMem pk)) := by
  unfold errnoEnd; axw

/-- **`pthread_create`, `pthread_join`, `pthread_exit`** keep the exit state. -/
theorem ax_threadCall (m : Module) (t : Tid) {f : ThreadFn} (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hf : f = .create ∨ f = .join ∨ f = .exit) :
    Fixes AX (threadCall (H := GMem pk) m t f dc e st) := by
  rcases hf with rfl | rfl | rfl
  · refine fixes_threadCall_create (ax_threadPrelude _ _ _) ?_ (fun _ _ => ?_) ?_
      (fun _ _ _ => ?_) (fun _ _ _ _ => ?_) fun _ => rfl
    all_goals (try unfold singleFirst?); (try unfold singleClear storeArg)
    all_goals axw
  all_goals
    unfold threadCall
    refine Fixes.bind (ax_threadPrelude _ _ _) fun args => ?_
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩ <;> dsimp only <;> axw

@[semwalk] theorem ax_threadActNext (i n₀ n₁ : Nat) :
    Fixes AX (threadActNext (H := GMem pk) i n₀ n₁) := by
  unfold threadActNext; axw
@[semwalk] theorem ax_mainStatus (v : Val) : Fixes AX (mainStatus (H := GMem pk) v) := by
  unfold mainStatus; axw
theorem ax_threadEnd (t : Tid) (r : Ret) : Fixes AX (threadEnd (H := GMem pk) t r) := by
  unfold threadEnd; axw

/-! ## No handler: a triple on the ends without a fault -/

set_option hygiene false in
local notation "HH" => (fun s : StG (GMem pk) => s.atexit.handlers = [])

theorem ht_of_ax {x : MX α} (h : Fixes AX x) : HT HH x (fun _ => HH) :=
  fun _ _ _ _ _ hp hr => (congrArg ExitState.handlers (h.run hr)).trans hp

theorem machStep_hh {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    (h : HT HH (mstep (sem (H := GMem pk) {} m) ms) (fun _ => HH)) :
    HT HH (machStep (H := GMem pk) {} m i ms) (fun _ => HH) := by
  unfold machStep
  refine HT.get_bind fun s₀ _ => ?_
  refine HT.bind (HT.pre h fun _ hp => hp.1) fun x => ?_
  refine HT.get_bind fun s₁ hs₁ => ?_
  have hk : HT (fun s' => HH s' ∧ s' = s₁)
      (threadActNext (H := GMem pk) i.enc s₀.nextAct s₁.nextAct >>= fun n =>
        (set { s₁ with nextAct := n,
                       deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pk)).isNone i s₁.spawned
                         s₁.stack x s₁.deferWhy } : MX PUnit) >>= fun _ => pure x)
      (fun _ => HH) := by
    refine HT.pre (P' := HH) ?_ fun _ h => h.1
    refine HT.bind (ht_of_ax (ax_threadActNext _ _ _)) fun n => ?_
    refine HT.bind (Q := fun _ => HH) (fun _ _ _ _ _ _ hr => by cases hr; exact hs₁) fun _ =>
      HT.pure' fun _ h => h
  split
  · split
    · simpa using hk
    · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  · simpa using hk

theorem tstepT_mach_hh {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    (hn : threadCallAt? m ms = none) (h : HT HH (mstep (sem (H := GMem pk) {} m) ms) (fun _ => HH)) :
    HT HH (tstepT (H := GMem pk) {} m i (.mach ms)) (fun _ => HH) := by
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := HH) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hn]
  dsimp only
  refine HT.bind (machStep_hh h) fun x => ?_
  rcases x with s' | r
  · exact HT.pure' fun _ h => h
  · exact ht_of_ax (ax_threadEnd _ _)

/-- **Exit processing with no handler** registers none. -/
theorem exitStep_hh (m : Module) (e : EnvFrame) (how : EnvExit) :
    HT HH (exitStep (H := GMem pk) m e how) (fun _ => HH) := by
  unfold exitStep
  refine HT.get_bind fun s hs => ?_
  have h0 : s.atexit.handlers = [] := hs
  dsimp only
  rw [h0]
  cases how with
  | main => exact HT.pre (ht_of_ax (ax_throwIllFormed _)) fun _ h => h.1
  | ret v => exact HT.pure' fun _ h => h.1
  | status c => exact HT.throw'

/-- **A return into an environment frame** registers no handler (the start frame's sets
`exiting`). -/
theorem resume_hh (e : EnvFrame) (r : Ret) :
    HT HH (EnvFrame.resume (H := GMem pk) e r) (fun _ => HH) := by
  cases r with
  | ret v =>
    simp only [EnvFrame.resume, wholeMem_gmem]
    split
    · exact HT.bind HT.modify' fun _ => HT.pure' fun s ⟨s0, h, hs⟩ => by subst hs; exact h
    · exact HT.pure' fun _ h => h
    · exact ht_of_ax (ax_unsupported _)
  | unwind _ =>
    simp only [EnvFrame.resume]
    split
    · exact HT.bind_inv (fun _ s _ _ _ hp hr => by cases hr; exact hp) fun _ => HT.throw'
    · exact ht_of_ax (ax_unsupported _)

/-- **An environment frame's step**, in exit processing or once started, at a declaration that is
no C++ runtime function unless it is a built-in. -/
theorem envStep_hh (m : Module) (e : EnvFrame) {dc : Decl} (hd : m.decls[e.decl]? = some dc)
    (h : e.exit = none → e.started = true ∧ (dc.builtin? = none → Eh.Fn.ofDecl? dc = none)) :
    HT HH (envStep (H := GMem pk) {} m e) (fun _ => HH) := by
  unfold envStep
  cases hx : e.exit with
  | some how => exact exitStep_hh m e how
  | none =>
    obtain ⟨hst, heh⟩ := h hx
    dsimp only
    refine HT.bind (Q := fun d s => d = dc ∧ HH s) ?_ fun d => ?_
    · unfold Module.decl?; rw [hd]; exact HT.pure' fun _ h => ⟨rfl, h⟩
    refine (Classical.em (d = dc)).elim (fun hdd => ?_) fun hdd =>
      fun _ _ _ _ _ h _ => absurd h.1 hdd
    subst hdd
    refine HT.pre (P' := HH) ?_ fun _ h => h.2
    cases hb : d.builtin? with
    | some f => simp only [hst]; exact HT.pure' fun _ h => h
    | none =>
      simp only [heh hb]
      unfold EnvFrame.step
      simp only [hst, wholeMem_gmem]
      exact HT.bind HT.any fun _ => HT.throw'

/-- **The bridge**: a triple of `tstepT` with no handler before and after is the step's. -/
theorem stepCtl_hh {m : Module} {i : Tid} {c : TCtlG (GMem pk)} {st₀ : StG (GMem pk)}
    (hsp : m.spawns = true)
    (h : HT HH (haveI : Who := Who.ofTid i; tstepT (H := GMem pk) {} m i c) (fun _ => HH))
    (hat : st₀.atexit.handlers = []) :
    StepCtl pk m i c st₀ fun _ s₁ => s₁.atexit.handlers = [] := by
  intro o x l nx s₁ hr
  rw [pg_step hsp] at hr
  letI : Who := Who.ofTid i
  exact HT.bind h (fun a => ht_raiseDeferred (pick := pk) (Q := fun _ s => s.atexit.handlers = []) a)
    o ((Pg pk m).L.set x st₀) l nx s₁ hat hr

/-- A thread-library declaration is no C++ runtime function. -/
theorem ehFn_none_of_threadFn {dc : Decl} {f : ThreadFn} (h : dc.threadFn? = some f) :
    Eh.Fn.ofDecl? dc = none := by
  have hall : ∀ tf ∈ ThreadFn.all, Eh.Fn.ofName? tf.name = none := by decide
  unfold Decl.threadFn? ThreadFn.ofName? at h
  unfold Eh.Fn.ofDecl?
  cases hfd : ThreadFn.all.find? (·.name == dc.name) with
  | none => rw [hfd] at h; cases h
  | some tf =>
    have h1 : tf.name = dc.name := by simpa using List.find?_some hfd
    rw [← h1, hall tf (List.mem_of_find?_eq_some hfd)]
    rfl

/-- **An environment frame of a declaration of the fragment**, unless it is a `printf` call that
has not started: the thread library's call, exit processing, or a started frame. -/
theorem env_hh {m : Module} {i : Tid} {e : EnvFrame} {st : List CallFrame} {dc : Decl}
    (hd : m.decls[e.decl]? = some dc) (hin : dc.inFrag = true)
    (hpf : ¬ (e.exit = none ∧ e.started = false ∧ dc.threadFn? = none)) :
    HT HH (tstepT (H := GMem pk) {} m i (.mach (.exec (.env e) st))) (fun _ => HH) := by
  cases hth : threadCallAt? m (.exec (.env e) st) with
  | some req =>
    obtain ⟨f, dc', e', st'⟩ := req
    have hf : dc.threadFn? = some f := by
      simp only [threadCallAt?, hd] at hth
      split at hth
      · obtain ⟨g, hg, hgf⟩ := Option.map_eq_some_iff.mp hth
        cases hgf; exact hg
      · cases hth
    have hf3 : f = .create ∨ f = .join ∨ f = .exit := by
      unfold Decl.inFrag at hin; rw [hf] at hin; revert hin; cases f <;> simp
    unfold tstepT
    refine HT.bind HT.modify' fun _ => HT.pre (P' := HH) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    dsimp only
    rw [hth]
    exact ht_of_ax (ax_threadCall _ _ _ _ _ hf3)
  | none =>
    refine tstepT_mach_hh hth ?_
    rw [mstep_exec, map_eq_pure_bind]
    refine HT.bind (envStep_hh m e hd fun hx => ?_) fun _ => HT.pure' fun _ h => h
    have hst : e.started = true := by
      cases hs : e.started
      · exfalso
        refine hpf ⟨hx, hs, ?_⟩
        simp only [threadCallAt?, hx, hs, hd] at hth
        simpa using hth
      · rfl
    refine ⟨hst, fun hb => ?_⟩
    cases htf : dc.threadFn? with
    | some f => exact ehFn_none_of_threadFn htf
    | none => simp [Decl.inFrag, htf, hb] at hin

end Walk

/-- **No step of the fragment registers an exit handler**: from a state with none, a thread step
at a control of the kinds the per-kind lemmas cover, the set-up being `entrySetup`'s, ends with
none. -/
theorem ctl_atexit_keep {pick : Pick} {m : Module} {i : Tid} {c : TCtlG (GMem pick)}
    {st₀ : StG (GMem pick)} (hsp : m.spawns = true) (_hfr : m.SumFrag = true) :
    CtlKind m c → (∀ su, c = .init su → ∃ f args, su = entrySetup m f args) →
    st₀.atexit.handlers = [] → StepCtl pick m i c st₀ fun _ s₁ => s₁.atexit.handlers = [] := by
  intro hk hsu hat
  letI : Who := Who.ofTid i
  cases c with
  | init su =>
    obtain ⟨f, args, rfl⟩ := hsu su rfl
    refine stepCtl_hh hsp ?_ hat
    unfold tstepT
    refine HT.bind HT.modify' fun _ =>
      HT.pre (P' := fun s : StG (GMem pick) => s.atexit.handlers = []) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    refine ht_of_ax (Fixes.map ?_)
    by_cases hi : ‹Who›.tid = .root
    · rw [initStep_eq _ hi]; unfold entrySetup
      exact Fixes.bind (Fixes.bind (ax_initModule m) fun _ => Fixes.pure' _) fun _ => Fixes.pure' _
    · rw [initStep_eq_child _ hi]; unfold entrySetup
      refine Fixes.bind ?_ fun p => Fixes.bind (Fixes.bind (ax_initModule m) fun _ => Fixes.pure' _)
        fun _ => Fixes.bind ?_ fun _ => Fixes.pure' _
      · unfold errnoNew; semwalk (disch := first | rfl | trivial)
      · unfold errnoInit; semwalk (disch := first | rfl | trivial)
  | mach ms =>
    cases ms with
    | call ct st =>
      refine stepCtl_hh hsp (tstepT_mach_hh rfl (ht_of_ax ?_)) hat
      rw [mstep_call]; exact Fixes.map (ax_init _ _ _)
    | ret r st =>
      refine stepCtl_hh hsp (tstepT_mach_hh rfl ?_) hat
      rcases st with _ | ⟨fr | e, st⟩
      · rw [mstep_ret_nil]; exact HT.pure' fun _ h => h
      · rw [mstep_ret_cons]; exact ht_of_ax (Fixes.map (ax_fnResume _ _ _))
      · rw [mstep_ret_cons, map_eq_pure_bind]
        exact HT.bind (resume_hh e r) fun _ => HT.pure' fun _ h => h
    | exec cf st =>
      cases cf with
      | fn fr =>
        refine stepCtl_hh hsp (tstepT_mach_hh rfl (ht_of_ax ?_)) hat
        rw [mstep_exec]; exact Fixes.map (ax_fnStep _ _ _)
      | env e =>
        obtain ⟨dc, hd, hin⟩ := hk
        by_cases hpf : e.exit = none ∧ e.started = false ∧ dc.threadFn? = none
        · have hb : dc.builtin? = some .printf := by
            simpa [Decl.inFrag, hpf.2.2] using hin
          exact fun o x l nx s₁ hr => (ctl_printf hsp hd hb hpf.2.1 hpf.1 o x l nx s₁ hr).elim
        · exact stepCtl_hh hsp (env_hh hd hin hpf) hat
  | answer a e st =>
    refine stepCtl_hh hsp ?_ hat
    unfold tstepT
    refine HT.bind HT.modify' fun _ =>
      HT.pre (P' := fun s : StG (GMem pick) => s.atexit.handlers = []) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    exact ht_of_ax (ax_answerStep _ _ _ _)
  | sync _ _ _ => exact hk.elim
  | wait _ _ => exact hk.elim

/-! ## `NoByval`, decided -/

/-- **No parameter of the module is `byval`**, as a Boolean (`NoByval`). -/
def _root_.LLVM2Lean.IR.Module.noByval (m : Module) : Bool :=
  m.funcs.all (fun fn => fn.paramAttrs.all fun a => a.byval.isNone) &&
    m.decls.all (fun dc => dc.paramAttrs.all fun a => a.byval.isNone)

theorem _root_.LLVM2Lean.IR.Module.noByval_spec {m : Module} (h : m.noByval = true) :
    NoByval m := by
  simp only [Module.noByval, Bool.and_eq_true, Array.all_eq_true] at h
  refine ⟨fun f fn hf a ha => ?_, fun d dc hd a ha => ?_⟩
  · obtain ⟨hj, hfj⟩ := Array.getElem?_eq_some_iff.mp hf
    have h1 := h.1 _ hj
    rw [hfj, List.all_eq_true] at h1
    exact Option.isNone_iff_eq_none.mp (h1 a ha)
  · obtain ⟨hj, hdj⟩ := Array.getElem?_eq_some_iff.mp hd
    have h1 := h.2 _ hj
    rw [hdj, List.all_eq_true] at h1
    exact Option.isNone_iff_eq_none.mp (h1 a ha)

end LLVM2Lean.IR.ThreadWalk
