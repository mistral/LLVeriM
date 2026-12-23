import LLVM2Lean.IR.Sem.Sys.Ops
import LLVM2Lean.IR.Sound.Logic
import LLVM2Lean.IR.Sem.RunSimp
import FVM.Core.Effects.Fixes
import FVM.Core.Effects.Rets

/-!
# Whole-program runs (docs: program logic, "Whole program runs")

`IR.run cfg m f args` is not the call `Module.call cfg m ⟨.fn f, args, [], {}⟩`: it initialises the
module (`initModule`), then runs the call on the machine above the start frame (`rootStack`), and
when the entry function returns `v` the start frame runs every exit handler registered with
`__cxa_atexit` (`StG.atexit.handlers`, `exitStep`) before the run returns `v` (C17 5.1.2.2.3:
returning from `main` is calling `exit`). A call contract gives the run's result only together with
a fact it does not state: no exit handler is registered when the call returns.

**No exit handler in a module without declarations** (`Module.call_noHandlers`). Only
`__cxa_atexit` registers a handler (`Eh.atexit`), and it runs in the environment frame of a
declaration (`envStep`, `Eh.Fn.ofDecl?`). The proof is the frame invariant (`FrameInv`) "no handler
is registered", under partial correctness (a fact about the state a run ends in, whatever its
outcome). A defined function's primitives (`init`, `fnStep`, `fnResume`) keep the whole exit
state (`Fixes StG.atexit`): one lemma per definition, bottom-up, each by unfolding the definition
and walking it with the `keeps` tactic (`semwalk`), as `Progress/Rule2.lean` proves that they
terminate.
An environment frame keeps the invariant in a module without declarations: its step fails on the
missing declaration or, in exit processing, finds no handler to call (`envStep_noHandlers`), and
its resumption adds none (`envResume_noHandlers`). So the invariant need not know which frames a
call creates (the module's calls create no environment frame: `init` fails on a declaration). It
is "no handler", not "the same exit state": the start frame's resumption sets `exiting`, and an
environment frame in exit processing calls (and removes) the latest handler.

**Module initialisation** registers no handler either (`keeps_initModule`). That it cannot fail in
a module without global variables or kernels (`TST.initModule_of_globals`) is a total-correctness
fact, stated with total state triples (`TST`, the total counterpart of checker
soundness's `Sound.ST`): a block finds an address whenever one is admissible
(`Mem.alloc_ok_of_admissible`), a code block always (`Mem.allocFunc_ok`, `TST.allocCode`).

**The run** (`run_of_call`): a triple of `initModule` that ends without a handler, and a call
contract that returns a value, give the run's result: `runM_call_cons` runs the call, then the
start frame begins exit processing and, with no handler, returns the value
(`runM_rootStack_ret`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

/-! ## Computations that keep a state invariant -/

section Keeps

variable {α β γ : Type}

/-- **`x` keeps `P`**: every run of `x` from a state satisfying `P` that returns or raises an
outcome ends in a state satisfying `P`, at every oracle (a diverging run ends in no state). -/
structure Preserves (P : St → Prop) (x : M α) : Prop where
  run : ∀ o s, P s → match x.run o s with
    | .ret _ (_, s') => P s'
    | .div _ => True

variable {P : St → Prop} {π : St → β}

theorem preserves_pure (a : α) : Preserves P (pure a : M α) := ⟨fun _ _ h => h⟩
theorem preserves_throw (e : Outcome) : Preserves P (throw e : M α) := ⟨fun _ _ h => h⟩
theorem preserves_modify {f : St → St} (h : ∀ s, P s → P (f s)) :
    Preserves P (modify f : M PUnit) :=
  ⟨fun _ s hs => h s hs⟩

theorem preserves_bind {x : M α} {f : α → M γ} (hx : Preserves P x)
    (hf : ∀ a, Preserves P (f a)) : Preserves P (x >>= f) := by
  refine ⟨fun o s hs => ?_⟩
  have h1 := hx.run o s hs
  rw [SemM.run_bind]
  revert h1
  cases x.run o s with
  | div t => intro _; trivial
  | ret l p =>
    obtain ⟨r, s1⟩ := p
    intro h1
    cases r with
    | ok a =>
      have h2 := (hf a).run o s1 h1
      simp only [T.ret_bind]
      revert h2
      cases (f a).run o s1 with
      | div t => intro _; trivial
      | ret l' p' => exact id
    | error e => exact h1

/-- A computation that keeps `π` (`Fixes`, `FVM/Core/Effects/Fixes.lean`) keeps every property of
it. -/
theorem preserves_of_fixes {x : M α} (h : Fixes π x) (Q : β → Prop) :
    Preserves (fun s => Q (π s)) x := by
  refine ⟨fun o s hs => ?_⟩
  cases hr : x.run o s with
  | div t => trivial
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    show Q (π s')
    rw [h.run hr]; exact hs

/-! ### The tactic -/

/-- Prove `Fixes StG.atexit x` by walking `x` (`semwalk`, `FVM/Core/Effects/Walk.lean`) down to
registered leaves (`@[semwalk]`), state updates (`modify f` and the oracle reads, with the side
goal that they keep the exit state, closed by `rfl` on the setters of the other fields) and
hypotheses. Goals it cannot decompose are left open. -/
macro "keeps" : tactic => `(tactic| semwalk (disch := rfl))

/-! ## A defined function's primitives keep the exit state

One lemma per definition, bottom-up, in the order of `Progress/Rule2.lean`; the environment's
definitions (`Libc`, `Sem/Havoc.lean`, `Sem/Callback.lean`, `envStep`) are left out, and so is the
C++ runtime's `Eh.exec`, which runs `__cxa_atexit` (`Eh.atexit`). -/

/-! ### State, memory and outcomes -/

theorem keeps_liftExcept (e : Except Outcome α) : Fixes StG.atexit (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem keeps_ub (why : String) : Fixes StG.atexit (ub why : M α) := Fixes.throw' _
theorem keeps_unsupported (w : String) : Fixes StG.atexit (unsupported w : M α) := Fixes.throw' _
theorem keeps_throwIllFormed (w : String) : Fixes StG.atexit (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem keeps_getMem : Fixes StG.atexit getMem := by unfold getMem; keeps
theorem keeps_getAddrs : Fixes StG.atexit getAddrs := by unfold getAddrs; keeps
theorem keeps_setMem (mm : Mem) : Fixes StG.atexit (setMem mm) := by unfold setMem; keeps

attribute [semwalk] keeps_liftExcept keeps_ub keeps_unsupported keeps_throwIllFormed keeps_getMem
attribute [semwalk] keeps_getAddrs keeps_setMem

/-- A memory operation changes the memory only (`setMem`). -/
theorem keeps_memRead (f : Mem → Except Outcome α) : Fixes StG.atexit (memRead f) := by
  unfold memRead; keeps
theorem keeps_memWrite (f : Mem → Except Outcome Mem) : Fixes StG.atexit (memWrite f) := by
  unfold memWrite; keeps
theorem keeps_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes StG.atexit (liftMem f) := by
  unfold liftMem; keeps
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem keeps_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes StG.atexit (stackWrite f : M Unit) := by
  unfold stackWrite; keeps

attribute [semwalk] keeps_memRead keeps_memWrite keeps_liftMem keeps_stackWrite

/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem keeps_access {β : Type} (r : CReq β) : Fixes StG.atexit (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact keeps_memRead _ | exact keeps_memWrite _ | exact keeps_liftMem _ | exact Fixes.pure' _
    | (split <;> exact keeps_memWrite _)

attribute [semwalk] keeps_access

/-- An OS request writes the heap, the counters and the OS state only (`LHeapFrame.osReq`). -/
theorem keeps_osReq {β : Type} (r : OSReq β) : Fixes StG.atexit (LHeap.osReq (H := Mem) w r) :=
  (LHeapFrame.osReq w r).comp StG.atexit

attribute [semwalk] keeps_osReq

/-- The main-thread gate (`Sys.onMain`) writes nothing beside what the entry writes. -/
theorem keeps_onMain [Who] {α : Type} {x : M α} (hx : Fixes StG.atexit x) :
    Fixes StG.atexit (Sys.onMain x) :=
  Sys.fixes_onMain hx

attribute [semwalk] keeps_onMain

/-! ### Activation limits (`Sem/State.lean`) -/

theorem keeps_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes StG.atexit (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; keeps
theorem keeps_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes StG.atexit (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; keeps
theorem keeps_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes StG.atexit (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> keeps
attribute [semwalk] keeps_checkEffect keeps_checkFree keeps_fnNofreeAfter
theorem keeps_checkRead (p : PPtr) (n : Nat) : Fixes StG.atexit (checkRead p n) := by
  unfold checkRead; keeps
theorem keeps_poisonInits (z : Option InitPz) : Fixes StG.atexit (poisonInits z) := by
  unfold poisonInits; split
  · keeps
  · split <;> keeps
theorem keeps_checkWrite (p : PPtr) (n : Nat) : Fixes StG.atexit (checkWrite p n) := by
  unfold checkWrite; keeps
attribute [semwalk] keeps_checkRead keeps_poisonInits keeps_checkWrite
theorem keeps_checkRmw (p : PPtr) (n : Nat) : Fixes StG.atexit (checkRmw p n) := by
  unfold checkRmw; keeps
attribute [semwalk] keeps_checkRmw
theorem keeps_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes StG.atexit (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; keeps
attribute [semwalk] keeps_checkAtomicRmw
theorem keeps_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes StG.atexit (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; keeps
attribute [semwalk] keeps_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem keeps_asInt (w : Nat) (v : Val) : Fixes StG.atexit (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
attribute [semwalk] keeps_asInt
theorem keeps_asIntLanes (w : Nat) (v : Val) :
    Fixes StG.atexit (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keeps
theorem keeps_asPtr (v : Val) : Fixes StG.atexit (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
theorem keeps_asVec (v : Val) : Fixes StG.atexit (v.asVec : M (List Val)) := by
  unfold Val.asVec; keeps
theorem keeps_asAgg (v : Val) : Fixes StG.atexit (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keeps
theorem keeps_asBytes (v : Val) : Fixes StG.atexit (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keeps
theorem keeps_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes StG.atexit (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keeps

attribute [semwalk] keeps_asIntLanes keeps_asPtr keeps_asVec keeps_asAgg keeps_asBytes
  keeps_getDefined

theorem keeps_asCond (w : Nat) (why : String) (v : Val) :
    Fixes StG.atexit (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keeps
theorem keeps_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes StG.atexit (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keeps
theorem keeps_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes StG.atexit (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keeps

attribute [semwalk] keeps_asCond keeps_ibinRun keeps_runLanes

theorem keeps_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes StG.atexit (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keeps
theorem keeps_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes StG.atexit (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keeps
theorem keeps_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes StG.atexit (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keeps
theorem keeps_select1 (t : Ty) (c a b : Val) : Fixes StG.atexit (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keeps
attribute [semwalk] keeps_select1
theorem keeps_select (t : Ty) (c a b : Val) : Fixes StG.atexit (Val.select t c a b : M Val) := by
  unfold Val.select; keeps
theorem keeps_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes StG.atexit (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keeps
theorem keeps_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes StG.atexit (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keeps
theorem keeps_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes StG.atexit (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keeps
theorem keeps_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes StG.atexit (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keeps
  | v, i :: is => by unfold Val.extractValue; keeps; exact keeps_extractValue _ is
theorem keeps_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes StG.atexit (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keeps
  | v, e, i :: is => by unfold Val.insertValue; keeps; exact keeps_insertValue _ e is

attribute [semwalk] keeps_binOp keeps_icmp keeps_cast keeps_select keeps_extractElement
attribute [semwalk] keeps_insertElement keeps_shuffle keeps_extractValue keeps_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem keeps_bitLanes (w : Nat) (v : Val) : Fixes StG.atexit (v.bitLanes w) := by
  unfold Val.bitLanes; keeps
attribute [semwalk] keeps_bitLanes
theorem keeps_byteResolveR (b : Byte) : Fixes StG.atexit (b.resolveR) := by
  unfold Byte.resolveR; keeps
attribute [semwalk] keeps_byteResolveR
theorem keeps_bytesResolveR (bs : List Byte) : Fixes StG.atexit (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keeps
attribute [semwalk] keeps_bytesResolveR
theorem keeps_bytesCastR (t : Ty) (bs : List Byte) : Fixes StG.atexit (Bytes.castR t bs) := by
  unfold Bytes.castR; keeps
attribute [semwalk] keeps_bytesCastR
theorem keeps_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes StG.atexit (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keeps
attribute [semwalk] keeps_bitcastLanesVal
theorem keeps_bitcastVal (src dst : Ty) (v : Val) : Fixes StG.atexit (bitcastVal src dst v) := by
  unfold bitcastVal; keeps
attribute [semwalk] keeps_bitcastVal
theorem keeps_fixedR (p : PPtr) : Fixes StG.atexit (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [semwalk] keeps_fixedR
theorem keeps_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes StG.atexit (checkR p n a acc) := by
  unfold checkR; keeps
attribute [semwalk] keeps_checkR
theorem keeps_exposeR (q : Ptr) : Fixes StG.atexit (exposeR q : M Unit) := by
  rw [exposeR_mem]; keeps
attribute [semwalk] keeps_exposeR
theorem keeps_addrR (p : PPtr) : Fixes StG.atexit (p.addrR) := by
  unfold PPtr.addrR; keeps
attribute [semwalk] keeps_addrR
theorem keeps_castR (d : AddrSpace) (p : PPtr) : Fixes StG.atexit (p.castR d) := by
  unfold PPtr.castR; keeps
attribute [semwalk] keeps_castR
theorem keeps_toIntR (b : Nat) (p : PPtr) : Fixes StG.atexit (p.toIntR b) := by
  unfold PPtr.toIntR; keeps
attribute [semwalk] keeps_toIntR
theorem keeps_stampR (p : PPtr) : Fixes StG.atexit p.stampR := by
  unfold PPtr.stampR; keeps
attribute [semwalk] keeps_stampR
theorem keeps_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes StG.atexit (castVal op fl src dst v) := by
  unfold castVal; keeps
theorem keeps_asIdx (v : Val) : Fixes StG.atexit v.asIdx := by unfold Val.asIdx; keeps
theorem keeps_addrOf (w : String) (p : Option Ptr) : Fixes StG.atexit (addrOf w p) := by
  unfold addrOf; keeps

attribute [semwalk] keeps_castVal keeps_asIdx keeps_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem keeps_gepWalk (t : Ty) (is : List Int) : Fixes StG.atexit (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keeps <;> exact ih _
attribute [semwalk] keeps_gepWalk
theorem keeps_gepTerms (t : Ty) (is : List Int) : Fixes StG.atexit (gepTerms t is) := by
  unfold gepTerms; keeps
theorem keeps_blockSize (b : BlockId) : Fixes StG.atexit (blockSize? b) := by
  unfold blockSize?; keeps
theorem keeps_blockAddr (b : BlockId) : Fixes StG.atexit (blockAddr? b) := by
  unfold blockAddr?; keeps
attribute [semwalk] keeps_gepTerms keeps_blockSize keeps_blockAddr
theorem keeps_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes StG.atexit (gep fl t base idxs as) := by
  unfold gep; keeps
attribute [semwalk] keeps_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem keeps_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes StG.atexit (provRes ρ sl v) := by
  unfold provRes; keeps
attribute [semwalk] keeps_provRes

mutual
theorem keeps_constEval : ∀ c : Const, Fixes StG.atexit c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; keeps
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; keeps
  | .vec _ cs => by rw [Const.eval]; keeps; exact keeps_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; keeps; exact keeps_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; keeps; exact keeps_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (keeps_constEval a) fun _ =>
      Fixes.bind (keeps_constEval b) fun _ => keeps_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (keeps_constEval c) fun _ =>
      Fixes.bind (keeps_castVal _ _ _ _ _) fun _ => keeps_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; keeps
    all_goals first | exact keeps_constEval base | exact keeps_constEvalList idxs
theorem keeps_constEvalList : ∀ cs : List Const, Fixes StG.atexit (Const.evalList cs)
  | [] => by rw [Const.evalList]; keeps
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (keeps_constEval c) fun _ =>
      Fixes.bind (keeps_constEvalList cs) fun _ => Fixes.pure' _
end

theorem keeps_opdEval (ρ : Env) (a : Opd) : Fixes StG.atexit (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keeps
  | const c => exact keeps_constEval c
theorem keeps_opdEvalList (ρ : Env) (as : List Opd) : Fixes StG.atexit (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => keeps_opdEval ρ _)

attribute [semwalk] keeps_opdEval keeps_opdEvalList

theorem keeps_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.atexit (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [semwalk] keeps_resolveR
theorem keeps_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.atexit (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
attribute [semwalk] keeps_resolveP

/-! ### Instructions -/

theorem keeps_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes StG.atexit (ptrIcmp p s a b) := by
  unfold ptrIcmp; keeps
attribute [semwalk] keeps_ptrIcmp
theorem keeps_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes StG.atexit (icmpVal p s t a b) := by
  unfold icmpVal; keeps
/-- One internal choice per leaf: recursion on the count. -/
theorem keeps_chooseInts : ∀ n, Fixes StG.atexit (chooseInts n)
  | 0 => by rw [chooseInts]; keeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keeps_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] keeps_chooseInts

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem Sys.keeps_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes StG.atexit (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; keeps
attribute [semwalk] Sys.keeps_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem Sys.keeps_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes StG.atexit (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; keeps
attribute [semwalk] Sys.keeps_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem Sys.keeps_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes StG.atexit (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes; keeps
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem Sys.keeps_barCheck (p : PPtr) (n : Nat) :
    Fixes StG.atexit (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; keeps
attribute [semwalk] Sys.keeps_areaBytes Sys.keeps_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem Sys.keeps_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes StG.atexit (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; keeps
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem Sys.keeps_storeBytes (d : PPtr) (bs : List UInt8) :
    Fixes StG.atexit (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes; keeps
attribute [semwalk] Sys.keeps_readArea Sys.keeps_storeBytes
/-- One environment answer per byte: recursion on the count. -/
theorem keeps_chooseEnvs : ∀ n, Fixes StG.atexit (chooseEnvs n)
  | 0 => by rw [chooseEnvs]; keeps
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (keeps_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] keeps_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem Sys.keeps_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Fixes StG.atexit (f a)) :
    ∀ l : List γ, Fixes StG.atexit (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => Sys.keeps_forM hf l
attribute [semwalk] Sys.keeps_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem Sys.keeps_draw (q : OS.Ask) : Fixes StG.atexit (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; split <;> keeps
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem Sys.keeps_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes StG.atexit (Sys.copyIn cfg p n : M (List UInt8)) := by
  unfold Sys.copyIn; keeps
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem Sys.keeps_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes StG.atexit (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; keeps
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem Sys.keeps_ensureStarted (cfg : SemCfg) :
    Fixes StG.atexit (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; keeps
attribute [semwalk] Sys.keeps_draw Sys.keeps_copyIn Sys.keeps_copyOut Sys.keeps_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem Sys.keeps_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes StG.atexit (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; split <;> keeps
attribute [semwalk] Sys.keeps_src
/-- The answer to a question (`Sys.answer`). -/
theorem Sys.keeps_answer (cfg : SemCfg) (q : OS.Ask) :
    Fixes StG.atexit (Sys.answer cfg q : M OS.Answer) := by
  unfold Sys.answer; split <;> keeps
attribute [semwalk] Sys.keeps_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem Sys.keeps_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.atexit ((Sys.osOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  keeps
attribute [semwalk] Sys.keeps_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem Sys.keeps_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.runSection cfg c : M Sys.Ret) := by
  unfold Sys.runSection; keeps
attribute [semwalk] Sys.keeps_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem Sys.keeps_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.resume cfg c : M Sys.Ret) := by
  unfold Sys.resume; keeps
attribute [semwalk] Sys.keeps_resume
/-- **A system call through the kernel's table** (`Sys.exec`) keeps the exit state. -/
theorem Sys.keeps_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes StG.atexit (Sys.exec cfg pointer n args : M Sys.Ret) := by
  unfold Sys.exec; keeps
attribute [semwalk] Sys.keeps_exec
theorem keeps_freezeVal (v : Val) : Fixes StG.atexit (freezeVal v) := by
  unfold freezeVal; keeps
theorem keeps_applyLeaf (md : ValMd) (v : Val) : Fixes StG.atexit (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [semwalk] keeps_applyLeaf
theorem keeps_mdApply (md : ValMd) (v : Val) : Fixes StG.atexit (md.apply v) := by
  unfold ValMd.apply; keeps

attribute [semwalk] keeps_icmpVal keeps_freezeVal keeps_mdApply
theorem keeps_mdApplyPoison (md : ValMd) (v : Val) : Fixes StG.atexit (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
attribute [semwalk] keeps_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem keeps_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes StG.atexit (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] keeps_decode
theorem keeps_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes StG.atexit (pick fp cs) := by
  unfold pick; keeps
attribute [semwalk] keeps_pick
theorem keeps_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.atexit (fbinVal fp op fl f a b) := by unfold fbinVal; keeps
theorem keeps_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes StG.atexit (fnegVal fp fl f a) := by unfold fnegVal; keeps
theorem keeps_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes StG.atexit (fcmpVal p fl f a b) := by unfold fcmpVal; keeps
theorem keeps_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes StG.atexit (fcastVal fp op fl nn src dst v) := by unfold fcastVal; keeps
theorem keeps_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.atexit (fmaVal fp t a b c) := by
  unfold fmaVal; keeps
theorem keeps_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes StG.atexit (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; keeps
attribute [semwalk] keeps_fbinVal keeps_fnegVal keeps_fcmpVal keeps_fcastVal keeps_fmaVal
attribute [semwalk] keeps_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem keeps_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes StG.atexit (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact keeps_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    keeps
attribute [semwalk] keeps_fbinCVal

theorem keeps_bitextractVal (t : Ty) (src off : Val) :
    Fixes StG.atexit (bitextractVal t src off) := by
  unfold bitextractVal; keeps
theorem keeps_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes StG.atexit (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keeps
attribute [semwalk] keeps_bitextractVal keeps_bitinsertVal

theorem keeps_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes StG.atexit (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keeps
attribute [semwalk] keeps_volatilePre

theorem keeps_cmpxchgCapture (t : Ty) (c r : Val) : Fixes StG.atexit (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; keeps
attribute [semwalk] keeps_cmpxchgCapture

theorem keeps_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes StG.atexit (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; keeps
attribute [semwalk] keeps_instExec

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem keeps_excBlock (what : String) (v : Val) : Fixes StG.atexit (Eh.excBlock what v) := by
  unfold Eh.excBlock; keeps
theorem keeps_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes StG.atexit (Eh.getField p off t) := by
  unfold Eh.getField; keeps
theorem keeps_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes StG.atexit (Eh.setField p off t v) := by
  unfold Eh.setField; keeps
attribute [semwalk] keeps_excBlock keeps_getField keeps_setField
theorem keeps_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes StG.atexit (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; keeps
attribute [semwalk] keeps_getPtrField
theorem keeps_thrownType (what : String) (p : Ptr) : Fixes StG.atexit (Eh.thrownType what p) := by
  unfold Eh.thrownType; keeps
theorem keeps_caught : Fixes StG.atexit Eh.caught := by unfold Eh.caught; keeps
theorem keeps_setCaught (e : List Ptr) : Fixes StG.atexit (Eh.setCaught e) := by
  unfold Eh.setCaught; keeps
theorem keeps_release (p : Ptr) : Fixes StG.atexit (Eh.release p) := by unfold Eh.release; keeps
attribute [semwalk] keeps_thrownType keeps_caught keeps_setCaught keeps_release
theorem keeps_allocate (n : Nat) : Fixes StG.atexit (Eh.allocate n) := by unfold Eh.allocate; keeps
theorem keeps_free (obj : Val) : Fixes StG.atexit (Eh.free obj) := by unfold Eh.free; keeps
theorem keeps_throw_ (obj tinfo dtor : Val) : Fixes StG.atexit (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; keeps
theorem keeps_getExceptionPtr (exn : Val) : Fixes StG.atexit (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; keeps
theorem keeps_beginCatch (exn : Val) : Fixes StG.atexit (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; keeps
theorem keeps_endCatch : Fixes StG.atexit Eh.endCatch := by unfold Eh.endCatch; keeps
attribute [semwalk] keeps_allocate keeps_free keeps_throw_ keeps_getExceptionPtr keeps_beginCatch
attribute [semwalk] keeps_endCatch
theorem keeps_typeidFor (tinfo : Val) : Fixes StG.atexit (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; keeps
theorem keeps_catches (m : Module) (h t : GlobalId) : Fixes StG.atexit (Eh.catches m h t) := by
  unfold Eh.catches; keeps
attribute [semwalk] keeps_typeidFor keeps_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem keeps_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes StG.atexit (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; keeps
  | .all :: _ => by rw [Eh.firstCatch]; keeps
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (keeps_catches m g t) fun b => by
      cases b
      · exact keeps_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] keeps_firstCatch
theorem keeps_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes StG.atexit (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> keeps
attribute [semwalk] keeps_adjustedFor
theorem keeps_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes StG.atexit (Eh.landing? m lp e) := by
  unfold Eh.landing?; keeps
theorem keeps_checkResume (e : Val) : Fixes StG.atexit (Eh.checkResume e) := by
  unfold Eh.checkResume; keeps
attribute [semwalk] keeps_checkResume keeps_landing?

/-! ### Intrinsics -/

theorem keeps_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes StG.atexit (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; keeps
attribute [semwalk] keeps_assumeAlignExec

theorem keeps_intLanes (t : Ty) (v : Val) : Fixes StG.atexit (intLanes t v) := by
  unfold intLanes; keeps
theorem keeps_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes StG.atexit (ofLanes w b xs) := by
  unfold ofLanes; keeps
attribute [semwalk] keeps_intLanes keeps_ofLanes
theorem keeps_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes StG.atexit (lanes1 t f a) := by
  unfold lanes1; keeps
theorem keeps_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes StG.atexit (lanes2 t f a b) := by
  unfold lanes2; keeps
theorem keeps_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes StG.atexit (lanes3 t f a b c) := by
  unfold lanes3; keeps
theorem keeps_immBool (v : Val) : Fixes StG.atexit (immBool v) := by unfold immBool; keeps
theorem keeps_memLen (w : Nat) (v : Val) : Fixes StG.atexit (memLen w v) := by unfold memLen; keeps

attribute [semwalk] keeps_lanes1 keeps_lanes2 keeps_lanes3 keeps_immBool keeps_memLen
theorem keeps_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes StG.atexit (checkInlineRanges i d s n) := by unfold checkInlineRanges; keeps
attribute [semwalk] keeps_checkInlineRanges
theorem keeps_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes StG.atexit (copyOverlapUB d s n) := by unfold copyOverlapUB; keeps
attribute [semwalk] keeps_copyOverlapUB
theorem keeps_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes StG.atexit (volatileBulk vol i d s n) := by unfold volatileBulk; keeps
attribute [semwalk] keeps_volatileBulk

theorem keeps_volatileAfter (vol : Bool) : Fixes StG.atexit (volatileAfter vol) := by
  unfold volatileAfter; keeps
attribute [semwalk] keeps_volatileAfter

/-- The variable argument intrinsics (`Sem/VaList.lean`); the first `va_start` makes
the areas (`vaAreas`, `vaBuild`). -/
theorem keeps_vaBuild (pr : VaPrep) : Fixes StG.atexit (vaBuild pr : M VaRec) := by
  unfold vaBuild; keeps
attribute [semwalk] keeps_vaBuild
theorem keeps_vaAreas : Fixes StG.atexit (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; keeps
theorem keeps_vaFill (p : Ptr) (bs : List Byte) : Fixes StG.atexit (vaFill p bs : M Unit) := by
  unfold vaFill; keeps
attribute [semwalk] keeps_vaAreas keeps_vaFill
theorem keeps_vaStartExec (p : Val) : Fixes StG.atexit (vaStartExec p : M Unit) := by
  unfold vaStartExec; keeps
theorem keeps_vaEndExec (p : Val) : Fixes StG.atexit (vaEndExec p : M Unit) := by
  unfold vaEndExec; keeps
theorem keeps_vaCopyBytes (d s : PPtr) : Fixes StG.atexit (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; keeps
attribute [semwalk] keeps_vaCopyBytes
theorem keeps_vaCopyExec (d s : Val) : Fixes StG.atexit (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; keeps
attribute [semwalk] keeps_vaStartExec keeps_vaEndExec keeps_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem Sys.keeps_rawWords : ∀ vs : List Val, Fixes StG.atexit (Sys.rawWords vs : M (List Nat))
  | [] => by rw [Sys.rawWords]; keeps
  | v :: vs => by rw [Sys.rawWords]; keeps; exact Sys.keeps_rawWords vs
attribute [semwalk] Sys.keeps_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem Sys.keeps_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.atexit (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; keeps
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem Sys.keeps_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes StG.atexit (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn; keeps
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem Sys.keeps_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes StG.atexit (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; keeps
attribute [semwalk] Sys.keeps_rawDecode Sys.keeps_rawCopyIn Sys.keeps_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem Sys.keeps_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.atexit ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  keeps
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem Sys.keeps_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.atexit ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  keeps
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem Sys.keeps_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes StG.atexit ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  keeps
/-- What a section's run gives (`Sys.retOf`). -/
theorem Sys.keeps_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes StG.atexit (Sys.retOf r : M Sys.Ret) := by
  unfold Sys.retOf; keeps
attribute [semwalk] Sys.keeps_rawRun Sys.keeps_quietRun Sys.keeps_inRun Sys.keeps_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem Sys.keeps_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; keeps
theorem Sys.keeps_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; keeps
theorem Sys.keeps_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; keeps
attribute [semwalk] Sys.keeps_rawSection Sys.keeps_quietSection Sys.keeps_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem Sys.keeps_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes StG.atexit (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; keeps
  | k + 1, c => by rw [Sys.rawQuiet]; keeps; exact Sys.keeps_rawQuiet cfg k _
attribute [semwalk] Sys.keeps_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem Sys.keeps_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.rawCopying cfg c : M Sys.Ret) := by
  unfold Sys.rawCopying; keeps
attribute [semwalk] Sys.keeps_rawCopying
theorem Sys.keeps_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.rawWhole cfg c : M Sys.Ret) := by
  unfold Sys.rawWhole; keeps
attribute [semwalk] Sys.keeps_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) keeps
the exit state. -/
theorem Sys.keeps_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes StG.atexit (Sys.raw cfg mem num args : M Sys.Ret) := by
  unfold Sys.raw; keeps
theorem Sys.keeps_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes StG.atexit (Sys.rawResume cfg c : M Sys.Ret) := by
  unfold Sys.rawResume; keeps
attribute [semwalk] Sys.keeps_raw Sys.keeps_rawResume

/-- `keeps_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "keeps_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; keeps)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem keeps_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec [] fty cfg) := by keeps_intr
theorem keeps_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec [a] fty cfg) := by keeps_intr
theorem keeps_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec [a, b] fty cfg) := by keeps_intr
theorem keeps_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec [a, b, c] fty cfg) := by keeps_intr
theorem keeps_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec [a, b, c, d] fty cfg) := by keeps_intr
theorem keeps_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes StG.atexit (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by keeps_intr

end IntrShapes

theorem keeps_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes StG.atexit (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact keeps_intrinsicExec_0 i
  · exact keeps_intrinsicExec_1 i
  · exact keeps_intrinsicExec_2 i
  · exact keeps_intrinsicExec_3 i
  · exact keeps_intrinsicExec_4 i
  · exact keeps_intrinsicExec_5 i
attribute [semwalk] keeps_intrinsicExec

/-! ### Setting up frames: `init` -/

theorem keeps_func? (m : Module) (f : FnId) : Fixes StG.atexit (m.func? f) := by
  unfold Module.func?; keeps
theorem keeps_decl? (m : Module) (d : DeclId) : Fixes StG.atexit (m.decl? d) := by
  unfold Module.decl?; keeps
theorem keeps_block? (fn : Func) (l : Label) : Fixes StG.atexit (fn.block? l) := by
  unfold Func.block?; keeps
attribute [semwalk] keeps_func? keeps_decl? keeps_block?
theorem keeps_codeTy (m : Module) (c : Code) : Fixes StG.atexit (codeTy m c) := by
  unfold codeTy; keeps
attribute [semwalk] keeps_codeTy
theorem keeps_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.atexit (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; keeps
attribute [semwalk] keeps_checkDerefBytes
theorem keeps_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.atexit (checkAttrs what a v) := by
  unfold checkAttrs; keeps
attribute [semwalk] keeps_checkAttrs
theorem keeps_storeBackRead (p : Ptr) (n : Nat) : Fixes StG.atexit (storeBackRead p n) := by
  unfold storeBackRead; keeps
attribute [semwalk] keeps_storeBackRead
theorem keeps_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes StG.atexit (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; keeps
attribute [semwalk] keeps_byvalForbidden
theorem keeps_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes StG.atexit (abiCheck what as need p) := by
  unfold abiCheck; keeps
attribute [semwalk] keeps_abiCheck
theorem keeps_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes StG.atexit (checkDeref what d n v as pend) := by
  unfold checkDeref; keeps
attribute [semwalk] keeps_checkDeref
theorem keeps_poisonArg (n : Option Nat) (v : Val) : Fixes StG.atexit (poisonArg n v) := by
  unfold poisonArg; keeps
attribute [semwalk] keeps_poisonArg
theorem keeps_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.atexit (poisonParam a u x) := by
  unfold poisonParam; keeps
attribute [semwalk] keeps_poisonParam
theorem keeps_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes StG.atexit (poisonRecorded i a u x) := by
  unfold poisonRecorded; keeps
attribute [semwalk] keeps_poisonRecorded
theorem keeps_freeCopy (v : Val) : Fixes StG.atexit (freeCopy v) := by
  unfold freeCopy; keeps
attribute [semwalk] keeps_freeCopy
theorem keeps_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.atexit (poisonDead a u x) := by
  unfold poisonDead; keeps
attribute [semwalk] keeps_poisonDead
theorem keeps_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes StG.atexit (argAtExit a u x) := by
  unfold argAtExit; keeps
attribute [semwalk] keeps_argAtExit
/-- `List.foldlM` of steps that keep the exit state. -/
theorem keeps_foldlM {γ δ : Type} {f : γ → δ → M γ} (hf : ∀ a b, Fixes StG.atexit (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes StG.atexit (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => keeps_foldlM hf l c
theorem keeps_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes StG.atexit (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by keeps)) fun _ => ?_
  refine Fixes.bind (keeps_foldlM (fun _ _ => by keeps) _ _) fun _ => ?_
  keeps
attribute [semwalk] keeps_checkAttrsAll
theorem keeps_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.atexit (checkAbi what as v) := by
  unfold checkAbi; keeps
attribute [semwalk] keeps_checkAbi
theorem keeps_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes StG.atexit (checkArg what as v) := by
  unfold checkArg; keeps
attribute [semwalk] keeps_checkArg
theorem keeps_pushAct (a : FnAttrs) : Fixes StG.atexit (pushAct a) := by
  unfold pushAct; keeps
attribute [semwalk] keeps_pushAct
theorem keeps_poisonInitializes (pr : ParamShadow) :
    Fixes StG.atexit (poisonInitializes pr) := by
  unfold poisonInitializes; keeps
theorem keeps_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes StG.atexit (bindRoots cfg eff ps args) := by
  unfold bindRoots; keeps
theorem keeps_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes StG.atexit (checkFinalize pr x) := by
  unfold checkFinalize; keeps
attribute [semwalk] keeps_checkFinalize
theorem keeps_finalizeInit (i : Nat) (x : Option Val) : Fixes StG.atexit (finalizeInit i x) := by
  unfold finalizeInit; keeps
attribute [semwalk] keeps_bindRoots keeps_finalizeInit
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem keeps_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes StG.atexit (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; keeps
  | _ :: ps, i => by
    rw [exitParams]
    have := keeps_exitParams fin u arg ps (i + 1)
    keeps
attribute [semwalk] keeps_exitParams
/-- The `norecurse` check walks the (finite) active call stack. -/
theorem keeps_enterActive (m : Module) (f : FnId) : Fixes StG.atexit (enterActive m f) := by
  unfold enterActive; keeps
attribute [semwalk] keeps_poisonInitializes keeps_enterActive
theorem keeps_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.atexit (initFn cfg m f args site) := by
  unfold initFn; keeps
attribute [semwalk] keeps_initFn
/-- A variadic definition's entry (`vaInit`): the extra arguments taken from the caller's
activation, their layout prepared and recorded. -/
theorem keeps_vaTakeCall :
    Fixes StG.atexit (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; keeps
theorem keeps_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes StG.atexit (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; keeps
attribute [semwalk] keeps_vaTakeCall keeps_vaPrep
theorem keeps_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes StG.atexit (vaInit cfg m f args site) := by
  unfold vaInit; keeps
attribute [semwalk] keeps_vaInit
/-- **Setting up a frame keeps the exit state**: a defined function's activation, or an environment
frame (set up here, run by `envStep`). -/
theorem keeps_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes StG.atexit (init cfg m c) := by
  unfold init; keeps

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/

theorem keeps_popFrame : Fixes StG.atexit popFrame := by rw [popFrame_mem]; keeps
attribute [semwalk] keeps_popFrame
theorem keeps_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes StG.atexit (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; keeps
attribute [semwalk] keeps_takeJump
theorem keeps_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes StG.atexit (c.resolve m ρ cl) := by
  unfold Callee.resolve; keeps
attribute [semwalk] keeps_resolve
theorem keeps_codeParamAttrs (m : Module) (c : Code) : Fixes StG.atexit (c.paramAttrs m) := by
  unfold Code.paramAttrs; keeps
theorem keeps_codeRetAttrs (m : Module) (c : Code) : Fixes StG.atexit (c.retAttrs m) := by
  unfold Code.retAttrs; keeps
attribute [semwalk] keeps_codeParamAttrs keeps_codeRetAttrs
theorem keeps_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes StG.atexit (t.retAttrs m) := by
  unfold CallTarget.retAttrs; keeps
attribute [semwalk] keeps_callTargetRetAttrs
theorem keeps_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes StG.atexit (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; keeps
  | i, ⟨_, _, _⟩ :: as => by
    have ih := keeps_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; keeps
theorem keeps_checkStoreBacks : ∀ xs : List ArgPre, Fixes StG.atexit (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; keeps
  | .val _ :: xs => by have ih := keeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .copy .. :: xs => by have ih := keeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .storeBack .. :: xs => by have ih := keeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
  | .refused _ :: xs => by have ih := keeps_checkStoreBacks xs; unfold checkStoreBacks; keeps
theorem keeps_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes StG.atexit (raiseRefused pend xs)
  | [] => by unfold raiseRefused; keeps
  | .val _ :: xs => by have ih := keeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .copy .. :: xs => by have ih := keeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .storeBack .. :: xs => by have ih := keeps_raiseRefused pend xs; unfold raiseRefused; keeps
  | .refused _ :: _ => by unfold raiseRefused; keeps
theorem keeps_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes StG.atexit (makeCopies pre xs)
  | [] => by unfold makeCopies; keeps
  | .val _ :: xs => by have ih := keeps_makeCopies pre xs; unfold makeCopies; keeps
  | .copy .. :: xs => by have ih := keeps_makeCopies pre xs; unfold makeCopies; keeps
  | .storeBack .. :: xs => by have ih := keeps_makeCopies pre xs; unfold makeCopies; keeps
  | .refused _ :: _ => by unfold makeCopies; keeps
attribute [semwalk] keeps_checkCallArgs keeps_checkStoreBacks keeps_raiseRefused keeps_makeCopies
theorem keeps_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes StG.atexit (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; keeps
theorem keeps_releaseCopies (n : Nat) : Fixes StG.atexit (releaseCopies n : M Unit) := by
  unfold releaseCopies; keeps
attribute [semwalk] keeps_chargeCopies keeps_releaseCopies
theorem keeps_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes StG.atexit (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; keeps
attribute [semwalk] keeps_evalCallArgs
theorem keeps_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes StG.atexit (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; keeps
  | _ :: _, [] => by unfold checkReturnedArgs; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keeps_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; keeps
attribute [semwalk] keeps_checkReturnedArgs
theorem keeps_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes StG.atexit (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; keeps
  | _ :: _, [] => by unfold unwindArgs; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keeps_unwindArgs as xs
    unfold unwindArgs; keeps
attribute [semwalk] keeps_unwindArgs
theorem keeps_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes StG.atexit (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; keeps
  | _ :: _, [] => by unfold unwindCopies; keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := keeps_unwindCopies as xs
    unfold unwindCopies; keeps
attribute [semwalk] keeps_unwindCopies
theorem keeps_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes StG.atexit (callResult c cr args v late) := by
  unfold callResult; keeps
attribute [semwalk] keeps_callResult
theorem keeps_syncCheck (a : Atomic) : Fixes StG.atexit (syncCheck a) := by
  unfold syncCheck; keeps
attribute [semwalk] keeps_syncCheck
theorem keeps_nosyncLate (m : Module) (i : Inst) : Fixes StG.atexit (nosyncLate m i) := by
  unfold nosyncLate; keeps
attribute [semwalk] keeps_nosyncLate
theorem keeps_checkInstEffect (ρ : Env) (i : Inst) : Fixes StG.atexit (checkInstEffect ρ i) := by
  unfold checkInstEffect; keeps
attribute [semwalk] keeps_checkInstEffect
theorem keeps_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes StG.atexit (checkCasWrite ρ i v) := by
  unfold checkCasWrite; keeps
attribute [semwalk] keeps_checkCasWrite
theorem keeps_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.atexit (hideByval fn ρ h) := by
  unfold hideByval; keeps
attribute [semwalk] keeps_hideByval
theorem keeps_markNoModRef (h : Bool) : Fixes StG.atexit (markNoModRef h) := by
  unfold markNoModRef; keeps
attribute [semwalk] keeps_markNoModRef
theorem keeps_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes StG.atexit (hideFrame fn ρ h) := by
  unfold hideFrame; keeps
attribute [semwalk] keeps_hideFrame
theorem keeps_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes StG.atexit (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; keeps
attribute [semwalk] keeps_vaTailTag
theorem keeps_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes StG.atexit (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; keeps
theorem keeps_vaExit (fn : Func) : Fixes StG.atexit (vaExit fn : M Unit) := by
  unfold vaExit; keeps
attribute [semwalk] keeps_vaNoteCall keeps_vaExit
theorem keeps_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes StG.atexit (beginCall cfg m fn ρ c) := by
  unfold beginCall; keeps
theorem keeps_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes StG.atexit (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; simp only [stackWrite_charge]; keeps
theorem keeps_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes StG.atexit (leave fn ρ r) := by
  unfold leave; keeps
attribute [semwalk] keeps_beginCall keeps_allocaStep keeps_leave
/-- **One instruction or terminator keeps the exit state**: no instruction, intrinsic or terminator
registers an exit handler or begins exit processing; only an environment frame does (`envStep`,
`EnvFrame.resume`). -/
theorem keeps_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes StG.atexit (fnStep cfg m fr) := by
  unfold fnStep; keeps
theorem keeps_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes StG.atexit (padFor m fn k e) := by
  unfold padFor; keeps
attribute [semwalk] keeps_padFor
/-- **Taking a callee's result back keeps the exit state.** -/
theorem keeps_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes StG.atexit (fnResume m fr r) := by
  unfold fnResume; keeps

/-! ### Module initialisation -/

/-- `allocCode n u` allocates code blocks: a loop over a range. -/
theorem keeps_allocCode (n : Nat) (u : Nat → Bool) : Fixes StG.atexit (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  keeps
attribute [semwalk] keeps_allocCode

/-- **Module initialisation registers no exit handler**: it allocates, fills the address table
and writes the initialisers, and never touches the exit state. -/
theorem keeps_initModule (m : Module) : Fixes StG.atexit (initModule m) := by
  unfold initModule
  keeps
  -- the initialiser's value: `Const.eval` is no leaf of `keeps` (operands are, `keeps_opdEval`)
  exact keeps_constEval _

end Keeps

/-! ## No exit handler in a module without declarations -/

section NoHandlers

variable {α : Type} {P : St → Prop}

/-- The exception postcondition of a partial-correctness triple that allows every outcome. -/
abbrev anyE : SemM.EPost Outcome St Event := ((fun _ _ _ => True), DivPost.partial)

/-- A computation that keeps `P` satisfies the partial-correctness triple of `P`. -/
theorem Preserves.triple {x : M α} (h : Preserves P x) :
    Triple x (fun _ s _ => P s) (fun _ _ s _ => P s) anyE :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := h.run o s hs
    revert this
    cases x.run o s with
    | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact fun h => by first | exact h | trivial
    | div t => exact fun _ => trivial⟩

/-- **A triple and a partial-correctness triple of the same program**: the postconditions hold
together, under the first triple's exception postcondition. -/
theorem triple_and_anyE {x : M α} {P : SemM.Assn St Event} {Q₁ Q₂ : α → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event} (h₁ : Triple x P Q₁ E) (h₂ : Triple x P Q₂ anyE) :
    Triple x P (fun a o s h => Q₁ a o s h ∧ Q₂ a o s h) E := by
  obtain ⟨EU, D⟩ := E
  refine ⟨fun o s hh hp => ?_⟩
  have a : wp x Q₁ (EU, D) o s hh := h₁.le_wp o s hh hp
  have b : wp x Q₂ ((fun _ _ _ => True), DivPost.partial) o s hh := h₂.le_wp o s hh hp
  show wp x (fun a o s h => Q₁ a o s h ∧ Q₂ a o s h) (EU, D) o s hh
  rw [SemM.wp_eq] at a b ⊢
  revert a b
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a => exact fun a b => ⟨a, b⟩
    | error e => exact fun a _ => a
  | div t => exact fun a _ => a

/-- **Exit processing with no handler** ends at once without changing the state: it returns the
entry function's result or exits with the status (`exitStep`). -/
theorem exitStep_noHandlers (m : Module) (e : EnvFrame) (how : EnvExit) (o : Orc) {s : St}
    (hs : s.atexit.handlers = []) : ∃ r, (exitStep m e how).run o s = .ret [] (r, s) := by
  unfold exitStep
  rw [run_bind_ret (run_get o s)]
  simp only [hs]
  cases how <;> exact ⟨_, rfl⟩

/-- In a module without declarations, looking one up fails. -/
theorem decl?_of_size_zero {m : Module} (hm : m.decls.size = 0) (d : DeclId) :
    m.decl? d = throwIllFormed "call: no such declaration" := by
  unfold Module.decl?
  rw [Array.getElem?_eq_none (by omega)]

/-- **An environment frame of a module without declarations registers no handler**: in exit
processing it finds none to call (`exitStep_noHandlers`); otherwise the step fails on the missing
declaration (`Module.decl?`), before the declaration's built-in (`__cxa_atexit`, `Eh.atexit`) or
the environment could run. -/
theorem envStep_noHandlers (cfg : SemCfg) {m : Module} (hm : m.decls.size = 0) (e : EnvFrame) :
    Preserves (fun s => s.atexit.handlers = []) (envStep cfg m e) := by
  refine ⟨fun o s hs => ?_⟩
  unfold envStep
  cases he : e.exit with
  | some how =>
    obtain ⟨r, hr⟩ := exitStep_noHandlers m e how o hs
    simp only [hr]
    cases r <;> exact hs
  | none =>
    simp only [decl?_of_size_zero hm, SemM.run_bind]
    exact hs

/-- **Resuming an environment frame registers no handler**: it begins exit processing (the start
frame), hands a callback's result to the environment, or passes an exception on. -/
theorem envResume_noHandlers (e : EnvFrame) (r : Ret) :
    Preserves (fun s => s.atexit.handlers = []) (EnvFrame.resume e r) := by
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · exact preserves_bind (preserves_modify fun _ h => h) fun _ => preserves_pure _
    · exact preserves_pure _
    · refine preserves_bind ⟨fun _ _ h => h⟩ fun _ => preserves_bind ?_ fun _ =>
        preserves_bind (preserves_modify fun _ h => h) fun _ =>
        preserves_bind (preserves_modify fun _ h => h) fun _ =>
        preserves_bind (preserves_of_fixes (keeps_memWrite _) (fun a => a.handlers = [])) fun _ =>
          preserves_pure _
      split
      · exact preserves_throw _
      · exact preserves_pure _
  | unwind _ =>
    simp only [EnvFrame.resume]
    split
    · exact preserves_bind ⟨fun _ _ h => h⟩ fun _ => preserves_throw _
    · exact preserves_throw _

/-- **The frame invariant "no exit handler"** of a module without declarations: every primitive
keeps it, whatever the frame (a defined function's frames keep the whole exit state). -/
def noHandlersInv [Who] (cfg : SemCfg) {m : Module} (hm : m.decls.size = 0) :
    FrameInv Sound.DivOK Unit (sem cfg m) anyE where
  pre _ _ _ s _ := s.atexit.handlers = []
  post _ _ _ _ s _ := s.atexit.handlers = []
  frame _ _ _ _ s _ := s.atexit.handlers = []
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := (preserves_of_fixes (keeps_init cfg m c) (fun a => a.handlers = [])).triple
  fstep _ _ fr := by
    have h : Preserves (fun s => s.atexit.handlers = []) ((sem cfg m).fstep fr) := by
      match fr with
      | .fn fr => exact preserves_of_fixes (keeps_fnStep cfg m fr) (fun a => a.handlers = [])
      | .env e => exact envStep_noHandlers cfg hm e
    refine ⟨fun o s hh hs => Triple.entails_wp_of_post h.triple (fun x o s h hx => ?_) o s hh hs⟩
    match x with
    | .inl _ => exact hx
    | .inr (.inl _) => exact hx
    | .inr (.inr (_, _)) =>
      simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
        ofProp_prop_eq]
      exact ⟨trivial, hx⟩
  resume _ _ fr _ r _ := by
    have h : Preserves (fun s => s.atexit.handlers = []) ((sem cfg m).resume fr r) := by
      match fr with
      | .fn fr => exact preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])
      | .env e => exact envResume_noHandlers e r
    exact ⟨fun o s hh hs => Triple.entails_wp_of_post h.triple
      (fun x _ _ _ hx => by cases x <;> exact hx) o s hh hs⟩
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

/-- **A call in a module without declarations registers no exit handler** (partial correctness:
every run that returns or raises an outcome ends with none, if it started with none). -/
theorem Module.call_noHandlers (cfg : SemCfg) {m : Module} (hm : m.decls.size = 0)
    (c : CallTarget) :
    Triple (Module.call cfg m c) (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
  (noHandlersInv cfg hm).callBig () c

end NoHandlers

/-! ## The run -/

section Run

/-- The machine above the start frame: the call, then the start frame with its result. -/
theorem runM_call_rootStack (cfg : SemCfg) (m : Module) (c : CallTarget) :
    runM (sem cfg m) (.call c rootStack) =
      (Module.call cfg m c >>= fun r => runM (sem cfg m) (.ret r rootStack)) :=
  runM_call_cons _ c _ []

/-- **The start frame after the entry function returned `v`, with no exit handler**: it begins
exit processing (`EnvFrame.resume`), finds no handler (`exitStep`) and returns `v`. -/
theorem runM_rootStack_ret (cfg : SemCfg) (m : Module) (v : Val) (o : Orc) {s : St}
    (hs : s.atexit.handlers = []) :
    (runM (sem cfg m) (.ret (.ret v) rootStack)).run o s =
      .ret [] (.ok (.ret v), s.setAtexit { s.atexit with exiting := true }) := by
  rw [runM_unfold, rootStack, mstep_ret_cons]
  show ((retK [] <$> EnvFrame.resume EnvFrame.start (.ret v)) >>= kont (runM (sem cfg m))).run o s
    = _
  simp only [EnvFrame.resume, EnvFrame.start, map_bind, bind_assoc, map_pure, pure_bind, retK_inl,
    kont_inl]
  rw [runM_unfold, mstep_exec]
  show SemM.run ((modify fun s : St => s.setAtexit { s.atexit with exiting := true }) >>= fun _ =>
    execK [] <$> envStep cfg m { decl := 0, args := [], exit := some (EnvExit.ret v) } >>=
      kont (runM (sem cfg m))) o s = _
  simp only [envStep, exitStep, bind_assoc, map_bind]
  rw [run_bind_ret (run_modify _ o s), run_bind_ret (run_get o _)]
  simp only [St.atexit_setAtexit, hs, map_pure, pure_bind, execK_ret, kont_inl, runM_ret_nil,
    SemM.run_pure]

/-- **A whole-program run from a call contract** (docs: program logic, "Whole program runs"): if
`initModule` ends, from `P`, in `R` with no exit handler registered, and the call of the defined
function `f` from `R` returns a value `v` with `Q v`, then the run (`IR.run`: initialisation, the
call above the start frame, the exit processing) returns `v`. The exception postcondition is the two
triples', both run by the main thread (`Who.main`, which `IR.run` supplies). The call's contract
need not mention the exit handlers: in a module without declarations, no call registers one
(`Module.call_noHandlers`). -/
theorem run_of_call {cfg : SemCfg} {m : Module} (hm : m.decls.size = 0) {f : FnId}
    {args : List Val} {P R : SemM.Assn St Event} {Q : Val → Prop}
    {E : SemM.EPost Outcome St Event}
    (hi : haveI : Who := Who.main
      Triple (initModule m) P (fun _ o s h => R o s h ∧ s.atexit.handlers = []) E)
    (hc : haveI : Who := Who.main
      Triple (Module.call cfg m ⟨.fn f, args, [], {}⟩) R
      (fun r _ _ _ => ∃ v, r = .ret v ∧ Q v) E) :
    Triple (IR.run cfg m f args) P (fun r _ _ _ => ∃ v, r = .ret v ∧ Q v) E := by
  unfold IR.run
  refine Triple.bind _ _ _ hi fun _ => ?_
  rw [runM_call_rootStack, bind_assoc]
  refine Triple.bind _ _ (fun r o s h => (∃ v, r = .ret v ∧ Q v) ∧ s.atexit.handlers = [])
    (triple_and_anyE ⟨fun o s hh hs => hc.le_wp o s hh hs.1⟩
      ⟨fun o s hh hs => (Module.call_noHandlers cfg hm _).le_wp o s hh hs.2⟩) fun r => ?_
  refine ⟨fun o s hh ⟨⟨v, hv, hq⟩, hs⟩ => ?_⟩
  subst hv
  obtain ⟨EU, D⟩ := E
  rw [SemM.wp_eq, run_bind_ret (runM_rootStack_ret cfg m v o hs)]
  exact (⟨v, rfl, hq⟩ : ∃ v', Ret.ret v = .ret v' ∧ Q v')

end Run

/-! ## Total state triples

The rules of checker soundness's state triples (`Sound/Logic.lean`), with every outcome and
divergence excluded: enough for module initialisation, a straight-line program with loops over
lists, whose memory operations must succeed. -/

section TST

variable {α β : Type} {P P' : St → Prop} {Q Q' : α → St → Prop} {x : M α}

/-- **A total state triple**: from a state satisfying `P`, every run of `x` returns, raising no
outcome and not diverging, in a state satisfying `Q a`; at every oracle and every history. -/
def TST (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  Triple x (fun _ s _ => P s) (fun a _ s _ => Q a s) ((fun _ _ _ => False), DivPost.total)

/-- A total state triple read off the run. -/
theorem TST.of_run (h : ∀ o s, P s → ∃ l a s', x.run o s = .ret l (.ok a, s') ∧ Q a s') :
    TST P x Q :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    obtain ⟨l, a, s', hr, hq⟩ := h o s hs
    rw [hr]
    exact hq⟩

theorem TST.conseq (h : TST P x Q) (hp : ∀ s, P' s → P s) (hq : ∀ a s, Q a s → Q' a s) :
    TST P' x Q' :=
  ⟨fun o s hh hs => Triple.entails_wp_of_pre_post h (fun _ _ _ h => hp _ h)
    (fun a _ _ _ h => hq a _ h) o s hh hs⟩

theorem TST.pre (h : TST P x Q) (hp : ∀ s, P' s → P s) : TST P' x Q := h.conseq hp fun _ _ h => h
theorem TST.post (h : TST P x Q) (hq : ∀ a s, Q a s → Q' a s) : TST P x Q' :=
  h.conseq (fun _ h => h) hq

theorem TST.pure (a : α) (h : ∀ s, P s → Q a s) : TST P (pure a : M α) Q :=
  Triple.pure a fun _ s _ hs => h s hs

theorem TST.bind {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop} (hx : TST P x R)
    (hf : ∀ a, TST (R a) (f a) Q) : TST P (x >>= f) Q :=
  Triple.bind x f (fun a _ s _ => R a s) hx hf

/-- A pure fact in the precondition may be assumed. -/
theorem TST.pure_pre {φ : Prop} (h : φ → TST P x Q) : TST (fun s => φ ∧ P s) x Q :=
  ⟨fun o s hh ⟨hφ, hs⟩ => (h hφ).le_wp o s hh hs⟩

/-- An impossible precondition. -/
theorem TST.false (h : ∀ s, P s → False) : TST P x Q := ⟨fun _ s _ hs => (h s hs).elim⟩

/-- A fact about the initial state may be assumed. -/
theorem TST.intro (h : ∀ s₀, P s₀ → TST (fun s => s = s₀) x Q) : TST P x Q :=
  ⟨fun o s hh hs => (h s hs).le_wp o s hh rfl⟩

theorem TST.modify {f : St → St} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (f s)) :
    TST P (modify f : M Unit) Q :=
  TST.of_run fun _ s hs => ⟨_, _, _, rfl, h s hs⟩

theorem TST.chooseInt : TST P (chooseInt : M Nat)
    (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .int) :=
  TST.of_run fun _ s hs => ⟨_, _, _, rfl, s, hs, rfl⟩

theorem TST.chooseEnv : TST P (chooseEnv : M Nat)
    (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .env) :=
  TST.of_run fun _ s hs => ⟨_, _, _, rfl, s, hs, rfl⟩

/-- `n` environment answers, each a step of the environment's position. -/
theorem TST.chooseEnvs (hb : ∀ s, P s → P (HasTicks.bump s .env)) :
    ∀ n, TST P (chooseEnvs n : M (List Nat)) (fun _ => P)
  | 0 => by unfold IR.chooseEnvs; exact TST.pure _ fun _ h => h
  | n + 1 => by
    unfold IR.chooseEnvs
    exact (TST.chooseEnv.post fun _ _ ⟨s₀, h, hs⟩ => hs ▸ hb s₀ h).bind fun _ =>
      (TST.chooseEnvs hb n).bind fun _ => TST.pure _ fun _ h => h

/-- A memory update that succeeds. -/
theorem TST.memWrite {f : Mem → Except Outcome Mem} {Q : Unit → St → Prop}
    (h : ∀ s, P s → match f s.mem with | .ok m => Q () (s.setMem m) | .error _ => False) :
    TST P (IR.memWrite f) Q :=
  TST.of_run fun o s hs => by
    have := h s hs
    revert this
    cases hf : f s.mem with
    | error e => exact False.elim
    | ok mm =>
      intro hq
      refine ⟨[], (), s.setMem mm, ?_, hq⟩
      unfold IR.memWrite
      rw [run_bind_ret (rfl : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s)), St.view_eq, hf]
      rfl

/-- A memory operation with a result that succeeds. -/
theorem TST.liftMem {f : Mem → Except Outcome (α × Mem)}
    (h : ∀ s, P s → match f s.mem with | .ok (a, m) => Q a (s.setMem m) | .error _ => False) :
    TST P (IR.liftMem f) Q :=
  TST.of_run fun o s hs => by
    have := h s hs
    revert this
    cases hf : f s.mem with
    | error e => exact False.elim
    | ok p =>
      obtain ⟨a, mm⟩ := p
      intro hq
      refine ⟨[], a, s.setMem mm, ?_, hq⟩
      unfold IR.liftMem
      rw [run_bind_ret (rfl : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s)), St.view_eq, hf]
      rfl

/-- `forIn` over a list with an invariant on the accumulator. -/
theorem TST.forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (I : β → St → Prop) (hf : ∀ x ∈ xs, ∀ b, TST (I b) (f x b) (fun r s => I r.value s)) :
    TST (I b) (forIn xs b f) I := by
  induction xs generalizing b with
  | nil => exact TST.pure b fun _ h => h
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hf x (List.mem_cons_self ..) b).bind fun r => ?_
    cases r with
    | done b' => exact TST.pure b' fun _ h => h
    | yield b' => exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

/-- `forIn` over a list with an invariant on the processed prefix and the accumulator, for a body
that always continues. -/
theorem TST.forIn_prefix {γ : Type} {f : γ → β → M (ForInStep β)} (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, TST (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), TST (I pre b) (forIn xs b f) (I (pre ++ xs))
  | [], pre, b => by
    rw [List.forIn_nil, List.append_nil]; exact TST.pure b fun _ h => h
  | x :: xs, pre, b => by
    rw [List.forIn_cons]
    refine (hf pre x b).bind fun r => ?_
    cases r with
    | done b' => exact TST.false fun _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine ((TST.forIn_prefix I hf xs (pre ++ [x]) b').pre fun s ⟨b'', h, hs⟩ => ?_).post
        fun _ _ h => by simpa using h
      cases h; exact hs

/-- **A block always finds an address when one is admissible**: `Mem.alloc` fails (`oom`) only
when no address is (`Layout.decode_eq_none`). -/
theorem Mem.alloc_ok_of_admissible {m : Mem} {size align : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp : AddrSpace} (c : Nat) {x : Nat}
    (hx : Layout.Admissible Mem.layout (m.rivals live) size (max align 1) x) :
    ∃ p mm, m.alloc size align kind live c u l sp = .ok (p, mm) := by
  unfold Mem.alloc
  split
  · exact ⟨_, _, rfl⟩
  · rename_i h; exact absurd hx (Layout.decode_eq_none (Mem.decode_eq_none_of_place h) x)

/-- **A code block always finds an address**: it is zero-sized, so it overlaps nothing, and the
address `1` is admissible. -/
theorem Mem.allocFunc_ok (m : Mem) (c : Nat) (u l : Bool) :
    ∃ p mm, m.allocFunc c u l = .ok (p, mm) :=
  Mem.alloc_ok_of_admissible c (x := 1) ⟨⟨by decide, by decide, by decide⟩, fun _ _ => Or.inl rfl⟩

/-- `allocCode n u` allocates `n` blocks, keeping an assertion that ticks and its code
allocations (the `i`-th with flag `u i`) keep; it cannot fail (`Mem.allocFunc_ok`). -/
theorem TST.allocCode {J : St → Prop} {u : Nat → Bool} (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (ha : ∀ s c i p mm, J s → s.mem.allocFunc c (u i) = .ok (p, mm) → J (s.setMem mm))
    (n : Nat) : TST J (IR.allocCode n u) (fun ps s => ps.size = n ∧ J s) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (TST.forIn_prefix (fun pre ps s => ps.size = pre.length ∧ J s) (fun pre x ps => ?_) _ []
    #[]).pre (fun s h => ⟨rfl, h⟩) |>.bind fun ps =>
      TST.pure ps fun s ⟨h1, h2⟩ => ⟨by simpa [Std.Legacy.Range.size] using h1, h2⟩
  refine TST.chooseInt.bind fun c => ?_
  refine (TST.liftMem
    (P := fun s => ∃ s₀, (ps.size = pre.length ∧ J s₀) ∧ s = HasTicks.bump s₀ .int)
    (Q := fun p s => ps.size = pre.length ∧ J s) fun s hs => ?_).bind fun p => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c (u x) Bool.false
    rw [h]
    exact ⟨h1, ha _ c x p mm (hb _ _ h2) h⟩
  · exact TST.pure _ fun s ⟨h1, h2⟩ => ⟨_, rfl, by simp [h1], h2⟩

/-- **A module without global variables or kernels initialises without failing**, at every
oracle: it only allocates code blocks (`Mem.allocFunc_ok`) and fills the address table. An
assertion that oracle choices, memory updates and the address table keep holds at the end (the
active functions, the activations, the exit handlers: initialisation touches none of them). -/
theorem TST.initModule_of_globals {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {I : St → Prop}
    (hb : ∀ s k, I s → I (HasTicks.bump s k)) (hm : ∀ s mm, I s → I (s.setMem mm))
    (ha : ∀ s a, I s → I (s.setAddrs a)) : TST I (IR.initModule m) (fun _ => I) := by
  unfold IR.initModule
  rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
  dsimp only
  rw [hg]
  simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
  rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
  have hc : ∀ s c u p mm, I s → s.mem.allocFunc c u = .ok (p, mm) → I (s.setMem mm) :=
    fun s _ _ _ mm h _ => hm s mm h
  refine (TST.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun funcs =>
    TST.pure_pre fun _ => ?_
  refine (TST.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun decls =>
    TST.pure_pre fun _ => ?_
  -- block addresses
  refine TST.bind (R := fun _ => I) ?_ fun bl => ?_
  · refine TST.forIn_list (fun _ => I) fun x _ b => ?_
    refine (TST.forIn_list (fun _ => I) fun l _ b' => ?_).bind fun r => TST.pure _ fun s h => h
    refine TST.chooseInt.bind fun c => ?_
    refine (TST.liftMem (Q := fun _ => I) fun s hs => ?_).bind fun p => TST.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact hm _ _ (hb _ _ h₀)
  -- the address table
  exact (TST.modify (Q := fun _ => I) fun s hs => ha s _ hs).bind fun _ =>
    TST.pure (Q := fun _ => I) () fun _ h => h

end TST

end LLVM2Lean.IR
