import Equiv.Ops.AddrsKeep

open Std.WP Lean.Order
open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActsUWalk

/-- **The shape of the activations** the walk keeps: the number of active functions and each
activation's `nofree` (so their number). No push-free piece changes it. -/
def shapeP (s : St) : Nat × List Bool := (s.active.length, s.acts.map (·.nofree))

@[simp] theorem shapeP_setActs (s : St) (a : List Act) :
    shapeP (s.setActs a) = (s.active.length, a.map (·.nofree)) := rfl
@[simp] theorem shapeP_setActive (s : St) (a : List FnId) :
    shapeP (s.setActive a) = (a.length, s.acts.map (·.nofree)) := rfl

@[simp] theorem vaSet_nofree (r : VaRec) (as : List Act) :
    (Act.vaSet r as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> rfl
@[simp] theorem vaSetPrep_nofree (r : VaPrep) (as : List Act) :
    (Act.vaSetPrep r as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> rfl
@[simp] theorem vaSetCall_nofree (r : Option (List (Ty × Option (Nat × Nat)))) (as : List Act) :
    (Act.vaSetCall r as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> rfl
@[simp] theorem vaAddLive_nofree (k : BlockId × Nat) (as : List Act) :
    (Act.vaAddLive k as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> rfl
@[simp] theorem vaDropLive_nofree (k : BlockId × Nat) (as : List Act) :
    (Act.vaDropLive k as).map (·.nofree) = as.map (·.nofree) := by
  cases as <;> rfl
@[simp] theorem keepRights_nofree :
    ∀ (as as' : List Act), (Act.keepRights as as').map (·.nofree) = as.map (·.nofree)
  | [], as' => by cases as' <;> simp [Act.keepRights]
  | a :: as, [] => by simp [Act.keepRights]
  | a :: as, a' :: as' => by
    simp only [Act.keepRights, List.map_cons]
    rw [keepRights_nofree as as']

/-- The walk's discharger: the state update keeps the shape. -/
macro "shape_disch" : tactic => `(tactic| first
  | rfl
  | (simp only [shapeP_setActs, shapeP_setActive, vaSet_nofree, vaSetPrep_nofree,
      vaSetCall_nofree, vaAddLive_nofree, vaDropLive_nofree, keepRights_nofree]; done)
  | (simp [shapeP]; done))

/-- `keeps` at `shapeP`. -/
macro "skeeps" : tactic => `(tactic| semwalk (disch := shape_disch))

variable {w : Who}
section Keeps

variable {α β γ : Type}

/-! ### State, memory and outcomes -/

theorem sk_liftExcept (e : Except Outcome α) : Fixes shapeP (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> skeeps
theorem sk_ub (why : String) : Fixes shapeP (ub why : M α) := Fixes.throw' _
theorem sk_unsupported (w : String) : Fixes shapeP (unsupported w : M α) := Fixes.throw' _
theorem sk_throwIllFormed (w : String) : Fixes shapeP (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem sk_getMem : Fixes shapeP getMem := by unfold getMem; skeeps
theorem sk_getAddrs : Fixes shapeP getAddrs := by unfold getAddrs; skeeps
theorem sk_setMem (mm : Mem) : Fixes shapeP (setMem mm) := by unfold setMem; skeeps

attribute [semwalk] sk_liftExcept sk_ub sk_unsupported sk_throwIllFormed sk_getMem
attribute [semwalk] sk_getAddrs sk_setMem

/-- A memory operation changes the memory only (`setMem`). -/
theorem sk_memRead (f : Mem → Except Outcome α) : Fixes shapeP (memRead f) := by
  unfold memRead; skeeps
theorem sk_memWrite (f : Mem → Except Outcome Mem) : Fixes shapeP (memWrite f) := by
  unfold memWrite; skeeps
theorem sk_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes shapeP (liftMem f) := by
  unfold liftMem; skeeps
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem sk_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes shapeP (stackWrite f : M Unit) := by
  unfold stackWrite; skeeps

attribute [semwalk] sk_memRead sk_memWrite sk_liftMem sk_stackWrite

/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem sk_access {β : Type} (r : CReq β) : Fixes shapeP (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact sk_memRead _ | exact sk_memWrite _ | exact sk_liftMem _ | exact Fixes.pure' _
    | (split <;> exact sk_memWrite _)

attribute [semwalk] sk_access

/-- An OS request writes the heap, the counters and the OS state only (`LHeapFrame.osReq`). -/
theorem sk_osReq {β : Type} (r : OSReq β) : Fixes shapeP (LHeap.osReq (H := Mem) w r) :=
  Fixes.of_run fun _ _ _ _ _ h =>
    ((LHeapFrame.osReq w r).comp
      (fun s : StG Unit => (s.active.length, s.acts.map (fun a : Act => a.nofree)))).run h

attribute [semwalk] sk_osReq

/-- The main-thread gate (`Sys.onMain`) writes nothing beside what the entry writes. -/
theorem sk_onMain [Who] {α : Type} {x : M α} (hx : Fixes shapeP x) :
    Fixes shapeP (Sys.onMain x) :=
  Sys.fixes_onMain hx

attribute [semwalk] sk_onMain

/-! ### Activation limits (`Sem/State.lean`) -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- `Act.accessAll` updates only the parameter shadows. -/
theorem accessAll_ok_nofree {blk : BlockId} {cands : List (List Root)}
    {x n : Nat} {w mk : Bool} :
    ∀ {ps : List Act} {r : List Act × List Nat},
      Act.accessAll blk cands x n w mk ps = .ok r → r.1.map (·.nofree) = ps.map (·.nofree)
  | [], r, h => by simp [Act.accessAll] at h; subst h; rfl
  | a :: as, r, h => by
    have ih := @accessAll_ok_nofree blk cands x n w mk as
    simp only [Act.accessAll] at h
    split at h <;>
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨⟨as', p2⟩, h2, h⟩ := except_bind_ok h
      cases h
      simp [ih h2]

theorem unerrno_nofree : ∀ (as as' : List Act), as'.length = as.length →
    (Act.unerrno as as').map (·.nofree) = as'.map (·.nofree)
  | [], as', h => by cases as' <;> simp_all [Act.unerrno]
  | _ :: _, [], h => by simp [Act.unerrno]
  | a :: as, a' :: as', h => by
    simp only [Act.unerrno, List.length_cons, List.map_cons] at h ⊢
    rw [unerrno_nofree as as' (by omega)]

theorem accessAll_ok_length {blk : BlockId} {cands : List (List Root)}
    {x n : Nat} {w mk : Bool} {ps : List Act} {r : List Act × List Nat}
    (h : Act.accessAll blk cands x n w mk ps = .ok r) : r.1.length = ps.length := by
  simpa using congrArg List.length (accessAll_ok_nofree h)

/-- Closes a goal whose hypothesis `h` says an `Except` program that throws, or returns `none`,
returned `.ok (some _)`. -/
theorem accessCheckIn_nofree {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheckIn s b x cands n w mk = .ok (some r)) :
    r.2.1.map (·.nofree) = s.acts.map (·.nofree) := by
  unfold accessCheckIn at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  repeat' (first | (split at h) | (cases h; done))
  all_goals first
    | (cases h; done)
    | (simp at h; done)
    | skip
  all_goals
    rename_i heq _
    cases h
    simp [accessAll_ok_nofree heq, Function.comp_def, Act.noteWrite, apply_ite]

theorem accessCheck_nofree {s : St} {b : BlockId} {x : Nat} {cands : List (List Root)} {n : Nat}
    {w mk : Bool} {r : BlockMeta × List Act × List Nat}
    (h : accessCheck s b x cands n w mk = .ok (some r)) :
    r.2.1.map (·.nofree) = s.acts.map (·.nofree) := by
  unfold accessCheck at h
  split at h
  · rcases hc : accessCheckIn s.errnoView b x cands n w mk with e | (_ | ⟨k, acts, pz⟩) <;>
      rw [hc] at h <;> try cases h
    have h1 := accessCheckIn_nofree hc
    have hl := congrArg List.length h1
    simp only [StG.errnoView, StG.setActs, List.length_map, List.map_map] at h1 hl
    rw [unerrno_nofree _ _ hl, h1]
    simp [Function.comp_def, Act.errnoView]
  · exact accessCheckIn_nofree h

theorem accessVerdict_nofree {s : St} {q : Ptr} {n : Nat} {w mk : Bool}
    {r : BlockMeta × List Act × List Nat × List Nat}
    (h : accessVerdict s q n w mk = .ok (some r)) :
    r.2.1.map (·.nofree) = s.acts.map (·.nofree) := by
  rw [St.accessVerdict_eq] at h
  unfold accessVerdictIn at h
  rcases hc : accessCheck s q.blk q.off.toNat (s.rootSets q) n w mk with e | (_ | ⟨k, acts, pz⟩) <;>
    simp only [hc, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq,
      Option.some.injEq] at h
  subst h
  exact accessCheck_nofree hc

theorem fixesFrom_modify {ε σ E β : Type} {f : σ → β} {v : β} {g : σ → σ}
    (hg : ∀ t, f t = v → f (g t) = v) : FixesFrom f v (modify g : SemM ε σ E Unit) := by
  intro o s l r s' hv h
  have : (modify g : SemM ε σ E Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hg s hv

/-- **The effect check keeps the shape**: it rewrites the activations' shadows only. -/
theorem sk_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes shapeP (checkEffect p n w d) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold checkEffect
  refine FixesFrom.get_bind fun s hs => ?_
  simp only [checkForeign_mem, pure_bind]
  have hp : ∀ {α : Type} (a : α), FixesFrom shapeP v (pure a : M α) :=
    fun a => FixesFrom.of_fixes (Fixes.pure' a)
  have hu : ∀ {α : Type} (why : String), FixesFrom shapeP v (ub why : M α) :=
    fun why => FixesFrom.of_fixes (Fixes.throw' _)
  split
  · exact hp _
  cases p with
  | val q =>
    simp only
    split
    · split
      · split
        · exact hu _
        · exact hp _
        · refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ => hp _
          have e := ht.trans hs.symm
          simp only [shapeP, Prod.mk.injEq] at e ⊢
          rw [← hs]
          simp only [St.acts_setActs, St.active_setActs, keepRights_nofree, shapeP, e.1]
      · exact hu _
    · exact hp _
    · rename_i r hr
      refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ => hp _
      have e := ht.trans hs.symm
      simp only [shapeP, Prod.mk.injEq] at e ⊢
      have h2 := accessVerdict_nofree hr
      simp only at h2
      rw [← hs]
      simp only [St.acts_setActs, St.active_setActs, h2, shapeP, e.1]
  | _ => exact hp _
theorem sk_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes shapeP (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; skeeps
theorem sk_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes shapeP (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> skeeps
attribute [semwalk] sk_checkEffect sk_checkFree sk_fnNofreeAfter
theorem sk_checkRead (p : PPtr) (n : Nat) : Fixes shapeP (checkRead p n) := by
  unfold checkRead; skeeps
theorem sk_poisonInits (z : Option InitPz) : Fixes shapeP (poisonInits z) := by
  unfold poisonInits; split
  · skeeps
  · split <;> skeeps
theorem sk_checkWrite (p : PPtr) (n : Nat) : Fixes shapeP (checkWrite p n) := by
  unfold checkWrite; skeeps
attribute [semwalk] sk_checkRead sk_poisonInits sk_checkWrite
theorem sk_checkRmw (p : PPtr) (n : Nat) : Fixes shapeP (checkRmw p n) := by
  unfold checkRmw; skeeps
attribute [semwalk] sk_checkRmw
theorem sk_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes shapeP (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; skeeps
attribute [semwalk] sk_checkAtomicRmw
theorem sk_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes shapeP (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; skeeps
attribute [semwalk] sk_checkAtomicWrite

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem sk_asInt (w : Nat) (v : Val) : Fixes shapeP (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; skeeps
attribute [semwalk] sk_asInt
theorem sk_asIntLanes (w : Nat) (v : Val) :
    Fixes shapeP (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; skeeps
theorem sk_asPtr (v : Val) : Fixes shapeP (v.asPtr : M PPtr) := by unfold Val.asPtr; skeeps
theorem sk_asVec (v : Val) : Fixes shapeP (v.asVec : M (List Val)) := by
  unfold Val.asVec; skeeps
theorem sk_asAgg (v : Val) : Fixes shapeP (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; skeeps
theorem sk_asBytes (v : Val) : Fixes shapeP (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; skeeps
theorem sk_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes shapeP (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; skeeps

attribute [semwalk] sk_asIntLanes sk_asPtr sk_asVec sk_asAgg sk_asBytes
  sk_getDefined

theorem sk_asCond (w : Nat) (why : String) (v : Val) :
    Fixes shapeP (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; skeeps
theorem sk_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes shapeP (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; skeeps
theorem sk_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes shapeP (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; skeeps

attribute [semwalk] sk_asCond sk_ibinRun sk_runLanes

theorem sk_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes shapeP (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; skeeps
theorem sk_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes shapeP (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; skeeps
theorem sk_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes shapeP (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; skeeps
theorem sk_select1 (t : Ty) (c a b : Val) : Fixes shapeP (Val.select1 t c a b : M Val) := by
  unfold Val.select1; skeeps
attribute [semwalk] sk_select1
theorem sk_select (t : Ty) (c a b : Val) : Fixes shapeP (Val.select t c a b : M Val) := by
  unfold Val.select; skeeps
theorem sk_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes shapeP (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; skeeps
theorem sk_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes shapeP (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; skeeps
theorem sk_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes shapeP (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; skeeps
theorem sk_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes shapeP (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; skeeps
  | v, i :: is => by unfold Val.extractValue; skeeps; exact sk_extractValue _ is
theorem sk_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes shapeP (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; skeeps
  | v, e, i :: is => by unfold Val.insertValue; skeeps; exact sk_insertValue _ e is

attribute [semwalk] sk_binOp sk_icmp sk_cast sk_select sk_extractElement
attribute [semwalk] sk_insertElement sk_shuffle sk_extractValue sk_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem sk_bitLanes (w : Nat) (v : Val) : Fixes shapeP (v.bitLanes w) := by
  unfold Val.bitLanes; skeeps
attribute [semwalk] sk_bitLanes
theorem sk_byteResolveR (b : Byte) : Fixes shapeP (b.resolveR) := by
  unfold Byte.resolveR; skeeps
attribute [semwalk] sk_byteResolveR
theorem sk_bytesResolveR (bs : List Byte) : Fixes shapeP (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; skeeps
attribute [semwalk] sk_bytesResolveR
theorem sk_bytesCastR (t : Ty) (bs : List Byte) : Fixes shapeP (Bytes.castR t bs) := by
  unfold Bytes.castR; skeeps
attribute [semwalk] sk_bytesCastR
theorem sk_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes shapeP (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; skeeps
attribute [semwalk] sk_bitcastLanesVal
theorem sk_bitcastVal (src dst : Ty) (v : Val) : Fixes shapeP (bitcastVal src dst v) := by
  unfold bitcastVal; skeeps
attribute [semwalk] sk_bitcastVal
theorem sk_fixedR (p : PPtr) : Fixes shapeP (p.fixedR) := by
  unfold PPtr.fixedR; skeeps
attribute [semwalk] sk_fixedR
theorem sk_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes shapeP (checkR p n a acc) := by
  unfold checkR; skeeps
attribute [semwalk] sk_checkR
theorem sk_exposeR (q : Ptr) : Fixes shapeP (exposeR q : M Unit) := by
  rw [exposeR_mem]; skeeps
attribute [semwalk] sk_exposeR
theorem sk_addrR (p : PPtr) : Fixes shapeP (p.addrR) := by
  unfold PPtr.addrR; skeeps
attribute [semwalk] sk_addrR
theorem sk_castR (d : AddrSpace) (p : PPtr) : Fixes shapeP (p.castR d) := by
  unfold PPtr.castR; skeeps
attribute [semwalk] sk_castR
theorem sk_toIntR (b : Nat) (p : PPtr) : Fixes shapeP (p.toIntR b) := by
  unfold PPtr.toIntR; skeeps
attribute [semwalk] sk_toIntR
theorem sk_stampR (p : PPtr) : Fixes shapeP (p.stampR) := by
  unfold PPtr.stampR; skeeps
attribute [semwalk] sk_stampR
theorem sk_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes shapeP (castVal op fl src dst v) := by
  unfold castVal; skeeps
theorem sk_asIdx (v : Val) : Fixes shapeP v.asIdx := by unfold Val.asIdx; skeeps
theorem sk_addrOf (w : String) (p : Option Ptr) : Fixes shapeP (addrOf w p) := by
  unfold addrOf; skeeps

attribute [semwalk] sk_castVal sk_asIdx sk_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem sk_gepWalk (t : Ty) (is : List Int) : Fixes shapeP (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> skeeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> skeeps <;> exact ih _
attribute [semwalk] sk_gepWalk
theorem sk_gepTerms (t : Ty) (is : List Int) : Fixes shapeP (gepTerms t is) := by
  unfold gepTerms; skeeps
theorem sk_blockSize (b : BlockId) : Fixes shapeP (blockSize? b) := by
  unfold blockSize?; skeeps
theorem sk_blockAddr (b : BlockId) : Fixes shapeP (blockAddr? b) := by
  unfold blockAddr?; skeeps
attribute [semwalk] sk_gepTerms sk_blockSize sk_blockAddr
theorem sk_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes shapeP (gep fl t base idxs as) := by
  unfold gep; skeeps
attribute [semwalk] sk_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem sk_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes shapeP (provRes ρ sl v) := by
  unfold provRes; skeeps
attribute [semwalk] sk_provRes

mutual
theorem sk_constEval : ∀ c : Const, Fixes shapeP c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; skeeps
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; skeeps
  | .vec _ cs => by rw [Const.eval]; skeeps; exact sk_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; skeeps; exact sk_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; skeeps; exact sk_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (sk_constEval a) fun _ =>
      Fixes.bind (sk_constEval b) fun _ => sk_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (sk_constEval c) fun _ =>
      Fixes.bind (sk_castVal _ _ _ _ _) fun _ => sk_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; skeeps
    all_goals first | exact sk_constEval base | exact sk_constEvalList idxs
theorem sk_constEvalList : ∀ cs : List Const, Fixes shapeP (Const.evalList cs)
  | [] => by rw [Const.evalList]; skeeps
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (sk_constEval c) fun _ =>
      Fixes.bind (sk_constEvalList cs) fun _ => Fixes.pure' _
end

theorem sk_opdEval (ρ : Env) (a : Opd) : Fixes shapeP (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; skeeps
  | const c => exact sk_constEval c
theorem sk_opdEvalList (ρ : Env) (as : List Opd) : Fixes shapeP (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => sk_opdEval ρ _)

attribute [semwalk] sk_opdEval sk_opdEvalList

theorem sk_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes shapeP (p.resolveR n al c) := by
  unfold PPtr.resolveR; skeeps
attribute [semwalk] sk_resolveR
theorem sk_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes shapeP (p.resolveP n c) := by
  unfold PPtr.resolveP; skeeps
attribute [semwalk] sk_resolveP

/-! ### Instructions -/

theorem sk_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes shapeP (ptrIcmp p s a b) := by
  unfold ptrIcmp; skeeps
attribute [semwalk] sk_ptrIcmp
theorem sk_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes shapeP (icmpVal p s t a b) := by
  unfold icmpVal; skeeps
/-- One internal choice per leaf: recursion on the count. -/
theorem sk_chooseInts : ∀ n, Fixes shapeP (chooseInts n)
  | 0 => by rw [chooseInts]; skeeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (sk_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] sk_chooseInts

/-! ### The OS entry (`Sem/Sys/Ops.lean`): the C library's byte copies, then the instance

The instance copies the caller's bytes through the C library's checked reads and stores, and
draws its answers from the environment oracle; a call runs one section per step
(`Sys.runSection`). -/

/-- The interpreter's cap on a copy (`Libc.bulkGuard`). -/
theorem Sys.sk_bulkGuard (cfg : SemCfg) (what : String) (n : Nat) :
    Fixes shapeP (Libc.bulkGuard cfg what n : M Unit) := by
  unfold Libc.bulkGuard; skeeps
attribute [semwalk] Sys.sk_bulkGuard
/-- A built-in's access checks on an area (`Libc.cArea`). -/
theorem Sys.sk_cArea (p : Val) (n : Nat) (acc : Mem.Access) :
    Fixes shapeP (Libc.cArea p n acc : M _) := by
  unfold Libc.cArea; skeeps
attribute [semwalk] Sys.sk_cArea
/-- The bytes of a checked area (`Libc.areaBytes`). -/
theorem Sys.sk_areaBytes (q : Ptr) (n : Nat) (ur : List Nat) (pz : Option InitPz) :
    Fixes shapeP (Libc.areaBytes q n ur pz : M _) := by
  unfold Libc.areaBytes; skeeps
/-- The `captures` bar on a library read (`Libc.barCheck`). -/
theorem Sys.sk_barCheck (p : PPtr) (n : Nat) :
    Fixes shapeP (Libc.barCheck p n : M Unit) := by
  unfold Libc.barCheck; skeeps
attribute [semwalk] Sys.sk_areaBytes Sys.sk_barCheck
/-- An array a reader reads whole (`Libc.readArea`). -/
theorem Sys.sk_readArea (cfg : SemCfg) (what : String) (p : Val) (n : Nat) :
    Fixes shapeP (Libc.readArea cfg what p n : M _) := by
  unfold Libc.readArea; skeeps
/-- Bytes stored as one store (`Libc.storeBytes`). -/
theorem Sys.sk_storeBytes (d : PPtr) (bs : List UInt8) :
    Fixes shapeP (Libc.storeBytes d bs : M Unit) := by
  unfold Libc.storeBytes; skeeps
attribute [semwalk] Sys.sk_readArea Sys.sk_storeBytes
/-- One environment answer per byte: recursion on the count. -/
theorem sk_chooseEnvs : ∀ n, Fixes shapeP (chooseEnvs n)
  | 0 => by rw [chooseEnvs]; skeeps
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (sk_chooseEnvs n) fun _ => Fixes.pure' _
attribute [semwalk] sk_chooseEnvs
/-- A list's effects, in order (`List.forM`). -/
theorem Sys.sk_forM {γ : Type} {f : γ → M PUnit} (hf : ∀ a, Fixes shapeP (f a)) :
    ∀ l : List γ, Fixes shapeP (l.forM f)
  | [] => Fixes.pure' _
  | a :: l => Fixes.bind (hf a) fun _ => Sys.sk_forM hf l
attribute [semwalk] Sys.sk_forM
/-- The environment's answer to a question (`Sys.draw`). -/
theorem Sys.sk_draw (q : OS.Ask) : Fixes shapeP (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; split <;> skeeps
/-- The caller's bytes read (`Sys.copyIn`). -/
theorem Sys.sk_copyIn (cfg : SemCfg) (p : Val) (n : Nat) :
    Fixes shapeP (Sys.copyIn cfg p n : M (List UInt8)) := by
  unfold Sys.copyIn; skeeps
/-- The bytes stored for the caller (`Sys.copyOut`). -/
theorem Sys.sk_copyOut (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    Fixes shapeP (Sys.copyOut cfg p bs : M Unit) := by
  unfold Sys.copyOut; skeeps
/-- The start at the first OS entry (`Sys.ensureStarted`). -/
theorem Sys.sk_ensureStarted (cfg : SemCfg) :
    Fixes shapeP (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; skeeps
attribute [semwalk] Sys.sk_draw Sys.sk_copyIn Sys.sk_copyOut Sys.sk_ensureStarted
/-- The source's word at a point of a call (`Sys.src`). -/
theorem Sys.sk_src (cfg : SemCfg) (p : Sys.Point) :
    Fixes shapeP (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; split <;> skeeps
attribute [semwalk] Sys.sk_src
/-- The answer to a question (`Sys.answer`). -/
theorem Sys.sk_answer (cfg : SemCfg) (q : OS.Ask) :
    Fixes shapeP (Sys.answer cfg q : M OS.Answer) := by
  unfold Sys.answer; split <;> skeeps
attribute [semwalk] Sys.sk_answer
/-- A kernel critical section run through the instance (`OSOps.run` over `Sys.osOps`). -/
theorem Sys.sk_osRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes shapeP ((Sys.osOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  skeeps
attribute [semwalk] Sys.sk_osRun
/-- One section of a call (`Sys.runSection`). -/
theorem Sys.sk_runSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.runSection cfg c : M Sys.Ret) := by
  unfold Sys.runSection; skeeps
attribute [semwalk] Sys.sk_runSection
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
theorem Sys.sk_resume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.resume cfg c : M Sys.Ret) := by
  unfold Sys.resume; skeeps
attribute [semwalk] Sys.sk_resume
/-- **A system call through the kernel's table** (`Sys.exec`) skeeps the exit state. -/
theorem Sys.sk_exec (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    Fixes shapeP (Sys.exec cfg pointer n args : M Sys.Ret) := by
  unfold Sys.exec; skeeps
attribute [semwalk] Sys.sk_exec
theorem sk_freezeVal (v : Val) : Fixes shapeP (freezeVal v) := by
  unfold freezeVal; skeeps
theorem sk_applyLeaf (md : ValMd) (v : Val) : Fixes shapeP (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; skeeps
attribute [semwalk] sk_applyLeaf
theorem sk_mdApply (md : ValMd) (v : Val) : Fixes shapeP (md.apply v) := by
  unfold ValMd.apply; skeeps

attribute [semwalk] sk_icmpVal sk_freezeVal sk_mdApply
theorem sk_mdApplyPoison (md : ValMd) (v : Val) : Fixes shapeP (md.applyPoison v) := by
  unfold ValMd.applyPoison; skeeps
attribute [semwalk] sk_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem sk_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes shapeP (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] sk_decode
theorem sk_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes shapeP (pick fp cs) := by
  unfold pick; skeeps
attribute [semwalk] sk_pick
theorem sk_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes shapeP (fbinVal fp op fl f a b) := by unfold fbinVal; skeeps
theorem sk_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes shapeP (fnegVal fp fl f a) := by unfold fnegVal; skeeps
theorem sk_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes shapeP (fcmpVal p fl f a b) := by unfold fcmpVal; skeeps
theorem sk_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes shapeP (fcastVal fp op fl nn src dst v) := by unfold fcastVal; skeeps
theorem sk_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes shapeP (fmaVal fp t a b c) := by
  unfold fmaVal; skeeps
theorem sk_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes shapeP (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; skeeps
attribute [semwalk] sk_fbinVal sk_fnegVal sk_fcmpVal sk_fcastVal sk_fmaVal
attribute [semwalk] sk_fmuladdVal
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem sk_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes shapeP (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact sk_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, Contraction.cands, FmaOpd.read, Contraction.holds, pickAlt,
      FVM.either]
    skeeps
attribute [semwalk] sk_fbinCVal

theorem sk_bitextractVal (t : Ty) (src off : Val) :
    Fixes shapeP (bitextractVal t src off) := by
  unfold bitextractVal; skeeps
theorem sk_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes shapeP (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; skeeps
attribute [semwalk] sk_bitextractVal sk_bitinsertVal

theorem sk_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes shapeP (volatilePre okTy what p n a acc) := by
  unfold volatilePre; skeeps
attribute [semwalk] sk_volatilePre

/-- `cmpxchg`'s capture check (llvm2lean 0.4.1, `cmpxchgCapture`,
`IR/Sem/Inst.lean:331`): two `fixedR` reads, a state read and `unsupported` (`capBreach`). -/
theorem sk_cmpxchgCapture (t : Ty) (cmp res : Val) :
    Fixes shapeP (cmpxchgCapture t cmp res) := by
  unfold cmpxchgCapture; skeeps
attribute [semwalk] sk_cmpxchgCapture

theorem sk_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) : Fixes shapeP (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; skeeps
attribute [semwalk] sk_instExec

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem sk_excBlock (what : String) (v : Val) : Fixes shapeP (Eh.excBlock what v) := by
  unfold Eh.excBlock; skeeps
theorem sk_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes shapeP (Eh.getField p off t) := by
  unfold Eh.getField; skeeps
theorem sk_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes shapeP (Eh.setField p off t v) := by
  unfold Eh.setField; skeeps
attribute [semwalk] sk_excBlock sk_getField sk_setField
theorem sk_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes shapeP (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; skeeps
attribute [semwalk] sk_getPtrField
theorem sk_thrownType (what : String) (p : Ptr) : Fixes shapeP (Eh.thrownType what p) := by
  unfold Eh.thrownType; skeeps
theorem sk_caught : Fixes shapeP Eh.caught := by unfold Eh.caught; skeeps
theorem sk_setCaught (e : List Ptr) : Fixes shapeP (Eh.setCaught e) := by
  unfold Eh.setCaught; skeeps
theorem sk_release (p : Ptr) : Fixes shapeP (Eh.release p) := by unfold Eh.release; skeeps
attribute [semwalk] sk_thrownType sk_caught sk_setCaught sk_release
theorem sk_allocate (n : Nat) : Fixes shapeP (Eh.allocate n) := by unfold Eh.allocate; skeeps
theorem sk_free (obj : Val) : Fixes shapeP (Eh.free obj) := by unfold Eh.free; skeeps
theorem sk_throw_ (obj tinfo dtor : Val) : Fixes shapeP (Eh.throw_ obj tinfo dtor) := by
  unfold Eh.throw_; skeeps
theorem sk_getExceptionPtr (exn : Val) : Fixes shapeP (Eh.getExceptionPtr exn) := by
  unfold Eh.getExceptionPtr; skeeps
theorem sk_beginCatch (exn : Val) : Fixes shapeP (Eh.beginCatch exn) := by
  unfold Eh.beginCatch; skeeps
theorem sk_endCatch : Fixes shapeP Eh.endCatch := by unfold Eh.endCatch; skeeps
attribute [semwalk] sk_allocate sk_free sk_throw_ sk_getExceptionPtr sk_beginCatch
attribute [semwalk] sk_endCatch
theorem sk_typeidFor (tinfo : Val) : Fixes shapeP (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; skeeps
theorem sk_catches (m : Module) (h t : GlobalId) : Fixes shapeP (Eh.catches m h t) := by
  unfold Eh.catches; skeeps
attribute [semwalk] sk_typeidFor sk_catches
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem sk_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes shapeP (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; skeeps
  | .all :: _ => by rw [Eh.firstCatch]; skeeps
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (sk_catches m g t) fun b => by
      cases b
      · exact sk_firstCatch m t cs
      · exact Fixes.pure' _
attribute [semwalk] sk_firstCatch
theorem sk_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes shapeP (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> skeeps
attribute [semwalk] sk_adjustedFor
theorem sk_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes shapeP (Eh.landing? m lp e) := by
  unfold Eh.landing?; skeeps
theorem sk_checkResume (e : Val) : Fixes shapeP (Eh.checkResume e) := by
  unfold Eh.checkResume; skeeps
attribute [semwalk] sk_checkResume sk_landing?

/-! ### Intrinsics -/

theorem sk_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes shapeP (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; skeeps
attribute [semwalk] sk_assumeAlignExec

theorem sk_intLanes (t : Ty) (v : Val) : Fixes shapeP (intLanes t v) := by
  unfold intLanes; skeeps
theorem sk_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes shapeP (ofLanes w b xs) := by
  unfold ofLanes; skeeps
attribute [semwalk] sk_intLanes sk_ofLanes
theorem sk_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes shapeP (lanes1 t f a) := by
  unfold lanes1; skeeps
theorem sk_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes shapeP (lanes2 t f a b) := by
  unfold lanes2; skeeps
theorem sk_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes shapeP (lanes3 t f a b c) := by
  unfold lanes3; skeeps
theorem sk_immBool (v : Val) : Fixes shapeP (immBool v) := by unfold immBool; skeeps
theorem sk_memLen (w : Nat) (v : Val) : Fixes shapeP (memLen w v) := by unfold memLen; skeeps

attribute [semwalk] sk_lanes1 sk_lanes2 sk_lanes3 sk_immBool sk_memLen
theorem sk_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes shapeP (checkInlineRanges i d s n) := by unfold checkInlineRanges; skeeps
attribute [semwalk] sk_checkInlineRanges
theorem sk_copyOverlapUB (d s : PPtr) (n : Nat) :
    Fixes shapeP (copyOverlapUB d s n) := by unfold copyOverlapUB; skeeps
attribute [semwalk] sk_copyOverlapUB
theorem sk_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes shapeP (volatileBulk vol i d s n) := by unfold volatileBulk; skeeps
attribute [semwalk] sk_volatileBulk

theorem sk_volatileAfter (vol : Bool) : Fixes shapeP (volatileAfter vol) := by
  unfold volatileAfter; skeeps
attribute [semwalk] sk_volatileAfter

/-- The variable argument intrinsics (`Sem/VaList.lean`); the first `va_start` makes
the areas (`vaAreas`, `vaBuild`). -/
theorem sk_vaBuild (pr : VaPrep) : Fixes shapeP (vaBuild pr : M VaRec) := by
  unfold vaBuild; skeeps
attribute [semwalk] sk_vaBuild
theorem sk_vaAreas : Fixes shapeP (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; skeeps
theorem sk_vaFill (p : Ptr) (bs : List Byte) : Fixes shapeP (vaFill p bs : M Unit) := by
  unfold vaFill; skeeps
attribute [semwalk] sk_vaAreas sk_vaFill
theorem sk_vaStartExec (p : Val) : Fixes shapeP (vaStartExec p : M Unit) := by
  unfold vaStartExec; skeeps
theorem sk_vaEndExec (p : Val) : Fixes shapeP (vaEndExec p : M Unit) := by
  unfold vaEndExec; skeeps
theorem sk_vaCopyBytes (d s : PPtr) : Fixes shapeP (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; skeeps
attribute [semwalk] sk_vaCopyBytes
theorem sk_vaCopyExec (d s : Val) : Fixes shapeP (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; skeeps
attribute [semwalk] sk_vaStartExec sk_vaEndExec sk_vaCopyExec

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-- The registers' words (`Sys.rawWords`): recursion on the list. -/
theorem Sys.sk_rawWords : ∀ vs : List Val, Fixes shapeP (Sys.rawWords vs : M (List Nat))
  | [] => by rw [Sys.rawWords]; skeeps
  | v :: vs => by rw [Sys.rawWords]; skeeps; exact Sys.sk_rawWords vs
attribute [semwalk] Sys.sk_rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`). -/
theorem Sys.sk_rawDecode (mem : Bool) (num : Val) (args : List Val) :
    Fixes shapeP (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; skeeps
/-- The caller's bytes read (`Sys.rawCopyIn`). -/
theorem Sys.sk_rawCopyIn (bulk : Option Nat) (p : Val) (n : Nat) :
    Fixes shapeP (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn; skeeps
/-- The bytes stored for the caller (`Sys.rawCopyOut`). -/
theorem Sys.sk_rawCopyOut (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    Fixes shapeP (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; skeeps
attribute [semwalk] Sys.sk_rawDecode Sys.sk_rawCopyIn Sys.sk_rawCopyOut
/-- A section run through the raw entry's instance (`OSOps.run` over `Sys.rawOps`). -/
theorem Sys.sk_rawRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes shapeP ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  skeeps
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`). -/
theorem Sys.sk_quietRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes shapeP ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  skeeps
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`). -/
theorem Sys.sk_inRun (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    Fixes shapeP ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  skeeps
/-- What a section's run gives (`Sys.retOf`). -/
theorem Sys.sk_retOf (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    Fixes shapeP (Sys.retOf r : M Sys.Ret) := by
  unfold Sys.retOf; skeeps
attribute [semwalk] Sys.sk_rawRun Sys.sk_quietRun Sys.sk_inRun Sys.sk_retOf
/-- The sections (`Sys.rawSection`, `Sys.quietSection`, `Sys.inSection`). -/
theorem Sys.sk_rawSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; skeeps
theorem Sys.sk_quietSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; skeeps
theorem Sys.sk_inSection (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; skeeps
attribute [semwalk] Sys.sk_rawSection Sys.sk_quietSection Sys.sk_inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): recursion on the fuel. -/
theorem Sys.sk_rawQuiet (cfg : SemCfg) :
    ∀ k (c : OS.Linux.Call Val), Fixes shapeP (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, c => by rw [Sys.rawQuiet]; skeeps
  | k + 1, c => by rw [Sys.rawQuiet]; skeeps; exact Sys.sk_rawQuiet cfg k _
attribute [semwalk] Sys.sk_rawQuiet
/-- The copying sections (`Sys.rawCopying`), then the whole call (`Sys.rawWhole`). -/
theorem Sys.sk_rawCopying (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.rawCopying cfg c : M Sys.Ret) := by
  unfold Sys.rawCopying; skeeps
attribute [semwalk] Sys.sk_rawCopying
theorem Sys.sk_rawWhole (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.rawWhole cfg c : M Sys.Ret) := by
  unfold Sys.rawWhole; skeeps
attribute [semwalk] Sys.sk_rawWhole
/-- **A system call through the raw entry** (`Sys.raw`, `Sys.rawResume`) skeeps
the exit state. -/
theorem Sys.sk_raw (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    Fixes shapeP (Sys.raw cfg mem num args : M Sys.Ret) := by
  unfold Sys.raw; skeeps
theorem Sys.sk_rawResume (cfg : SemCfg) (c : OS.Linux.Call Val) :
    Fixes shapeP (Sys.rawResume cfg c : M Sys.Ret) := by
  unfold Sys.rawResume; skeeps
attribute [semwalk] Sys.sk_raw Sys.sk_rawResume

/-- `sk_intrinsicExec` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "sk_intr" : tactic => `(tactic| (
  intro i; cases i <;> (delta Intrinsic.exec; simp only; skeeps)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem sk_intrinsicExec_0 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec [] fty cfg) := by sk_intr
theorem sk_intrinsicExec_1 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec [a] fty cfg) := by sk_intr
theorem sk_intrinsicExec_2 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec [a, b] fty cfg) := by sk_intr
theorem sk_intrinsicExec_3 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec [a, b, c] fty cfg) := by sk_intr
theorem sk_intrinsicExec_4 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec [a, b, c, d] fty cfg) := by sk_intr
theorem sk_intrinsicExec_5 : ∀ i : Intrinsic,
    Fixes shapeP (i.exec (a :: b :: c :: d :: e :: rest) fty cfg) := by sk_intr

end IntrShapes

theorem sk_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy)
    (cfg : SemCfg) : Fixes shapeP (i.exec args fty cfg) := by
  rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact sk_intrinsicExec_0 i
  · exact sk_intrinsicExec_1 i
  · exact sk_intrinsicExec_2 i
  · exact sk_intrinsicExec_3 i
  · exact sk_intrinsicExec_4 i
  · exact sk_intrinsicExec_5 i
attribute [semwalk] sk_intrinsicExec

/-! ### Setting up frames: `init` -/

theorem sk_func? (m : Module) (f : FnId) : Fixes shapeP (m.func? f) := by
  unfold Module.func?; skeeps
theorem sk_decl? (m : Module) (d : DeclId) : Fixes shapeP (m.decl? d) := by
  unfold Module.decl?; skeeps
theorem sk_block? (fn : Func) (l : Label) : Fixes shapeP (fn.block? l) := by
  unfold Func.block?; skeeps
attribute [semwalk] sk_func? sk_decl? sk_block?
theorem sk_codeTy (m : Module) (c : Code) : Fixes shapeP (codeTy m c) := by
  unfold codeTy; skeeps
attribute [semwalk] sk_codeTy
theorem sk_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes shapeP (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; skeeps
attribute [semwalk] sk_checkDerefBytes
theorem sk_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes shapeP (checkAttrs what a v) := by
  unfold checkAttrs; skeeps
attribute [semwalk] sk_checkAttrs
theorem sk_storeBackRead (p : Ptr) (n : Nat) : Fixes shapeP (storeBackRead p n) := by
  unfold storeBackRead; skeeps
attribute [semwalk] sk_storeBackRead
theorem sk_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes shapeP (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; skeeps
attribute [semwalk] sk_byvalForbidden
theorem sk_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes shapeP (abiCheck what as need p) := by
  unfold abiCheck; skeeps
attribute [semwalk] sk_abiCheck
theorem sk_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : Fixes shapeP (checkDeref what d n v as pend) := by
  unfold checkDeref; skeeps
attribute [semwalk] sk_checkDeref
theorem sk_poisonArg (n : Option Nat) (v : Val) : Fixes shapeP (poisonArg n v) := by
  unfold poisonArg; skeeps
attribute [semwalk] sk_poisonArg
theorem sk_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes shapeP (poisonParam a u x) := by
  unfold poisonParam; skeeps
attribute [semwalk] sk_poisonParam
theorem sk_freeCopy (v : Val) : Fixes shapeP (freeCopy v) := by
  unfold freeCopy; skeeps
attribute [semwalk] sk_freeCopy
theorem sk_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes shapeP (poisonDead a u x) := by
  unfold poisonDead; skeeps
attribute [semwalk] sk_poisonDead
theorem sk_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes shapeP (argAtExit a u x) := by
  unfold argAtExit; skeeps
attribute [semwalk] sk_argAtExit
/-- `List.foldlM` of steps that keep the address table. -/
theorem sk_foldlM {γ δ : Type} {f : γ → δ → M γ} (hf : ∀ a b, Fixes shapeP (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes shapeP (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => sk_foldlM hf l c
theorem sk_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes shapeP (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by skeeps)) fun _ => ?_
  refine Fixes.bind (sk_foldlM (fun _ _ => by skeeps) _ _) fun _ => ?_
  skeeps
attribute [semwalk] sk_checkAttrsAll
theorem sk_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes shapeP (checkAbi what as v) := by
  unfold checkAbi; skeeps
attribute [semwalk] sk_checkAbi
theorem sk_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes shapeP (checkArg what as v) := by
  unfold checkArg; skeeps
attribute [semwalk] sk_checkArg

theorem sk_poisonInitializes (pr : ParamShadow) :
    Fixes shapeP (poisonInitializes pr) := by
  unfold poisonInitializes; skeeps

theorem sk_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes shapeP (poisonRecorded i a u x) := by
  unfold poisonRecorded; skeeps
attribute [semwalk] sk_poisonRecorded

attribute [semwalk] sk_poisonInitializes

/-- A variadic definition's entry (`vaInit`): the extra arguments taken from the caller's
activation, their layout prepared and recorded. -/
theorem sk_vaTakeCall :
    Fixes shapeP (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; skeeps
theorem sk_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes shapeP (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; skeeps
attribute [semwalk] sk_vaTakeCall sk_vaPrep

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/


theorem sk_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes shapeP (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; skeeps
attribute [semwalk] sk_takeJump
theorem sk_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes shapeP (c.resolve m ρ cl) := by
  unfold Callee.resolve; skeeps
attribute [semwalk] sk_resolve
theorem sk_codeParamAttrs (m : Module) (c : Code) : Fixes shapeP (c.paramAttrs m) := by
  unfold Code.paramAttrs; skeeps
theorem sk_codeRetAttrs (m : Module) (c : Code) : Fixes shapeP (c.retAttrs m) := by
  unfold Code.retAttrs; skeeps
attribute [semwalk] sk_codeParamAttrs sk_codeRetAttrs
theorem sk_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes shapeP (t.retAttrs m) := by
  unfold CallTarget.retAttrs; skeeps
attribute [semwalk] sk_callTargetRetAttrs
theorem sk_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes shapeP (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; skeeps
  | i, ⟨_, _, _⟩ :: as => by
    have ih := sk_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; skeeps
theorem sk_checkStoreBacks : ∀ xs : List ArgPre, Fixes shapeP (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; skeeps
  | .val _ :: xs => by have ih := sk_checkStoreBacks xs; unfold checkStoreBacks; skeeps
  | .copy .. :: xs => by have ih := sk_checkStoreBacks xs; unfold checkStoreBacks; skeeps
  | .storeBack .. :: xs => by have ih := sk_checkStoreBacks xs; unfold checkStoreBacks; skeeps
  | .refused _ :: xs => by have ih := sk_checkStoreBacks xs; unfold checkStoreBacks; skeeps
theorem sk_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes shapeP (raiseRefused pend xs)
  | [] => by unfold raiseRefused; skeeps
  | .val _ :: xs => by have ih := sk_raiseRefused pend xs; unfold raiseRefused; skeeps
  | .copy .. :: xs => by have ih := sk_raiseRefused pend xs; unfold raiseRefused; skeeps
  | .storeBack .. :: xs => by have ih := sk_raiseRefused pend xs; unfold raiseRefused; skeeps
  | .refused _ :: _ => by unfold raiseRefused; skeeps
theorem sk_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes shapeP (makeCopies pre xs)
  | [] => by unfold makeCopies; skeeps
  | .val _ :: xs => by have ih := sk_makeCopies pre xs; unfold makeCopies; skeeps
  | .copy .. :: xs => by have ih := sk_makeCopies pre xs; unfold makeCopies; skeeps
  | .storeBack .. :: xs => by have ih := sk_makeCopies pre xs; unfold makeCopies; skeeps
  | .refused _ :: _ => by unfold makeCopies; skeeps
attribute [semwalk] sk_checkCallArgs sk_checkStoreBacks sk_raiseRefused sk_makeCopies
theorem sk_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes shapeP (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; skeeps
theorem sk_releaseCopies (n : Nat) : Fixes shapeP (releaseCopies n : M Unit) := by
  unfold releaseCopies; skeeps
attribute [semwalk] sk_chargeCopies sk_releaseCopies
theorem sk_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) : Fixes shapeP (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; skeeps
attribute [semwalk] sk_evalCallArgs
theorem sk_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes shapeP (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; skeeps
  | _ :: _, [] => by unfold checkReturnedArgs; skeeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := sk_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; skeeps
attribute [semwalk] sk_checkReturnedArgs
theorem sk_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes shapeP (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; skeeps
  | _ :: _, [] => by unfold unwindArgs; skeeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := sk_unwindArgs as xs
    unfold unwindArgs; skeeps
attribute [semwalk] sk_unwindArgs
theorem sk_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes shapeP (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; skeeps
  | _ :: _, [] => by unfold unwindCopies; skeeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := sk_unwindCopies as xs
    unfold unwindCopies; skeeps
attribute [semwalk] sk_unwindCopies
theorem sk_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes shapeP (callResult c cr args v late) := by
  unfold callResult; skeeps
attribute [semwalk] sk_callResult
theorem sk_syncCheck (a : Atomic) : Fixes shapeP (syncCheck a) := by
  unfold syncCheck; skeeps
attribute [semwalk] sk_syncCheck
theorem sk_nosyncLate (m : Module) (i : Inst) : Fixes shapeP (nosyncLate m i) := by
  unfold nosyncLate; skeeps
attribute [semwalk] sk_nosyncLate
theorem sk_checkInstEffect (ρ : Env) (i : Inst) : Fixes shapeP (checkInstEffect ρ i) := by
  unfold checkInstEffect; skeeps
attribute [semwalk] sk_checkInstEffect
theorem sk_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes shapeP (checkCasWrite ρ i v) := by
  unfold checkCasWrite; skeeps
attribute [semwalk] sk_checkCasWrite
theorem sk_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes shapeP (hideByval fn ρ h) := by
  unfold hideByval; skeeps
attribute [semwalk] sk_hideByval
theorem sk_markNoModRef (h : Bool) : Fixes shapeP (markNoModRef h) := by
  unfold markNoModRef; skeeps
attribute [semwalk] sk_markNoModRef
theorem sk_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes shapeP (hideFrame fn ρ h) := by
  unfold hideFrame; skeeps
attribute [semwalk] sk_hideFrame
theorem sk_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes shapeP (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; skeeps
attribute [semwalk] sk_vaTailTag
theorem sk_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes shapeP (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; skeeps
theorem sk_vaExit (fn : Func) : Fixes shapeP (vaExit fn : M Unit) := by
  unfold vaExit; skeeps
attribute [semwalk] sk_vaNoteCall sk_vaExit
theorem sk_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes shapeP (beginCall cfg m fn ρ c) := by
  unfold beginCall; skeeps
theorem sk_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes shapeP (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; simp only [stackWrite_charge]; skeeps

attribute [semwalk] sk_beginCall sk_allocaStep

theorem sk_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes shapeP (padFor m fn k e) := by
  unfold padFor; skeeps
attribute [semwalk] sk_padFor

end Keeps

/-! ### Ok runs: the parameters' exit

`checkFinalize` judges the exit write with the callers' activations under `Act.exitView`, then
restores them (`Act.unexit`). An outcome thrown in between ends in the viewed state, whose head is
dropped, so the exit pieces keep `shapeP` on the runs that end with a value only (`OkFixes`). An
outcome ends the machine (`machineT` gives `.inr`), so the reach walk needs only those. -/

theorem unexit_nofree : ∀ (as as' : List Act),
    (Act.unexit as as').map (·.nofree) = as'.map (·.nofree)
  | _ :: as, _ :: as' => by simp only [Act.unexit, List.map_cons, unexit_nofree as as']
  | [], _ => by simp [Act.unexit]
  | _ :: _, [] => by simp [Act.unexit]

@[simp] theorem exitView_nofree (a : Act) : a.exitView.nofree = a.nofree := rfl

/-- **`x` keeps `f` on its ok runs**: a run that ends with a value ends in a state on which `f`
is what it was. Weaker than `Fixes`: an outcome may end in another state. -/
def OkFixes {ε σ E α β : Type} (f : σ → β) (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (.ok r, s') → f s' = f s

namespace OkFixes
variable {ε σ E α β γ : Type} {f : σ → γ}

theorem of_fixes {x : SemM ε σ E α} (h : Fixes f x) : OkFixes f x :=
  fun _ _ _ _ _ hr => h.run hr

/-- An ok run of a `bind` is an ok run of each part. -/
theorem run_bind_ok {x : SemM ε σ E α} {g : α → SemM ε σ E β} {o : Orc} {s s' : σ}
    {l : List E} {r : β} (h : (x >>= g).run o s = .ret l (.ok r, s')) :
    ∃ a s₁ l₁ l₂, x.run o s = .ret l₁ (.ok a, s₁) ∧ (g a).run o s₁ = .ret l₂ (.ok r, s') := by
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      cases h.2.1
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact ⟨a, s₁, l₁, l₂, rfl, h₂⟩

theorem bind {x : SemM ε σ E α} {g : α → SemM ε σ E β} (hx : OkFixes f x)
    (hg : ∀ a, OkFixes f (g a)) : OkFixes f (x >>= g) := fun o s l r s' h => by
  obtain ⟨a, s₁, l₁, l₂, h₁, h₂⟩ := run_bind_ok h
  rw [hg a o s₁ l₂ r s' h₂, hx o s l₁ a s₁ h₁]

theorem get_bind {g : σ → SemM ε σ E α} (hg : ∀ s, OkFixes f (g s)) :
    OkFixes f (get >>= g) := fun o s l r s' h => by
  obtain ⟨a, s₁, l₁, l₂, h₁, h₂⟩ := run_bind_ok h
  change (T.ret [] (Except.ok s, s) : T E (Except ε σ × σ)) = _ at h₁
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h₁
  obtain ⟨-, rfl, rfl⟩ := h₁
  exact hg s o s l₂ r s' h₂

/-- A `get` names the state the run starts in. -/
theorem get_bind' {g : σ → SemM ε σ E α}
    (hg : ∀ o s l r s', (g s).run o s = .ret l (.ok r, s') → f s' = f s) :
    OkFixes f (get >>= g) := fun o s l r s' h => by
  obtain ⟨a, s₁, l₁, l₂, h₁, h₂⟩ := run_bind_ok h
  change (T.ret [] (Except.ok s, s) : T E (Except ε σ × σ)) = _ at h₁
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h₁
  obtain ⟨-, rfl, rfl⟩ := h₁
  exact hg o s l₂ r s' h₂

theorem pure' (a : α) : OkFixes f (pure a : SemM ε σ E α) := of_fixes (Fixes.pure' a)

theorem ite' {c : Prop} [Decidable c] {x y : SemM ε σ E α} (hx : c → OkFixes f x)
    (hy : ¬ c → OkFixes f y) : OkFixes f (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end OkFixes

theorem sk_checkFinalize (pr : ParamShadow) (x : Option Val) :
    OkFixes shapeP (checkFinalize pr x) := by
  unfold checkFinalize
  split
  · refine OkFixes.get_bind' fun o s l r s' h => ?_
    split at h
    · rename_i a rest heq
      split at h
      · split at h
        · exact (OkFixes.pure' _) o s l r s' h
        · dsimp only at h
          split at h
          · exact (OkFixes.pure' _) o s l r s' h
          · obtain ⟨_, s₁, l₁, l₂, h₁, h₂⟩ := OkFixes.run_bind_ok h
            rw [run_modify] at h₁
            simp only [T.ret.injEq, Prod.mk.injEq] at h₁
            obtain ⟨-, -, rfl⟩ := h₁
            obtain ⟨_, s₂, l₃, l₄, h₃, h₄⟩ := OkFixes.run_bind_ok h₂
            have e3 := (Fixes.forIn_list (f := shapeP) (fun _ _ => by skeeps)).run h₃
            rw [run_modify] at h₄
            simp only [T.ret.injEq, Prod.mk.injEq] at h₄
            obtain ⟨-, -, rfl⟩ := h₄
            simp only [shapeP, Prod.mk.injEq, St.acts_setActs, St.active_setActs] at e3 ⊢
            refine ⟨e3.1, ?_⟩
            rw [heq, List.map_cons, List.map_cons, unexit_nofree, e3.2]
            simp [Function.comp_def]
      · exact (OkFixes.pure' _) o s l r s' h
    · exact (OkFixes.pure' _) o s l r s' h
  · exact OkFixes.pure' _

theorem sk_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes shapeP (bindRoots cfg eff ps args) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold bindRoots
  dsimp only
  split
  · refine FixesFrom.get_bind fun s hs => ?_
    split
    · split
      · rename_i top rest heq
        refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ =>
          FixesFrom.of_fixes (Fixes.pure' _)
        have e := ht.trans hs.symm
        simp only [shapeP, Prod.mk.injEq] at e ⊢
        rw [← hs]
        simp [shapeP, heq, e.1]
      · exact FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem sk_finalizeInit (i : Nat) (x : Option Val) : OkFixes shapeP (finalizeInit i x) := by
  unfold finalizeInit
  refine OkFixes.get_bind fun s => ?_
  split
  · split
    · split
      · exact OkFixes.of_fixes (by skeeps)
      · exact OkFixes.bind (sk_checkFinalize _ _) fun _ => OkFixes.of_fixes (by skeeps)
    · exact OkFixes.pure' _
  · exact OkFixes.pure' _

/-- The parameters' ends: recursion on the parameter attributes. -/
theorem sk_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), OkFixes shapeP (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; exact OkFixes.pure' _
  | a :: ps, i => by
    rw [exitParams]
    have ih := sk_exitParams fin u arg ps (i + 1)
    have hj : ∀ _u : Unit, OkFixes shapeP
        (if (fin && !u && !a.initializes.isEmpty) = true then
          (finalizeInit i (arg i) >>= fun _ => exitParams fin u arg ps (i + 1))
        else exitParams fin u arg ps (i + 1)) := fun _ =>
      OkFixes.ite' (fun _ => OkFixes.bind (sk_finalizeInit _ _) fun _ => ih) fun _ => ih
    dsimp only
    split
    · split
      · exact OkFixes.bind (OkFixes.of_fixes (by skeeps)) hj
      · exact OkFixes.bind (OkFixes.of_fixes (by skeeps)) hj
    · exact hj ()


end Equiv.Whole.StartLinkActsUWalk
