import Equiv.Whole.ArgvStrAccessFreeAlloca

/-!
# `AccessFreeStmt`: the generic instruction arm of `FreeArms.fnStep`

At an instruction of an F6 module that is neither a `call` nor an `alloca`, `fnStep` runs
`checkInstEffect`, `Inst.exec`, `checkCasWrite`, `poisonInits`, `nosyncLate` and returns a
continuing function frame. `freeFnStep_inst` (statement `FreeFnStepInst`) says it keeps the fast
path (`KeepsFree`) and returns `StepResOk`.

Proof (`freeFnStep_inst hp hc`; `hp` gives the `fbin` contraction fact, `instRel_of_corrP`):
* `fnStep_inst_free` unfolds `fnStep` at such an instruction to the five-stage chain.
* `checkInstEffect`, `checkCasWrite`, `poisonInits`, `nosyncLate`: `keepsFree_checkInstEffect` and
  `ArgvStrAccessFreeAlloca`'s premise-free tail lemmas.
* `Inst.exec`: `fixes_exec_of_instRel`, a `Fixes afProj` walk over `InstRel`'s cases. Every operand is
  plain (`opdPlain_of_opdRel`, so `fixes_opdEval`), every primitive is an `afk_*` leaf (section
  `AFKeep`), and an `fbin` has no contractions at F6 (`instRel_of_corrP`'s second conjunct, from
  `FopSimF6.fop_facts6`); `InstRel` itself comes from `CorrP`'s code relation (`codeRel_get_memI`).

Rule 6 (section `Rule6`): instance `fnStep_store_dangle_stack` (dangle_stack.ll's `@f` store at
pc 1, via `inF6`/`corrP`); mutation `not_keepsFree_exec_inrange`, a `freeze` of a constant
`getelementptr inrange` operand (not plain), which sets `tagged` (`freeze_inrange_off`, by kernel
evaluation).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops (KeepsFree afProj)

/-- **The generic arm's statement**: at an instruction of `m` that is neither a `call` nor an
`alloca`, `fnStep` keeps the fast path and returns `StepResOk`. `freeFnStep_inst hp hc` proves it
for an F6 module in `CorrP`; the assembly may take it as a
hypothesis. -/
def FreeFnStepInst (m : Module) : Prop :=
  ∀ {fr : FnFrame} {fn : Func} {b : Block} {i : Inst},
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i →
    (∀ c, i ≠ .call c) → (∀ t cw count al sd, i ≠ .alloca t cw count al sd) →
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes))

/-! ## `Fixes afProj` of the value functions

A copy of `Equiv/Ops/AddrsKeep.lean`'s walk (itself LLVM2Lean's `IR/Spec/Run.lean` section `Keeps`)
with the kept projection `StG.addrs` replaced by `afProj` (`tagged` and the activations): every
primitive `Inst.exec` reaches, outside the operands, writes neither. The operand evaluations
(`Opd.eval`, `Const.eval`) are left out: a constant `getelementptr ... inrange` sets `tagged`. Each
arm below uses `fixes_opdEval` at its plain operands instead (`opdPlain_of_opdRel`). So is
`fbinCVal` with contractions (it evaluates the contraction's operands): at F6 an `fbin` has none
(`fbin_cs_nil`). -/

section AFKeep

open Std.WP Lean.Order

variable {w : Who} {α β γ : Type}

/-! ### State, memory and outcomes -/

theorem afk_liftExcept (e : Except Outcome α) : Fixes afProj (liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> keeps
theorem afk_ub (why : String) : Fixes afProj (ub why : M α) := Fixes.throw' _
theorem afk_unsupported (w : String) : Fixes afProj (unsupported w : M α) := Fixes.throw' _
theorem afk_throwIllFormed (w : String) : Fixes afProj (throwIllFormed w : M α) :=
  Fixes.throw' _
theorem afk_getMem : Fixes afProj getMem := by unfold getMem; keeps
theorem afk_getAddrs : Fixes afProj getAddrs := by unfold getAddrs; keeps
theorem afk_setMem (mm : Mem) : Fixes afProj (setMem mm) := by unfold setMem; keeps

attribute [semwalk] afk_liftExcept afk_ub afk_unsupported afk_throwIllFormed afk_getMem
attribute [semwalk] afk_getAddrs afk_setMem

/-- A memory operation changes the memory only (`setMem`). -/
theorem afk_memRead (f : Mem → Except Outcome α) : Fixes afProj (memRead f) := by
  unfold memRead; keeps
theorem afk_memWrite (f : Mem → Except Outcome Mem) : Fixes afProj (memWrite f) := by
  unfold memWrite; keeps
theorem afk_liftMem (f : Mem → Except Outcome (α × Mem)) : Fixes afProj (liftMem f) := by
  unfold liftMem; keeps
/-- An operation on the thread's stack changes the memory only (`stackWrite`). -/
theorem afk_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes afProj (stackWrite f : M Unit) := by
  unfold stackWrite; keeps

attribute [semwalk] afk_memRead afk_memWrite afk_liftMem afk_stackWrite

/-- A content request at `Mem` (`IR/Sem/HeapClass.lean`) is a memory operation (`memAccess`). -/
theorem afk_access {β : Type} (r : CReq β) : Fixes afProj (LHeap.access (H := Mem) w r) := by
  cases r <;> simp only [access_mem, memAccess] <;> first
    | exact afk_memRead _ | exact afk_memWrite _ | exact afk_liftMem _ | exact Fixes.pure' _
    | (split <;> exact afk_memWrite _)

attribute [semwalk] afk_access

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem afk_asInt (w : Nat) (v : Val) : Fixes afProj (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
attribute [semwalk] afk_asInt
theorem afk_asIntLanes (w : Nat) (v : Val) :
    Fixes afProj (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keeps
theorem afk_asPtr (v : Val) : Fixes afProj (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
theorem afk_asVec (v : Val) : Fixes afProj (v.asVec : M (List Val)) := by
  unfold Val.asVec; keeps
theorem afk_asAgg (v : Val) : Fixes afProj (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keeps
theorem afk_asBytes (v : Val) : Fixes afProj (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keeps
theorem afk_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes afProj (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keeps

attribute [semwalk] afk_asIntLanes afk_asPtr afk_asVec afk_asAgg afk_asBytes
  afk_getDefined

theorem afk_asCond (w : Nat) (why : String) (v : Val) :
    Fixes afProj (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keeps
theorem afk_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes afProj (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keeps
theorem afk_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes afProj (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keeps

attribute [semwalk] afk_asCond afk_ibinRun afk_runLanes

theorem afk_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes afProj (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keeps
theorem afk_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes afProj (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keeps
theorem afk_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes afProj (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keeps
theorem afk_select1 (t : Ty) (c a b : Val) : Fixes afProj (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keeps
attribute [semwalk] afk_select1
theorem afk_select (t : Ty) (c a b : Val) : Fixes afProj (Val.select t c a b : M Val) := by
  unfold Val.select; keeps
theorem afk_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes afProj (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keeps
theorem afk_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes afProj (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keeps
theorem afk_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes afProj (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keeps
theorem afk_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes afProj (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keeps
  | v, i :: is => by unfold Val.extractValue; keeps; exact afk_extractValue _ is
theorem afk_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes afProj (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keeps
  | v, e, i :: is => by unfold Val.insertValue; keeps; exact afk_insertValue _ e is

attribute [semwalk] afk_binOp afk_icmp afk_cast afk_select afk_extractElement
attribute [semwalk] afk_insertElement afk_shuffle afk_extractValue afk_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem afk_bitLanes (w : Nat) (v : Val) : Fixes afProj (v.bitLanes w) := by
  unfold Val.bitLanes; keeps
attribute [semwalk] afk_bitLanes
theorem afk_byteResolveR (b : Byte) : Fixes afProj (b.resolveR) := by
  unfold Byte.resolveR; keeps
attribute [semwalk] afk_byteResolveR
theorem afk_bytesResolveR (bs : List Byte) : Fixes afProj (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keeps
attribute [semwalk] afk_bytesResolveR
theorem afk_bytesCastR (t : Ty) (bs : List Byte) : Fixes afProj (Bytes.castR t bs) := by
  unfold Bytes.castR; keeps
attribute [semwalk] afk_bytesCastR
theorem afk_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes afProj (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keeps
attribute [semwalk] afk_bitcastLanesVal
theorem afk_bitcastVal (src dst : Ty) (v : Val) : Fixes afProj (bitcastVal src dst v) := by
  unfold bitcastVal; keeps
attribute [semwalk] afk_bitcastVal
theorem afk_fixedR (p : PPtr) : Fixes afProj (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [semwalk] afk_fixedR
theorem afk_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes afProj (checkR p n a acc) := by
  unfold checkR; keeps
attribute [semwalk] afk_checkR
theorem afk_exposeR (q : Ptr) : Fixes afProj (exposeR q : M Unit) := by
  rw [exposeR_mem]; keeps
attribute [semwalk] afk_exposeR
theorem afk_addrR (p : PPtr) : Fixes afProj (p.addrR) := by
  unfold PPtr.addrR; keeps
attribute [semwalk] afk_addrR
theorem afk_castR (d : AddrSpace) (p : PPtr) : Fixes afProj (p.castR d) := by
  unfold PPtr.castR; keeps
attribute [semwalk] afk_castR
theorem afk_toIntR (b : Nat) (p : PPtr) : Fixes afProj (p.toIntR b) := by
  unfold PPtr.toIntR; keeps
attribute [semwalk] afk_toIntR
theorem afk_stampR (p : PPtr) : Fixes afProj (p.stampR) := by
  unfold PPtr.stampR; keeps
attribute [semwalk] afk_stampR
theorem afk_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes afProj (castVal op fl src dst v) := by
  unfold castVal; keeps
theorem afk_asIdx (v : Val) : Fixes afProj v.asIdx := by unfold Val.asIdx; keeps
theorem afk_addrOf (w : String) (p : Option Ptr) : Fixes afProj (addrOf w p) := by
  unfold addrOf; keeps

attribute [semwalk] afk_castVal afk_asIdx afk_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem afk_gepWalk (t : Ty) (is : List Int) : Fixes afProj (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keeps <;> exact ih _
attribute [semwalk] afk_gepWalk
theorem afk_gepTerms (t : Ty) (is : List Int) : Fixes afProj (gepTerms t is) := by
  unfold gepTerms; keeps
theorem afk_blockSize (b : BlockId) : Fixes afProj (blockSize? b) := by
  unfold blockSize?; keeps
theorem afk_blockAddr (b : BlockId) : Fixes afProj (blockAddr? b) := by
  unfold blockAddr?; keeps
attribute [semwalk] afk_gepTerms afk_blockSize afk_blockAddr
theorem afk_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes afProj (gep fl t base idxs as) := by
  unfold gep; keeps
attribute [semwalk] afk_gep

theorem afk_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes afProj (provRes ρ sl v) := by
  unfold provRes; keeps
attribute [semwalk] afk_provRes

theorem afk_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes afProj (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [semwalk] afk_resolveR
theorem afk_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes afProj (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
attribute [semwalk] afk_resolveP

/-! ### Instructions -/

theorem afk_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes afProj (ptrIcmp p s a b) := by
  unfold ptrIcmp; keeps
attribute [semwalk] afk_ptrIcmp
theorem afk_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes afProj (icmpVal p s t a b) := by
  unfold icmpVal; keeps
/-- One internal choice per leaf: recursion on the count. -/
theorem afk_chooseInts : ∀ n, Fixes afProj (chooseInts n)
  | 0 => by rw [chooseInts]; keeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (afk_chooseInts n) fun _ => Fixes.pure' _
attribute [semwalk] afk_chooseInts
theorem afk_freezeVal (v : Val) : Fixes afProj (freezeVal v) := by
  unfold freezeVal; keeps
theorem afk_applyLeaf (md : ValMd) (v : Val) : Fixes afProj (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [semwalk] afk_applyLeaf
theorem afk_mdApply (md : ValMd) (v : Val) : Fixes afProj (md.apply v) := by
  unfold ValMd.apply; keeps

attribute [semwalk] afk_icmpVal afk_freezeVal afk_mdApply
theorem afk_mdApplyPoison (md : ValMd) (v : Val) : Fixes afProj (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
attribute [semwalk] afk_mdApplyPoison

/-! ### Floating point (`Sem/Float.lean`) -/

theorem afk_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes afProj (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
attribute [semwalk] afk_decode
theorem afk_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    Fixes afProj (pick fp cs) := by
  unfold pick; keeps
attribute [semwalk] afk_pick
theorem afk_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes afProj (fbinVal fp op fl f a b) := by unfold fbinVal; keeps
theorem afk_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes afProj (fnegVal fp fl f a) := by unfold fnegVal; keeps
theorem afk_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes afProj (fcmpVal p fl f a b) := by unfold fcmpVal; keeps
theorem afk_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes afProj (fcastVal fp op fl nn src dst v) := by unfold fcastVal; keeps
theorem afk_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes afProj (fmaVal fp t a b c) := by
  unfold fmaVal; keeps
theorem afk_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes afProj (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; keeps
attribute [semwalk] afk_fbinVal afk_fnegVal afk_fcmpVal afk_fcastVal afk_fmaVal
attribute [semwalk] afk_fmuladdVal

theorem afk_bitextractVal (t : Ty) (src off : Val) :
    Fixes afProj (bitextractVal t src off) := by
  unfold bitextractVal; keeps
theorem afk_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes afProj (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; keeps
attribute [semwalk] afk_bitextractVal afk_bitinsertVal

theorem afk_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat)
    (acc : Mem.Access) : Fixes afProj (volatilePre okTy what p n a acc) := by
  unfold volatilePre; keeps
attribute [semwalk] afk_volatilePre

/-- `cmpxchg`'s capture check (llvm2lean, `cmpxchgCapture`, `IR/Sem/Inst.lean:331`):
two `fixedR`
reads, a state read and `unsupported` (`capBreach`). -/
theorem afk_cmpxchgCapture (t : Ty) (cmp res : Val) :
    Fixes afProj (cmpxchgCapture t cmp res) := by
  unfold cmpxchgCapture; keeps
attribute [semwalk] afk_cmpxchgCapture

end AFKeep

/-! ## The generic arm -/

section Arm

variable {w : Who}

open Equiv.Corr (OpdRel InstRel CodeRel ExpInstRel GepIdxsRel)

/-- `fnStep` at an instruction that is neither a `call` nor an `alloca`. -/
theorem fnStep_inst_free {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hcall : ∀ c, i ≠ .call c)
    (hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd) :
    (letI : Who := Who.main; (IR.fnStep (H := Mem) {} m fr : M StepRes)) =
      (letI : Who := Who.main; (do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        return .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : M StepRes)) := by
  cases i with
  | call c => exact absurd rfl (hcall c)
  | alloca t cw count al sd => exact absurd rfl (hal t cw count al sd)
  | _ => simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]

/-- **`checkInstEffect` keeps the fast path**: every memory arm returns at once on it
(`accessFree`), `syncCheck` is `pure ()`, and the other arms are `pure`. -/
theorem keepsFree_checkInstEffect (ρ : Env) (i : Inst) :
    KeepsFree (checkInstEffect ρ i : M (List Nat × Option InitPz)) := by
  unfold checkInstEffect
  split <;> (try simp only [syncCheck, pure_bind]) <;> first
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | (refine FixesFrom.get_bind fun s hs => ?_
       simp only [hs, ↓reduceIte]
       exact FixesFrom.of_fixes (Fixes.pure' _))

theorem afk_fbinCVal_nil (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (ρ : Env)
    (a b : Val) : Fixes afProj (fbinCVal fp op fl f [] ρ a b : M Val) :=
  afk_fbinVal fp op fl f a b
attribute [semwalk] afk_fbinCVal_nil

/-- A list computation keeps `f` when each step on a member does. -/
theorem fixes_mapM_mem {δ ε' : Type} {β : Type} {f : St → β} {g : δ → M ε'} :
    ∀ {xs : List δ}, (∀ x ∈ xs, Fixes f (g x)) → Fixes f (xs.mapM g)
  | [], _ => by rw [List.mapM_nil]; exact Fixes.pure' _
  | x :: xs, h => by
    rw [List.mapM_cons]
    exact Fixes.bind (h x List.mem_cons_self) fun _ =>
      Fixes.bind (fixes_mapM_mem fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ =>
        Fixes.pure' _

theorem gepIdxsRel_plain {m : Module} {sc} : ∀ {es} {os : List (Nat × Opd)},
    GepIdxsRel m sc es os → ∀ x ∈ os, OpdPlain x.2
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons h hs => fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact opdPlain_of_opdRel h
    · exact gepIdxsRel_plain hs x hx

/-- The walk of `Inst.exec` at plain operands: `keeps` with the operand leaf. -/
macro "afk_walk" : tactic => `(tactic| repeat' (first
  | semwalk_step
  | assumption
  | split
  | (dsimp only)
  | (apply fixes_opdEval; apply opdPlain_of_opdRel; assumption)
  | rfl))

/-- **`Inst.exec` keeps `afProj`** at an instruction of related code that is neither a `call` nor
an `alloca`, whose `fbin`s have no contraction: its operands are plain. -/
theorem fixes_exec_of_instRel {m : Module} {sc id ins md} {i : Inst}
    (hI : InstRel m sc id ins md i) (hcall : ∀ c, i ≠ .call c)
    (hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd)
    (hcs : ∀ op fl f a b cs, i = .fbin op fl f a b cs → cs = [])
    (ρ : Env) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Fixes afProj (i.exec ρ ur fp sl tgt : M Val) := by
  cases hI with
  | call => exact absurd rfl (hcall _)
  | alloca => exact absurd rfl (hal _ _ _ _ _)
  | load => simp only [Inst.exec]; afk_walk
  | store => simp only [Inst.exec]; afk_walk
  | op hE =>
    cases hE with
    | fbin _ _ _ _ ha hb =>
      rw [hcs _ _ _ _ _ _ rfl]; simp only [Inst.exec]; afk_walk
    | gep _ hb hidx =>
      simp only [Inst.exec]
      refine Fixes.bind (fixes_opdEval ρ (opdPlain_of_opdRel hb)) fun _ =>
        Fixes.bind (afk_asPtr _) fun _ => Fixes.bind (fixes_mapM_mem fun x hx => ?_) fun _ =>
          Fixes.bind (afk_gep _ _ _ _ _) fun _ => Fixes.pure' _
      obtain ⟨w, o⟩ := x
      exact Fixes.bind (fixes_opdEval ρ (gepIdxsRel_plain hidx _ hx)) fun _ =>
        Fixes.bind (afk_asInt _ _) fun _ => Fixes.pure' _
    | _ => simp only [Inst.exec]; afk_walk

/-- `codeRel_get` with the Vellvm statement's membership. Named `…I` and private: `ArgvStrStepTriv`
exports a public `codeRel_get_mem` of another shape, and Lean rejects a private
declaration whose name an import already declares publicly, and a module may import both. -/
private theorem codeRel_get_memI {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i →
      ∃ sc' id ins md, ((id, ins), md) ∈ code ∧ InstRel m sc' id ins md i
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hI _ _, 0, _, h => by
    simp at h; subst h; exact ⟨_, _, _, _, List.mem_cons_self, hI⟩
  | _, _, _, .cons _ _ hs, pc + 1, _, h => by
    obtain ⟨sc', id, ins, md, hm, hI⟩ := codeRel_get_memI hs (pc := pc) (by simpa using h)
    exact ⟨sc', id, ins, md, List.mem_cons_of_mem _ hm, hI⟩

/-- **The instruction at a frame of an F6 module in `CorrP`**: related (`InstRel`), and an `fbin`
has no contraction (F6's `fbin` has no fast-math flag, `fop_facts6`, so no `contract`). -/
theorem instRel_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) :
    (∃ sc id ins md, InstRel m sc id ins md i) ∧
      ∀ op fl f a b cs, i = .fbin op fl f a b cs → cs = [] := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hfn)
  obtain ⟨bid, vb, -, hf, sc0, -, -, -, hC, -⟩ := hR.blocks _ b hb
  obtain ⟨sc', id, ins, md, hm, hI⟩ := codeRel_get_memI hC hi
  refine ⟨⟨_, _, _, _, hI⟩, ?_⟩
  rintro op fl f a b' cs rfl
  cases hI with
  | op hE =>
    cases hE with
    | fbin _ _ _ hcs _ _ =>
      have hF := Equiv.Whole.FopSimF6.fop_facts6 hp (List.mem_of_getElem? hd)
        (List.mem_of_find?_eq_some hf) hm rfl
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.false_or, Bool.and_eq_true,
        List.isEmpty_iff] at hF
      exact hcs (by rw [hF.1.1.1.2]; rfl)

/-- **The generic arm of `FreeArms.fnStep`**: at an instruction of an F6 module in `CorrP` that is
neither a `call` nor an `alloca`, `fnStep` keeps the fast path and returns a function frame. -/
theorem freeFnStep_inst {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : FreeFnStepInst m := by
  intro fr fn b i hfn hb hi hcall hal
  letI : Who := Who.main
  obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := instRel_of_corrP hp hc hfn hb hi
  rw [fnStep_inst_free hfn hb hi hcall hal]
  refine ⟨FixesFrom.bind (keepsFree_checkInstEffect _ _) fun x => ?_,
    Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ =>
      Rets.pure trivial⟩
  obtain ⟨ur, pz⟩ := x
  exact FixesFrom.bind (KeepsFree.of_afProj (fixes_exec_of_instRel hI hcall hal hcs _ _ _ _ _))
    fun v => FixesFrom.bind (keepsFree_checkCasWrite _ _ _) fun _ =>
      FixesFrom.bind (keepsFree_poisonInits _) fun _ =>
        FixesFrom.bind (keepsFree_nosyncLate _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

end Arm

/-! ## Rule 6 -/

section Rule6

open Equiv.Whole.F6Corpus (dangle_stackM inF6_dangle_stack corrP_dangle_stack)

/-- `dangle_stack.ll`'s `@f` (function 0) stores to its `alloca` at instruction 1. -/
theorem dangle_stack_store : ∃ fn b t vo p al vol ao sp,
    dangle_stackM.funcs[0]? = some fn ∧ fn.blocks[0]? = some b ∧
    b.insts[1]? = some (.store t vo p al vol ao sp) :=
  ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

/-- **Instance**: every frame of `dangle_stack.ll`'s `@f` at its `store` keeps the fast path. -/
theorem fnStep_store_dangle_stack (fr : FnFrame) (h0 : fr.fn = 0) (h1 : fr.blk = 0)
    (h2 : fr.pc = 1) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} dangle_stackM fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} dangle_stackM fr : M StepRes)) := by
  obtain ⟨fn, b, t, vo, p, al, vol, ao, sp, hfn, hb, hi⟩ := dangle_stack_store
  exact freeFnStep_inst inF6_dangle_stack corrP_dangle_stack (fr := fr) (by rw [h0]; exact hfn)
    (by rw [h1]; exact hb) (by rw [h2]; exact hi) (fun _ h => by cases h)
    (fun _ _ _ _ _ h => by cases h)

/-- The fast-path flag after `Inst.exec` of a `freeze` of the `inrange` constant
(`inrangeCount`), from `St.init`. -/
def freezeInrangeFree : Option Bool :=
  match (letI : Who := Who.main;
      (Inst.exec #[] (.freeze .ptr inrangeCount) : M Val)).run Orc.zero St.init with
  | .ret _ (_, s) => some s.accessFree
  | _ => none

/-- **Mutation**: the `inrange` operand's evaluation sets `tagged`; the run ends off the fast
path. -/
theorem freeze_inrange_off : freezeInrangeFree = some false := by decide +kernel

/-- So `fixes_exec_of_instRel`'s premise `InstRel` (through it, plain operands,
`opdPlain_of_opdRel`) is load-bearing: off it `Inst.exec` leaves the fast path. -/
theorem not_keepsFree_exec_inrange :
    ¬ (letI : Who := Who.main; KeepsFree (Inst.exec #[] (.freeze .ptr inrangeCount) : M Val)) := by
  intro h
  have e := freeze_inrange_off
  unfold freezeInrangeFree at e
  split at e
  · rename_i l r s hr
    have := h _ _ _ _ _ Equiv.Ops.MemInvInitF4.init_accessFree hr
    simp only at this
    rw [this] at e
    cases e
  · cases e

end Rule6

end Equiv.Whole.ArgvStrEq
