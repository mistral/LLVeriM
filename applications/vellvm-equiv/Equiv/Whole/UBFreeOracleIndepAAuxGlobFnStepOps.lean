import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStep
import Equiv.Whole.UBFreeOracleIndepAMemRun
import Equiv.Whole.UBFreeOracleIndepAStepMemLoad

/-!
# The load and op arms of `GlobFnStepCase`

The arms `GlobFnStepLoadCase` and `GlobFnStepOpCase` of
`UBFreeOracleIndepAAuxGlobFnStep` are proved here. The jump and ret arms are proved in
`UBFreeOracleIndepAAuxGlobFnStepTerm`, and `globMemStep_of_loadOp globFnStepLoadCase
globFnStepOpCase : GlobMemStep` closes `GlobMemStep`.

| arm | proof |
|---|---|
| `globFnStepLoadCase` | the generic arm (`fnStep_inst_eq`) keeps the memory (`Fixes StG.mem`) |
| `globFnStepOpCase` | the same: no F4 instruction but a call, an `alloca` or a store writes memory |

The walks are the memory twins `gkeeps_*` of `Equiv.Ops.AddrsKeep`'s `akeeps_*` (the same
`semwalk` proofs with `StG.addrs` replaced by `StG.mem`), together with `.mem`'s `mkeeps_*` leaves.
They need no premise on the registers. Two of them carry an F4 premise, because the general
statement is false: `gkeeps_castVal` is for `trunc`/`zext`/`sext` only (a `ptrtoint` marks its
block escaped, `exposeR`), and `gkeeps_constEval` is for `constL4` constants only (a constant
expression may contain such a cast).

**Circularity.** No use of `auxReach_stmt`, `invOwn4_stmt` or any register fact at reached states:
every walk is a `Fixes StG.mem` fact without premises, and the F4 facts come from `InSetting`
(`inF4L_of_setting`, `blockL4_of`, `attrs_of`, `varargs_of`).

**Status: proofs**, with no `sorry`; no new statement.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open Equiv.Corr (constL4 constL4L opdL4 instL4 termL4 jumpL4)

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAMem

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GlobOps

section Keeps
variable [Who] {α β γ : Type}

attribute [local semwalk] mkeeps_ub mkeeps_checkEffect mkeeps_checkRead mkeeps_checkWrite
  mkeeps_resolveR mkeeps_poisonInits mkeeps_throwIllFormed mkeeps_unsupported mkeeps_liftExcept
  mkeeps_getMem mkeeps_memRead mkeeps_fixedOf mkeeps_liveOf mkeeps_checkR mkeeps_checkAtomicWrite
  mkeeps_fixedR mkeeps_applyLeaf mkeeps_applyPoison mkeeps_resolveP

theorem gkeeps_getAddrs : Fixes StG.mem (getAddrs : M Addrs) := by unfold getAddrs; keeps
attribute [local semwalk] gkeeps_getAddrs

theorem gkeeps_asInt (w : Nat) (v : Val) : Fixes StG.mem (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; keeps
attribute [local semwalk] gkeeps_asInt
theorem gkeeps_asIntLanes (w : Nat) (v : Val) :
    Fixes StG.mem (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; keeps
theorem gkeeps_asPtr (v : Val) : Fixes StG.mem (v.asPtr : M PPtr) := by unfold Val.asPtr; keeps
theorem gkeeps_asVec (v : Val) : Fixes StG.mem (v.asVec : M (List Val)) := by
  unfold Val.asVec; keeps
theorem gkeeps_asAgg (v : Val) : Fixes StG.mem (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; keeps
theorem gkeeps_asBytes (v : Val) : Fixes StG.mem (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; keeps
theorem gkeeps_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes StG.mem (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; keeps

attribute [local semwalk] gkeeps_asIntLanes gkeeps_asPtr gkeeps_asVec gkeeps_asAgg gkeeps_asBytes
  gkeeps_getDefined

theorem gkeeps_asCond (w : Nat) (why : String) (v : Val) :
    Fixes StG.mem (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; keeps
theorem gkeeps_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes StG.mem (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; keeps
theorem gkeeps_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes StG.mem (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; keeps

attribute [local semwalk] gkeeps_asCond gkeeps_ibinRun gkeeps_runLanes

theorem gkeeps_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes StG.mem (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; keeps
theorem gkeeps_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes StG.mem (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; keeps
theorem gkeeps_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes StG.mem (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; keeps
theorem gkeeps_select1 (t : Ty) (c a b : Val) : Fixes StG.mem (Val.select1 t c a b : M Val) := by
  unfold Val.select1; keeps
attribute [local semwalk] gkeeps_select1
theorem gkeeps_select (t : Ty) (c a b : Val) : Fixes StG.mem (Val.select t c a b : M Val) := by
  unfold Val.select; keeps
theorem gkeeps_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes StG.mem (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; keeps
theorem gkeeps_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes StG.mem (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; keeps
theorem gkeeps_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes StG.mem (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; keeps
theorem gkeeps_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes StG.mem (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; keeps
  | v, i :: is => by unfold Val.extractValue; keeps; exact gkeeps_extractValue _ is
theorem gkeeps_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes StG.mem (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; keeps
  | v, e, i :: is => by unfold Val.insertValue; keeps; exact gkeeps_insertValue _ e is

attribute [local semwalk] gkeeps_binOp gkeeps_icmp gkeeps_cast gkeeps_select gkeeps_extractElement
attribute [local semwalk] gkeeps_insertElement gkeeps_shuffle gkeeps_extractValue gkeeps_insertValue

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem gkeeps_bitLanes (w : Nat) (v : Val) : Fixes StG.mem (v.bitLanes w) := by
  unfold Val.bitLanes; keeps
attribute [local semwalk] gkeeps_bitLanes
theorem gkeeps_byteResolveR (b : Byte) : Fixes StG.mem (b.resolveR) := by
  unfold Byte.resolveR; keeps
attribute [local semwalk] gkeeps_byteResolveR
theorem gkeeps_bytesResolveR (bs : List Byte) : Fixes StG.mem (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; keeps
attribute [local semwalk] gkeeps_bytesResolveR
theorem gkeeps_bytesCastR (t : Ty) (bs : List Byte) : Fixes StG.mem (Bytes.castR t bs) := by
  unfold Bytes.castR; keeps
attribute [local semwalk] gkeeps_bytesCastR
theorem gkeeps_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes StG.mem (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; keeps
attribute [local semwalk] gkeeps_bitcastLanesVal
theorem gkeeps_bitcastVal (src dst : Ty) (v : Val) : Fixes StG.mem (bitcastVal src dst v) := by
  unfold bitcastVal; keeps
attribute [local semwalk] gkeeps_bitcastVal
theorem gkeeps_fixedR (p : PPtr) : Fixes StG.mem (p.fixedR) := by
  unfold PPtr.fixedR; keeps
attribute [local semwalk] gkeeps_fixedR
theorem gkeeps_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes StG.mem (checkR p n a acc) := by
  unfold checkR; keeps
attribute [local semwalk] gkeeps_checkR
theorem gkeeps_addrR (p : PPtr) : Fixes StG.mem (p.addrR) := by
  unfold PPtr.addrR; keeps
attribute [local semwalk] gkeeps_addrR
theorem gkeeps_castR (d : AddrSpace) (p : PPtr) : Fixes StG.mem (p.castR d) := by
  unfold PPtr.castR; keeps
attribute [local semwalk] gkeeps_castR
theorem gkeeps_toIntR (b : Nat) (p : PPtr) : Fixes StG.mem (p.toIntR b) := by
  unfold PPtr.toIntR; keeps
attribute [local semwalk] gkeeps_toIntR
theorem gkeeps_stampR (p : PPtr) : Fixes StG.mem (p.stampR) := by
  unfold PPtr.stampR; keeps
attribute [local semwalk] gkeeps_stampR
/-- F4's casts are `trunc`/`zext`/`sext` (`instL4`): no `ptrtoint`, whose `exposeR` marks the block
escaped and so changes the memory. -/
theorem gkeeps_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val)
    (hop : op = .trunc ∨ op = .zext ∨ op = .sext) :
    Fixes StG.mem (castVal op fl src dst v) := by
  rcases hop with rfl | rfl | rfl <;> (unfold castVal; keeps)
theorem gkeeps_asIdx (v : Val) : Fixes StG.mem v.asIdx := by unfold Val.asIdx; keeps
theorem gkeeps_addrOf (w : String) (p : Option Ptr) : Fixes StG.mem (addrOf w p) := by
  unfold addrOf; keeps

attribute [local semwalk] gkeeps_asIdx gkeeps_addrOf

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem gkeeps_gepWalk (t : Ty) (is : List Int) : Fixes StG.mem (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> keeps <;> exact ih _
attribute [local semwalk] gkeeps_gepWalk
theorem gkeeps_gepTerms (t : Ty) (is : List Int) : Fixes StG.mem (gepTerms t is) := by
  unfold gepTerms; keeps
theorem gkeeps_blockSize (b : BlockId) : Fixes StG.mem (blockSize? b) := by
  unfold blockSize?; keeps
theorem gkeeps_blockAddr (b : BlockId) : Fixes StG.mem (blockAddr? b) := by
  unfold blockAddr?; keeps
attribute [local semwalk] gkeeps_gepTerms gkeeps_blockSize gkeeps_blockAddr
theorem gkeeps_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes StG.mem (gep fl t base idxs as) := by
  unfold gep; keeps
attribute [local semwalk] gkeeps_gep

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

theorem gkeeps_provRes (ρ : Env) (sl : I2PSlice) (v : Val) :
    Fixes StG.mem (provRes ρ sl v) := by
  unfold provRes; keeps
attribute [local semwalk] gkeeps_provRes

/-! F4's constants (`constL4`) have no constant expression (`bin`, `cast`, `gep`): their
evaluation does not touch the memory. -/

mutual
theorem gkeeps_constEval : ∀ c : Const, constL4 c = true → Fixes StG.mem c.eval
  | .int .., _ | .poison _, _ | .undef _, _ | .null _, _ | .zero _, _ => by rw [Const.eval]; keeps
  | .global _ _, _ => by rw [Const.eval]; keeps
  | .vec _ cs, h => by
    simp only [constL4, Bool.and_eq_true] at h
    rw [Const.eval]; keeps; exact gkeeps_constEvalList cs h.2
  | .arr _ cs, h => by
    simp only [constL4, Bool.and_eq_true] at h
    rw [Const.eval]; keeps; exact gkeeps_constEvalList cs h.2
  | .struct false cs, h => by
    simp only [constL4] at h
    rw [Const.eval]; keeps; exact gkeeps_constEvalList cs h
  | .struct true _, h | .func _, h | .extern _, h | .blockaddr .., h | .bin .., h | .cast .., h
  | .gep .., h => by simp [constL4] at h
theorem gkeeps_constEvalList : ∀ cs : List Const, constL4L cs = true →
    Fixes StG.mem (Const.evalList cs)
  | [], _ => by rw [Const.evalList]; keeps
  | c :: cs, h => by
    simp only [constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact Fixes.bind (gkeeps_constEval c h.1) fun _ =>
      Fixes.bind (gkeeps_constEvalList cs h.2) fun _ => Fixes.pure' _
end

theorem gkeeps_opdEval (ρ : Env) (a : Opd) (h : opdL4 a = true) : Fixes StG.mem (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keeps
  | const c => exact gkeeps_constEval c h


theorem gkeeps_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes StG.mem (p.resolveR n al c) := by
  unfold PPtr.resolveR; keeps
attribute [local semwalk] gkeeps_resolveR
theorem gkeeps_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes StG.mem (p.resolveP n c) := by
  unfold PPtr.resolveP; keeps
attribute [local semwalk] gkeeps_resolveP

/-! ### Instructions -/

theorem gkeeps_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes StG.mem (ptrIcmp p s a b) := by
  unfold ptrIcmp; keeps
attribute [local semwalk] gkeeps_ptrIcmp
theorem gkeeps_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes StG.mem (icmpVal p s t a b) := by
  unfold icmpVal; keeps
/-- One internal choice per leaf: recursion on the count. -/
theorem gkeeps_chooseInts : ∀ n, Fixes StG.mem (chooseInts n)
  | 0 => by rw [chooseInts]; keeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (gkeeps_chooseInts n) fun _ => Fixes.pure' _
attribute [local semwalk] gkeeps_chooseInts
theorem gkeeps_freezeVal (v : Val) : Fixes StG.mem (freezeVal v) := by
  unfold freezeVal; keeps
theorem gkeeps_applyLeaf (md : ValMd) (v : Val) : Fixes StG.mem (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; keeps
attribute [local semwalk] gkeeps_applyLeaf
theorem gkeeps_mdApply (md : ValMd) (v : Val) : Fixes StG.mem (md.apply v) := by
  unfold ValMd.apply; keeps

attribute [local semwalk] gkeeps_icmpVal gkeeps_freezeVal gkeeps_mdApply gkeeps_opdEval gkeeps_castVal
theorem gkeeps_mdApplyPoison (md : ValMd) (v : Val) : Fixes StG.mem (md.applyPoison v) := by
  unfold ValMd.applyPoison; keeps
attribute [local semwalk] gkeeps_mdApplyPoison

/-! ### The generic arm of `fnStep` -/

omit [Who] in
/-- `mapM` over a list keeps the memory when each element's run does. -/
theorem gkeeps_mapM_mem {δ β : Type} {g : δ → M β} :
    ∀ {xs : List δ}, (∀ x ∈ xs, Fixes StG.mem (g x)) → Fixes StG.mem (xs.mapM g)
  | [], _ => by simp only [List.mapM_nil]; exact Fixes.pure' _
  | x :: xs, h => by
    simp only [List.mapM_cons]
    exact Fixes.bind (h x (List.mem_cons_self ..)) fun _ =>
      Fixes.bind (gkeeps_mapM_mem fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ =>
        Fixes.pure' _

/-- **The generic arm keeps the memory** at an F4 instruction (`instL4`) other than a store: a call
or an `alloca` is excluded, a load reads (`memRead`), and the other instructions compute on
operands that F4 restricts to locals and memory-free constants. -/
theorem gkeeps_instStep (m : Module) (ρ : Env) (fp : FpCfg) (sl : I2PSlice) (tgt : Target)
    (k : Val → StepRes)
    {ha : Bool} (i : Inst) (hL : instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hA : ∀ t cw n al sd, i ≠ .alloca t cw n al sd)
    (hS : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp) :
    Fixes StG.mem (do
      let (ur, pz) ← checkInstEffect ρ i
      let v ← i.exec ρ ur fp sl tgt
      checkCasWrite ρ i v
      poisonInits pz
      nosyncLate m i
      return k v : M StepRes) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca t cw n al sd => exact absurd rfl (hA t cw n al sd)
  | store t v p al vol atm sp => exact absurd rfl (hS t v p al vol atm sp)
  | gep fl t base idxs as =>
    simp only [instL4, Bool.and_eq_true, List.all_eq_true] at hL
    simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
    refine Fixes.bind (gkeeps_opdEval _ _ hL.1.1.2) fun _ => ?_
    refine Fixes.bind (gkeeps_asPtr _) fun _ => ?_
    refine Fixes.bind (gkeeps_mapM_mem fun x hx => ?_) fun _ => by keeps
    exact Fixes.bind (gkeeps_opdEval _ _ (hL.1.2 x hx)) fun _ =>
      Fixes.bind (gkeeps_asInt _ _) fun _ => Fixes.pure' _
  | _ =>
    simp only [instL4, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.false_eq_true, false_and] at hL
    all_goals
      simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec,
          pure_bind, bind_assoc, access_mem, memAccess]
      try (obtain ⟨⟨⟨⟨⟨_, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hL)
      semwalk (disch := first | rfl | simp_all)

/-! ### Terminators -/

/-- An operand of `opdL` (a `condBr`/`switch` condition: a local or an integer constant). -/
theorem gkeeps_opdEvalL (ρ : Env) (a : Opd) (h : Equiv.Corr.opdL a = true) :
    Fixes StG.mem (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; keeps
  | const c =>
    cases c <;> simp only [Equiv.Corr.opdL] at h
    all_goals (try split at h) <;> (try simp at h)
    all_goals (simp only [Opd.eval, Const.eval]; keeps)

end Keeps

end GlobOps

open GlobOps

/-! ### The arms -/

open UBFreeOracleIndepAFnStep in
/-- The frame's function and block, as `fnStep` fetches them, and the rest of its run. -/
theorem fnStep_fetch {m : Module} {fr : FnFrame} {o : Orc} {s s' : St} {l : List Event}
    {y : StepRes}
    (hrun : (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s')) :
    ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b := by
  letI : Who := Who.main
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := func?_run h1
  obtain ⟨_, b, s2, _, h2, -⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, -⟩ := block?_run h2
  exact ⟨fn, b, hfe, hb⟩

open UBFreeOracleIndepAFnStep in
/-- **The generic arm**: an F4 instruction that is not a call, an `alloca` or a store keeps the
memory. -/
theorem memGlobKeep_inst {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hset : InSetting m f args o) {fr : FnFrame} {s s' : St} {l : List Event} {y : StepRes}
    {fn : Func} {b : Block} {i : Inst} (hf : m.funcs[fr.fn]? = some fn)
    (hb : fn.blocks[fr.blk]? = some b) (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (ha : ∀ t cw n al sd, i ≠ .alloca t cw n al sd)
    (hs : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp)
    (hrun : (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s')) :
    MemGlobKeep s.mem s'.mem := by
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  have hins := (blockL4_of hm (Array.mem_of_getElem? hf) (Array.mem_of_getElem? hb)).1
  have hL : instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
    List.all_eq_true.mp hins i (List.mem_of_getElem? hi)
  rw [UBFreeOracleIndepAStepMem.fnStep_inst_eq hf hb hi hc ha] at hrun
  rw [Fixes.run (GlobOps.gkeeps_instStep m fr.env _ _ _
    (fun v => .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) i hL hc ha hs) hrun]
  exact memGlobKeep_refl _

/-- **Arm: a load.** -/
theorem globFnStepLoadCase : GlobFnStepLoadCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  obtain ⟨fn, b, hf, hb⟩ := fnStep_fetch hrun
  obtain ⟨t, p, al, vol, md, atm, sp, hi⟩ := hP fn b hf hb
  exact memGlobKeep_inst hset hf hb hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h) hrun

/-- **Arm: any other instruction.** -/
theorem globFnStepOpCase : GlobFnStepOpCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  obtain ⟨fn, b, hf, hb⟩ := fnStep_fetch hrun
  obtain ⟨i, hi, hc, ha, -, hs⟩ := hP fn b hf hb
  exact memGlobKeep_inst hset hf hb hi hc ha hs hrun

end Equiv.Whole.UBFreeOracleIndepAAux
