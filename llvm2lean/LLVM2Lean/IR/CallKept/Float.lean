import LLVM2Lean.IR.CallKept.Ops

/-!
# Floating-point steps keep `CallKept`

The steps of `Sem/Float.lean` read their operands, draw internal choices (a NaN result, an `nsz`
sign, `fmuladd`'s fusion) or throw `unsupported`: none touches the memory, so each keeps
`CallKept` (`Keeps`). Leaves of `inst_exec_keeps` and of the intrinsics' cases.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

variable {w : Who}

theorem Keeps.decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Keeps (FVM.decode k dec : M α) :=
  Keeps.of_mem fun _ => KT.of_run fun _ _ h => h ▸ rfl

theorem keeps_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : Keeps (pick fp cs) := by
  unfold pick
  split
  · exact Keeps.decode _ _
  · exact Keeps.pure _

/-- The steps' proof: their structure, the operand reads, the choices, the throws. -/
macro "fp_keeps" : tactic => `(tactic| repeat' (first
  | keeps_struct
  | with_reducible exact keeps_asInt
  | with_reducible exact keeps_pick _ _
  | with_reducible exact Keeps.decode _ _
  | ck_keeps_leaf))

theorem keeps_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Keeps (fbinVal fp op fl f a b) := by
  unfold fbinVal; fp_keeps

theorem keeps_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Keeps (fnegVal fp fl f a) := by
  unfold fnegVal; fp_keeps

theorem keeps_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Keeps (fcmpVal p fl f a b) := by
  unfold fcmpVal; fp_keeps

theorem keeps_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Keeps (fcastVal fp op fl nn src dst v) := by
  unfold fcastVal; fp_keeps

theorem keeps_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) : Keeps (fmaVal fp t a b c) := by
  unfold fmaVal; fp_keeps

theorem keeps_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) : Keeps (fmuladdVal fp t a b c) := by
  unfold fmuladdVal FVM.either; fp_keeps

theorem keeps_fmaOpdRead (nd : NanDefault) (f : FTy) (ρ : Env) (o : FmaOpd) :
    Keeps (o.read nd f ρ) := by
  unfold FmaOpd.read
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_contrHolds (ρ : Env) (c : Contraction) : Keeps (c.holds ρ) := by
  unfold Contraction.holds
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_contrCands (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width))
    (c : Contraction) : Keeps (c.cands nd f ρ own) := by
  unfold Contraction.cands
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_fmaOpdRead _ _ _ _
    | with_reducible exact keeps_contrHolds _ _
    | ck_keeps_leaf)

theorem keeps_pickAlt {w : Nat} (alts : List (List (BitVec w))) : Keeps (pickAlt alts) := by
  unfold pickAlt
  split
  · exact Keeps.decode _ _
  · exact Keeps.pure _

/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem keeps_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Keeps (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact keeps_fbinVal _ _ _ _ _ _
  | cons c cs =>
    unfold fbinCVal FVM.either
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_asInt
      | with_reducible exact keeps_pick _ _
      | with_reducible exact Keeps.decode _ _
      | with_reducible exact keeps_pickAlt _
      | with_reducible exact keeps_contrCands _ _ _ _ _
      | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
