import Equiv.Whole.StartLinkOptnoneResume

/-! # startlink (c4): the value leaves of `fnStep` commute with `withOpt b`

Per-definition `@[semwalk]` leaves for `FnStepArm`, as `OptC b` (`CommU (withOpt b)`, every
oracle, every state), each `unfold X; owalk`, mirroring LLVM2Lean's `Reloc` list
(`IR/Refine/Reloc/Ops.lean`) in its order: the value layer (`Val.icmp`, `select`, `asCond`, the
aggregate and vector operations), the floating-point values (`pick`, `pickAlt`, `Contraction.*`,
`fbinCVal`), `Inst.lean`'s helpers (`icmpVal`, `chooseInts`/`freezeVal`, `ValMd.apply`, the bit
fields, `volatilePre`, `cmpxchgCapture`), `allocaStep`, and the terminators' `leave` and
`Eh.checkResume`. None needs a premise: none resolves a pointer (`PPtr.resolveR`, the only reader of
`allOptnone`). With them, `unfold Inst.exec; owalk` leaves only the `resolveR` goals of the memory
instructions, which are `StartLinkOptnoneArms`' (`optC_resolveR`, at a stamp-free pointer).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

variable {b : Bool}

@[semwalk] theorem optC_icmp (p sg w' a c) :
    OptC b (Val.icmp (m := M) p sg w' a c) := by
  unfold Val.icmp; owalk
@[semwalk] theorem optC_select1 (t c x y) :
    OptC b (Val.select1 (m := M) t c x y) := by
  unfold Val.select1; owalk
@[semwalk] theorem optC_select (t c x y) :
    OptC b (Val.select (m := M) t c x y) := by
  unfold Val.select; owalk
@[semwalk] theorem optC_asCond (w' why c) :
    OptC b (Val.asCond (m := M) w' why c) := by
  unfold Val.asCond; owalk
@[semwalk] theorem optC_asAgg (x) :
    OptC b (Val.asAgg (m := M) x) := by
  unfold Val.asAgg; owalk
@[semwalk] theorem optC_extractElement (vt w' v idx) :
    OptC b (Val.extractElement (m := M) vt w' v idx) := by
  unfold Val.extractElement; owalk
@[semwalk] theorem optC_insertElement (vt w' v e idx) :
    OptC b (Val.insertElement (m := M) vt w' v e idx) := by
  unfold Val.insertElement; owalk
@[semwalk] theorem optC_shuffle (t v₁ v₂ mask) :
    OptC b (Val.shuffle (m := M) t v₁ v₂ mask) := by
  unfold Val.shuffle; owalk
@[semwalk] theorem optC_extractValue (a0 a1) : OptC b (Val.extractValue (m := M) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => (unfold Val.extractValue; owalk)
  | cons i is ih => (unfold Val.extractValue; owalk)
@[semwalk] theorem optC_insertValue (a0 a1 a2) :
    OptC b (Val.insertValue (m := M) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => (unfold Val.insertValue; owalk)
  | cons i is ih => (unfold Val.insertValue; owalk)
@[semwalk] theorem optC_pick [Who] {n : Nat} (fp cs) :
    OptC b (pick (H := Mem) (w := n) fp cs) := by
  unfold pick; owalk
@[semwalk] theorem optC_fbinVal [Who] (fp op fl f x y) :
    OptC b (fbinVal (H := Mem) fp op fl f x y) := by
  unfold fbinVal; owalk
@[semwalk] theorem optC_fnegVal [Who] (fp fl f x) :
    OptC b (fnegVal (H := Mem) fp fl f x) := by
  unfold fnegVal; owalk
@[semwalk] theorem optC_fcmpVal [Who] (p fl f x y) :
    OptC b (fcmpVal (H := Mem) p fl f x y) := by
  unfold fcmpVal; owalk
@[semwalk] theorem optC_fcastVal [Who] (fp op fl nneg src dst v) :
    OptC b (fcastVal (H := Mem) fp op fl nneg src dst v) := by
  unfold fcastVal; owalk
@[semwalk] theorem optC_fmaVal [Who] (fp t x y z) :
    OptC b (fmaVal (H := Mem) fp t x y z) := by
  unfold fmaVal; owalk
@[semwalk] theorem optC_fmuladdVal [Who] (fp t x y z) :
    OptC b (fmuladdVal (H := Mem) fp t x y z) := by
  unfold fmuladdVal; owalk
@[semwalk] theorem optC_fmaOpdRead [Who] (nd f ρ o) :
    OptC b (FmaOpd.read (H := Mem) nd f ρ o) := by
  unfold FmaOpd.read; owalk
@[semwalk] theorem optC_contractionHolds [Who] (ρ c) :
    OptC b (Contraction.holds (H := Mem) ρ c) := by
  unfold Contraction.holds; owalk
@[semwalk] theorem optC_contractionCands [Who] (nd f ρ own c) :
    OptC b (Contraction.cands (H := Mem) nd f ρ own c) := by
  unfold Contraction.cands; owalk
@[semwalk] theorem optC_pickAlt [Who] {n : Nat} (alts) :
    OptC b (pickAlt (H := Mem) (w := n) alts) := by
  unfold pickAlt; owalk
@[semwalk] theorem optC_fbinCVal [Who] (fp op fl f cs ρ x y) :
    OptC b (fbinCVal (H := Mem) fp op fl f cs ρ x y) := by
  unfold fbinCVal; owalk
@[semwalk] theorem optC_ptrIcmp [Who] (p samesign x y) :
    OptC b (ptrIcmp (H := Mem) p samesign x y) := by
  unfold ptrIcmp; owalk
@[semwalk] theorem optC_cmpxchgCapture [Who] (t c r) :
    OptC b (cmpxchgCapture (H := Mem) t c r) := by
  unfold cmpxchgCapture; owalk
@[semwalk] theorem optC_icmpVal [Who] (p samesign t x y) :
    OptC b (icmpVal (H := Mem) p samesign t x y) := by
  unfold icmpVal; owalk
@[semwalk] theorem optC_chooseInts [Who] (n : Nat) : OptC b (chooseInts (H := Mem) n) := by
  induction n with
  | zero => (unfold chooseInts; owalk)
  | succ n ih => (unfold chooseInts; owalk)
@[semwalk] theorem optC_freezeVal [Who] (v) :
    OptC b (freezeVal (H := Mem) v) := by
  unfold freezeVal; owalk
@[semwalk] theorem optC_valMdApply [Who] (md v) :
    OptC b (ValMd.apply (H := Mem) md v) := by
  unfold ValMd.apply; owalk
@[semwalk] theorem optC_bitextractVal [Who] (t src off) :
    OptC b (bitextractVal (H := Mem) t src off) := by
  unfold bitextractVal; owalk
@[semwalk] theorem optC_bitinsertVal [Who] (bt t base v off) :
    OptC b (bitinsertVal (H := Mem) bt t base v off) := by
  unfold bitinsertVal; owalk
@[semwalk] theorem optC_volatilePre [Who] (okTy what p n a acc) :
    OptC b (volatilePre (H := Mem) okTy what p n a acc) := by
  unfold volatilePre; owalk
@[semwalk] theorem optC_allocaStep [Who] (cfg ρ static startsDead t cw count align) :
    OptC b (allocaStep (H := Mem) cfg ρ static startsDead t cw count align) := by
  unfold allocaStep; owalk

/-! ## Terminators -/

@[semwalk] theorem optC_checkResume [Who] (e : Val) : OptC b (Eh.checkResume e : M Unit) := by
  unfold Eh.checkResume Eh.excBlock; owalk

@[semwalk] theorem optC_leave [Who] (fn : Func) (ρ : Env) (r : Ret) :
    OptC b (leave fn ρ r : M StepRes) := by
  unfold leave; owalk

end Equiv.Whole.StartLinkOptnone
