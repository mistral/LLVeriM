import LLVM2Lean.IR.Refine.Reloc.Call

/-!
# The instruction arms are relocatable (docs: refinement, "Calls refine")

Every arm of `Inst.exec` (`IR/Sem/Inst.lean`) and the steps around it that `fnStep` takes for an
instruction other than a call: the access checks of the memory family (`checkRead`, `checkWrite`,
the atomics'), aggregates, the rest of the casts and of `gep`, floating point with its choices
(`pick`, `pickAlt`, contraction's `either`), comparisons, `freeze` (`chooseInts`), the bit-field
instructions, `volatile`'s check, `alloca` (`allocaStep`), the effect check before an instruction
(`checkInstEffect`) and the write check of `cmpxchg` (`checkCasWrite`). At the whole memory
(`H = Mem`), one lemma per definition in `IR/Concurrency/Bind/TicksSem.lean`'s order, each by
`unfold X; rwalk` (`IR/Refine/Reloc/Kit.lean`) over the lemmas of `Reloc/Call.lean`.
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

variable {w : Who}

/-! ### Comparisons and selections of the value layer -/

@[semwalk] theorem reloc_icmp (p sg w' a b) : Reloc (Val.icmp (m := M) p sg w' a b) := by
  unfold Val.icmp; rwalk
@[semwalk] theorem reloc_select1 (t c a b) : Reloc (Val.select1 (m := M) t c a b) := by
  unfold Val.select1; rwalk
@[semwalk] theorem reloc_select (t c a b) : Reloc (Val.select (m := M) t c a b) := by
  unfold Val.select; rwalk
@[semwalk] theorem reloc_asCond (w' why c) : Reloc (Val.asCond (m := M) w' why c) := by
  unfold Val.asCond; rwalk

/-! ### The heap's hooks and the access checks -/

/-- At `Mem` the other threads' calls note nothing (`instHeapRegMem`). -/
@[semwalk] theorem reloc_freeNote (fs) : Reloc (HeapReg.freeNote (H := Mem) fs : M Unit) :=
  reloc_pure _

/-- At `Mem` an environment step notes nothing for the other threads (`instHeapRegMem`). -/
@[semwalk] theorem reloc_envNote (sy b a) : Reloc (HeapReg.envNote (H := Mem) sy b a : M Unit) :=
  reloc_pure _

@[semwalk] theorem reloc_checkStackFree (bs note) : Reloc (checkStackFree (H := Mem) bs note) := by
  unfold checkStackFree; rwalk
@[semwalk] theorem reloc_checkRead (p n) : Reloc (checkRead (H := Mem) p n) := by
  unfold checkRead; rwalk
@[semwalk] theorem reloc_checkWrite (p n) : Reloc (checkWrite (H := Mem) p n) := by
  unfold checkWrite; rwalk
@[semwalk] theorem reloc_poisonInits (z) : Reloc (poisonInits (H := Mem) z) := by
  unfold poisonInits; rwalk
@[semwalk] theorem reloc_checkRmw (p n) : Reloc (checkRmw (H := Mem) p n) := by
  unfold checkRmw; rwalk
@[semwalk] theorem reloc_checkAtomicRmw (p n) : Reloc (checkAtomicRmw (H := Mem) p n) := by
  unfold checkAtomicRmw; rwalk
@[semwalk] theorem reloc_checkAtomicWrite (p n) : Reloc (checkAtomicWrite (H := Mem) p n) := by
  unfold checkAtomicWrite; rwalk

/-! ### `IR/Value/Aggregate.lean` -/

@[semwalk] theorem reloc_asAgg (x) :
    Reloc (Val.asAgg (m := M) x) := by
  unfold Val.asAgg; rwalk
@[semwalk] theorem reloc_extractElement (vt w' v idx) :
    Reloc (Val.extractElement (m := M) vt w' v idx) := by
  unfold Val.extractElement; rwalk
@[semwalk] theorem reloc_insertElement (vt w' v e idx) :
    Reloc (Val.insertElement (m := M) vt w' v e idx) := by
  unfold Val.insertElement; rwalk
@[semwalk] theorem reloc_shuffle (t v₁ v₂ mask) :
    Reloc (Val.shuffle (m := M) t v₁ v₂ mask) := by
  unfold Val.shuffle; rwalk
@[semwalk] theorem reloc_extractValue (a0 a1) :
    Reloc (Val.extractValue (m := M) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => (unfold Val.extractValue; rwalk)
  | cons i is ih => (unfold Val.extractValue; rwalk)
@[semwalk] theorem reloc_insertValue (a0 a1 a2) :
    Reloc (Val.insertValue (m := M) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => (unfold Val.insertValue; rwalk)
  | cons i is ih => (unfold Val.insertValue; rwalk)

/-! ### `IR/Sem/Float.lean` -/

@[semwalk] theorem reloc_pick {n : Nat} (fp cs) :
    Reloc (pick (H := Mem) (w := n) fp cs) := by
  unfold pick; rwalk
@[semwalk] theorem reloc_fbinVal (fp op fl f a b) :
    Reloc (fbinVal (H := Mem) fp op fl f a b) := by
  unfold fbinVal; rwalk
@[semwalk] theorem reloc_fnegVal (fp fl f a) :
    Reloc (fnegVal (H := Mem) fp fl f a) := by
  unfold fnegVal; rwalk
@[semwalk] theorem reloc_fcmpVal (p fl f a b) :
    Reloc (fcmpVal (H := Mem) p fl f a b) := by
  unfold fcmpVal; rwalk
@[semwalk] theorem reloc_fcastVal (fp op fl nneg src dst v) :
    Reloc (fcastVal (H := Mem) fp op fl nneg src dst v) := by
  unfold fcastVal; rwalk
@[semwalk] theorem reloc_fmaVal (fp t a b c) :
    Reloc (fmaVal (H := Mem) fp t a b c) := by
  unfold fmaVal; rwalk
@[semwalk] theorem reloc_fmuladdVal (fp t a b c) :
    Reloc (fmuladdVal (H := Mem) fp t a b c) := by
  unfold fmuladdVal; rwalk
@[semwalk] theorem reloc_fmaOpdRead (nd f ρ o) :
    Reloc (FmaOpd.read (H := Mem) nd f ρ o) := by
  unfold FmaOpd.read; rwalk
@[semwalk] theorem reloc_contractionHolds (ρ c) :
    Reloc (Contraction.holds (H := Mem) ρ c) := by
  unfold Contraction.holds; rwalk
@[semwalk] theorem reloc_contractionCands (nd f ρ own c) :
    Reloc (Contraction.cands (H := Mem) nd f ρ own c) := by
  unfold Contraction.cands; rwalk
@[semwalk] theorem reloc_pickAlt {n : Nat} (alts) :
    Reloc (pickAlt (H := Mem) (w := n) alts) := by
  unfold pickAlt; rwalk
@[semwalk] theorem reloc_fbinCVal (fp op fl f cs ρ a b) :
    Reloc (fbinCVal (H := Mem) fp op fl f cs ρ a b) := by
  unfold fbinCVal; rwalk

/-! ### `IR/Sem/Inst.lean` -/

@[semwalk] theorem reloc_ptrIcmp (p samesign a b) :
    Reloc (ptrIcmp (H := Mem) p samesign a b) := by
  unfold ptrIcmp; rwalk
@[semwalk] theorem reloc_cmpxchgCapture (t c r) :
    Reloc (cmpxchgCapture (H := Mem) t c r) := by
  unfold cmpxchgCapture; rwalk
@[semwalk] theorem reloc_icmpVal (p samesign t a b) :
    Reloc (icmpVal (H := Mem) p samesign t a b) := by
  unfold icmpVal; rwalk
@[semwalk] theorem reloc_chooseInts (n : Nat) : Reloc (chooseInts (H := Mem) n) := by
  induction n with
  | zero => (unfold chooseInts; rwalk)
  | succ n ih => (unfold chooseInts; rwalk)
@[semwalk] theorem reloc_freezeVal (v) :
    Reloc (freezeVal (H := Mem) v) := by
  unfold freezeVal; rwalk
@[semwalk] theorem reloc_valMdApply (md v) :
    Reloc (ValMd.apply (H := Mem) md v) := by
  unfold ValMd.apply; rwalk
@[semwalk] theorem reloc_bitextractVal (t src off) :
    Reloc (bitextractVal (H := Mem) t src off) := by
  unfold bitextractVal; rwalk
@[semwalk] theorem reloc_bitinsertVal (bt t base v off) :
    Reloc (bitinsertVal (H := Mem) bt t base v off) := by
  unfold bitinsertVal; rwalk
@[semwalk] theorem reloc_volatilePre (okTy what p n a acc) :
    Reloc (volatilePre (H := Mem) okTy what p n a acc) := by
  unfold volatilePre; rwalk
@[semwalk] theorem reloc_instExec (ρ i ur fp sl tgt) :
    Reloc (Inst.exec (H := Mem) ρ i ur fp sl tgt) := by
  unfold Inst.exec; rwalk

/-! ### `IR/Sem/Step.lean` -/

@[semwalk] theorem reloc_allocaStep (cfg ρ static startsDead t cw count align) :
    Reloc (allocaStep (H := Mem) cfg ρ static startsDead t cw count align) := by
  unfold allocaStep; rwalk
@[semwalk] theorem reloc_checkInstEffect (ρ x) :
    Reloc (checkInstEffect (H := Mem) ρ x) := by
  unfold checkInstEffect; rwalk
@[semwalk] theorem reloc_checkCasWrite (ρ x v) :
    Reloc (checkCasWrite (H := Mem) ρ x v) := by
  unfold checkCasWrite; rwalk

end LLVM2Lean.IR
