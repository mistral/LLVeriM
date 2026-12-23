import Equiv.Whole.ArgvStrBundles

/-!
# The `icmp` and `gep` arms of the `.ops` step

Two of the three record-reading arms of `OpsRecArms` (`ArgvStrStepOps`, split by `opsRecArms_of`):

| arm | step (`Inst.exec`) | record read | here |
|---|---|---|---|
| `icmp` | `icmpVal`: on pointers (scalar or lane-wise) `ptrIcmp`, else `Val.icmp` lifted | `fixedR` of both blocks | `SS.ptrIcmp`, `SS.icmpVal`, `opsIcmpArm` |
| `gep` | `asPtr` of the base, `asInt` of the indices, then `gep` | `blockSize?`/`blockAddr?` of the base's block; `fixedOf` of a provenance-free base's sole contributor (`inbounds`) | `SS.gep`, `opsGepArm` |

The operands are plain (`opdPlain_of_opdRel`, `ArgvStrBundles`), so their values are the same on
both sides and are `ValOffSb` (`retsOff_opdEval`): a pointer operand's block is not `sb`, and the
record `fixedR` reads of it is the same on both sides (`SS.fixedR`). `ptrIcmp`'s capture check
(`cmpRefused`) reads the action log, not the memory.

The dispatcher `stepStrOn_ops_of_arms` (using `ArgvStrBundles.sb_pos` rather than a private copy)
routes the pure instructions and terminators to `ss_ops_pure`/`ss_ops_term` and the rest to
`OpsRecArms`.

The `cast` arm: `stepStrOn_ops_of_cast` gives the `.ops` piece
from it. Rule 6 is in `ArgvStrStepOpsExamples`.

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
section
variable {sb : BlockId} {o : Orc}

variable [Who]

/-- **Pointer comparison** of two pointers off `sb`: the same on both sides. -/
theorem SS.ptrIcmp {P : St → Prop} (p : ICmpPred) (ss : Bool) {a b : PPtr} (ha : PPtrOffSb sb a)
    (hb : PPtrOffSb sb b) : SS sb o P Eq (IR.ptrIcmp p ss a b : M (PVal 1)) (IR.ptrIcmp p ss a b) := by
  unfold IR.ptrIcmp
  refine SS.bind_eq (Q := fun _ _ => True) (SS.fixedR ha) (fun _ _ _ _ _ _ => trivial) fun ka => ?_
  refine SS.bind_eq (Q := fun _ _ => True) (SS.fixedR hb) (fun _ _ _ _ _ _ => trivial) fun kb => ?_
  refine SS.of_memFree ?_
  intro o' s
  dsimp only
  split
  · exact ⟨_, rfl, fun _ => rfl⟩
  split
  · exact ⟨_, rfl, fun _ => rfl⟩
  split
  · split
    · rename_i x y _ _ _
      by_cases hr : s.cmpRefused p ss ka kb a b = true
      · refine ⟨.error (.unsupported cmpCaptureMsg), ?_, fun m => ?_⟩
        · simp [SemM.run_bind, hr, capBreach, unsupported]
        · have : (s.setMem m).cmpRefused p ss ka kb a b = s.cmpRefused p ss ka kb a b := rfl
          simp [SemM.run_bind, this, hr, capBreach, unsupported]
      · refine ⟨.ok (p.eval ss (.val x) (.val y)), ?_, fun m => ?_⟩
        · simp [SemM.run_bind, hr]
        · have : (s.setMem m).cmpRefused p ss ka kb a b = s.cmpRefused p ss ka kb a b := rfl
          simp [SemM.run_bind, this, hr]
    · exact ⟨_, rfl, fun _ => rfl⟩
  · exact ⟨_, rfl, fun _ => rfl⟩

/-- **`icmpVal`** of two values off `sb` (pointers, pointer vectors, integers). -/
theorem SS.icmpVal (p : ICmpPred) (ss : Bool) (t : Ty) {a b : Val} (ha : ValOffSb sb a)
    (hb : ValOffSb sb b) :
    SS sb o (fun s => AddrsOffSb sb s.addrs) Eq (IR.icmpVal p ss t a b : M Val) (IR.icmpVal p ss t a b) := by
  unfold IR.icmpVal
  split
  · refine SS.bind_off (SS.asPtr a) (retsOff_asPtr ha) fun x hx => ?_
    refine SS.bind_off (SS.asPtr b) (retsOff_asPtr hb) fun y hy => ?_
    exact SS.bind_eq (Q := fun _ _ => True) (SS.ptrIcmp p ss hx hy) (fun _ _ _ _ _ _ => trivial)
      fun _ => SS.pure rfl
  · have hV : ∀ v : Val, MemFree (v.asVec : M (List Val)) := by
      intro v; cases v <;> first | exact MemFree.pure _ | exact MemFree.throw _
    refine SS.bind_off (SS.of_memFree (hV a)) (retsOff_asVec ha) fun as' has => ?_
    refine SS.bind_off (SS.of_memFree (MemFree.mapM MemFree.asPtr _))
      (RetsOff.mapM_mem _ fun v hv => retsOff_asPtr (has v hv)) fun xs hxs => ?_
    refine SS.bind_off (SS.of_memFree (hV b)) (retsOff_asVec hb) fun bs' hbs => ?_
    refine SS.bind_off (SS.of_memFree (MemFree.mapM MemFree.asPtr _))
      (RetsOff.mapM_mem _ fun v hv => retsOff_asPtr (hbs v hv)) fun ys hys => ?_
    have hjp : ∀ P : St → Prop, SS sb o P Eq
        ((List.mapM (fun x => match x with
            | (x, y) => do
              let r ← IR.ptrIcmp p ss x y
              Pure.pure (Val.int 1 r)) (xs.zip ys)) >>= fun l => (Pure.pure (Val.vec l) : M Val))
        ((List.mapM (fun x => match x with
            | (x, y) => do
              let r ← IR.ptrIcmp p ss x y
              Pure.pure (Val.int 1 r)) (xs.zip ys)) >>= fun l => (Pure.pure (Val.vec l) : M Val)) := by
      intro P
      refine SS.bind_eq (Q := fun _ _ => True) (SS.mapM_eq _ fun q hq => ?_)
        (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl
      obtain ⟨x, y⟩ := q
      have hm := List.of_mem_zip hq
      exact SS.bind_eq (Q := fun _ _ => True) (SS.ptrIcmp p ss (hxs _ hm.1) (hys _ hm.2))
        (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl
    split
    · exact hjp _
    · exact SS.bind_eq (Q := fun _ _ => True) (SS.throw _) (fun _ _ _ _ _ _ => trivial) fun _ => hjp _
  · rw [Equiv.Ops.icmp_MG_all]; exact SS.liftExcept _
  · rw [Equiv.Ops.icmp_MG_all]; exact SS.liftExcept _
  · exact SS.throw _
end

/-- **The `icmp` arm.** -/
theorem opsIcmpArm : OpsIcmpArm := by
  intro p m sb o hc hsb fr st fn b i hf hb hi hI0 hE
  obtain ⟨pr, ss, t, a, b', rfl⟩ := hI0
  letI : Who := Who.main
  obtain ⟨d, vb, hd, hvb, ⟨sc, hC⟩, -⟩ := blk_facts hc hf hb
  obtain ⟨sc', ⟨⟨id, ins⟩, md⟩, he, hI⟩ := codeRel_get_mem hC hi
  dsimp only at hI
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
    Inst.exec, pure_bind, bind_assoc]
  refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  cases hI with
  | op hE' =>
    cases hE' with
    | icmp _ ha hb =>
      refine SS.bind_off (SS.opdEval (opdPlain_of_opdRel ha))
        (retsOff_opdEval hsb hE (opdPlain_of_opdRel ha)) fun x hx => ?_
      refine SS.bind_off (SS.opdEval (opdPlain_of_opdRel hb))
        (retsOff_opdEval hsb hE (opdPlain_of_opdRel hb)) fun y hy => ?_
      exact SS.bind_eq (Q := fun _ _ => True) (SS.icmpVal _ _ _ hx hy)
        (fun _ _ _ _ _ _ => trivial) fun _ => SS.pure rfl

section
variable {sb : BlockId} {o : Orc}

/-- `throwIllFormed` reads no memory. -/
theorem MemFree.illFormed {α : Type} (w : String) : MemFree (throwIllFormed w : M α) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

/-- `unsupported` reads no memory. -/
theorem MemFree.unsupported {α : Type} (w : String) : MemFree (IR.unsupported w : M α) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

/-- `gepWalk` (the offsets of the indices after the first) reads no memory. -/
theorem MemFree.gepWalk : ∀ (t : Ty) (is : List Int), MemFree (IR.gepWalk t is : M (List Int))
  | t, [] => by cases t <;> exact MemFree.pure _
  | t, i :: is => by
    cases t with
    | arr n e => exact (MemFree.gepWalk e is).bind fun _ => MemFree.pure _
    | vec n e => exact (MemFree.gepWalk e is).bind fun _ => MemFree.pure _
    | struct p fs =>
      simp only [IR.gepWalk]
      split
      · split
        · exact (MemFree.gepWalk _ is).bind fun _ => MemFree.pure _
        · exact MemFree.illFormed _
      · exact MemFree.illFormed _
    | _ => exact MemFree.illFormed _

/-- `gepTerms` reads no memory. -/
theorem MemFree.gepTerms (t : Ty) : ∀ is : List Int, MemFree (IR.gepTerms t is : M (List Int))
  | [] => MemFree.pure _
  | _ :: is => (MemFree.gepWalk t is).bind fun _ => MemFree.pure _

variable [Who]

/-- **`gep` off a pointer off `sb`**: the same on both sides. A provenance pointer reads its own
block's record (`blockSize?`, `blockAddr?`), an `inbounds` `gep` without provenance reads its sole
contributor's (`fixedOf q.blk`); neither block is `sb` (`PPtrOffSb`). -/
theorem SS.gep {P : St → Prop} (fl : GepFlags) (t : Ty) {base : PPtr} (hb : PPtrOffSb sb base)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace) :
    SS sb o P Eq (IR.gep fl t base idxs as : M PPtr) (IR.gep fl t base idxs as) := by
  unfold IR.gep
  split
  rotate_left
  · exact SS.pure rfl
  rename_i bits _
  dsimp only
  split
  · exact SS.pure rfl
  split
  · exact SS.pure rfl
  refine SS.bind_eq (Q := fun _ _ => True) (SS.of_memFree (MemFree.gepTerms _ _))
    (fun _ _ _ _ _ _ => trivial) fun ts => ?_
  refine SS.bind_eq (Q := fun _ _ => True) (SS.of_memFree (MemFree.gepTerms _ _))
    (fun _ _ _ _ _ _ => trivial) fun us => ?_
  split
  · exact SS.pure rfl
  have hP : ∀ {α : Type} (a : α), SS sb o (fun _ => True) Eq (Pure.pure a : M α) (Pure.pure a) :=
    fun _ => SS.pure rfl
  have hU : ∀ {α : Type} (w : String), SS sb o (fun _ => True) Eq (IR.unsupported w : M α) (IR.unsupported w) :=
    fun w => SS.of_memFree (MemFree.unsupported w)
  have hFx : ∀ b, b ≠ sb → ∀ {α : Type} (k : Option Fixed → M α),
      (∀ x, SS sb o (fun _ => True) Eq (k x) (k x)) →
      SS sb o (fun _ => True) Eq (LHeap.access ‹Who› (.fixedOf b) >>= k) (LHeap.access ‹Who› (.fixedOf b) >>= k) :=
    fun b hb _ k hk => SS.bind_eq (Q := fun _ _ => True) (SS.fixedOf hb) (fun _ _ _ _ _ _ => trivial) hk
  cases base with
  | poison => exact hP _
  | noprov a r sole st =>
    dsimp only
    split
    · exact hP _
    split
    · split
      · split
        · rename_i q
          refine hFx _ (hb q rfl) _ fun x => ?_
          split <;> first | exact hP _ | exact hU _
        · exact hU _
      · split
        · exact hU _
        · exact hP _
    · exact hP _
  | val p =>
    dsimp only
    split
    · exact hP _
    split
    · split
      · exact SS.bind_eq (Q := fun _ _ => True) (hU _) (fun _ _ _ _ _ _ => trivial) fun _ => by
          split <;> exact hP _
      · split <;> exact hP _
    · simp only [blockSize?, blockAddr?, bind_assoc, pure_bind]
      refine hFx _ hb _ fun x => ?_
      split
      · exact hP _
      split
      · exact hP _
      split
      · exact hP _
      split
      · exact hU _
      refine hFx _ hb _ fun y => ?_
      split
      · split <;> exact hP _
      · exact hP _
end

/-- The indices `GepIdxsRel` relates are plain operands. -/
theorem gepIdxs_plain {m : Module} {sc} : ∀ {es os}, Equiv.Corr.GepIdxsRel m sc es os →
    ∀ x ∈ os, OpdPlain x.2
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact opdPlain_of_opdRel h
    · exact gepIdxs_plain hs x hx

/-- **The `gep` arm.** -/
theorem opsGepArm : OpsGepArm := by
  intro p m sb o hc hsb fr st fn b i hf hb hi hI0 hE
  obtain ⟨fl, t, base, idxs, as, rfl⟩ := hI0
  letI : Who := Who.main
  obtain ⟨d, vb, hd, hvb, ⟨sc, hC⟩, -⟩ := blk_facts hc hf hb
  obtain ⟨sc', ⟨⟨id, ins⟩, md⟩, he, hI⟩ := codeRel_get_mem hC hi
  dsimp only at hI
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
    Inst.exec, pure_bind, bind_assoc]
  refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  cases hI with
  | op hE' =>
    cases hE' with
    | gep _ hbase hidx =>
      have hpb := opdPlain_of_opdRel hbase
      refine SS.bind_off (SS.opdEval hpb) (retsOff_opdEval hsb hE hpb) fun x hx => ?_
      refine SS.bind_off (SS.asPtr x) (retsOff_asPtr hx) fun y hy => ?_
      refine SS.bind_eq (Q := fun _ _ => True) (SS.mapM_eq _ fun q hq => ?_)
        (fun _ _ _ _ _ _ => trivial) fun is => ?_
      · exact SS.bind_eq (Q := fun _ _ => True) (SS.opdEval (gepIdxs_plain hidx q hq))
          (fun _ _ _ _ _ _ => trivial) fun v =>
          SS.bind_eq (Q := fun _ _ => True) (SS.asInt _ v) (fun _ _ _ _ _ _ => trivial)
            fun _ => SS.pure rfl
      · exact SS.bind_eq (Q := fun _ _ => True) (SS.gep _ _ hy _ _) (fun _ _ _ _ _ _ => trivial)
          fun _ => SS.pure rfl

section
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **`StepStrOn .ops` from its bundle, given the record-reading arms.** -/
theorem stepStrOn_ops_of_arms (hA : OpsRecArms) : OpsStrOfStmt := by
  intro hO p m f fn hp hc hR hmi hf hty l s1 hrun
  have hsb := sb_pos hc hrun
  apply stepStrSim_of_SSAt
  rintro ⟨c, s⟩ x' ⟨hReach, hk⟩ hxx
  have hH := hO p m f fn hp hc hR hmi hf hty l s1 hrun (c, s) hReach hk
  refine SS.toAt (P := fun s0 => AddrsOffSb s1.mem.blocks.size s0.addrs) ?_ hH.addrs hxx.2.1 hxx.2.2
  letI : Who := Who.main
  dsimp only at hk hH ⊢
  match c, hk, hH with
  | .call _ _, hk, _ => simp [strKind] at hk
  | .ret r [], hk, _ => simp [strKind] at hk
  | .ret _ (_ :: _), hk, _ => simp [strKind] at hk
  | .exec (.fn fr) st, hk, hH =>
    have hE := hH.env fr st rfl
    cases hf' : m.funcs[fr.fn]? with
    | none => simp [strKind, hf'] at hk
    | some fn' =>
      cases hb : fn'.blocks[fr.blk]? with
      | none => simp [strKind, hf', hb] at hk
      | some b =>
        cases hi : b.insts[fr.pc]? with
        | some i =>
          simp only [strKind, hf', hb, hi] at hk
          by_cases hpure : OpsPure i
          · exact (ss_ops_pure hc fr st hf' hb hi hk hpure).mono_pre fun _ _ => trivial
          · exact hA p m _ _ hc hsb fr st fn' b i hf' hb hi hk hpure hE
        | none =>
          simp only [strKind, hf', hb, hi] at hk
          exact (ss_ops_term hc fr st hf' hb hi hk).mono_pre fun _ _ => trivial
  | .exec (.env e) st, hk, _ =>
    cases hx : e.exit with
    | some _ => simp [strKind, hx] at hk
    | none =>
      cases hd : m.decls[e.decl]? with
      | none => simp [strKind, hx, hd] at hk
      | some dc =>
        simp only [strKind, hx, hd] at hk
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hk
        split at hk <;> cases hk

end

/-- **`StepStrOn .ops` from its bundle, given the `cast` arm**:
the `icmp` and `gep` arms are proved here. -/
theorem stepStrOn_ops_of_cast (hC : OpsCastArm) : OpsStrOfStmt :=
  stepStrOn_ops_of_arms (opsRecArms_of opsIcmpArm hC opsGepArm)

end Equiv.Whole.ArgvStrEq
