import Equiv.Whole.F6FullAA

/-!
# `NoRelocObs` projected to the readers' operand facts

`F6FullAA.NoRelocObs p` says that no position of Vellvm's run reached by `Reach6` is the sink
`BadAddrObsAA (RelocAid x)`. The proof side does not consume the sink itself: each reader that would
read an address (the `_except`/`_AA` sites) takes, at its operand, a
fact "this provenance is not relocated". This file derives those facts from `NoRelocObs`, one per
arm, at a reached position whose head is the reader.

Each lemma takes the sink's negation at one position, `hB : ¬ BadAddrObsAA (RelocAid x) F x`,
which `NoRelocObs p` gives at every `Reach6 p F x` (`not_bad_of`; the `_run` forms). Stating
them pointwise lets rule 6 use reached positions of programs that are not `NoRelocObs` as a whole
(`AARelocSinkExamples`). Every lemma is generic in the proof side's relocated set `R` (`RelocSet`) through
`hRL : ∀ aid, R aid → RelocAid x aid` (`relocAid_of_relocSet`). The conclusions are stated for `R`, so that the existing `¬ ArgvAid` facts
combine with them at `E := fun a => ArgvAid a ∨ R a` (`notExempt_of`).

**Scope of `hRL`.** The pointwise lemmas ask `hRL` for every `aid`, but use it only at the
operand's allocation id. Read `R` as the position's relocated set, `RelocSet μ m` at the current
state (where `relocAid_of_relocSet` gives `hRL` at every id). For a set fixed along the run, such as
`AdAA`'s `R`, `hRL` can fail at a position before one of `R`'s blocks is allocated
(`RelocAid x` needs `x.log aid`); there use the op class's `RelocLinkHead`, which asks the link only
at observed operands, or instantiate the pointwise lemma at `fun a => R a ∧ RelocAid x a`.

* **Head, `ptrtoint`** (`notRelocVal_ptrtoint`): the operand's value carries no `R` provenance
  (`NotRelocVal R v`, which is `InstrF6Ptr.NotExemptVal R v`).
* **Head, pointer `icmp a, b` with `a ≠ b`** (`notRelocVal_icmp`): both operands. An `icmp e, e` is
  exempt from the sink (`AASink.HeadICmpSelf`), and its reader (`icmpPtr_step_self`) needs no fact.
* **Load** (`notReloc_loadByte`): a pointer byte read by a non-`ptr` `load` in Vellvm's memory
  carries no `R` provenance.
* **Puts** (`notReloc_putsByte`): the first pointer byte after a non-zero prefix of `puts`' string
  carries no `R` provenance.
* **Free** (`notReloc_free`, `notReloc_free0`): a freed pointer with `R` provenance is at a logged
  base; in particular a `free` at Vellvm address `0` has no `R` provenance (a relocated base is
  `8 mod 16`, so not `0`, without `VAddrBound`).

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocSink
open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.AASink Equiv.Whole.F6FullAA
open Equiv.Sim.OpdF5 (atomVal5)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A value with no `R` provenance**: a pointer value's single allocation id is not in `R`.
The body is `InstrF6Ptr.NotExemptVal R`'s, token for token. The `rfl` identification
(`NotRelocVal = InstrF6Ptr.NotExemptVal`) is in `AARelocSinkHead`. -/
def NotRelocVal (R : N → Prop) (v : dvalue) : Prop :=
  ∀ p aid, v = DVALUE_Base (DVALUE_Pointer p) → p.2 = some [aid] → ¬ R aid

/-- **`¬ ArgvAid` and `¬ R` combine** into the exemption set `ArgvAid ∨ R` (the unfolded
`NotExemptVal (fun a => ArgvAid a ∨ R a) v`). -/
theorem notExempt_of {A R : N → Prop} {v : dvalue}
    (hA : ∀ p aid, v = DVALUE_Base (DVALUE_Pointer p) → p.2 = some [aid] → ¬ A aid)
    (hR : NotRelocVal R v) :
    ∀ p aid, v = DVALUE_Base (DVALUE_Pointer p) → p.2 = some [aid] → ¬ (A aid ∨ R aid) :=
  fun p aid hv hp h => h.elim (hA p aid hv hp) (hR p aid hv hp)

/-- `EvalTo` of an F5 atom (`CallDefF5Aux.evalTo_atom5`, restated to keep the import small). -/
theorem evalTo_atom5 {F : FTab} {t : Option dtyp} {e : exp dtyp} {s : FusedS} {v : dvalue}
    (h : atomVal5 (locals s) (globals s) t e = some v) : EvalTo F t e s v :=
  fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r t e k s v h

/-- `ptrOf` of a pointer with one allocation id. -/
theorem ptrOf_one {p : ptr} {aid : N} (hp : p.2 = some [aid]) :
    ptrOf (DVALUE_Base (DVALUE_Pointer p)) = some (p.1, aid) := by
  obtain ⟨a, pr⟩ := p
  simp only at hp
  subst hp
  rfl

/-- No `null` atom has a single allocation id (`PtrOpStepF6.atomVal5_null_ne`, restated). -/
theorem atomVal5_null_ne {l : Vellvm.Semantics.Handlers.Local.local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {t : Option dtyp} {a : Z} {aid : N}
    (h : atomVal5 l genv t EXP_Null = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))) : False := by
  simp only [atomVal5, Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at h
  injection h with h
  injection h with h
  have h2 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr).2 = some [aid] :=
    congrArg Prod.snd h
  change (some [] : Option (List N)) = some [aid] at h2
  simp at h2

section Arms
variable {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {R : N → Prop}

/-! ## The head arm -/

/-- **The head arm, generic**: an operand of `headAddrObs` that evaluates to a pointer with a single
allocation id in `R` is the sink, unless the head is `icmp e, e`. -/
theorem notReloc_head (hB : ¬ BadAddrObsAA (RelocAid x) F x) (hRL : ∀ aid, R aid → RelocAid x aid)
    {o : dtyp × exp dtyp} (ho : o ∈ headAddrObs x) {v : dvalue}
    (hv : EvalTo F (some o.1) o.2 x.st v) (hns : ¬ HeadICmpSelf x) : NotRelocVal R v := by
  intro q aid hq hqa hr
  subst hq
  exact hB (.inl ⟨o, _, q.1, aid, ho, hv, ptrOf_one hqa, hRL aid hr, hns⟩)

/-- **`ptrtoint`'s operand is not relocated** at a reached head. -/
theorem notRelocVal_ptrtoint (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {t : dtyp} {e : exp dtyp} {dt' : dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c) :
    ∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v → NotRelocVal R v := by
  intro v hv
  refine notReloc_head hB hRL (o := (t, e)) (by simp [headAddrObs, hc])
    (evalTo_atom5 hv) (not_headICmpSelf_of_code hc fun _ _ _ _ _ _ h => ?_)
  simp at h

/-- **Both operands of a pointer `icmp a, b` with `a ≠ b` are not relocated** at a reached head. -/
theorem notRelocVal_icmp (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {ss : Bool} {cc : icmp} {t : dtyp}
    {e₁ e₂ : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cc t e₁ e₂)), md) :: c) (hab : e₁ ≠ e₂) :
    (∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e₁ = some v → NotRelocVal R v) ∧
    (∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e₂ = some v → NotRelocVal R v) := by
  have hns := not_headICmpSelf_icmp hc hab
  have key : ∀ e, (t, e) ∈ [(t, e₁), (t, e₂)] →
      ∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v → NotRelocVal R v := by
    intro e hm v hv q aid hq hqa
    have hne : e ≠ EXP_Null := by
      rintro rfl
      obtain ⟨a, pr⟩ := q
      simp only at hqa
      subst hq hqa
      exact atomVal5_null_ne hv
    have ho : (t, e) ∈ headAddrObs x := by
      simp only [headAddrObs, hc, List.mem_filter]
      refine ⟨hm, ?_⟩
      cases e <;> simp_all
    exact notReloc_head hB hRL ho (evalTo_atom5 hv) hns q aid hq hqa
  exact ⟨key e₁ (by simp), key e₂ (by simp)⟩

/-! ## The load arm -/

/-- **A pointer byte read by a non-`ptr` `load` is not relocated** at a reached head: the byte `j`
of the access (Vellvm's memory at the operand's address plus `j`) is a `BYTE_Pointer` whose single
allocation id is not in `R`. -/
theorem notReloc_loadByte (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : t ≠ DTYPE_Base DTYPE_Pointer) {b : ptr} (hv : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)))
    {j : Nat} (hj : j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.1.toInt + j)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) : ¬ R aid := fun hr =>
  hB (.inr (.inl ⟨t, accAlign t anns, du, e, _, b.1, j, _, aid', pp, idx, pp.1, aid,
    by simp [headAccess, hc], ⟨id, anns, md, cc, hc⟩, ht, hv, ⟨b, rfl, rfl⟩, hj, hrd, rfl,
    ptrOf_one hpa, hRL aid hr⟩))

/-- **The load arm in `mbAids` form**: every allocation id of a pointer byte read by a non-`ptr`
`load` is not in `R`. -/
theorem notReloc_loadByte_mbAids (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : t ≠ DTYPE_Base DTYPE_Pointer) {b : ptr} (hv : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)))
    {j : Nat} (hj : j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.1.toInt + j)) = some (BYTE_Pointer pp idx, aid')) :
    ∀ k ∈ GlueF4.mbAids (BYTE_Pointer pp idx), ¬ R k := by
  intro k hk
  obtain ⟨a, pr⟩ := pp
  simp only [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?] at hk
  split at hk
  · rename_i aid0 heq
    simp only [Option.toList_some, List.mem_singleton] at hk
    subst hk
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact notReloc_loadByte hB hRL hc ht hv hj hrd rfl
  · simp at hk

/-! ## The `puts` arm -/

/-- **`puts`' first pointer byte after a non-zero prefix is not relocated** at a reached head. -/
theorem notReloc_putsByte (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp}
    {e : exp dtyp} {pa : List param_attr} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {fv : dvalue} (hf : EvalTo F none f x.st fv)
    (hput : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    {sp : ptr} (he : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp))) {k : Nat}
    (hpre : ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (GlueF4.strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) : ¬ R aid := fun hr =>
  hB (.inr (.inr (.inl ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, sp, k, aid', pp, idx,
    pp.1, aid, hc, hf, hput, he, hpre, hrd, ptrOf_one hpa, hRL aid hr⟩)))

/-- **The `puts` arm in `mbAids` form**: every allocation id of the first pointer byte after a
non-zero prefix of `puts`' string is not in `R`. Only such a byte is read: a byte after the
terminating zero is not, and a non-`BYTE_Pointer` byte reads no address. So the arm gives `hva`
in this prefix form, not for every byte below a bound. -/
theorem notReloc_putsByte_mbAids (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp}
    {e : exp dtyp} {pa : List param_attr} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {fv : dvalue} (hf : EvalTo F none f x.st fv)
    (hput : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    {sp : ptr} (he : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp))) {k : Nat}
    (hpre : ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (GlueF4.strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid')) :
    ∀ a ∈ GlueF4.mbAids (BYTE_Pointer pp idx), ¬ R a := by
  intro a ha
  obtain ⟨z, pr⟩ := pp
  simp only [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?] at ha
  split at ha
  · rename_i aid0 heq
    simp only [Option.toList_some, List.mem_singleton] at ha
    subst ha
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact notReloc_putsByte hB hRL hc hf hput he hpre hrd rfl
  · simp at ha

/-! ## The `free` arm -/

/-- **A relocated base is not `0`** (it is `8 mod 16`). -/
theorem relocAid_base_ne_zero {aid : N} (h : RelocAid x aid) {le : LogE} (hl : x.log aid = some le) :
    le.base.toInt ≠ 0 := by
  obtain ⟨le', hl', -, h8⟩ := h
  rw [hl] at hl'
  cases hl'
  omega

/-- **A freed pointer with `R` provenance is at a logged base** of its allocation, at a reached
`free` head. -/
theorem notReloc_free (hB : ¬ BadAddrObsAA (RelocAid x) F x) (hRL : ∀ aid, R aid → RelocAid x aid)
    {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) {aid : N} (hpa : a.2 = some [aid])
    (hr : R aid) : ∃ le : LogE, x.log aid = some le ∧ a.1 = le.base := by
  refine Classical.byContradiction fun hn => hB (.inr (.inr (.inr
    ⟨t, e, a, aid, hh, hv, fun le hl heq => hn ⟨le, hl, heq⟩, ptrOf_one hpa, hRL aid hr⟩)))

/-- **A `free` at Vellvm address `0` has no `R` provenance** at a reached `free` head
(`FreeZeroAddrF6`'s `hna`, the `¬ R` half). -/
theorem notReloc_free0 (hB : ¬ BadAddrObsAA (RelocAid x) F x) (hRL : ∀ aid, R aid → RelocAid x aid)
    {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) (hz : a.1.toInt = 0) {aid : N}
    (hpa : a.2 = some [aid]) : ¬ R aid := fun hr => by
  obtain ⟨le, hl, hb⟩ := notReloc_free hB hRL hh hv hpa hr
  exact relocAid_base_ne_zero (hRL aid hr) hl (hb ▸ hz)

/-! ## The converses: each hypothesis is the sink, exactly

A relocated operand at the head makes the position the sink, so the pointwise lemmas above use
`hB` at exactly the arm they project (rule 6's mutation side: `F6FullAAExamples`'
`heap_gap_reach_relocObs` and `AARelocSinkExamples`). -/

/-- **A `ptrtoint` of a relocated operand is the sink.** -/
theorem badAA_ptrtoint {iid : instr_id} {t : dtyp} {e : exp dtyp} {dt' : dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c)
    {q : ptr} (hv : atomVal5 (locals x.st) (globals x.st) (some t) e = some (DVALUE_Base (DVALUE_Pointer q)))
    {aid : N} (hq : q.2 = some [aid]) (hr : RelocAid x aid) : BadAddrObsAA (RelocAid x) F x := by
  refine Classical.byContradiction fun hB => ?_
  exact notRelocVal_ptrtoint (R := RelocAid x) hB (fun _ h => h) hc _ hv q aid rfl hq hr

/-- **A `free` at Vellvm address `0` of a relocated pointer is the sink.** -/
theorem badAA_free0 {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) (hz : a.1.toInt = 0) {aid : N}
    (hpa : a.2 = some [aid]) (hr : RelocAid x aid) : BadAddrObsAA (RelocAid x) F x := by
  refine Classical.byContradiction fun hB => ?_
  exact notReloc_free0 (R := RelocAid x) hB (fun _ h => h) hh hv hz hpa hr

/-! ## Along the run: `NoRelocObs` -/

/-- `NoRelocObs` at a reached position (`hB` of the lemmas above). -/
theorem not_bad_of (hR : Reach6 p F x) (hNR : NoRelocObs p) : ¬ BadAddrObsAA (RelocAid x) F x :=
  hNR F x hR

/-- **`ptrtoint`, along the run.** -/
theorem notRelocVal_ptrtoint_run (hR : Reach6 p F x) (hNR : NoRelocObs p)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {t : dtyp} {e : exp dtyp} {dt' : dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c) :
    ∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v → NotRelocVal R v :=
  notRelocVal_ptrtoint (hNR F x hR) hRL hc

/-- **Pointer `icmp a, b` (`a ≠ b`), along the run.** -/
theorem notRelocVal_icmp_run (hR : Reach6 p F x) (hNR : NoRelocObs p)
    (hRL : ∀ aid, R aid → RelocAid x aid) {iid : instr_id} {ss : Bool} {cc : icmp} {t : dtyp}
    {e₁ e₂ : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cc t e₁ e₂)), md) :: c) (hab : e₁ ≠ e₂) :
    (∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e₁ = some v → NotRelocVal R v) ∧
    (∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e₂ = some v → NotRelocVal R v) :=
  notRelocVal_icmp (hNR F x hR) hRL hc hab

/-- **`free` at Vellvm address `0`, along the run.** -/
theorem notReloc_free0_run (hR : Reach6 p F x) (hNR : NoRelocObs p) (hRL : ∀ aid, R aid → RelocAid x aid)
    {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) (hz : a.1.toInt = 0) {aid : N}
    (hpa : a.2 = some [aid]) : ¬ R aid :=
  notReloc_free0 (hNR F x hR) hRL hh hv hz hpa

end Arms

end Equiv.Whole.AARelocSink
