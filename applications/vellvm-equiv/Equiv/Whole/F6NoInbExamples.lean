import Equiv.Whole.F6
import Equiv.Whole.RunHypF3Examples
import Equiv.Whole.RunHypF3Reach

/-!
# Rule 6 for `F6.BadInboundsWild` (clause 7 of `RunHypF6`)

The controls of `F6FullExamples` (`RunHypF6F`),
restated against `F6.BadInboundsWild`, whose text is the same.

`%q = inttoptr i64 5 to ptr` (Vellvm: `(5, none)`, the wildcard provenance), then
`%r = getelementptr inbounds i8, ptr %q, i64 1`. Vellvm checks `inbounds` only at address 0
(`gep_flags_violated`), so `%r` is `(6, none)`; LLVM2Lean's `noprov` base need not be in an
object (`I2PStamp`/`noprovWild` may resolve it against a contributor), so `inbounds` can
give poison. That is `BadInboundsWild`.

Controls: the same `inbounds` gep at address 0 is poison in Vellvm too (and `a ≠ 0` fails); a
flagless gep is not `inbounds`; a base with a single allocation id is not wildcard (it is
F3's `BadInboundsLog`'s business); all-zero indices are exempt. Each control is also stated at a
position against the clause itself (`_pos`).
-/

namespace Equiv.Whole.F6NoInbExamples

open Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Examples Equiv.Whole.F6
open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Operations.Gep
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory

/-- Vellvm's `gep` off the wildcard `(a, none)` as an address with the wildcard provenance,
`none` for poison or anything else. -/
def gepAddrWild (fl : gep_flags) (a : Int) (vs : List dvalue) : Option Int :=
  match eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, none)) vs with
  | .raise_ret (DVALUE_Base (DVALUE_Pointer (b, none))) => some b.toInt
  | _ => none

/-- Whether Vellvm's `gep` off `(a, pr)` is poison. -/
def gepPoisonProv (fl : gep_flags) (a : Int) (pr : Option (List N)) (vs : List dvalue) : Bool :=
  match eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, pr)) vs with
  | .raise_ret (DVALUE_Base DVALUE_Poison) => true
  | _ => false

/-- **Mutation** (Vellvm side): `inbounds` off the wildcard `(5, none)` by 1 is defined, `(6, none)`. -/
theorem wild_inb_value : gepAddrWild (mk_gep_flags true false false) 5 [i64 1] = some 6 := by
  decide +kernel

/-- **Mutation** (at a position): a position whose head is `%r = getelementptr inbounds i8, ptr %q,
i64 1`, with `%q` evaluating to `(5, none)` and the index to `1`, is `BadInboundsWild`. -/
theorem wild_mut_bad {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c)
    (he : EvalTo F (some DTYPE_Pointer) e x.st (Equiv.Ops.vptr (Z.ofInt 5, none)))
    (hi : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) ie x.st (i64 1)) : BadInboundsWild F x := by
  have hok : stepsOk (gep_steps i8T [i64 1]) = true := by decide +kernel
  have hs := eq_stepsOf hok
  refine ⟨id, _, i8T, _, e, _, md, c, Z.ofInt 5, [i64 1], _, hc, rfl, he, by decide,
    rfl, ?_, hs, by decide +kernel⟩
  intro ie' w hm
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact hi

/-- **Mutation** (program level): a program with such a reachable position fails
`NoInboundsWild`, so `RunHypF6` excludes it. -/
theorem wild_mut_not_noInboundsWild {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hR : F6.Reach6 p F x) (hB : BadInboundsWild F x) : ¬ NoInboundsWild p :=
  fun h => h F x hR hB

/-- **Control** (at a position): the same position with a flagless gep at its head is not
`BadInboundsWild`, whatever `%q` evaluates to. -/
theorem wild_ctl_flagless_pos {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr gep_no_flags i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c) : ¬ BadInboundsWild F x := by
  rintro ⟨id', fl, t, du, e', idxs, md', c', a, vs, steps, h, hinb, -⟩
  rw [hc] at h; cases h; cases hinb

/-- **Control** (a single-aid base): when `%q` evaluates to `(5, some [7])`, the position is not
`BadInboundsWild` (`EvalTo` is deterministic and the provenances differ). -/
theorem wild_ctl_aid_pos {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c)
    (he : EvalTo F (some DTYPE_Pointer) e x.st (Equiv.Ops.vptr (Z.ofInt 5, some [7]))) :
    ¬ BadInboundsWild F x := by
  rintro ⟨id', fl, t, du, e', idxs, md', c', a, vs, steps, h, -, he', -⟩
  rw [hc] at h; cases h
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det he he'
  simp [Equiv.Ops.vptr] at this
  exact absurd (congrArg Prod.snd this) (by simp)

/-- **Control** (address 0): the same `inbounds` gep off the wildcard `(0, none)` is poison in
Vellvm as well, so it is not a deviation; the clause's `a ≠ 0` excludes it. -/
theorem wild_ctl_zero_addr : gepPoisonProv (mk_gep_flags true false false) 0 none [i64 1] = true := by
  decide +kernel

/-- **Control** (flagless): defined in Vellvm, and not `inbounds`. -/
theorem wild_ctl_flagless :
    gepAddrWild gep_no_flags 5 [i64 1] = some 6 ∧ gep_no_flags.gep_inbounds = false :=
  ⟨by decide +kernel, rfl⟩

/-- **Control** (all-zero indices): exempt. -/
theorem wild_ctl_zero_idx : ([i64 0].all fun w => gep_index w == some 0) = true := by decide +kernel

/-- **Control** (address 0, at a position): the gep base evaluates to the wildcard `(0, none)`;
the clause's `a ≠ 0` excludes it (Vellvm's `inbounds` check fires there, `wild_ctl_zero_addr`). -/
theorem wild_ctl_zero_addr_pos {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c)
    (he : EvalTo F (some DTYPE_Pointer) e x.st (Equiv.Ops.vptr (Z.ofInt 0, none))) :
    ¬ BadInboundsWild F x := by
  rintro ⟨id', fl, t, du, e', idxs, md', c', a, vs, steps, h, -, he', ha, -⟩
  rw [hc] at h; cases h
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det he he'
  simp only [Equiv.Ops.vptr] at this
  have h0 : a = Z.ofInt 0 := by
    have := congrArg (fun v => match v with
      | DVALUE_Base (DVALUE_Pointer q) => q.1 | _ => Z.ofInt 1) this
    simpa using this.symm
  subst h0
  exact ha (by decide +kernel)

/-- **Control** (all-zero indices, at a position): the index evaluates to `i64 0`, so the
clause's not-all-zero conjunct fails. -/
theorem wild_ctl_zero_idx_pos {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c)
    (hi : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) ie x.st (i64 0)) :
    ¬ BadInboundsWild F x := by
  rintro ⟨id', fl, t, du, e', idxs, md', c', a, vs, steps, h, -, -, -, hl, hz, -, hall⟩
  rw [hc] at h; cases h
  match vs, hl with
  | [w], _ =>
    have hw :=
      Equiv.Whole.RunHypF3Reach.EvalTo.det hi (hz (DTYPE_Base (DTYPE_I 64), ie) w (by simp))
    subst hw
    exact absurd hall (by decide +kernel)

end Equiv.Whole.F6NoInbExamples
