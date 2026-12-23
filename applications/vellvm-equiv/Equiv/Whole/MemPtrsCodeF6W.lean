import Equiv.Whole.MemPtrsStepF6W
import Equiv.Whole.StepPartsF6

/-!
# `MemPtrsCode6 p F wild` at every `wild`

`MemPtrsCodeF6.MemPtrsCode6 p F wild` is the named premise "one `VStep6` from a reached position
keeps `MemPtrsLive6 … wild`". At `wild := false` glue discharges it by
`StepPartsF6.memPtrsCode6_of_inF6` (`MemPtrsStepF6.memPtrsLive6_step'`). This file discharges it at
every `wild`, so also at the F6 form `wild := true`, where a local or a stored pointer may carry
Vellvm's wildcard provenance (`p.2 = none`, an `inttoptr` result).

The step skeleton and the store case are `MemPtrsStepF6W`. This file adds the copy case and the
assembly:

* `copySrc_mem_headAccessOps`: a `memcpy`/`memmove` source operand (`F6MemTyping.CopySrc`, operand 1)
  is an accessed operand of the head (`F6.headAccessOps`, through `GlueF4.intrAccesses`).
* `copyOk6_ofW`: `MemPtrsStepF6.CopyOk6` at a reached F6 position from `LocalsLiveF6 … wild` and
  `¬ F6.BadWild F x`. At `wild := true` the locals' (L0) admits a source with provenance `none`, and
  Vellvm's `access_allowed none _ = true`, so `owner_not_vonly` would not apply. The source is an
  accessed operand, so `¬ BadWild` gives it one allocation id (`VPtr.aid? ≠ none`; this also excludes
  `some []`), and the locals' (L1) makes that id admissible, hence mapped, hence not Vellvm-only.
* `memPtrsLive6_step'W`: `MemPtrsStepF6.memPtrsLive6_step'` at `wild`, with `¬ F6.BadWild F x`.
* `memPtrsCode6_of_inF6W`: `MemPtrsCode6 p F wild` for every `InF6` program with `F6.NoWildAccess p`
  (RunHypF6's clause 3, the 4th component of `F6.RunHypF6`), and `memPtrsCode6_of_runHypF6W` from
  `RunHypF6` itself.

**The one premise that is new against the `false` discharger** is `F6.NoWildAccess p`. It is not a
binder of `MemPtrsCode6`, so it is a hypothesis of the discharger; glue has it from `RunHypF6`
(`memPtrsCode6_of_runHypF6W`), so the glue gets no new obligation. It is used only by the copy case:
a `memcpy` whose source is a wildcard pointer copies bytes of whatever live block the address hits,
including a Vellvm-only one, so without it the copied bytes are not bounded by `MemPtrsLive6`.

Rule 6: `MemPtrsCodeF6WExamples`.
-/

namespace Equiv.Whole.MemPtrsCodeF6W

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VOnly)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt EvalTo)
open Equiv.Whole.RelF3 (dvAids dvPtrs)
open Equiv.Whole.F6MemTyping
open Equiv.Whole.MemPtrsF6Defs (AdmAid6 MemPtrsLive6)
open Equiv.Whole.MemPtrsStepF6 (AidMetaKept CopyOk6 ArgvFrame)
open Equiv.Whole.MemPtrsStepF6W (StoreOk6W storeOk6_ofW valOk6_of_atomW memPtrsLive6_stepW)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The copy source is an accessed operand -/

/-- **A `memcpy`/`memmove` source operand is in `F6.headAccessOps`**: the head is a call of the
intrinsic (`Corr.memIntr?` is `.memcpy`/`.memmove`, so `GlueF4.headMemIntr` sees it), and
`GlueF4.intrAccesses` lists operand 1 as the read access. -/
theorem copySrc_mem_headAccessOps {x : VPos} {id : instr_id} {dt : dtyp} {n : string}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp} {a : (dtyp × exp dtyp) × List param_attr}
    (hc : x.top.code = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) :: c)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove)
    (ha1 : args[1]? = some a) : a.1 ∈ Equiv.Whole.F6.headAccessOps x := by
  unfold Equiv.Whole.F6.headAccessOps Equiv.Whole.GlueF4.headMemIntr
  apply List.mem_append_right
  rw [hc]
  match args, ha1 with
  | d0 :: a0 :: rest, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rcases hn with hk | hk <;>
      simp [Equiv.Corr.memIntr?, hk, Equiv.Whole.GlueF4.intrAccesses]

/-! ## 2. `CopyOk6` at a reached position, at every `wild` -/

/-- **`CopyOk6` at a reached F6 position, at every `wild`** (`MemPtrsStepF6.copyOk6_of` with the
locals' invariant at `wild` and `¬ F6.BadWild F x`): the source is an F5 atom argument of the call
(`callOkD5`), so it evaluates to its `atomVal5` value; it is an accessed operand
(`copySrc_mem_headAccessOps`), so `¬ BadWild` gives it one allocation id; and that id is admissible
(`valOk6_of_atomW`), hence mapped, hence not Vellvm-only. -/
theorem copyOk6_ofW {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem}
    {ρ : LLVM2Lean.IR.Env} {ex : Option local_id} {wild : Bool}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hW : ¬ Equiv.Whole.F6.BadWild F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem wild) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    CopyOk6 μ F x := by
  rintro sp ⟨id, dt, n, args, anns, md, c, a, hc, hn, ha1, hev⟩
  obtain ⟨d0, hd0, b0, hb0, hi0⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  have hco := (callOkD5_of_inF6' hp hd0 hb0 hi0 ⟨_, _, _, _, rfl⟩).1
  have hargs := (Equiv.Whole.InF5Facts.callOkD5_parts hco).argsOk
  rw [List.all_eq_true] at hargs
  have hmem := List.mem_of_getElem? ha1
  have hacc := copySrc_mem_headAccessOps hc hn ha1
  obtain ⟨⟨t0, e0⟩, attrs⟩ := a
  have hta := hargs _ hmem
  simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hta
  have hv := F6MemTyping.atomVal5_of_vrun _ _ t0 e0 hta.1.2 _ _ _ hev
  -- `¬ BadWild`: the source has one allocation id
  have hne : Equiv.Bridge.VPtr.aid? sp ≠ none := fun h =>
    hW ⟨(t0, e0), sp, hacc, Equiv.Whole.WalkCallF5.evalTo_atom5 hv, h⟩
  have hone : ∃ aid, sp.2 = some [aid] := by
    obtain ⟨sa, pr⟩ := sp
    match pr, hne with
    | some [aid], _ => exact ⟨aid, rfl⟩
    | none, h => exact absurd rfl h
    | some [], h => exact absurd rfl h
    | some (_ :: _ :: _), h => exact absurd rfl h
  obtain ⟨aid, haid⟩ := hone
  have hok := valOk6_of_atomW (wild := wild) hta.1.2 hv hL.1 hL.2.2.1
    (fun y v' hm hy => hAO y v' hy fun he => by
      obtain ⟨d, hd, hbm, hy'⟩ := hex y he
      have := Equiv.Whole.MemPtrsStepF6.head_not_mentions_argv hp hx hc hd hbm hy'
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
      have := this.2 _ hmem
      simp only at this
      rw [hm] at this; exact this rfl) hG
  have hsp : sp ∈ dvPtrs (DVALUE_Base (DVALUE_Pointer sp)) := by simp [dvPtrs]
  obtain ⟨e, he⟩ := Equiv.Whole.MemPtrsStepF6.AdmAid6.mapped
    (hok.2 aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs haid hsp)).1
  exact .inr ⟨aid, haid, Equiv.Bridge.VOnly.not_mapped he⟩

/-! ## 3. The assembly -/

/-- **One `VStep6` keeps `MemPtrsLive6 … wild`, with `StoreOk6W`/`CopyOk6` discharged**
(`MemPtrsStepF6.memPtrsLive6_step'` at `wild`): the store case is `storeOk6_ofW`, the copy case
`copyOk6_ofW` (which reads `¬ F6.BadWild F x`). -/
theorem memPtrsLive6_step'W {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    {μ μ' : MemMap} {mem mem' : Mem} {ρ : LLVM2Lean.IR.Env} {ex : Option local_id} {wild : Bool}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hxy : Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x y) (hB : F6Typing.StoreNoBVAt F x)
    (hW : ¬ Equiv.Whole.F6.BadWild F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem wild) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem wild) : MemPtrsLive6 μ' y mem' wild :=
  memPtrsLive6_stepW hp hx hxy (storeOk6_ofW hp hx hB hL hAO hex hG)
    (copyOk6_ofW hp hx hW hL hAO hex hG) hle hm hg hl h

/-- **`MemPtrsCode6 p F wild` at every `wild`**, for an `InF6` program with `F6.NoWildAccess p`
(the store case reads nothing new; the copy case reads `¬ BadWild` at the reached position). At
`wild := false` this is `StepPartsF6.memPtrsCode6_of_inF6` with one more (unused there) premise. -/
theorem memPtrsCode6_of_inF6W {p : Equiv.Fragment.Prog} {wild : Bool} (hp : Equiv.Fragment.InF6 p)
    (hW : Equiv.Whole.F6.NoWildAccess p) (F : FTab) :
    Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild :=
  fun hx hxy hB hL hAO hex hG hle hm hg hl h =>
    memPtrsLive6_step'W hp hx hxy
      (fun i t e pa a md c v hc he => (Equiv.Whole.StepPartsF6.noBV_code_typing v) ▸
        hB i t e pa a md c v hc he)
      (hW F _ hx) hL hAO hex hG hle hm hg hl h

/-- **`MemPtrsCode6 p F wild` from `RunHypF6`** (its clause 3, `NoWildAccess`): the form glue
consumes, with no premise beyond what glue already holds. -/
theorem memPtrsCode6_of_runHypF6W {p : Equiv.Fragment.Prog} {wild : Bool} (hp : Equiv.Fragment.InF6 p)
    (hrun : Equiv.Whole.F6.RunHypF6 p) (F : FTab) :
    Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild :=
  memPtrsCode6_of_inF6W hp hrun.2.2.2.1 F

end Equiv.Whole.MemPtrsCodeF6W
