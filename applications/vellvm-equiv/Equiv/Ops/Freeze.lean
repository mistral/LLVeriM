import Equiv.Ops.MG
import ITree.Laws
import Equiv.Ops.Result
import Equiv.Bridge.Int
import Vellvm.Semantics.Operations.Freeze
import Vellvm.Semantics.Handlers.Draw
import LLVM2Lean.IR.Sem.Inst
import Vellvm.Semantics.InterpretationStack

/-!
# `freeze` at `Orc.zero`

`select` is proved E1 in `Equiv/Ops/CmpConv.lean` (`select_agree`). This file is
`freeze`.

* Vellvm: `OP_Freeze` → `freeze dt dv` (`Vellvm/Semantics/Denotation.lean:393`,
  `Vellvm/Semantics/Operations/Freeze.lean:83`): poison becomes `draw dt`, a defined scalar is returned as is. The
  interpreter's `DrawE` handler (`Handlers/Draw.lean:38`, `handle_draw`) answers `default_dvalue_of_dtyp dt`
  (`DynamicValues.lean:1391`): `0`, `null`, `+0.0`. `vfreeze` is `freeze` with only that handler
  applied (`interp_draw`), the way the interpreter (`InterpretationStack.lean:119`, `fused_draw`)
  runs it (`interp_draw_h_draw`, `fused_draw_eq`: both answer `Draw` with `handle_draw`);
  `RetsTo t r`: `t` is `r` after finitely many silent steps.
* LLVM2Lean: `.freeze _ a` → `freezeVal` (`LLVM2Lean/IR/Sem/Inst.lean:220`, `:483`; under `third_party/llvm2lean/`): one internal
  choice (`chooseInt`) per scalar leaf, and a poison leaf takes its choice
  (`Val.freezeWith`, `IR/Value/Dyn.lean:457`; `FreezeChoice.ofList`, `Inst.lean:216`); a poison pointer becomes the
  address of its choice without provenance. It reads the oracle, so it is stated with `runMG`
  (`Equiv/Ops/MG.lean`).

## Statements

* `freeze_agree_zero` (**E2**): at a scalar type (`FrzScalar`: `iN`, `ptr`, `float`, `double`), on
  related operands, poison included, at `Orc.zero` and from any state: Vellvm's result and
  LLVM2Lean's are related by `ValRel`. Poison: `0` against the answer `0`; `null` against
  `noprov 0` (`PtrRel.noprovNil`); `+0.0` against the zero bits.
* `freeze_agree_defined` (**E1** on defined operands): both sides return the operand, at every oracle.
* `freeze_poison_int_reach` (**E3** for poison): every value of `iN`, Vellvm's `0` included, is
  LLVM2Lean's at some oracle.
* `freeze_poison_int_gap` (**not E1**, the explicit gap): at every width, some oracle (the answer
  `1`) gives LLVM2Lean a value that Vellvm's result is not related to. This is the `both-allowed`
  value of a `freeze`: LangRef leaves it open; Vellvm's
  interpreter picks `0`, LLVM2Lean's oracle picks any value.

## Composition

`runMG` drops the final state. `freezeVal` advances the `.int` tick once per leaf, even on a defined
operand; whole-program composition (E1/E2 with `InF0fr`) uses the stateful
`freezeVal_run_scalar` (the state after is `bump s .int`), not the `runMG` form.

## Scope

* F0 with `freeze` (`InF0fr`, `Equiv/Fragment.lean`) freezes integer atoms only; `FrzScalar` covers
  them, and pointers and `float`/`double`.
* Not here: other float types (Vellvm's `default_dvalue_of_dtyp` raises an error: no claim), byte
  types `bN` (frozen per bit on both sides), aggregates and vectors).
-/

namespace Equiv.Ops

open Equiv.Bridge
open ITree
open Vellvm.Semantics.Operations.Freeze (freeze freeze_base)
open Vellvm.Semantics.LLVMEvents (DrawE FailureE OOME UBE draw EOU_to_itree)
open Vellvm.Semantics.Handlers.Draw (interp_draw)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base default_dvalue_of_dtyp)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open LLVM2Lean.IR (Val PVal PPtr MG StG LHeap freezeVal FreezeChoice)

attribute [local instance] IPZ IPZTheory

/-- The events left after the draw handler: Vellvm's failure, out of memory, UB. -/
abbrev FreezeE := void1 +' (FailureE +' OOME +' UBE)

/-- **Vellvm's `freeze`**, with the interpreter's draw handler (`0`, `null`, `+0.0`). -/
def vfreeze (dt : dtyp) (v : dvalue) : itree FreezeE dvalue :=
  interp_draw (E := void1) (G := FailureE +' OOME +' UBE) (freeze dt v)

section Handler
variable [Vellvm.Semantics.Interfaces.Params.Params]
open Vellvm.Semantics.Handlers.Draw (interp_draw_h handle_draw)
open Vellvm.Semantics.InterpretationStack (fused_draw FusedS)

/-- `vfreeze`'s handler (`interp_draw_h`) answers a `Draw` event with `handle_draw`. -/
theorem interp_draw_h_draw {E G : Type → Type} [FailureE -< G] [OOME -< G] [UBE -< G] {T : Type}
    (e : DrawE T) : interp_draw_h (E := E) (G := G) (sum1.inr1 (sum1.inl1 e)) = handle_draw e := rfl

/-- The interpreter's handler (`fused_draw`, `InterpretationStack.lean:119`) answers a `Draw` event
with the same `handle_draw`, leaving the state unchanged: the two agree on `Draw`. -/
theorem fused_draw_eq {T : Type} (e : DrawE T) (s : FusedS) :
    fused_draw e s = ITree.bind (handle_draw e) (fun r => Ret (s, r)) := rfl
end Handler

/-- `n` silent steps before `t`. -/
def taus {E : Type → Type} {R : Type} : Nat → itree E R → itree E R
  | 0, t => t
  | n + 1, t => Tau (taus n t)

/-- `t` returns `r` after finitely many silent steps, with no event. -/
def RetsTo {E : Type → Type} {R : Type} (t : itree E R) (r : R) : Prop := ∃ n, t = taus n (Ret r)

/-- The scalar types of this file: `iN`, `ptr`, `float`, `double`. -/
inductive FrzScalar : dtyp → Prop
  | int (sz : positive) : FrzScalar (.DTYPE_Base (.DTYPE_I sz))
  | ptr : FrzScalar (.DTYPE_Base .DTYPE_Pointer)
  | float : FrzScalar (.DTYPE_Base (.DTYPE_FP .FP_float))
  | double : FrzScalar (.DTYPE_Base (.DTYPE_FP .FP_double))

/-! ## Vellvm -/

/-- Vellvm's `freeze poison` is the draw handler's answer, after one silent step. -/
theorem vfreeze_poison (dt : dtyp) (r : dvalue) (h : default_dvalue_of_dtyp dt = .raise_ret r) :
    vfreeze dt (.DVALUE_Base .DVALUE_Poison) = Tau (Ret r) := by
  simp only [vfreeze, freeze, freeze.freeze_h, freeze_base, interp_draw, draw, ITree.trigger,
    ITree.interp_vis, ITree.interp_ret]
  show ITree.bind (EOU_to_itree (default_dvalue_of_dtyp dt)) _ = _
  rw [h]; exact ITree.bind_ret_l _ _

/-- Vellvm's `freeze` of a scalar that is neither poison nor a byte value is that value. -/
theorem vfreeze_nonpoison (dt : dtyp) (b : dvalue_base) (hp : b ≠ .DVALUE_Poison)
    (hb : ∀ sz bs, b ≠ .DVALUE_B sz bs) :
    vfreeze dt (.DVALUE_Base b) = Ret (.DVALUE_Base b) := by
  cases b <;> first
    | exact absurd rfl hp
    | exact absurd rfl (hb _ _)
    | (simp only [vfreeze, freeze, freeze.freeze_h, freeze_base, interp_draw]
       show interp _ (ITree.map _ (Ret _)) = _
       simp)

/-! ## LLVM2Lean -/

section L
variable {H : Type} [LHeap H]

/-- LLVM2Lean's `freeze` of a value with one scalar leaf: one internal choice, read at the
internal counter. -/
theorem freezeVal_run_scalar (x : Val) (hx : x.leaves = 1) (o : FVM.Orc) (s : StG H) :
    (freezeVal (H := H) x).run o s
      = .ret [] (.ok (x.freezeWith (FreezeChoice.ofList [o.int (FVM.HasTicks.tick s .int)]) 0).1,
          FVM.HasTicks.bump s .int) := by
  unfold freezeVal; rw [hx]; rfl

theorem runMG_freezeVal_scalar (x : Val) (hx : x.leaves = 1) (o : FVM.Orc) (s : StG H) :
    runMG o (freezeVal (H := H) x) s
      = .ok (x.freezeWith (FreezeChoice.ofList [o.int (FVM.HasTicks.tick s .int)]) 0).1 := by
  unfold runMG; rw [freezeVal_run_scalar x hx]

end L

/-! ## The E2 statement at `Orc.zero` -/

/-- A returning tree returns one value. -/
theorem taus_ret_inj {E : Type → Type} {R : Type} : ∀ (n m : Nat) (r r' : R),
    (taus n (Ret r) : itree E R) = taus m (Ret r') → r = r'
  | 0, 0, r, r', h => by
    have := congrArg observe h; simp only [taus, observe_Ret] at this; cases this; rfl
  | n + 1, 0, r, r', h => by
    have := congrArg observe h; simp only [taus, observe_Ret, observe_Tau] at this; cases this
  | 0, m + 1, r, r', h => by
    have := congrArg observe h; simp only [taus, observe_Ret, observe_Tau] at this; cases this
  | n + 1, m + 1, r, r', h => by
    have := congrArg observe h; simp only [taus, observe_Tau] at this
    injection this with h'
    exact taus_ret_inj n m r r' h'

theorem RetsTo.unique {E : Type → Type} {R : Type} {t : itree E R} {r r' : R}
    (h : RetsTo t r) (h' : RetsTo t r') : r = r' := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨m, hm⟩ := h'; exact taus_ret_inj n m r r' hm

section E2
variable {H : Type} [LHeap H]

/-- **E2: `freeze` agrees at `Orc.zero`** on scalars, poison included. -/
theorem freeze_agree_zero (ι : PtrMap) {dt : dtyp} (hs : FrzScalar dt) {v : dvalue} {x : Val}
    (h : ValRel ι dt v x) (s : StG H) :
    ∃ r x', RetsTo (vfreeze dt v) r ∧ runMG FVM.Orc.zero (freezeVal (H := H) x) s = .ok x' ∧
      ValRel ι dt r x' := by
  cases h with
  | int sz i =>
    refine ⟨_, _, ⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _, ?_⟩
    exact .int sz i
  | float f =>
    refine ⟨_, _, ⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _, ?_⟩
    exact .float f
  | double f =>
    refine ⟨_, _, ⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _, ?_⟩
    exact .double f
  | ptr p q hpq =>
    refine ⟨_, _, ⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _, ?_⟩
    cases q with
    | poison => exact absurd hpq (PtrRel.not_poison ι p)
    | _ => exact .ptr _ _ hpq
  | none => cases hs
  | struct => cases hs
  | arr => cases hs
  | vec => cases hs
  | poison _ t ht =>
    cases hs with
    | int sz =>
      cases ht
      refine ⟨_, _, ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩,
        runMG_freezeVal_scalar _ rfl _ _, ?_⟩
      have e : Equiv.Bridge.Int.toBV sz (Vellvm.Numeric.Integers.repr sz 0) = BitVec.ofNat sz.toNat 0 := by
        have := Equiv.Bridge.Int.toBV_repr sz 0
        exact this.trans (by simp)
      have := ValRel.int (ι := ι) sz (Vellvm.Numeric.Integers.repr sz 0)
      rw [e] at this
      exact this
    | ptr =>
      cases ht
      refine ⟨_, _, ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩,
        runMG_freezeVal_scalar _ rfl _ _, ?_⟩
      exact .ptr _ _ (.noprovNil 0 none false)
    | float =>
      cases ht
      refine ⟨_, _, ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩,
        runMG_freezeVal_scalar _ rfl _ _, ?_⟩
      exact .float _
    | double =>
      cases ht
      refine ⟨_, _, ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩,
        runMG_freezeVal_scalar _ rfl _ _, ?_⟩
      exact .double _

/-- **E1 on defined operands**: a defined scalar is unchanged by `freeze` on both sides, at every
oracle. -/
theorem freeze_agree_defined (ι : PtrMap) {dt : dtyp} (hs : FrzScalar dt) {v : dvalue} {x : Val}
    (h : ValRel ι dt v x) (hp : v ≠ .DVALUE_Base .DVALUE_Poison) (o : FVM.Orc) (s : StG H) :
    RetsTo (vfreeze dt v) v ∧ runMG o (freezeVal (H := H) x) s = .ok x := by
  cases h with
  | int sz i => exact ⟨⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _⟩
  | float f => exact ⟨⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _⟩
  | double f => exact ⟨⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, runMG_freezeVal_scalar _ rfl _ _⟩
  | ptr p q hpq =>
    refine ⟨⟨0, vfreeze_nonpoison _ _ nofun nofun⟩, ?_⟩
    rw [runMG_freezeVal_scalar _ rfl]
    cases q with
    | poison => exact absurd hpq (PtrRel.not_poison ι p)
    | _ => rfl
  | none => cases hs
  | struct => cases hs
  | arr => cases hs
  | vec => cases hs
  | poison => exact absurd rfl hp

/-- **LLVM2Lean's `freeze poison` at an integer type reaches every value** (one oracle per value):
the E3 direction holds, Vellvm's `0` included. -/
theorem freeze_poison_int_reach (sz : positive) (b : BitVec sz.toNat) (s : StG H) :
    ∃ o, runMG o (freezeVal (H := H) (.int sz.toNat .poison)) s = .ok (.int sz.toNat (.val b)) :=
  ⟨⟨fun _ => b.toNat, fun _ => 0⟩, by
    rw [runMG_freezeVal_scalar _ rfl]
    simp [LLVM2Lean.IR.Val.freezeWith, FreezeChoice.ofList]⟩

/-- **The E1 gap**: at every integer width, some oracle makes LLVM2Lean's `freeze poison` differ
from Vellvm's (the answer `1`, so the value `1`, against Vellvm's `0`). So `freeze` of poison is E2
(`freeze_agree_zero`) and E3 (`freeze_poison_int_reach`), not E1. -/
theorem freeze_poison_int_gap (ι : PtrMap) (sz : positive) (s : StG H) :
    ∃ o x', runMG o (freezeVal (H := H) (.int sz.toNat .poison)) s = .ok x' ∧
      ∀ r, RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base .DVALUE_Poison)) r →
        ¬ ValRel ι (.DTYPE_Base (.DTYPE_I sz)) r x' := by
  obtain ⟨o, ho⟩ := freeze_poison_int_reach (H := H) sz 1 s
  refine ⟨o, _, ho, fun r hr hrel => ?_⟩
  have h0 : RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base .DVALUE_Poison))
      (.DVALUE_Base (.DVALUE_I sz (Vellvm.Numeric.Integers.repr sz 0))) :=
    ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩
  rw [RetsTo.unique hr h0, ValRel.int_iff] at hrel
  have e : Equiv.Bridge.Int.toBV sz (Vellvm.Numeric.Integers.repr sz 0) = 0 :=
    (Equiv.Bridge.Int.toBV_repr sz 0).trans (by simp)
  rw [e] at hrel
  injection hrel with _ hv
  have := congrArg BitVec.toNat (LLVM2Lean.IR.PVal.val.inj hv)
  have hpos : 0 < sz.toNat := sz.toNat_pos
  have h1 : 1 % 2 ^ sz.toNat = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp [h1] at this

end E2

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
variable {H : Type} [LHeap H]

/-- `corpus/stage0/fidelity/freezepoison.ll` (`%f = freeze i32 poison`): at `Orc.zero` LLVM2Lean's
`%f` is `0`, Vellvm's is `0`, and they are related (so `and i32 %f, 7` is `0` on both sides). -/
example (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.int 32 .poison)) s = .ok (.int 32 (.val 0)) ∧
    RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I 32)) (.DVALUE_Base .DVALUE_Poison))
      (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))) ∧
    ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))) (.int 32 (.val 0)) :=
  ⟨by rw [runMG_freezeVal_scalar _ rfl]; rfl,
   ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩, by decide⟩

/-- The statement instantiated on `freezepoison.ll`. -/
example (s : StG H) : ∃ r x', RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I 32)) (.DVALUE_Base .DVALUE_Poison)) r ∧
    runMG FVM.Orc.zero (freezeVal (H := H) (.int 32 .poison)) s = .ok x' ∧
    ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32)) r x' :=
  freeze_agree_zero PtrMap.empty (.int 32) (.poison _ _ rfl) s

/-- Mutation (the oracle): at the oracle answering `5`, LLVM2Lean's `freeze i32 poison` is `5`, which
is not Vellvm's `0`: E2 holds at `Orc.zero` only. -/
example (s : StG H) :
    runMG ⟨fun _ => 5, fun _ => 0⟩ (freezeVal (H := H) (.int 32 .poison)) s = .ok (.int 32 (.val 5)) ∧
    ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_I 32))
      (.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))) (.int 32 (.val 5)) :=
  ⟨by rw [runMG_freezeVal_scalar _ rfl]; rfl, by decide⟩

/-- `corpus/stage0/fidelity/freeze.ll` (`%a = add nsw i32 2147483647, 1`, poison; `freeze i32 %a`):
the same as `freezepoison.ll` once `%a` is poison on both sides (`arith_agree_int`). A defined operand
(`freeze i8 %a` of `coverage/flags_poison.ll` on a non-poison flag result) is unchanged at every
oracle: -/
example (o : FVM.Orc) (s : StG H) :
    runMG o (freezeVal (H := H) (.int 8 (.val 42))) s = .ok (.int 8 (.val 42)) ∧
    RetsTo (vfreeze (.DTYPE_Base (.DTYPE_I 8))
      (.DVALUE_Base (.DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 42))))
      (.DVALUE_Base (.DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 42))) :=
  have h := freeze_agree_defined (H := H) PtrMap.empty (.int 8)
    (.int 8 (Vellvm.Numeric.Integers.repr 8 42)) nofun o s
  ⟨h.2, h.1⟩

/-- Mutation (the operand): a defined operand is not frozen to `0`. -/
example (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.int 8 (.val 42))) s ≠ .ok (.int 8 (.val 0)) := by
  rw [runMG_freezeVal_scalar _ rfl]; intro h; cases h

/-- A poison pointer: Vellvm's `null` (address `0`, empty provenance) against LLVM2Lean's address `0`
without provenance, related by `PtrRel.noprovNil`. -/
example (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.ptr .poison)) s = .ok (.ptr (.noprov 0)) := by
  rw [runMG_freezeVal_scalar _ rfl]; rfl

/-- `float`/`double` poison: Vellvm's default is `+0.0`
(`to_double Float32.zero`, `DynamicValues.lean:1380`); LLVM2Lean's frozen `double` is the bits `0` at
`Orc.zero`; they are related. -/
example (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.int 64 .poison)) s = .ok (.int 64 (.val 0)) ∧
    RetsTo (vfreeze (.DTYPE_Base (.DTYPE_FP .FP_double)) (.DVALUE_Base .DVALUE_Poison))
      (.DVALUE_Base (.DVALUE_Double (Vellvm.Numeric.Floats.Float32.to_double Vellvm.Numeric.Floats.Float32.zero))) ∧
    ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
      (.DVALUE_Base (.DVALUE_Double (Vellvm.Numeric.Floats.Float32.to_double Vellvm.Numeric.Floats.Float32.zero)))
      (.int 64 (.val 0)) :=
  ⟨by rw [runMG_freezeVal_scalar _ rfl]; rfl,
   ⟨1, vfreeze_poison _ _ (by rw [default_dvalue_of_dtyp]; rfl)⟩, by decide +kernel⟩

/-- Mutation (the sign of the FP default): Vellvm's `+0.0` is not related to the bits of `-0.0`
(`0x8000000000000000`). -/
example :
    ¬ ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_double))
      (.DVALUE_Base (.DVALUE_Double (Vellvm.Numeric.Floats.Float32.to_double Vellvm.Numeric.Floats.Float32.zero)))
      (.int 64 (.val 0x8000000000000000#64)) := by decide +kernel

/-- `float` poison: `+0.0` against the 32 zero bits. -/
example (s : StG H) :
    runMG FVM.Orc.zero (freezeVal (H := H) (.int 32 .poison)) s = .ok (.int 32 (.val 0)) ∧
    ValRel PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_float))
      (.DVALUE_Base (.DVALUE_Float Vellvm.Numeric.Floats.Float32.zero)) (.int 32 (.val 0)) :=
  ⟨by rw [runMG_freezeVal_scalar _ rfl]; rfl, by decide +kernel⟩

end Examples

end Equiv.Ops