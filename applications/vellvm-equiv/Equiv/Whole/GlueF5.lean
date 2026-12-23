import Equiv.Whole.FnF4RunHypNoMem
import Equiv.Sim.InstrFloat
import Equiv.Corr.ScalarParamsF5

/-!
# The pieces of `equiv_F5`'s statement

* F5's parameter condition `Corr.scalarParamsD5` is in `Corr/ScalarParamsF5.lean` (`sigF5L` reads it
  too).
* `itofpFits_of_opF5`: the `uitofp`/`sitofp` operands that `opF5` admits (from at most 32 bits to
  `float`, at most 64 to `double`) are in the range Vellvm converts. So `Sim.ItofpFits` (D-0033)
  holds for every F5 program, and `equiv_F5` needs no run hypothesis for it.
* `callFreeD` and `runHypF4_callFree`: on a program with no call at all and no memory
  instruction (`quietD`), `GlueF4.RunHypF4` holds. All eleven F5 corpus pairs are such programs
  (`ExamplesRunF5F6`), which gives the rule-6 instances of `equiv_F5`'s run hypothesis.
-/

set_option autoImplicit false

namespace Equiv.Whole.GlueF5

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.DynamicValues
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Whole.FnF4
open Equiv.Whole.RunHypF3NoMem (mem_of_find_ocfg_map)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## D-0033 is outside F5 -/

/-- **`opF5`'s integer-to-float conversions are in Vellvm's range** (D-0033): a `w`-bit operand
with `w ≤ 32` (to `float`) or `w ≤ 64` (to `double`) is never one `D0033.disagrees` flags. -/
theorem not_disagrees (signed dbl : Bool) (sz : positive)
    (i : Vellvm.Numeric.Integers.bit_int sz) (hw : sz.toNat ≤ (if dbl then 64 else 32)) :
    Equiv.Differences.D0033.disagrees signed dbl (Equiv.Ops.FConv.intOf signed sz i) = false := by
  have hr := Equiv.Ops.FConv.inRange_intOf signed sz i
  have hp := Pos.toNat_pos sz
  generalize Equiv.Ops.FConv.intOf signed sz i = x at hr
  generalize hk : (if dbl then 64 else 32) = k at hw
  have hk1 : 1 ≤ k := by cases dbl <;> simp at hk <;> omega
  unfold Equiv.Differences.D0033.disagrees
  simp only [hk]
  have hpow : ∀ a b : Nat, a ≤ b → (2:Int)^a ≤ 2^b := fun a b h => by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    exact_mod_cast this
  cases signed
  · simp only [Equiv.Differences.D0033.InRange, Bool.false_eq_true, ite_false] at hr ⊢
    have := hpow _ _ hw
    simp only [decide_eq_false_iff_not]; omega
  · simp only [Equiv.Differences.D0033.InRange, ite_true] at hr ⊢
    have := hpow _ _ (show sz.toNat - 1 ≤ k - 1 by omega)
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- **`ItofpFits` on F5's operands**: for an `iN` operand with `N ≤ 32` (to `float`) or `N ≤ 64`
(to `double`), `Sim.ItofpFits` holds whatever `nneg`. -/
theorem itofpFits_of_width (signed nneg dbl : Bool) (sz : positive)
    (i : Vellvm.Numeric.Integers.bit_int sz) (hw : sz.toNat ≤ (if dbl then 64 else 32)) :
    Equiv.Sim.InstrFloat.ItofpFits signed nneg dbl (.DVALUE_Base (.DVALUE_I sz i)) :=
  .inr (not_disagrees signed dbl sz i hw)

/-! ## The run hypotheses of a call-free program -/

/-- `i` is not a `call` (`RunHypF3.isCall`). -/
def callFreeI (i : VInstrT) : Bool := !isCall i

/-- **The decider**: no instruction of any block of any definition of `q` is a `call`. -/
def callFreeD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun df => (blks (df_instrs df)).all fun b => b.blk_code.all callFreeI

/-- A frame whose code, and the code of every block of its block map, is call-free. -/
def FrmC (fr : VFrm) : Prop :=
  (∀ i ∈ fr.code, callFreeI i = true) ∧
    ∀ tgt b, RM.find tgt fr.bmap = some b → ∀ i ∈ b.blk_code, callFreeI i = true

/-- The invariant: the top frame and every caller's frame are `FrmC`. -/
def InvC (x : VPos) : Prop := FrmC x.top ∧ ∀ c ∈ x.callers, FrmC c.frm

theorem frmC_entry {q : mcfg dtyp} (hq : callFreeD q = true) {df : definition dtyp (cfg dtyp)}
    (hdf : df ∈ q.m_definitions) {b0 : block dtyp}
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) : FrmC (entryFrm df b0 va) := by
  have hdf' := List.all_eq_true.1 hq df hdf
  have hb : ∀ b ∈ blks (df_instrs df), ∀ i ∈ b.blk_code, callFreeI i = true :=
    fun b hb i hi => List.all_eq_true.1 (List.all_eq_true.1 hdf' b hb) i hi
  exact ⟨hb b0 (mem_of_find_ocfg_map hb0), fun tgt b h => hb b (mem_of_find_ocfg_map h)⟩

theorem invC_vstep {q : mcfg dtyp} {F : FTab} (_hq : callFreeD q = true) {x y : VPos}
    (hx : InvC x) (h : VStep q F x y) : InvC y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | instr fr i c cs s s' log log' hc _ _ _ =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall _ _ hdf _ hb0 =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    have := hc0 i List.mem_cons_self
    simp [callFreeI, hcall] at this
  | jump fr cs s s' s'' log tgt b _ _ hf _ =>
    simp only at hc0 hm0 hcs ⊢
    exact ⟨⟨hm0 tgt b hf, hm0⟩, hcs⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    simp only at hcs ⊢
    exact ⟨hcs c List.mem_cons_self, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩

theorem invC_lib {F : FTab} {x y : VPos} (hx : InvC x) (h : LibCallStep F x y) : InvC y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | intr fr i c cs s s' log log' n hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩

theorem invC_steps4 {q : mcfg dtyp} {F : FTab} (hq : callFreeD q = true) {x y : VPos}
    (hx : InvC x) (h : VSteps4 q F x y) : InvC y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih =>
    exact ih (h1.1.elim (fun h => invC_vstep hq hx h.1) (fun h => invC_lib hx h.1))

/-- The entry of a call of a definition is `InvC`. -/
theorem invC_fnEntry {q : mcfg dtyp} (hq : callFreeD q = true) {F : FTab} {f : String} {fv : dvalue}
    {a : List (dtyp × dvalue)} {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    {x : VPos} (h : VFnEntry q F f fv a s0 x) : InvC x := by
  obtain ⟨df, b0, -, -, -, -, -, hdf, -, -, hb, -, -, -, rfl⟩ := h
  exact ⟨frmC_entry hq hdf hb _, by simp⟩

/-- **Every position of `@main`'s run of a call-free program satisfies `InvC`.** -/
theorem reach4_invC {p : Equiv.Fragment.Prog} (hq : callFreeD (Equiv.Corr.lower p) = true)
    {F : FTab} {x : VPos} (h : Reach4 p F x) : InvC x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -⟩ := h
  exact invC_steps4 hq (invC_fnEntry (f := "main") hq he) hs

/-- **`PutsDefined` of a call-free program**: no `puts` is ever at the head. -/
theorem putsDefined_callFree {p : Equiv.Fragment.Prog}
    (hq : callFreeD (Equiv.Corr.lower p) = true) : PutsDefined p := by
  intro F x hx
  have hI := reach4_invC hq hx
  have hnc : ∀ i c, x.top.code = i :: c → isCall i = false := fun i c h => by
    have := hI.1.1 i (by rw [h]; exact List.mem_cons_self)
    simpa [callFreeI] using this
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩
  have := hnc _ _ h; simp [isCall] at this

/-- **`RunHypF4` of a quiet, call-free program** (every F5 corpus pair). For a program with calls
of defined functions, see `ExamplesRunF5Call.runHypF4_defCalls` (`quietD` + `defCallsD`). -/
theorem runHypF4_callFree {p : Equiv.Fragment.Prog} (hq : FnF4RunHypNoMem.quietD (Equiv.Corr.lower p) = true)
    (hc : callFreeD (Equiv.Corr.lower p) = true) : RunHypF4 p :=
  FnF4RunHypNoMem.runHypF4_quiet hq (putsDefined_callFree hc)

end Equiv.Whole.GlueF5
