import Equiv.Whole.RelF6ReadersAAExamples
import Equiv.Whole.RelF6AdCarryExamples

/-!
# Rule 6 for the icmp sink choices of the relocation route

The relocation route (`RelF6.AdAA R K`: `AddrAgreeExcept (ArgvAid ∨ R) ∧ RelocAgree R K`) places a
relocated allocation's block at Vellvm's base plus `K`. NoRelocObs makes a pointer
`icmp` of a relocated operand a sink, with one exemption: `icmp p, p` (the same operand twice). It keeps
`icmp p, null` a sink. This file is the evidence for both choices, at the state of
`AddrExceptExamples` (allocation `3 ∈ R`, Vellvm base `24`, `malloc` block `1` at LLVM2Lean address
`24 + K`, `K = 2^46 + 2^34 + 8`).

* **Counterexample** `icmp_eq_null_reloc` (why `null` stays a sink): the Vellvm pointer `pW` of
  allocation `3` at address `2^64 - K` (a non-`inbounds` `getelementptr` off the base reaches it)
  is related (`PtrRel.alloc`) to block `1` at offset `2^64 - K - 24`, whose LLVM2Lean address is
  `(24 + K) + (2^64 - K - 24) mod 2^64 = 0`. Vellvm's `icmp eq pW, null` gives `false`, LLVM2Lean's
  gives `true`, and no outcome of `icmp_ptr_agree`'s conclusion holds there. The route's invariant
  `AdAA R K` holds, `NotExemptVal` fails at `pW`, and so does `AddrAgreeAt`: the comparison against
  `null` needs the same premise as any other pointer `icmp`.
* **Counterexample** `icmp_slt_null_reloc`: the same at `pS`, address `2^63 - K`: Vellvm's
  `icmp slt pS, null` is `false` (`2^63 - K` is positive as a signed 64-bit value), LLVM2Lean's is
  `true` (its address is `2^63`, negative). A signed order against `null` is not exempt either.
* **Positive instance** `icmp_self_wrap` (why `icmp p, p` is exempt): at the same state and the same
  relocated operand `pW`, `ReadersAA.icmp_ptr_self_agree` (no address premise) gives
  agreement for every predicate, with and without `samesign`; at `eq` both sides give `true`
  (`icmp_eq_self_wrap`).

These are the state-level forms. The whole-program versions are `icmp_null_wrap.ll` and
`icmp_slt_wrap.ll`: under `c + relocK`, Vellvm returns `0` and LLVM2Lean `1`.

**Status:** proved, by `decide +kernel` and `rfl` (no `native_decide`, no `sorry`).
-/

namespace Equiv.Whole.RelF6.AAIcmpNullExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.AddrExceptExamples (K R μR heapAt route_ok)
open Equiv.Whole.RelF6.AdCarryExamples (aa_ok)
open Equiv.Whole.RelF6.ReadersAAExamples (nullBlk_heapAt mapped_μR nolab_μR)
open Equiv.Whole.RelF6.ReadersAA (icmp_ptr_self_agree)
open Equiv.Ops.PtrIntAgree (AddrAgreeAt OkOrNoClaim ptrIcmp_run_plain eval_icmp_ptr)
open Equiv.Sim.InstrF6Ptr (NotExemptVal)
open LLVM2Lean.IR (Mem PPtr Ptr ICmpPred Who St Val M)
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open FVM
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

local instance : Who := Who.main

/-- LLVM2Lean's state: the route's memory, block `1` at `24 + K`. -/
def sR : St := { mem := heapAt (24 + K) }

/-- A Vellvm pointer of the relocated allocation `3` at address `a`. -/
def pAt (a : Int) : VPtr := (Z.ofInt a, some [N.ofNat 3])

/-- LLVM2Lean's pointer related to `pAt a` (`PtrRel.alloc`: block `1`, offset `a - 24`). -/
def qAt (a : Int) : Ptr := ⟨1, BitVec.ofInt 64 ((Z.ofInt a).toInt - (Z.ofInt 24).toInt), []⟩

theorem rel_qAt (a : Int) : PtrRel μR.ι (pAt a) (.val (qAt a)) :=
  .alloc _ _ _ _ (by decide +kernel)

/-- Vellvm's null pointer and LLVM2Lean's (`PtrRel.nullBlock`). -/
def nV : VPtr := (Z.ofInt 0, some [])

/-- LLVM2Lean's null pointer: block `0`, offset `0`. -/
def nL : Ptr := ⟨0, 0, []⟩

theorem rel_null : PtrRel μR.ι nV (.val nL) := .nullBlock (Z.ofInt 0)

/-- The wrapping address: `2^64 - K`. -/
def aW : Int := 2 ^ 64 - K

/-- The sign-flipping address: `2^63 - K`. -/
def aS : Int := 2 ^ 63 - K

/-- The relocated operand at `2^64 - K`. -/
abbrev pW : VPtr := pAt aW

/-- The relocated operand at `2^63 - K`. -/
abbrev pS : VPtr := pAt aS

/-- LLVM2Lean's run of a pointer `icmp` on two `.val` pointers of the route state, through
`ptrIcmp_run_plain` (no `unnamed_addr` block, no label). -/
theorem icmp_run (c : ICmpPred) (ss : Bool) (q₁ q₂ : Ptr) (o : Orc) (h₁ : q₁.tags = [])
    (h₂ : q₂.tags = []) (hl₁ : (PPtr.val q₁).labelOff? sR.mem = none)
    (hl₂ : (PPtr.val q₂).labelOff? sR.mem = none)
    (hu : (((PPtr.val q₁).unnamedF (sR.mem.fixedP (.val q₁)) &&
          !((PPtr.val q₂).addr? sR.mem == some 0)) ||
        ((PPtr.val q₂).unnamedF (sR.mem.fixedP (.val q₂)) &&
          !((PPtr.val q₁).addr? sR.mem == some 0))) = false) :
    (LLVM2Lean.IR.icmpVal c ss .ptr (.ptr (.val q₁)) (.ptr (.val q₂)) : M Val).run o sR =
      .ret [] (.ok (.int 1 (match (PPtr.val q₁).addr? sR.mem, (PPtr.val q₂).addr? sR.mem with
        | some x, some y => c.eval ss (.val x) (.val y)
        | _, _ => .poison)), sR) := by
  have hP := ptrIcmp_run_plain c ss (.val q₁) (.val q₂) o sR h₁ h₂ hl₁ hl₂
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hP
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  simp only [LLVM2Lean.IR.icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
  rfl

/-! ## The route's premises at the operands -/

/-- The relocated operand is not exempt-free: its allocation `3` is in `ArgvAid ∨ R`. -/
theorem not_notExempt (a : Int) :
    ¬ NotExemptVal (fun x => ArgvAid x ∨ R x) (DVALUE_Base (DVALUE_Pointer (pAt a))) :=
  fun h => h (pAt a) (N.ofNat 3) rfl rfl (.inr rfl)

/-- `AddrAgreeAt` fails at the relocated operand (Vellvm base `24`, block at `24 + K`). -/
theorem not_addrAt (a : Int) : ¬ AddrAgreeAt μR.ι sR.mem (pAt a) := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl
  revert this; decide +kernel

/-- LLVM2Lean's address of `qAt aW` is `0`: `(24 + K) + (2^64 - K - 24)` wraps. -/
theorem addr_qW : (PPtr.val (qAt aW)).addr? sR.mem = some 0 := by decide +kernel

/-- LLVM2Lean's address of `qAt aS` is `2^63`. -/
theorem addr_qS : (PPtr.val (qAt aS)).addr? sR.mem = some (BitVec.ofNat 64 (2 ^ 63)) := by
  decide +kernel

/-- LLVM2Lean's address of `null` is `0`. -/
theorem addr_nL : (PPtr.val nL).addr? sR.mem = some 0 := by decide +kernel

/-- Neither operand of the route's comparisons is in an `unnamed_addr` block. -/
theorem nounnamed (a b : Int) :
    (((PPtr.val (qAt a)).unnamedF (sR.mem.fixedP (.val (qAt a))) &&
        !((PPtr.val nL).addr? sR.mem == some 0)) ||
      ((PPtr.val nL).unnamedF (sR.mem.fixedP (.val nL)) &&
        !((PPtr.val (qAt a)).addr? sR.mem == some 0))) = false ∧
    (((PPtr.val (qAt a)).unnamedF (sR.mem.fixedP (.val (qAt a))) &&
        !((PPtr.val (qAt b)).addr? sR.mem == some 0)) ||
      ((PPtr.val (qAt b)).unnamedF (sR.mem.fixedP (.val (qAt b))) &&
        !((PPtr.val (qAt a)).addr? sR.mem == some 0))) = false := by
  constructor <;> rfl

/-- Vellvm's address of `pW` is not `0` modulo `2^64`. -/
theorem vaddr_pW : BitVec.ofInt 64 pW.1.toInt ≠ 0 := by decide +kernel

/-! ## (a) Counterexamples: `icmp` against `null` of a relocated pointer -/

/-- The `icmp` of `pAt a` and `null` disagrees: Vellvm gives `vV`, LLVM2Lean `.ok (.int 1 vL)` at an
unchanged state, and no outcome of `icmp_ptr_agree`'s conclusion holds. -/
def Disagree (c : Vellvm.Syntax.LLVMAst.icmp) (a : Int) (vV vL : LLVM2Lean.IR.PVal 1) : Prop :=
  Vellvm.Semantics.Operations.Compare.eval_icmp false c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base (DVALUE_Pointer (pAt a))) (DVALUE_Base (DVALUE_Pointer nV)) =
    pure (DVALUE_Base (toDvb 1 vV)) ∧
  (LLVM2Lean.IR.icmpVal (icmpPred c) false .ptr (.ptr (.val (qAt a))) (.ptr (.val nL)) : M Val).run
      (Orc.zero) sR = .ret [] (.ok (.int 1 vL), sR) ∧
  ¬ ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp false c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base (DVALUE_Pointer (pAt a))) (DVALUE_Base (DVALUE_Pointer nV)) = pure vres ∧
    ∃ x, (LLVM2Lean.IR.icmpVal (icmpPred c) false .ptr (.ptr (.val (qAt a))) (.ptr (.val nL)) :
        M Val).run Orc.zero sR = .ret [] (x, sR) ∧ OkOrNoClaim μR.ι (DTYPE_Base (DTYPE_I 1)) vres x

theorem disagree_of {c : Vellvm.Syntax.LLVMAst.icmp} {a : Int} {vV vL : LLVM2Lean.IR.PVal 1}
    (hV : Vellvm.Semantics.Operations.Compare.eval_icmp false c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base (DVALUE_Pointer (pAt a))) (DVALUE_Base (DVALUE_Pointer nV)) =
      pure (DVALUE_Base (toDvb 1 vV)))
    (hL : (LLVM2Lean.IR.icmpVal (icmpPred c) false .ptr (.ptr (.val (qAt a))) (.ptr (.val nL)) :
      M Val).run Orc.zero sR = .ret [] (.ok (.int 1 vL), sR))
    (hne : ¬ ValRel μR.ι (DTYPE_Base (DTYPE_I 1)) (DVALUE_Base (toDvb 1 vV)) (.int 1 vL)) :
    Disagree c a vV vL := by
  refine ⟨hV, hL, ?_⟩
  rintro ⟨vres, hv, x, hx, hok⟩
  rw [hV] at hv
  cases hv
  rw [hL] at hx
  cases hx
  exact hne hok

/-- **Counterexample (`icmp eq`, null)**: on the route state, where `AdAA R K` holds, the relocated
pointer `pW` (Vellvm address `2^64 - K`) and LLVM2Lean's related pointer (address `0`) give
different answers to `icmp eq p, null`: Vellvm `false`, LLVM2Lean `true`. `NotExemptVal` and
`AddrAgreeAt` fail at `pW`, so an exemption of the null comparison from the sink would be unsound. -/
theorem icmp_eq_null_reloc :
    AdAA R K μR.ι sR.mem ∧ PtrRel μR.ι pW (.val (qAt aW)) ∧ PtrRel μR.ι nV (.val nL) ∧
      BitVec.ofInt 64 pW.1.toInt ≠ 0 ∧ (PPtr.val (qAt aW)).addr? sR.mem = some 0 ∧
      ¬ NotExemptVal (fun x => ArgvAid x ∨ R x) (DVALUE_Base (DVALUE_Pointer pW)) ∧
      ¬ AddrAgreeAt μR.ι sR.mem pW ∧
      Disagree .Eq aW (.val 0) (.val 1) := by
  refine ⟨aa_ok, rel_qAt aW, rel_null, vaddr_pW, addr_qW, not_notExempt aW, not_addrAt aW, ?_⟩
  have hV : (icmpPred .Eq).evalBits false (BitVec.ofInt 64 pW.1.toInt) (BitVec.ofInt 64 nV.1.toInt) =
      .val 0 := by decide +kernel
  have hL : (icmpPred .Eq).eval false (.val (0 : BitVec 64)) (.val 0) = .val 1 := by decide +kernel
  refine disagree_of ?_ ?_ (by decide +kernel)
  · rw [eval_icmp_ptr, hV]
  · rw [icmp_run _ _ _ _ _ rfl rfl rfl rfl (nounnamed aW aW).1, addr_qW, addr_nL]
    simp only [hL]

/-- **Counterexample (`icmp slt`, null)**: the same at `pS` (Vellvm address `2^63 - K`, LLVM2Lean
address `2^63`): Vellvm's `icmp slt p, null` is `false`, LLVM2Lean's is `true`. -/
theorem icmp_slt_null_reloc :
    AdAA R K μR.ι sR.mem ∧ PtrRel μR.ι pS (.val (qAt aS)) ∧ PtrRel μR.ι nV (.val nL) ∧
      (PPtr.val (qAt aS)).addr? sR.mem = some (BitVec.ofNat 64 (2 ^ 63)) ∧
      ¬ NotExemptVal (fun x => ArgvAid x ∨ R x) (DVALUE_Base (DVALUE_Pointer pS)) ∧
      ¬ AddrAgreeAt μR.ι sR.mem pS ∧
      Disagree .Slt aS (.val 0) (.val 1) := by
  refine ⟨aa_ok, rel_qAt aS, rel_null, addr_qS, not_notExempt aS, not_addrAt aS, ?_⟩
  have hV : (icmpPred .Slt).evalBits false (BitVec.ofInt 64 pS.1.toInt) (BitVec.ofInt 64 nV.1.toInt) =
      .val 0 := by decide +kernel
  have hL : (icmpPred .Slt).eval false (.val (BitVec.ofNat 64 (2 ^ 63))) (.val 0) = .val 1 := by
    decide +kernel
  refine disagree_of ?_ ?_ (by decide +kernel)
  · rw [eval_icmp_ptr, hV]
  · rw [icmp_run _ _ _ _ _ rfl rfl rfl rfl (nounnamed aS aS).1, addr_qS, addr_nL]
    simp only [hL]

/-! ## (b) Positive instance: `icmp p, p` of the same relocated pointer -/

/-- **Instance**: `icmp_ptr_self_agree` at the wrapping relocated operand `pW` on the route state,
every predicate, with and without `samesign` (no address premise: `AddrAgreeAt` fails there). -/
theorem icmp_self_wrap (o : Orc) (c : Vellvm.Syntax.LLVMAst.icmp) (ss : Bool) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer pW)) (DVALUE_Base (DVALUE_Pointer pW)) = pure vres ∧
      ∃ x, (LLVM2Lean.IR.icmpVal (icmpPred c) ss .ptr (.ptr (.val (qAt aW))) (.ptr (.val (qAt aW))) :
          M Val).run o sR = .ret [] (x, sR) ∧ OkOrNoClaim μR.ι (DTYPE_Base (DTYPE_I 1)) vres x :=
  icmp_ptr_self_agree c ss o sR (nullBlk_heapAt _) (mapped_μR _) (nolab_μR _) (.ptr _ _ (rel_qAt aW))

/-- **Instance, computed at `eq`**: both sides give `true` for `icmp eq pW, pW`, on the state where
`icmp eq pW, null` disagrees (`icmp_eq_null_reloc`). -/
theorem icmp_eq_self_wrap :
    Vellvm.Semantics.Operations.Compare.eval_icmp false .Eq (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer pW)) (DVALUE_Base (DVALUE_Pointer pW)) =
      pure (DVALUE_Base (toDvb 1 (.val 1))) ∧
    (LLVM2Lean.IR.icmpVal (icmpPred .Eq) false .ptr (.ptr (.val (qAt aW))) (.ptr (.val (qAt aW))) :
        M Val).run Orc.zero sR = .ret [] (.ok (.int 1 (.val 1)), sR) := by
  have hV : (icmpPred .Eq).evalBits false (BitVec.ofInt 64 pW.1.toInt) (BitVec.ofInt 64 pW.1.toInt) =
      .val 1 := by decide +kernel
  have hL : (icmpPred .Eq).eval false (.val (0 : BitVec 64)) (.val 0) = .val 1 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [eval_icmp_ptr, hV]; rfl
  · rw [icmp_run _ _ _ _ _ rfl rfl rfl rfl (nounnamed aW aW).2, addr_qW]
    simp only [hL]

end Equiv.Whole.RelF6.AAIcmpNullExamples
