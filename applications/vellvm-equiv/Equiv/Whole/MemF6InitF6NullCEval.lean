import Equiv.Ops.MemInvInitF6L
import Equiv.Whole.RelF3

/-!
# A related constant has no provenance-free pointer

`constEval_noprov`: every value a halting run of `Const.eval c` returns, for a constant `c` that
`ConstRel` relates to a Vellvm constant expression, has no `PPtr.noprov` leaf (`RelF3.valNoprov`).
It is the `valNoprov w = false` premise of `MemF6InitF6Null.nullBytesFrag_init_store`, read off each
initialiser's run in `initModule`'s store loop (`IChain6`). By recursion on `ConstRel`:
integer/boolean literals, `null`, `zeroinitializer` (`ZeroConst`), `undef`/`poison` (a fill with
`.val Ptr.null`/`.poison` pointers), a global's/function's/declaration's address (`addrOf`: a
`.val` pointer or `illFormed`), the `fp` bitcast of an integer, and aggregates of those.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.MemF6InitF6NullCEval

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Corr (ZeroConst ConstRel ConstsRel VExp)
open Equiv.Whole.RelF3 (valNoprov)

set_option autoImplicit false

/-- A pointer leaf that is not provenance-free. -/
def PtrOk : PPtr → Prop
  | .noprov .. => False
  | _ => True

mutual
/-- A fill with a non-`noprov` pointer leaf has no `noprov` leaf. -/
theorem valNoprov_fill (l : Leaves) (hl : PtrOk l.ptr) : ∀ t : Ty, valNoprov (Val.fill l t) = false
  | .void => by simp [Val.fill, valNoprov]
  | .int w => by simp [Val.fill, valNoprov]
  | .byte w => by simp [Val.fill, valNoprov]
  | .fp f => by simp [Val.fill, valNoprov]
  | .ptr _ => by
    rcases h : l.ptr with p | ⟨a, r, s, st⟩ | _ <;> simp_all [Val.fill, valNoprov, PtrOk]
  | .vec n t => by
    simp only [Val.fill, valNoprov]
    exact repl n (valNoprov_fill l hl t)
  | .arr n t => by
    simp only [Val.fill, valNoprov]
    exact repl n (valNoprov_fill l hl t)
  | .struct _ ts => by
    simp only [Val.fill, valNoprov]
    exact valNoprov_fillList l hl ts
/-- List form of `valNoprov_fill`. -/
theorem valNoprov_fillList (l : Leaves) (hl : PtrOk l.ptr) :
    ∀ ts : List Ty, valNoprov.valNoprovL (Val.fillList l ts) = false
  | [] => by simp [Val.fillList, valNoprov.valNoprovL]
  | t :: ts => by
    simp only [Val.fillList, valNoprov.valNoprovL, valNoprov_fill l hl t, valNoprov_fillList l hl ts]
    rfl
/-- A replication of a `noprov`-free value is `noprov`-free. -/
theorem repl {v : Val} (n : Nat) (h : valNoprov v = false) :
    valNoprov.valNoprovL (List.replicate n v) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, valNoprov.valNoprovL, h, ih]
end


section
variable [Who]

/-- The value has no `noprov` pointer leaf. -/
abbrev NP (v : Val) : Prop := valNoprov v = false

omit [Who] in
/-- `addrOf` returns a `.val` pointer (or fails). -/
theorem kt_addrOf {P : St → Prop} (w : String) (o : Option Ptr) :
    KT P (addrOf w o : M Val) (fun v _ => NP v) := by
  cases o with
  | none => exact KT.throwIllFormed _
  | some p => exact KT.pure _ fun _ _ => rfl

omit [Who] in
/-- The int-to-fp lane bitcast returns no pointer. -/
theorem kt_bitcastLanes {P : St → Prop} (w : Nat) (f : FTy) (v : Val) :
    KT P (bitcastLanesVal (.int w) (.fp f) v : M Val) (fun v _ => NP v) := by
  unfold bitcastLanesVal
  simp only [Ty.bitLanes]
  refine KT.bind (R := fun _ _ => True) (KT.of_run fun _ _ _ => by split <;> trivial) fun lanes => ?_
  simp only [List.range_one, List.map_cons, List.map_nil]
  exact KT.pure _ fun _ _ => rfl

/-- `Const.evalList` of constants each of which evaluates `noprov`-free. -/
theorem kt_evalList_of {P : St → Prop} : ∀ (cs : List Const),
    (∀ c ∈ cs, ∀ P' : St → Prop, KT P' (Const.eval c : M Val) (fun v _ => NP v)) →
    KT P (Const.evalList cs : M (List Val)) (fun vs _ => valNoprov.valNoprovL vs = false)
  | [], _ => by rw [Const.evalList]; exact KT.pure _ fun _ _ => rfl
  | c :: cs, h => by
    rw [Const.evalList]
    refine KT.bind (h c (List.mem_cons_self ..) P) fun v => ?_
    refine KT.intro fun _ hv => ?_
    refine KT.bind (kt_evalList_of cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) fun vs => ?_
    exact KT.pure _ fun _ hvs => by simp [valNoprov.valNoprovL, hv, hvs]

/-- A `zeroinitializer` constant evaluates `noprov`-free. -/
theorem kt_zero {P : St → Prop} {t : Ty} {c : Const} (h : ZeroConst t c) :
    KT P (Const.eval c : M Val) (fun v _ => NP v) := by
  cases h
  · rw [Const.eval_zero]; exact KT.pure _ fun _ _ => valNoprov_fill ⟨fun _ => .val 0, .val Ptr.null⟩ trivial _
  · rw [Const.eval_int]; exact KT.pure _ fun _ _ => rfl
  · rw [Const.eval_null]; exact KT.pure _ fun _ _ => rfl

mutual
/-- `KT` form of `constEval_noprov`, by recursion on `ConstRel`. -/
theorem kt_constEval_noprov {m : Module} : {dt : Vellvm.Syntax.DynamicTypes.dtyp} → {e : VExp} →
    {c : Const} → ConstRel m dt e c → ∀ P : St → Prop, KT P (Const.eval c : M Val) (fun v _ => NP v)
  | _, _, _, .int, P => by rw [Const.eval_int]; exact KT.pure _ fun _ _ => rfl
  | _, _, _, .bool, P => by rw [Const.eval_int]; exact KT.pure _ fun _ _ => rfl
  | _, _, _, .undef _, P => by rw [Const.eval_undef]; exact KT.pure _ fun _ _ => valNoprov_fill ⟨fun _ => .poison, .poison⟩ trivial _
  | _, _, _, .poison _, P => by rw [Const.eval_poison]; exact KT.pure _ fun _ _ => valNoprov_fill ⟨fun _ => .poison, .poison⟩ trivial _
  | _, _, _, .zero _ hz, P => kt_zero hz
  | _, _, _, .null, P => by rw [Const.eval_null]; exact KT.pure _ fun _ _ => rfl
  | _, _, _, .fp _ _, P => by
    rw [Const.eval]; simp only [Const.eval_int, castVal, bitcastVal, provRes]
    refine KT.bind (R := fun _ _ => True) (KT.pure _ fun _ _ => trivial) fun _ => ?_
    refine KT.bind (kt_bitcastLanes _ _ _) fun v => ?_
    exact KT.pure _ fun _ h => h
  | _, _, _, .func _ _, P => by
    rw [Const.eval]
    exact KT.bind (R := fun _ _ => True) (KT.of_run fun _ _ _ => by split <;> trivial) fun _ => kt_addrOf _ _
  | _, _, _, .global _ _, P => by
    rw [Const.eval]
    exact KT.bind (R := fun _ _ => True) (KT.of_run fun _ _ _ => by split <;> trivial) fun _ => kt_addrOf _ _
  | _, _, _, .decl _ _ _, P => by
    rw [Const.eval]
    exact KT.bind (R := fun _ _ => True) (KT.of_run fun _ _ _ => by split <;> trivial) fun _ => kt_addrOf _ _
  | _, _, _, .struct _ hs, P => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_noprov hs P) fun _ => KT.pure _ fun _ h => h
  | _, _, _, .packedStruct _ hs, P => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_noprov hs P) fun _ => KT.pure _ fun _ h => h
  | _, _, _, .array _ _ _ _ hs, P => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_noprov hs P) fun _ => KT.pure _ fun _ h => h
  | _, _, _, .cstring _ _ _ hs, P => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_noprov hs P) fun _ => KT.pure _ fun _ h => h
  | _, _, _, .vector _ _ _ hs, P => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_noprov hs P) fun _ => KT.pure _ fun _ h => h
  | _, _, _, .splat (cs := cs) _ _ _ h, P => by
    rw [Const.eval]
    exact KT.bind (kt_evalList_of cs fun c hc P' => kt_constEval_noprov (h c hc) P') fun _ =>
      KT.pure _ fun _ h => h
/-- List form of `kt_constEval_noprov` over `ConstsRel`. -/
theorem kt_constsEval_noprov {m : Module} : {es : List (Vellvm.Syntax.DynamicTypes.dtyp × VExp)} →
    {cs : List Const} → ConstsRel m es cs → ∀ P : St → Prop,
    KT P (Const.evalList cs : M (List Val)) (fun vs _ => valNoprov.valNoprovL vs = false)
  | _, _, .nil, P => by rw [Const.evalList]; exact KT.pure _ fun _ _ => rfl
  | _, _, .cons hc hs, P => by
    rw [Const.evalList]
    refine KT.bind (kt_constEval_noprov hc P) fun v => ?_
    refine KT.intro fun _ hv => ?_
    refine KT.bind (kt_constsEval_noprov hs _) fun vs => ?_
    exact KT.pure _ fun _ hvs => by simp [valNoprov.valNoprovL, hv, hvs]
end

/-- **A related constant evaluates to no provenance-free pointer** (module docstring). -/
theorem constEval_noprov {m : Module} {dt : Vellvm.Syntax.DynamicTypes.dtyp} {e : VExp} {c : Const}
    (h : ConstRel m dt e c) : Rets (fun w : Val => valNoprov w = false) (Const.eval c : M Val) := by
  intro o s l a s₁ hr
  have k := KT.run (kt_constEval_noprov h (fun _ => True)) (o := o) (s := s) trivial
  rw [hr] at k
  exact k

end

end Equiv.Whole.MemF6InitF6NullCEval
