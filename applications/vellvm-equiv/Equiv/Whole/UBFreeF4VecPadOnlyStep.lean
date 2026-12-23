import Equiv.Whole.UBFreeF4VecPadOnlyStmts

/-!
# one `VStep4` keeps `VecPadOnly` (assembly of the leaves)

`vecPadOnly_vstep4` combines the per-step leaves of `UBFreeF4VecPadOnlyStmts` (taken as hypotheses)
into one statement for a `VStep4` step pinned by `CallPin`: the ghost set grows
only at a vecPad `alloca` (`allocaV`), otherwise it stays. The context (`VPOCtx`), the freshness
of the aid an `alloca` or a library step logs (`AidFresh`) and the caller's continuation
(`KVPost`) are premises, discharged along the walk.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4VecPadOnly

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VFrm VCaller VInstrT RunsTo logAfter isCall entryFrm LogE CallPin)
open Equiv.Whole.UBFreeF4AllocEndVecE (VecPadOnly VecPadDef vecPadD)

set_option autoImplicit false

/-- The leaves, together. -/
structure Leaves : Prop where
  mem : vecPadOnly_mem_stmt
  other : vecPadOnly_other_stmt
  jump : vecPadOnly_jump_stmt
  lib : vecPadOnly_lib_stmt
  call : vecPadOnly_call_stmt
  ret : vecPadOnly_ret_stmt

/-- The ghost set after a step from `x`: `allocaV` at the head instruction, if any. -/
def stepV (V : N → Prop) (x : VPos) : N → Prop :=
  match x.top.code with
  | i :: _ => allocaV V x.st i
  | [] => V

theorem stepV_le {V : N → Prop} {x : VPos} {a : N} (h : V a) : stepV V x a := by
  unfold stepV
  cases x.top.code with
  | nil => exact h
  | cons _ _ => exact Or.inl h

/-- At a call head, `stepV` is `V`. -/
theorem stepV_call {V : N → Prop} {x : VPos} {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) (hi : isCall i = true) : stepV V x = V := by
  funext a; simp only [stepV, hc, allocaV]
  apply propext; constructor
  · rintro (ha | ⟨_, _, _, he, -⟩)
    · exact ha
    · exfalso; rw [isCall, he] at hi; cases hi
  · exact Or.inl

/-- **One `VStep4` step, pinned at calls, keeps `VecPadOnly`**, the ghost set becoming `stepV`. -/
theorem vecPadOnly_vstep4 (L : Leaves) {q : mcfg dtyp} {F : FTab} {V : N → Prop} {x y : VPos}
    (hC : VPOCtx q x) (hLT : Equiv.Whole.GlueF4.LibTable q F x.st.2.2)
    (hS : Equiv.Whole.GlueF4.VStep4 q F x y) (hP : CallPin q F x y)
    (hFresh : ∀ aid, (y.log aid ≠ x.log aid ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
      AidFresh V x aid)
    (hK : ∀ c cs, x.callers = c :: cs → KVPost F c)
    (h : VecPadOnly q V x) : VecPadOnly q (stepV V x) y := by
  obtain ⟨hS | hS, hg⟩ := hS
  · obtain ⟨hS, -⟩ := hS
    cases hS with
    | instr fr i c cs s s' log log' hc hnc hR hL =>
      have hsv : stepV V ⟨fr, cs, s, log⟩ = allocaV V s i := by
        simp only [stepV, hc]
      rw [hsv]
      cases hm : memInstr i
      · have hV : allocaV V s i = V := by
          funext a; unfold allocaV
          apply propext; constructor
          · rintro (ha | ⟨y, t, anns, hi, -, -⟩)
            · exact ha
            · exfalso; rw [memInstr, hi] at hm; cases hm
          · exact Or.inl
        rw [hV]
        exact L.other q F V fr i c cs s s' log log' hC hc hm hnc hR hL hg h
      · exact L.mem q F V fr i c cs s s' log log' hC hc hm hR hL hg (hFresh _ (Or.inr rfl)) h
    | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hcall _ _ _ _ _ =>
      obtain ⟨id, dt', argsE, anns, obs, md, dvs, dfg', b0', hi, hd, hb, hE, hy⟩ := hP i c hc hcall
      have hsv : stepV V ⟨fr, cs, s, log⟩ = V := by
        funext a; simp only [stepV, hc, allocaV, hi]
        apply propext; constructor
        · rintro (ha | ⟨_, _, _, he, -⟩)
          · exact ha
          · cases he
        · exact Or.inl
      rw [hsv, hy]
      exact L.call q F V ⟨fr, cs, s, log⟩ c id dt' argsE anns obs md dvs dfg' b0' hC
        (by rw [← hi]; exact hc) hd hb hE h
    | jump fr cs s s' s'' log tgt b hc hT hb hph =>
      have hsv : stepV V ⟨fr, cs, s, log⟩ = V := by simp only [stepV, hc]
      rw [hsv]
      exact L.jump q F V fr cs s s' s'' log tgt b hC hc hT hb hph hg h
    | ret fr c cs s s2 s3 log v fm hc hT hfm hk =>
      have hsv : stepV V ⟨fr, c :: cs, s, log⟩ = V := by simp only [stepV, hc]
      rw [hsv]
      exact L.ret q F V fr c cs s s2 s3 log v fm hC (hK c cs rfl) hc hT hfm hk hg h
  · obtain ⟨hS, hO⟩ := hS
    have hsv : stepV V x = V := by
      cases hS with
      | intr fr i c cs s s' log log' n hc hn _ _ =>
        refine stepV_call (i := i) (c := c) hc ?_
        unfold Equiv.Whole.GlueF4.libIntr? at hn; unfold isCall
        split at hn <;> simp_all
      | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hn _ _ =>
        refine stepV_call (i := i) (c := c) hc ?_
        have hio := hO i c hc hn
        unfold Equiv.Whole.GlueF4.libIO? at hio; unfold isCall
        split at hio <;> simp_all
    rw [hsv]
    exact L.lib q F V x y hC hS hO hLT hg (fun aid hne => hFresh aid (Or.inl hne)) (hFresh _ (Or.inr rfl)) h

end Equiv.Whole.UBFreeF4VecPadOnly
