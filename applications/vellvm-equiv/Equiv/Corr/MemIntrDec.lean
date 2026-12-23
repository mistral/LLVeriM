import Equiv.Corr.FragmentF4
import Equiv.Corr.ExamplesMemIntr
import Equiv.Corr.MemIntrCall

/-!
# F4's decider implies the call-site condition of a memory intrinsic

`memIntrCallsOk_of_inF4D : InF4D q → memIntrCallsOkD q = true` (and `_fr`): every call of
`llvm.memset`/`llvm.memcpy`/`llvm.memmove` in a lowered F4 program has the shape the call-site lemma
(`memIntr_sim3`) takes as its premise.

The target is `memIntrCallOk` (`Corr/MemIntrCall.lean`): its rule covers argument attributes and
`isvolatile` (`immarg`,
the literal `i1 false` or `i1 0`: `memIntrAttrOk`/`memIntrFalseLit`, equal by cases to F4's
`immargD`/`falseLitD`), with **`notail`-only** annotations (`memIntrAnnOk`).

No `sorry`: F4 itself excludes `tail` on a memory-intrinsic call (`FragmentX.memIntrNoTail`, the
last conjunct of `callX` and `callOkD4`; `callL4` on LLVM2Lean's side), so `memIntrAnnOk`'s
notail-only clause comes from the decider. Everything comes from the decider:
* `memIntrCall_of_callOkD4`: a memory-intrinsic call accepted by `callOkD4` has `void`/`IVoid`,
  4 arguments, the last an `i1` (`memIntrShapeD`, proved in `lower_F4` from `sigX`), the false literal
  (`libArgsOkD`), `immarg` attributes and `notail` annotations (`memIntrNoTail`);
* `memIntr_hdecl` (`FragmentF4`): in `f4frD?`, a callee name with `memIntr?` is a declared `libDecls` memory
  intrinsic, because definitions are not intrinsics (`f4frD?`'s `is_intrinsic` clause).
-/
namespace Equiv.Corr
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst

/-- `memIntrAttrOk` (`MemIntrCall.lean`) is `immargD` (`FragmentF4`), by cases. -/
theorem memIntrAttrOk_eq_immargD : memIntrAttrOk = immargD := by
  funext a; cases a <;> rfl

/-- `memIntrFalseLit` (`MemIntrCall.lean`) is `falseLitD` (`FragmentF4`), by cases. -/
theorem memIntrFalseLit_eq_falseLitD : memIntrFalseLit = falseLitD := by
  funext e; cases e <;> rfl

/-! proof -/

-- `libDecls_memIntr`, `memIntr_is_intrinsic` and `memIntr_hdecl` are in `FragmentF4` (`call_ok4`).

theorem nm_ne_of_memIntr {s : string} (hm : (memIntr? s).isSome = true) (x : String)
    (hx : (memIntr? (string.ofString x)).isSome = false) : (Name s == Equiv.FragX.nm x) = false := by
  cases h : (Name s == Equiv.FragX.nm x)
  · rfl
  · simp only [beq_iff_eq, Equiv.FragX.nm, raw_id.Name.injEq] at h
    subst h; rw [hx] at hm; cases hm

theorem memIntrCall_of_callOkD4 {names libs : List function_id} {gl ha id i}
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (h : callOkD4 names libs gl ha id i = true) (hm : isMemIntrCall i = true) :
    memIntrCallOk (id, i) = true := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [isMemIntrCall] at hm; done)
    rename_i x; cases x <;> try (simp [isMemIntrCall] at hm; done)
    rename_i f; cases f <;> try (simp [isMemIntrCall] at hm; done)
    rename_i s
    simp only [isMemIntrCall] at hm
    have hp := callOkD4_parts h
    have hn := hp.name
    have hlib := hp.libArgs
    have hobs := hp.obsEmpty
    have hargs := hp.argsOk
    have hanns := hp.annsOk
    have hshape := hp.memIntrShape
    have hnt := hp.memIntrNoTail
    obtain ⟨hl, hmi⟩ := hdecl s (List.contains_iff_mem.1 hn) hm
    simp only [Equiv.FragX.memIntrNoTail, hl, hmi, Bool.and_self, Bool.not_true,
      Bool.false_or] at hnt
    rw [hl, hmi] at hshape
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hshape
    have hfl : ∀ y, args.getLast? = some y → falseLitD y.1.2 = true := by
      unfold libArgsOkD at hlib
      rw [nm_ne_of_memIntr hm "malloc" (by decide +kernel),
        nm_ne_of_memIntr hm "puts" (by decide +kernel), hl, hmi] at hlib
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.getLast?_map] at hlib
      intro y hy; rw [hy] at hlib; exact hlib
    simp only [List.all_eq_true, Bool.and_eq_true] at hargs
    cases id with
    | IId _ => cases t <;> simp [memIntrShapeD] at hshape
    | IVoid _ =>
    simp only [memIntrShapeD, Bool.and_eq_true, beq_iff_eq] at hshape
    obtain ⟨⟨hv, hlen⟩, hlast⟩ := hshape
    match t, hv with
    | .DTYPE_Base .DTYPE_Void, _ =>
    simp only [memIntrCallOk, hm, hobs, hlen, Bool.and_eq_true, beq_self_eq_true, and_true,
      true_and, List.all_eq_true]
    refine ⟨⟨?_, fun x hx => by rw [memIntrAttrOk_eq_immargD]; exact (hargs x hx).2⟩, ?_⟩
    · cases hy : args.getLast? with
      | none => rw [hy] at hlast; cases hlast
      | some y =>
        rw [hy] at hlast
        rcases y with ⟨⟨yt, ye⟩, ya⟩
        have hya := (hargs _ (List.mem_of_getLast? hy)).2
        have hf := hfl _ hy
        match yt, hlast with
        | .DTYPE_Base (.DTYPE_I .xH), _ =>
        simp only [Option.map_some, Option.getD_some, volFalseArg, Bool.and_eq_true,
          memIntrFalseLit_eq_falseLitD, memIntrAttrOk_eq_immargD]
        exact ⟨hf, List.all_eq_true.2 hya⟩
    · intro a ha
      have := List.all_eq_true.1 hanns a ha
      have hnt' := List.all_eq_true.1 hnt a ha
      cases a <;> try (simp at this; done)
      rename_i tc; cases tc
      · simp at hnt'
      · simp at this
      · rfl
  | _ => simp [isMemIntrCall] at hm

theorem instrOkD4_memIntr {fr names libs gl ha} {i : instr_id × instr dtyp}
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (h : instrOkD4 fr names libs gl ha i = true) :
    (!isMemIntrCall i.2 || memIntrCallOk i) = true := by
  rcases i with ⟨id, i⟩
  cases hm : isMemIntrCall i
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    cases i <;> try (simp [isMemIntrCall] at hm; done)
    exact memIntrCall_of_callOkD4 hdecl h hm

theorem memIntrCallsOk_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) :
    memIntrCallsOkD q = true := by
  have hdecl := memIntr_hdecl h
  simp only [f4frD?, Bool.and_eq_true] at h
  have hdefs := h.1.2
  simp only [memIntrCallsOkD, List.all_eq_true]
  intro d hd b hb x hx
  have h1 := List.all_eq_true.1 hdefs d hd
  simp only [defOkD4, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1.1.2 b hb
  simp only [blockOkD4, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.1.2 x hx
  simp only [Bool.and_eq_true] at h3
  exact instrOkD4_memIntr hdecl h3.1

theorem memIntrCallsOk_of_inF4D {q : VProg} (h : InF4D q) : memIntrCallsOkD q = true :=
  memIntrCallsOk_of_f4frD h
theorem memIntrCallsOk_of_inF4frD {q : VProg} (h : InF4frD q) : memIntrCallsOkD q = true :=
  memIntrCallsOk_of_f4frD h

/-! Instance: `bulk_cap_oob.ll` (a `llvm.memset.p0.i64` call, `ExamplesMemIntr`). -/

theorem memIntrCallsOk_bulk : memIntrCallsOkD Equiv.Corr.ExamplesMemIntr.bulkV = true :=
  memIntrCallsOk_of_inF4D (by decide +kernel)

/-- The decider's conclusion is not vacuous on the instance: it has a memory-intrinsic call. -/
theorem bulk_has_memIntrCall :
    (Equiv.Corr.ExamplesMemIntr.bulkV.m_definitions.any fun d => d.df_instrs.blks.any fun b =>
      b.blk_code.any fun (i, _) => isMemIntrCall i.2) = true := by decide +kernel

/-! Mutation: `isvolatile = true`. The memset call of `bulk_cap_oob.ll` with its last argument
replaced by `i1 true` is rejected by `callOkD4` (`libArgsOkD`'s false literal), as by `memIntrCallOk`. -/

/-- The first memory-intrinsic call of a program, if any. -/
def firstMemIntrCall (q : VProg) : Option (instr_id × instr dtyp) :=
  (q.m_definitions.flatMap fun d => d.df_instrs.blks.flatMap fun b =>
    b.blk_code.map (·.1)).find? (isMemIntrCall ·.2)

/-- Replace the last argument of a call by `i1 true`. -/
def volTrue : instr_id × instr dtyp → instr_id × instr dtyp
  | (id, INSTR_Call f args anns obs) =>
      (id, INSTR_Call f (args.dropLast ++ [((.DTYPE_Base (.DTYPE_I .xH), EXP_Bool true), [])]) anns obs)
  | i => i

theorem memIntrMut_bulk :
    ((firstMemIntrCall Equiv.Corr.ExamplesMemIntr.bulkV).map fun (id, i) =>
      (callOkD4 (defNamesD Equiv.Corr.ExamplesMemIntr.bulkV ++ declNamesD Equiv.Corr.ExamplesMemIntr.bulkV)
        (declNamesD Equiv.Corr.ExamplesMemIntr.bulkV) (globNamesD Equiv.Corr.ExamplesMemIntr.bulkV)
        false id i,
       callOkD4 (defNamesD Equiv.Corr.ExamplesMemIntr.bulkV ++ declNamesD Equiv.Corr.ExamplesMemIntr.bulkV)
        (declNamesD Equiv.Corr.ExamplesMemIntr.bulkV) (globNamesD Equiv.Corr.ExamplesMemIntr.bulkV)
        false (volTrue (id, i)).1 (volTrue (id, i)).2,
       memIntrCallOk (volTrue (id, i)))) = some (true, false, false) := by decide +kernel

end Equiv.Corr
