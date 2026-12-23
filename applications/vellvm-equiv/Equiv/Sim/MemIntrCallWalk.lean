import Equiv.Sim.HeapCallDecF4
import Equiv.Corr.MemIntrCall
import Equiv.Corr.ExamplesMemIntr

/-!
# A memory-intrinsic call of the walk has the site's shape

`memIntrCallOk_walk4_of` is `WalkLibF4.memIntrCallOk_walk4`'s conclusion: at an instruction
of a definition of `q` whose `GlueF4.libIntr?` is `n`, with `n` neither `malloc` nor `free`,
`memIntrCallOk (id, ins) = true`.

* **From `InF4D`** (`memIntr_of_inF4D`): the callee `@n` is a Vellvm intrinsic (`libIntr?`), so it
  is declared (`HeapCallDecF4.intr_declared`, D-0046), so `n` is one of `FragX.libDecls`' names
  (`declOkD`); not `malloc`/`free`, and `puts`/`putchar` are not intrinsics, so it is a memory
  intrinsic (`memIntr? n` is `some`), i.e. `isMemIntrCall ins`.
* **From `memIntrCallsOkD q`**: the call has `memIntrCallOk`. That premise is decided by
  `MemIntrDec.memIntrCallsOk_of_inF4D`, through `callOkD4`'s
  `memIntrShapeD`/`memIntrNoTail`; `hM` is discharged by that lemma and drops out.
-/

namespace Equiv.Sim.MemIntrCallWalk

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr
open Equiv.Sim.HeapCallDec Equiv.Sim.HeapCallDecF4

set_option autoImplicit false

/-- A `libDecls` name that is a Vellvm intrinsic other than `malloc`/`free` is a memory
intrinsic. -/
theorem memIntr_of_lib {s : string}
    (hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name s) = true)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none)
    (hn : s ≠ string.ofString "malloc" ∧ s ≠ string.ofString "free") :
    (memIntr? s).isSome = true := by
  simp only [Equiv.FragX.libDecls, Equiv.FragX.nm, List.map_cons, List.map_nil,
    List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    raw_id.Name.injEq] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    first
    | exact absurd rfl hn.1
    | exact absurd rfl hn.2
    | (exfalso; revert hi; decide +kernel)
    | decide +kernel

/-- **An `instrOkD4` call whose `libIntr?` is neither `malloc` nor `free` is a memory-intrinsic
call.** -/
theorem memIntr_of_instrOkD4 {fr : Bool} {q : VProg} (hq : f4frD? fr q = true) {ha}
    {id : instr_id} {ins : instr dtyp}
    (hc : instrOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) ha
      (id, ins) = true)
    {n : string} (hci : callIntr? ins = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    isMemIntrCall ins = true := by
  obtain ⟨t, args, anns, obs, rfl, hi⟩ := callIntr?_some hci
  have hc' : callOkD4 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) ha id
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    cases id <;> exact hc
  have hmem : Name n ∈ defNamesD q ++ declNamesD q := by
    exact List.contains_iff_mem.1 (callOkD4_parts hc').name
  have hdecl := List.contains_iff_mem.1 (intr_declared hq hmem hi)
  obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
  have hok : declOkD vd = true := List.all_eq_true.1 (f4frD?_declOk hq) vd hvd
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
    simp only [declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
  simpa [isMemIntrCall] using memIntr_of_lib hl hi hn

/-- **At an F4 instruction, a non-heap `libIntr?` is a memory-intrinsic call.** -/
theorem memIntr_of_inF4D {q : VProg} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp}
    {md : VMd} (him : ((id, ins), md) ∈ vb.blk_code) {n : string}
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    isMemIntrCall ins = true := by
  rw [libIntr?_eq] at hli
  have hq : f4frD? fr q = true := hD
  have h := hq
  simp only [f4frD?, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.1 h.1.2 d hd
  simp only [defOkD4, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1.1.2 vb hvb
  simp only [blockOkD4, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.1.2 _ him
  simp only [Bool.and_eq_true] at h3
  exact memIntr_of_instrOkD4 hq h3.1 hli hn

/-- **`WalkLibF4.memIntrCallOk_walk4`'s conclusion**, from `InF4D` and `memIntrCallsOkD`. -/
theorem memIntrCallOk_walk4_of {q : VProg} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hM : memIntrCallsOkD q = true)
    {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp}
    {md : VMd} (him : ((id, ins), md) ∈ vb.blk_code) (n : string)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    memIntrCallOk (id, ins) = true := by
  have hm := memIntr_of_inF4D hD hd hvb him hli hn
  have h := List.all_eq_true.1 hM d hd
  have h' := List.all_eq_true.1 (List.all_eq_true.1 h vb hvb) _ him
  simpa [hm] using h'

/-! ## Rule 6 -/

/-- **Instance**: `bulk.ll` (`memset`, `memcpy`, `memmove`) is in F4 and passes
`memIntrCallsOkD`, so `memIntrCallOk_walk4_of` applies at each of its calls. -/
theorem inF4D_bulk : InF4D Equiv.Corr.ExamplesMemIntr.bulkV := by unfold InF4D; decide +kernel
theorem memIntrCallsOk_bulk : memIntrCallsOkD Equiv.Corr.ExamplesMemIntr.bulkV = true := by
  decide +kernel

/-- `bulk.ll` with `tail` on each call. -/
def bulkTailV : VProg :=
  let q := Equiv.Corr.ExamplesMemIntr.bulkV
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, tailCall i), md) } } } }

/-- **Mutation**: the `tail` variant fails `memIntrCallsOkD` (`memIntrAnnOk` is notail-only), so
`hM` has content. It does not show that `hM` is independent of `InF4D`: `bulk.ll`'s `@main` has an
`alloca`, so `callOkD4` already rejects its `tail` calls and `bulkTailV` is not in F4. For
`callOkD4` (`memIntrNoTail`/`memIntrShapeD`), `InF4D` gives `hM`
(`Corr.memIntrCallsOk_of_inF4D`), which `WalkLibF4.memIntrCallOk_walk4` uses. -/
theorem not_memIntrCallsOk_bulkTail : memIntrCallsOkD bulkTailV = false := by decide +kernel

end Equiv.Sim.MemIntrCallWalk
