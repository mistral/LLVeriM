import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot
import Equiv.Whole.RootsF4Walk

/-!
# A root slot is bound by a `select` of roots (`InstArm0`, part a1)

This is the slot half of part (a) of `InstArm0`. `instArm0_of_slot` takes it as a hypothesis.

`instSlot_select`: at a placed frame of a defined function, the non-call instruction at `pc` defines
the slot `n = (b.ctx (fn.inCtx l) pc).size`. If the witness names that slot with a local `y` of
`mallocRootsD d`, then the instruction is a `select` of two levels, and the witness names both
levels with locals of `mallocRootsD d`.

**Route.** `Scope.of_corrWith` and `Scope.blockRel_at` give the block's `CodeRel` from its base
scope `sc0`, and its scope `sc0 ++ codeSlots vb.blk_code`. `sc0` has length
`(fn.inCtx l).size + b.params.length` (`Scope.scope_length`, `Scope.endCtx_size`,
`Scope.codeRel_length`), so slot `n` is the `pc`-th code slot `slotOf id`, and `id = IId y`.
`codeRel_at` (`UBFreeOracleIndepARootOffFnCallSlot`) gives the `InstRel` in a scope whose entries are entries of
the block's scope. `RootsF4Walk.root_shape` says that the Vellvm twin is a call of `malloc` or a
`select` of two locals. A call is related only to `.call`, which `hc` excludes. A `select` is
`ExpInstRel.select`, and its local arms are `OpdRel.loc` levels. `RootsF4Walk.select_args_roots`
makes both arm locals roots.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnInst

open LLVM2Lean LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARootOff
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

set_option autoImplicit false

/-- **(a1) of `InstArm0`**: a root slot defined by a non-call instruction is a `select` of two
levels whose slots name roots. -/
theorem instSlot_select {P : Equiv.Corr.VProg} {m : Module} {ws : List Equiv.Corr.FnWit}
    (hws : Equiv.Corr.CorrWith ws P m) {f : FnId} {fn : Func} {l : Nat} {b : Block} {pc : Nat} {i : Inst}
    (hfe : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) (hi : b.insts[pc]? = some i)
    (hc : ∀ c, i ≠ .call c) {d : Equiv.Corr.VDef} (hd : P.m_definitions[f]? = some d)
    {n : Nat} (hn : n = (b.ctx (fn.inCtx l) pc).size) {y : Equiv.Corr.LocalId}
    (hy : SlotName ws f l n y) (hr : y ∈ Equiv.Corr.mallocRootsD d) :
    ∃ ct t c la lb a a', i = .select ct t c (.loc la) (.loc lb) ∧
      SlotName ws f l la a ∧ a ∈ Equiv.Corr.mallocRootsD d ∧
      SlotName ws f l lb a' ∧ a' ∈ Equiv.Corr.mallocRootsD d := by
  letI : Who := Who.main
  obtain ⟨d', w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hws hfe
  rw [hd] at hd'; cases hd'
  obtain ⟨vb, hvbOf, sc0, -, -, -, hCR, hsc, -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  have hvb : vb ∈ d.df_instrs.blks := (Equiv.Whole.Scope.vblockOf_mem hvbOf).1
  -- the length of the base scope
  have hlen := Equiv.Whole.Scope.scope_length hR hW hsc
  rw [Equiv.Whole.Scope.endCtx_size hb] at hlen
  have hcl := Equiv.Whole.Scope.codeRel_length hCR
  have hcs : (Equiv.Corr.codeSlots vb.blk_code).length = b.insts.length := by
    simp [Equiv.Corr.codeSlots, hcl]
  rw [List.length_append, hcs] at hlen
  have hsc0 : sc0.length = (fn.inCtx l).size + b.params.length := by omega
  have hpc : pc < b.insts.length := (List.getElem?_eq_some_iff.1 hi).1
  have hn' : n = sc0.length + pc := by
    rw [hn, hsc0]; simp [Block.ctx]; omega
  -- the instruction's Vellvm twin
  obtain ⟨id, ins, md, sc', hcode, hI, hpre⟩ := Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCR hi
  have him : ((id, ins), md) ∈ vb.blk_code := List.mem_of_getElem? hcode
  -- slot `n` is `slotOf id`
  obtain ⟨w', scl, hw', hscl, hyn⟩ := hy
  rw [hw] at hw'; cases hw'
  rw [hsc] at hscl; cases hscl
  have hslot : Equiv.Corr.slotOf id = some y := by
    rw [hn', List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hyn
    simpa [Equiv.Corr.codeSlots, hcode] using hyn
  have hid : id = .IId y := by
    cases id with
    | IId x => simp only [Equiv.Corr.slotOf, Option.some.injEq] at hslot; rw [hslot]
    | IVoid _ => simp [Equiv.Corr.slotOf] at hslot
  subst hid
  have hshape := Equiv.Whole.RootsF4Walk.root_shape hR hvb him hr
  rcases hshape with ⟨dt, g, args, anns, obs, rfl, -⟩ | ⟨fm, c, t1, a, t2, a', rfl⟩
  · cases hI with
    | call _ => exact absurd rfl (hc _)
  · cases hI with
    | op hE =>
    cases hE with
    | select _ _ _ hA hB =>
    cases hA with
    | const hk => cases hk
    | loc hla =>
    cases hB with
    | const hk => cases hk
    | loc hlb =>
    rename_i la lb
    obtain ⟨hra, hrb⟩ := Equiv.Whole.RootsF4Walk.select_args_roots hR hvb him hr
    exact ⟨_, _, _, la, lb, a, a', rfl, ⟨w, _, hw, hsc, hpre _ _ hla⟩, hra,
      ⟨w, _, hw, hsc, hpre _ _ hlb⟩, hrb⟩

end Equiv.Whole.UBFreeOracleIndepARootOffFnInst
