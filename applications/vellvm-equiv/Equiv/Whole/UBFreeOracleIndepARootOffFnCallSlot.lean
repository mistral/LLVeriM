import Equiv.Whole.UBFreeOracleIndepARootOffFn
import Equiv.Whole.Scope
import Equiv.Sim.FreeRootF4
import Equiv.Corr.FragmentF4

/-!
# `free`'s argument slot names a `malloc` root

For `CallArm0`: at a call of the declaration `free` in a function of an F4 setting, the call's
first argument is a local of level `lvl`, and the witness's scope of the block names, at `lvl`, a
local `y` of `mallocRootsD d` (`d` the function's Vellvm definition). So `FrRootOff0` of the
calling frame gives the argument a `RootVal0`, which is the `CallOk` clause of `RootOff0W` for the
call out.

**Route.** `Scope.of_corrWith`/`Scope.blockRel_at` give the block's `CodeRel` in its base scope
`sc0` and its scope `sc0 ++ codeSlots vb.blk_code`. `codeRel_at` reads the instruction at `pc`:
its Vellvm twin and the `InstRel` in the scope at `pc`, whose entries are entries of the block's
scope. The twin is a call (`InstRel.call`, `CallRel`) of `@free` (`CalleeRel.external`), a library
intrinsic (`libIntr?`, `FreeSim4.lookup_free`), so D-0042's `freeOkD`
(`FreeRootF4.freeArg_root_of_inF4D`) makes its one argument a local `y ∈ mallocRootsD d`;
`ArgsRel`/`OpdRel.loc` give its level.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot

open LLVM2Lean LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARootOff
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

set_option autoImplicit false

/-- **The instruction at `pc` of related code**: its Vellvm twin at `pc`, related in the scope
extended by the slots before it, and every entry of that scope is an entry of the whole code's
scope. -/
theorem codeRel_at {m : Module} :
    ∀ {sc : Equiv.Corr.Scope} {code : Equiv.Corr.VCode} {is : List Inst},
      Equiv.Corr.CodeRel m sc code is → ∀ {pc : Nat} {i : Inst}, is[pc]? = some i →
      ∃ id ins md sc', code[pc]? = some ((id, ins), md) ∧ Equiv.Corr.InstRel m sc' id ins md i ∧
        ∀ (n : Nat) (z : Option Equiv.Corr.LocalId), sc'[n]? = some z → (sc ++ Equiv.Corr.codeSlots code)[n]? = some z
  | _, _, _, .nil, _, _, h => by simp at h
  | sc, _, _, @Equiv.Corr.CodeRel.cons _ _ id ins md rest i' is hI _ hR, pc, i, h => by
    cases pc with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨id, ins, md, sc, rfl, hI, fun n z hz => ?_⟩
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]; exact hz
    | succ pc =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨id', ins', md', sc', h1, h2, h3⟩ := codeRel_at hR h
      refine ⟨id', ins', md', sc', by simpa using h1, h2, fun n z hz => ?_⟩
      have := h3 n z hz
      simpa [Equiv.Corr.codeSlots, List.append_assoc] using this

/-- **`free`'s argument slot names a `malloc` root.** At a call of the declaration `free` at
`pc` of block `l` of function `f`, the first argument is the local of a level `lvl` whose slot,
in the witness's scope of `l`, names a local of `mallocRootsD d`. -/
theorem freeSlot_root {p : Equiv.Fragment.Prog} {m : Module} {file : String} {ws : List Equiv.Corr.FnWit}
    (hs : UBFreeF4.Setting p m file) (hws : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    {f : FnId} {fn : Func} {l : Nat} {b : Block} {pc : Nat} {c : Call}
    (hfe : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) (hc : b.insts[pc]? = some (.call c))
    {dd : DeclId} {dc : Decl} (hcal : c.callee = .external dd) (hdc : m.decls[dd]? = some dc)
    (hn : dc.name = "free") :
    ∃ a rest lvl y d, c.args = a :: rest ∧ a.val = .loc lvl ∧ SlotName ws f l lvl y ∧
      (Equiv.Corr.lower p).m_definitions[f]? = some d ∧ y ∈ Equiv.Corr.mallocRootsD d := by
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hs.1
  obtain ⟨d, w, hd, hw, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hws hfe
  obtain ⟨vb, hvbOf, sc0, -, -, -, hCR, hsc, -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  have hvbmem : vb ∈ d.df_instrs.blks := by
    simp only [Equiv.Whole.Scope.vblockOf, Option.bind_eq_some_iff] at hvbOf
    obtain ⟨bid, -, hf⟩ := hvbOf
    unfold Equiv.Corr.findBlock at hf
    exact List.mem_of_find?_eq_some hf
  obtain ⟨id, ins, md, sc', hcode, hI, hpre⟩ := codeRel_at hCR hc
  have him : ((id, ins), md) ∈ vb.blk_code := List.mem_of_getElem? hcode
  cases hI with
  | op hE => cases hE
  | call hC =>
  rename_i dt fe args anns obs
  obtain ⟨s, rfl, -, hCal, -, hA, -⟩ := hC
  rw [hcal] at hCal
  cases hCal with
  | external hdc' hs' =>
  rw [hdc] at hdc'; cases hdc'
  rw [hn] at hs'; subst hs'
  have hli : Equiv.Whole.GlueF4.libIntr?
      ((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string.ofString "free")))) args anns obs), md) =
      some (string.ofString "free") := by
    simp [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
      Equiv.Sim.FreeSim4.lookup_free]
  obtain ⟨y, hy, hroot⟩ := Equiv.Sim.FreeRootF4.freeArg_root_of_inF4D hD
    (List.mem_of_getElem? hd) hvbmem him hli
  unfold Equiv.Sim.FreeSim4.freeArg? at hy
  split at hy
  · rename_i heq
    simp only [instr.INSTR_Call.injEq] at heq
    obtain ⟨-, rfl, -, -⟩ := heq
    simp only [Option.some.injEq] at hy
    subst hy
    generalize hca : c.args = cargs at hA
    cases hA with
    | @cons _ _ _ _ a0 _ as _ _ _ hO _ =>
    generalize hav : a0.val = av at hO
    cases hO with
    | const hk => cases hk
    | loc hl =>
    rename_i lvl
    exact ⟨a0, as, lvl, _, d, rfl, hav, ⟨w, _, hw, hsc, hpre _ _ hl⟩, hd, hroot⟩
  · cases hy
