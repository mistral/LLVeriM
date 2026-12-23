import Equiv.Whole.PtrOpI2PPairF6
import Equiv.Whole.WildPairsF6Reached

/-!
# Rule 6 for the pairing clause at a reached, stamped `inttoptr`

This is the pairing clause `WildPairs6` on a corpus program
just after `%p = inttoptr`, with the stamped `.noprov` that LLVM2Lean's run really writes. The program
is `wild_inside.ll`:

```
%a = ptrtoint ptr @g4 to i64
%b = add i64 %a, 4
%p = inttoptr i64 %b to ptr
%v = load i32, ptr %p
```

`WildPairsF6Reached.wi_pairs_reached` reaches Vellvm's side only: its LLVM2Lean `.noprov` is given by
hand, without a stamp. Here **both** sides are reached, through `PtrOpI2PPairF6.wi_i2p_pair`:

* **Vellvm.** An entry `e` of `wild_inside.ll`'s run in F6's machine (`Entry6`), `VSteps6` to the
  `inttoptr`, and one `VStep6` to the `load`. There `%p` is the wildcard pointer `(A, none)`, with
  `A = 36`.
* **LLVM2Lean.** At the oracle `oWI`, which starts with `initAns6` at `e`'s entry state
  (`StartsInit6`), the same file's run (`ReachL` from `startL`'s set-up) reaches the `inttoptr` at
  `pc = 2`. Its next `machineT {}` step writes slot 2 with `.noprov A res sole (some ⟨[1], A⟩)`: the
  stamp that the run's state gives at `A` (`@g4`'s block 1 exposed by the `ptrtoint`).
* **Instance.** With `%p` at level 0 (scope `[some %p]`, context `#[.ptr 0]`), `EnvRel6 true` holds
  at every `ι` against that stamped value (`PtrRel.noprovWild` at `st = some _`).
* **Mutation (i), the stamp.** The pairing, with the stamp fixed to `none`
  (`WildPairNoStamp`), fails on this reached pair. So the reached run needs the quantified stamp.
* **Mutation (ii), the cross pair.** At the same position and the same `A`, the null block's `.val`
  (`PtrRel.nullBlockWild`) is in `EnvRel` but not in `EnvRel6 true`.

**Not here.** The scope is the one level `[some %p]`, not the block's full scope
`codeSlots (take 3)` with `%a`/`%b`. This is the pairing clause at the reached pair, not a
`MidBlockF6 … true` instance (`wild_inside.ll` fails `RunHypF6`: `BadWild` at the load).
-/

namespace Equiv.Whole.WildPairsF6.Stamped
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.PtrOpI2PPairF6
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap PtrRel ValRel)
open Equiv.Whole.WildPairsF6 (WildPairs6 WildPair EnvRel6)
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The pairing text with the stamp fixed to `none`** (`WildPair`'s earlier
text): a wildcard pointer is paired with an unstamped `.noprov` only. Used as mutation (i). -/
def WildPairNoStamp (p : Equiv.Bridge.VPtr) (q : PPtr) : Prop :=
  p.2 = none ↔ ∃ a res sole, q = .noprov a res sole none

set_option maxRecDepth 100000 in
/-- **Rule 6 at the reached, stamped `inttoptr` pair** (`wild_inside.ll`, module docstring). -/
theorem wi_pairs_stamped :
    ∃ (A : Z) (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (x x' : VPos)
      (c : MCfg) (fr : FnFrame) (stk : List CallFrame) (s : St)
      (fr' : FnFrame) (stk' : List CallFrame) (s' : St) (q : PPtr),
      A.toInt = 36 ∧
      -- Vellvm: the entry, the `inttoptr` head, the step to the `load`
      Entry6 wild_insideP e ∧ VSteps6 (lower wild_insideP) e.1 e.2.2.2.2 x ∧
      x.top.code = wiB0.blk_code.drop 2 ∧
      VStep6 (lower wild_insideP) e.1 x x' ∧ x'.top.code = wiB0.blk_code.drop 3 ∧
      Maps.lookup (Name (string.ofString "p")) (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      -- the oracle: `initAns6` at that entry's state
      GlueF6.StartsInit6 wild_insideM e.2.2.2.1 oWI ∧
      -- LLVM2Lean: the same file's run reaches the `inttoptr` and steps; slot 2 is `q`
      startL wild_insideM "wild_inside.ll" = some (0, pure []) ∧
      ReachL wild_insideM 0 (pure []) oWI c ∧ c = (.exec (.fn fr) stk, s) ∧
      fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 2 ∧
      (wild_insideM.funcs[0]!.blocks[0]!.insts)[2]? = some (.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1)) ∧
      machineT {} wild_insideM oWI c = .ret [] (.inl (.exec (.fn fr') stk', s')) ∧
      fr'.fn = 0 ∧ fr'.blk = 0 ∧ fr'.pc = 3 ∧ fr'.env[2]? = some (.ptr q) ∧
      -- `q` is the stamped `.noprov`: the run's stamp at `A`, `@g4`'s block exposed
      (∃ res sole, q = .noprov (BitVec.ofInt 64 A.toInt) res sole
        (some ⟨[1], BitVec.ofInt 64 A.toInt⟩)) ∧
      s.i2pStamp (BitVec.ofInt 64 A.toInt) = some ⟨[1], BitVec.ofInt 64 A.toInt⟩ ∧
      -- instance: the pairing clause holds at every ι
      (∀ ι : PtrMap, EnvRel6 true ι [some (Name (string.ofString "p"))] #[.ptr 0]
        (locals x'.st) #[.ptr q]) ∧
      -- mutation (i): the stamp-free text fails on the reached pair
      ¬ WildPairNoStamp (A, none) q ∧
      -- mutation (ii): the null block's `.val` at the same `A` is in `EnvRel`, not in `EnvRel6 true`
      (∀ ι : PtrMap,
        Equiv.Sim.Instr.EnvRel ι [some (Name (string.ofString "p"))] #[.ptr 0] (locals x'.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] ∧
        ¬ EnvRel6 true ι [some (Name (string.ofString "p"))] #[.ptr 0] (locals x'.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)]) := by
  obtain ⟨A, e, x, x', -, c, fr, stk, s, fr', stk', s', -, w', hA, hE, hS, hx, -, -, hstep, hx', hp,
    hSI, hstart, hR, hc, hf, hb, hpc, hinst, -, -, hm, hf', hb', hp', he2, ⟨res, sole, hw'⟩, hst,
    -, -, -, -⟩ := wi_i2p_pair
  rw [hst] at hw'
  subst hw'
  refine ⟨A, e, x, x', c, fr, stk, s, fr', stk', s', _, hA, hE, hS, hx, hstep, hx', hp, hSI, hstart,
    hR, hc, hf, hb, hpc, hinst, hm, hf', hb', hp', he2, ⟨res, sole, rfl⟩, hst,
    fun ι => ⟨Reached.envRel_one hp (.noprovWild A res sole _),
      (Reached.wildPairs6_one_iff hp).2 (by simp [WildPair])⟩, ?_,
    fun ι => ⟨Reached.envRel_one hp (.nullBlockWild A), fun h => ?_⟩⟩
  · simp [WildPairNoStamp]
  · have := (Reached.wildPairs6_one_iff hp).1 h.2
    simp [WildPair] at this

end Equiv.Whole.WildPairsF6.Stamped
