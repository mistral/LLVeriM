import Equiv.Whole.EntryF6LRetCore
import Equiv.Whole.EntryF6PtrLRetExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops.MemInvInitF4ModExamples

/-! # Rule 6 for `EntryF6LRetCore`

`entry_f4_ptrinit.ll` (`PB`/`mB`) has `@p = global ptr @g`: `@p`'s initialiser is
`Const.global 0 0` (`init_p_PB`), whose evaluation reads the address table. This is the impure case
`InitModuleNoOom.initModule_ret` excludes and the core exists for.

* `initModule_PB`, `mainSetupL_PB`: `initModule_ret6` / `mainSetupL_ret6` applied at `PB`/`mB`
  (`inF6_PB`, `corrP_PB`), with the size bounds from `EntryF6PtrLRetExamples.premises6_PB`.
* Mutation of `AddrsOk`: `St.init`'s address table is empty (`not_addrsOk_init`), and there
  `Const.eval` of `@g`'s address does not return a quiet `.ok` (`constEval_PB_empty`, kernel run at
  `Orc.zero`). So `constEval_ret`'s `AddrsOk` premise is needed.
-/

namespace Equiv.Whole.EntryF6LRetCoreExamples

/-- `mB`'s initialisers: `@g = 7`, and `@p` is `@g`'s address (the impure case). -/
theorem init_p_PB : mB.globals.toList.map (·.init) = [some (.int 32 7), some (.global 0 0)] := by
  decide +kernel

/-- **`initModule` returns at the pointer-global probe**, every oracle. -/
theorem initModule_PB (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule mB : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) := by
  obtain ⟨⟨-, -, hal, hB⟩, -⟩ := Equiv.Whole.EntryF6PtrLRetExamples.premises6_PB
  exact Equiv.Whole.EntryF6LRetCore.initModule_ret6 Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB hal
    (by omega) o

/-- **`main`'s set-up returns at the pointer-global probe**, every oracle. -/
theorem mainSetupL_PB (f : FnId) (o : Orc) :
    ∃ pl s1, (Equiv.Sim.L.mainSetupL mB f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := by
  obtain ⟨⟨-, -, hal, hB⟩, -⟩ := Equiv.Whole.EntryF6PtrLRetExamples.premises6_PB
  exact Equiv.Whole.EntryF6LRetCore.mainSetupL_ret6 Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB f
    "todo" hal (by rw [Nat.add_assoc, Equiv.Whole.EntryF6PtrLRet.todo_len]; omega) o

/-- Whether a run returns quietly with a value. -/
def okRet {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret [] (.ok _, _) => true
  | _ => false

/-- `Const.eval` of `@g`'s address at `St.init`'s empty address table: not a quiet `.ok`. -/
theorem constEval_PB_empty_b :
    okRet ((haveI : Who := Who.main; (Const.eval (.global 0 0) : M Val)).run Orc.zero St.init) = false := by
  decide +kernel

/-- Mutation: at `St.init`'s empty address table (`AddrsOk` fails), `@p`'s initialiser does not
return a value. -/
theorem constEval_PB_empty :
    ¬ ∃ v s, (haveI : Who := Who.main; (Const.eval (.global 0 0) : M Val)).run Orc.zero St.init =
      .ret [] (.ok v, s) := by
  rintro ⟨v, s, h⟩
  have := constEval_PB_empty_b
  rw [h] at this
  cases this

/-- `St.init`'s address table is empty, so `AddrsOk` fails there. -/
theorem not_addrsOk_init : ¬ Equiv.Whole.EntryF6LRetCore.AddrsOk mB St.init.addrs := by
  intro h
  have : St.init.addrs.globals.size = 2 := h.1
  revert this
  decide +kernel

end Equiv.Whole.EntryF6LRetCoreExamples
