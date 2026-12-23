import Equiv.Corr.ExamplesF4
import Equiv.Whole.RelF4

/-!
# `GlobalOpd` at a call's arguments (rule 6: instance and mutation)

`RelF4.globalOpd_of_callOkD4` discharges `call_step4_def`/`call_step4_putchar`/`call_step4_puts`'s
`hgo` (every argument of an F4 direct call satisfies `GlobalOpd`). On LLVM2Lean's corpus program
`stage0/fidelity/putscall.ll` (`ExamplesF4.putsV`/`putsM`, `Corr` by the kernel), whose `@main`
calls `puts(ptr @s)`:

* **Instance** `putscall_hgo`: the call `%r = call i32 @puts(ptr @s)` passes `callOkD4` at the
  program's name lists (kernel), so `globalOpd_of_callOkD4` gives `GlobalOpd` at its argument `@s`;
  `putscall_globalOpd_s` is that fact.
* **Mutation** `not_globalOpd_puts`: `@puts`, a declaration's name in the same module, is related
  by `ConstRel.decl` to `.extern 0`, so `GlobalOpd` fails for it; and `not_callOkD4_puts_arg`: the
  call with `@puts` as its argument is not `callOkD4` (its atom is not a global variable's name), so
  the premise of `globalOpd_of_callOkD4` is what excludes it.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.GlobalOpdCallExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes LLVM2Lean.IR Equiv.Corr.ExamplesF4

/-- `@s`. -/
def gS : exp dtyp := .EXP_Ident (.ID_Global (.Name (string.ofString "s")))
/-- `@puts`. -/
def fPuts : function_id := .Name (string.ofString "puts")

/-- The call of `putscall.ll`'s `@main`, `%r = call i32 @puts(ptr @s)`, with argument `a`. -/
def putsCall (a : exp dtyp) : instr dtyp :=
  .INSTR_Call (.DTYPE_Base (.DTYPE_I 32), .EXP_Ident (.ID_Global fPuts))
    [((.DTYPE_Base .DTYPE_Pointer, a), [])] [] []

/-- `@main`'s first instruction in Vellvm's dump, `(id, ins)`. -/
def headInstr : Option (instr_id × instr dtyp) :=
  putsV.m_definitions.head?.bind fun d => d.df_instrs.blks.head?.bind
    fun b => b.blk_code.head?.map (·.1)

/-- The dump's call (`#eval headInstr` prints `putsCall gS`; `instr` has no `DecidableEq`, so the
equality is not kernel-checked) passes `callOkD4`: kernel evaluation on the real instruction, not on
the hand-written copy. -/
theorem putsV_call : headInstr.any (fun i => Equiv.Corr.callOkD4 (Equiv.Corr.defNamesD putsV ++
    Equiv.Corr.declNamesD putsV) (Equiv.Corr.declNamesD putsV) (Equiv.Corr.globNamesD putsV) false
    i.1 i.2) = true := by
  decide +kernel

/-- `callOkD4` at the program's name lists. -/
theorem callOkD4_putsCall :
    Equiv.Corr.callOkD4 (Equiv.Corr.defNamesD putsV ++ Equiv.Corr.declNamesD putsV) (Equiv.Corr.declNamesD putsV) (Equiv.Corr.globNamesD putsV) false
      (.IId (.Name (string.ofString "r"))) (putsCall gS) = true := by
  decide +kernel

/-- **Instance**: `hgo` at the real call. -/
theorem putscall_hgo : ∀ p ∈ [(((.DTYPE_Base .DTYPE_Pointer : dtyp), gS), ([] : List param_attr))],
    Equiv.Sim.InstrF4Mem.GlobalOpd putsM p.1.2 := by
  obtain ⟨ws, hC⟩ := corr_puts
  exact Equiv.Whole.RelF4.globalOpd_of_callOkD4 hC callOkD4_putsCall

theorem putscall_globalOpd_s : Equiv.Sim.InstrF4Mem.GlobalOpd putsM gS :=
  putscall_hgo _ (List.mem_singleton_self _)

/-- **Mutation**: `@puts`, a declaration, fails `GlobalOpd`. -/
theorem not_globalOpd_puts :
    ¬ Equiv.Sim.InstrF4Mem.GlobalOpd putsM (.EXP_Ident (.ID_Global fPuts)) := by
  intro h
  cases hd : putsM.decls[0]? with
  | none => exact absurd hd (by decide +kernel)
  | some dc =>
    have hn : (putsM.decls[0]?).map (·.name) = some "puts" := by decide +kernel
    rw [hd] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    obtain ⟨g, hg⟩ := h rfl _ (Equiv.Corr.ConstRel.decl hd (by rw [hn]) (by decide +kernel))
    cases hg

/-- **Mutation** of the premise: with `@puts` as argument, the call is not `callOkD4`. -/
theorem not_callOkD4_puts_arg :
    Equiv.Corr.callOkD4 (Equiv.Corr.defNamesD putsV ++ Equiv.Corr.declNamesD putsV) (Equiv.Corr.declNamesD putsV) (Equiv.Corr.globNamesD putsV) false
      (.IId (.Name (string.ofString "r"))) (putsCall (.EXP_Ident (.ID_Global fPuts))) = false := by
  decide +kernel

end Equiv.Whole.GlobalOpdCallExamples

/-- info: 'Equiv.Whole.GlobalOpdCallExamples.putscall_hgo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Whole.GlobalOpdCallExamples.putscall_hgo
/-- info: 'Equiv.Whole.GlobalOpdCallExamples.putsV_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Whole.GlobalOpdCallExamples.putsV_call
/-- info: 'Equiv.Whole.GlobalOpdCallExamples.not_globalOpd_puts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Whole.GlobalOpdCallExamples.not_globalOpd_puts
