import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.StartLinkPrologue

/-!
# A2 of `stepSim_stmt .call`: `initFn`'s parameter checks

`initFn` (Frame.lean:1470) checks each
argument against its parameter's entry attributes (`checkAttrs "parameter" a.forEntry v`). With
default parameter attributes, as in F4 (`paramAttrs_of_InF4L`), each check is `applyPoison {}`,
which is quiet and gives `polP`. So the checks return `args.map (polP s.mem)` and keep the state
(`checkArgs_run`). Under a `MemRen`, `polP` commutes with the renaming (`polP_map_ren`).

No statement; these are lemmas that
`StartLinkCallInitFn` imports.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkPrologue (polP run_applyPoison_empty)
open Equiv.Whole.UBFreeOracleIndepAReachInit (checkAttrs_forEntry_empty)

namespace Equiv.Whole.StartLinkCallInitArgs
set_option autoImplicit false

/-- One parameter check at default attributes. -/
theorem checkArg_run [Who] (o : Orc) (s : St) (v : Val) :
    (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val).run o s =
      .ret [] (.ok (polP s.mem v), s) := by
  rw [checkAttrs_forEntry_empty]; exact run_applyPoison_empty s v

/-- The checks over zipped pairs whose attributes are all default. -/
theorem checkPairs_run [Who] (o : Orc) (s : St) :
    ∀ (L : List (Val × ParamAttrs)), (∀ x ∈ L, x.2 = {}) →
      (L.mapM (fun (va : Val × ParamAttrs) => checkAttrs "parameter" va.2.forEntry va.1)
        : M (List Val)).run o s = .ret [] (.ok (L.map (fun x => polP s.mem x.1)), s)
  | [], _ => rfl
  | (v, a) :: L, hL => by
    have ha : a = {} := hL (v, a) (List.mem_cons_self ..)
    subst ha
    rw [List.mapM_cons, run_bind_ret (checkArg_run o s v),
      run_bind_ret (checkPairs_run o s L fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    rfl

/-- **`initFn`'s parameter checks at default attributes** return the arguments through `polP` and
keep the state. -/
theorem checkArgs_run [Who] (o : Orc) (s : St) (ps : List ParamAttrs) (hps : ∀ x ∈ ps, x = {})
    (args : List Val) :
    ((args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).mapM
        (fun (va : Val × ParamAttrs) => checkAttrs "parameter" va.2.forEntry va.1) :
        M (List Val)).run o s =
      .ret [] (.ok (args.map (StartLinkPrologue.polP s.mem)), s) := by
  have hall : ∀ x ∈ args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)), x.2 = {} := by
    intro x hx
    rcases List.mem_append.mp (List.of_mem_zip hx).2 with h | h
    · exact hps _ h
    · exact List.eq_of_mem_replicate h
  rw [checkPairs_run o s _ hall]
  congr 3
  have hlen : args.length ≤ (ps ++ List.replicate args.length ({} : ParamAttrs)).length := by
    simp
  conv => rhs; rw [← List.map_fst_zip hlen, List.map_map]
  rfl

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **`polP` commutes with the renaming**, over a list of arguments. -/
theorem polP_map_ren (h : MemRen ren δ extra Z mU mL) (args : List Val) :
    (args.map (renVal ren)).map (polP mL) = (args.map (polP mU)).map (renVal ren) := by
  simp only [List.map_map]
  exact List.map_congr_left fun v _ => StartLinkRelCtlArms.polP_ren h v

end

end Equiv.Whole.StartLinkCallInitArgs
