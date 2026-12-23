import Equiv.Whole.PutsArgSingleF6
import Equiv.Whole.F6RunHypInstClauses

/-!
# Rule 6 for `PutsArgSingle`'s `hf0`

`PutsArgSingleF6.putsArgSingle` proves `AARelocObsLogged.PutsArgSingle p F` at `InF6` because the
predicate asks for the argument's provenance only at a direct call `call @puts(e)` (`hf0`), where
`libArgsOkD` pins the argument to a global.

* **Mutation: another callee** (`putsArg_needs_callee`): at a position whose local `%f` holds the
  address `0` and whose local `%s` holds a pointer with two provenance ids `some [1, 2]`, the call
  `call %f(%s)` evaluates its callee to a value that `F := {0 ↦ puts_denotation}` binds to `puts`'
  denotation, and the argument to that pointer. Every premise of `PutsArgSingle` past the head holds
  except `hf0` (the callee is the local `%f`, not `@puts`), and the conclusion
  `∃ aid, sp.2 = some [aid]` fails. So without `hf0` the predicate is false at such a head, and
  `hf0` is the binder that carries the lemma. The same holds for a wildcard argument
  (`putsArg_needs_callee_wild`, `sp.2 = none`). Scope: these positions are given by their locals
  and are not reached. They refute `PutsArgSingle`'s body without `hf0`; they do not exhibit a
  reached `InF6` head whose callee is not `@puts`, which `InF6` likely excludes (`callOkD5` asks
  for a global callee among the module's names).
* **Instance at a reached `@puts` head:** not given here; it needs a reached-`puts` witness.
  `putsArgSingle` itself holds at every `F`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.PutsArgSingleF6Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- The function table binding address `0` to `puts`' denotation. -/
def Fputs : FTab :=
  Vellvm.Utils.IntMaps.add (Z.ofInt 0) Vellvm.Semantics.Libraries.puts_denotation Vellvm.Utils.IntMaps.empty

/-- The callee value `0` binds to `puts`' denotation in `Fputs`. -/
theorem lookup_Fputs (pr : Option (List N)) :
    lookup_defn (DVALUE_Base (DVALUE_Pointer ((Z.ofInt 0, pr) : Equiv.Bridge.VPtr))) Fputs =
      some Vellvm.Semantics.Libraries.puts_denotation := by
  rfl

/-- **Mutation, another callee**: at a position whose local `fid` holds `puts`' address in `Fputs`
and whose local `sid` holds a pointer `(a, pr)` with no single provenance, the head `call %fid(%sid)`
meets every premise of `PutsArgSingle` past the head (the callee's value binds to
`puts_denotation`, the argument evaluates to the pointer) except `hf0`, and the conclusion fails.
The position is arbitrary, not reached (see the module docstring). -/
theorem putsArg_needs_callee (x : VPos) (fid sid : raw_id) (t : dtyp) (pf : Option (List N))
    (a : Z) (pr : Option (List N)) (hpr : ∀ aid, pr ≠ some [aid])
    (hf : Maps.lookup fid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, pf))))
    (hs : Maps.lookup sid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    (∃ fv, EvalTo Fputs none (EXP_Ident (ID_Local fid)) x.st fv ∧
      lookup_defn fv Fputs = some Vellvm.Semantics.Libraries.puts_denotation) ∧
    EvalTo Fputs (some t) (EXP_Ident (ID_Local sid)) x.st
      (DVALUE_Base (DVALUE_Pointer ((a, pr) : Equiv.Bridge.VPtr))) ∧
    (EXP_Ident (ID_Local fid) : exp dtyp) ≠ EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) ∧
    ¬ ∃ aid, ((a, pr) : Equiv.Bridge.VPtr).2 = some [aid] :=
  ⟨⟨_, Equiv.Whole.F6RunHypInstClauses.evalTo_local hf, lookup_Fputs pf⟩,
    Equiv.Whole.F6RunHypInstClauses.evalTo_local hs, (fun h => by cases h),
    fun ⟨aid, h⟩ => hpr aid h⟩

/-- The mutation at a two-id provenance `some [1, 2]`. -/
theorem putsArg_needs_callee_two (x : VPos) (fid sid : raw_id) (t : dtyp) (pf : Option (List N))
    (a : Z)
    (hf : Maps.lookup fid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, pf))))
    (hs : Maps.lookup sid (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [N.ofNat 1, N.ofNat 2])))) :
    (∃ fv, EvalTo Fputs none (EXP_Ident (ID_Local fid)) x.st fv ∧
      lookup_defn fv Fputs = some Vellvm.Semantics.Libraries.puts_denotation) ∧
    EvalTo Fputs (some t) (EXP_Ident (ID_Local sid)) x.st
      (DVALUE_Base (DVALUE_Pointer ((a, some [N.ofNat 1, N.ofNat 2]) : Equiv.Bridge.VPtr))) ∧
    (EXP_Ident (ID_Local fid) : exp dtyp) ≠ EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) ∧
    ¬ ∃ aid, ((a, some [N.ofNat 1, N.ofNat 2]) : Equiv.Bridge.VPtr).2 = some [aid] :=
  putsArg_needs_callee x fid sid t pf a _ (fun _ h => by simp at h) hf hs

/-- The mutation at the wildcard provenance `none`. -/
theorem putsArg_needs_callee_wild (x : VPos) (fid sid : raw_id) (t : dtyp) (pf : Option (List N))
    (a : Z)
    (hf : Maps.lookup fid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, pf))))
    (hs : Maps.lookup sid (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, none)))) :
    (∃ fv, EvalTo Fputs none (EXP_Ident (ID_Local fid)) x.st fv ∧
      lookup_defn fv Fputs = some Vellvm.Semantics.Libraries.puts_denotation) ∧
    EvalTo Fputs (some t) (EXP_Ident (ID_Local sid)) x.st
      (DVALUE_Base (DVALUE_Pointer ((a, none) : Equiv.Bridge.VPtr))) ∧
    (EXP_Ident (ID_Local fid) : exp dtyp) ≠ EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) ∧
    ¬ ∃ aid, ((a, none) : Equiv.Bridge.VPtr).2 = some [aid] :=
  putsArg_needs_callee x fid sid t pf a _ (fun _ h => by cases h) hf hs

/-- **Instance**: at `InF6`, `PutsArgSingle` holds at every function table, in particular `Fputs`. -/
theorem putsArgSingle_Fputs {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.AARelocObsLogged.PutsArgSingle p Fputs :=
  Equiv.Whole.PutsArgSingleF6.putsArgSingle hp

end Equiv.Whole.PutsArgSingleF6Examples
