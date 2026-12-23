import Equiv.Whole.WildPairsF6
import Equiv.Whole.RelEntry

/-!
# The pairing clause at a callee's entry

`RelEntry.envRel_callee_entry` relates Vellvm's callee frame `argFrame dfg args` to LLVM2Lean's
`vs.toArray` on the arguments' scope. At `wild := true` `EnvRel6` also asks for `WildPairs6`; it
holds when every argument pair meets `WildPairV` (`ArgsWild`), which is what the caller's own
`EnvRel6 true` gives for operands read from locals.

* `ArgsWild args vs`: the `j`-th argument value and the `j`-th LLVM2Lean value meet `WildPairV`.
* `wildPairs6_callee_entry`: `WildPairs6` at a callee's entry, from `ArgsWild`.
* `envRel6_callee_entry`: `EnvRel6 wild` at a callee's entry, the `WildPairs6` half asked only at
  `wild = true`. At `false` it is `envRel_callee_entry` itself.
* `callee_entry_wild_pair`: rule 6, an instance (`noprovWild`) and a mutation (`nullBlockWild`,
  `ArgsRel` holds but `EnvRel6 true` fails) at a one-parameter callee.

`ArgsWild` is a premise: at a call site it comes from the caller's `EnvRel6 true` for an argument
read from a local, and from operand evaluation for a constant argument (a global, `null`, a constant
`inttoptr`); the call class discharges it.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.InterpretationStack
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap PtrRel)
open Equiv.Corr (VDef)
open LLVM2Lean.IR (Val)
open Equiv.Whole.RelEntry (ArgsRel lookup_argFrame envRel_callee_entry)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

/-- **The arguments meet the pairing clause** pointwise: the `j`-th Vellvm argument value and the
`j`-th LLVM2Lean value meet `WildPairV`. -/
def ArgsWild (args : List (dtyp × dvalue)) (vs : List Val) : Prop :=
  ∀ (j : Nat) (a : dtyp × dvalue) (v : Val), args[j]? = some a → vs[j]? = some v → WildPairV a.2 v

/-- **`WildPairs6` at a callee's entry**: with distinct parameter names and as many arguments as
parameters, `ArgsWild` gives the pairing clause on the parameters' scope. -/
theorem wildPairs6_callee_entry (s1 : FusedS) (dfg : VDef) {args : List (dtyp × dvalue)}
    {vs : List Val} (hN : (df_args dfg).Nodup) (hlen : args.length = (df_args dfg).length)
    (hW : ArgsWild args vs) :
    WildPairs6 ((df_args dfg).map some) (locals (callSt s1 dfg args)) vs.toArray := by
  intro lvl x dv w hx hl hw
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨x', hx', hxx⟩ := hx
  cases hxx
  have hlt : lvl < (df_args dfg).length := (List.getElem?_eq_some_iff.1 hx').1
  have ha : args[lvl]? = some args[lvl] := List.getElem?_eq_getElem (by omega)
  have hl' := lookup_argFrame s1 dfg args hN hlen hx' ha
  rw [hl] at hl'
  cases hl'
  have hw' : vs[lvl]? = some w := by simpa using hw
  exact hW lvl _ w ha hw'

/-- **`EnvRel6` at a callee's entry** (`RelEntry.envRel_callee_entry` at any `wild`): at `true` the
arguments must meet `ArgsWild`. -/
theorem envRel6_callee_entry {wild : Bool} (ι : PtrMap) (s1 : FusedS) (dfg : VDef)
    {tys : List LLVM2Lean.IR.Ty} {args : List (dtyp × dvalue)} {vs : List Val}
    (hN : (df_args dfg).Nodup) (hlen : (df_args dfg).length = tys.length)
    (hA : ArgsRel ι args tys vs) (hW : wild = true → ArgsWild args vs) :
    EnvRel6 wild ι ((df_args dfg).map some) tys.toArray
      (locals (callSt s1 dfg args)) vs.toArray := by
  have hE := envRel_callee_entry ι s1 dfg hN hlen hA
  cases wild
  · exact hE
  · exact ⟨hE, wildPairs6_callee_entry s1 dfg hN (by have := hA.1; have := hA.2.1; omega) (hW rfl)⟩

/-- **Rule 6 at a callee's entry**: for any callee with one parameter `x`
(of pointer type) called with a wild pointer `(A, none)`,
* **instance**: against `.noprov` (`noprovWild`) `envRel6_callee_entry` applies at `wild := true`;
* **mutation**: against the null block's `.val` (`nullBlockWild`) `ArgsRel` holds, but the callee's
  entry is not in `EnvRel6 true`, so `ArgsWild` is not implied by `ArgsRel`. -/
theorem callee_entry_wild_pair (ι : PtrMap) (s1 : FusedS) (dfg : VDef) (x : local_id)
    (hx : df_args dfg = [x]) (A : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) :
    EnvRel6 true ι ((df_args dfg).map some) #[.ptr 0]
        (locals (callSt s1 dfg [(.DTYPE_Base .DTYPE_Pointer, .DVALUE_Base (.DVALUE_Pointer (A, none)))]))
        #[.ptr (.noprov (BitVec.ofInt 64 A.toInt) res sole none)] ∧
      ArgsRel ι [(.DTYPE_Base .DTYPE_Pointer, .DVALUE_Base (.DVALUE_Pointer (A, none)))] [.ptr 0]
        [.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] ∧
      ¬ EnvRel6 true ι ((df_args dfg).map some) #[.ptr 0]
        (locals (callSt s1 dfg [(.DTYPE_Base .DTYPE_Pointer, .DVALUE_Base (.DVALUE_Pointer (A, none)))]))
        #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] := by
  have hN : (df_args dfg).Nodup := by rw [hx]; simp
  have hlen : (df_args dfg).length = [LLVM2Lean.IR.Ty.ptr 0].length := by rw [hx]; rfl
  have hArel : ∀ q : LLVM2Lean.IR.PPtr, PtrRel ι (A, none) q →
      ArgsRel ι [(.DTYPE_Base .DTYPE_Pointer, .DVALUE_Base (.DVALUE_Pointer (A, none)))] [.ptr 0]
        [.ptr q] := by
    intro q hq
    refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
    match j, ha, ht, hv with
    | 0, ha, ht, hv =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ht hv
      subst ha ht hv
      exact ⟨.ptr, .ptr _ _ hq⟩
  refine ⟨envRel6_callee_entry (wild := true) ι s1 dfg hN hlen
      (hArel _ (.noprovWild A res sole)) (fun _ j a v ha hv => ?_),
    hArel _ (.nullBlockWild A), fun h => ?_⟩
  · match j, ha, hv with
    | 0, ha, hv =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
      subst ha hv
      exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
  · have hx0 : (df_args dfg)[0]? = some x := by rw [hx]; rfl
    have hl := lookup_argFrame s1 dfg
      [(.DTYPE_Base .DTYPE_Pointer, .DVALUE_Base (.DVALUE_Pointer (A, none)))] hN
      (by rw [hx]; rfl) hx0 rfl
    have := h.2 0 x _ _ (by rw [List.getElem?_map, hx0]; rfl) hl rfl
    simp [WildPairV, WildPair] at this

end Equiv.Whole.WildPairsF6
