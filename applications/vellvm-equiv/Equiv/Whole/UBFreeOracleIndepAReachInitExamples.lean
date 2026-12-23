import Equiv.Whole.UBFreeOracleIndepAReachInit
import Equiv.Whole.FnF4PtrLocalExamples

/-!
# Oracle independence (A): rule 6 for `initFn_post`

**N1, the instance.** `wr9_initFn_post` runs on `fn_call_ptr_local.ll`'s callee `@wr9(ptr %p)`
(function 0). The callee is entered by `initFn` (kernel-evaluated, `wr9_init_ok`) with one pointer
argument `p9` (block 1, offset 0, no tags) from the initial state at `Orc.zero`. Both premises of
`initFn_post` hold at that callee: `hf`, and `hpa` (`wr9_fn`, every declared parameter attribute is
`{}`, decided). The run returns, and so the conclusion follows: `pushFrameB` succeeds, the final memory
is its result, and every register of the new frame is `BlkSub` of the pointer argument.

`p9` stands in for `@main`'s `alloca` pointer. `initFn` reads only the argument's shape (its block
and tags under `applyPoison {}`/`rootArgs`), not that block's contents.

**N2, why `hpa`.** `hpa` is what makes `initFn`'s argument check `checkAttrs "parameter"
a.forEntry` (`Sem/Frame.lean:1416`) collapse to `ValMd.applyPoison {}`
(`checkAttrs_forEntry_empty`). With a non-default attribute it does more:
* `nonnull`/`align`/`range` poison leaves the `{}` metadata keeps;
* `noundef` is UB on poison;
* `dereferenceable(n)` reads the bytes (`checkDerefBytes`);
* an unmodelled attribute is `unsupported`.

`initFn_post`'s proof (the `hpairs` step) relies on this collapse. In F4, `hpa` holds at every callee
by `UBFreeOracleIndepB.paramAttrs_of_InF4L`, which is how `initCase` discharges it.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReachInitExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.FnF4PtrLocalExamples
open Equiv.Whole.UBFreeOracleIndepAReachInit
set_option autoImplicit false

/-- A decidable test for "the run returned normally". -/
def okRun {α : Type} (t : T Event (Except Outcome α × St)) : Bool :=
  match t with
  | .ret _ (.ok _, _) => true
  | _ => false

theorem okRun_eq {α : Type} {t : T Event (Except Outcome α × St)} (h : okRun t = true) :
    ∃ l a s, t = .ret l (.ok a, s) := by
  unfold okRun at h; split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

/-- The pointer argument of the instance: block 1, offset 0, no tags. -/
def p9 : Val := .ptr (.val ⟨1, 0, []⟩)

/-- `@wr9` is function 0 of `fn_call_ptr_local.ll`, and its declared parameter attributes are all
the default ones (`initFn_post`'s `hf` and `hpa`). -/
theorem wr9_fn : ∃ fn, localM.funcs[0]? = some fn ∧ ∀ x ∈ fn.paramAttrs, x = ({} : ParamAttrs) := by
  refine ⟨_, rfl, ?_⟩; decide +kernel

/-- `initFn` enters `@wr9` with `p9` and returns. -/
theorem wr9_init_ok :
    okRun ((haveI : Who := Who.main; (initFn {} localM 0 [p9] {} : M FnFrame)).run
      Orc.zero St.init) = true := by
  decide +kernel

/-- **N1: `initFn_post` at `@wr9`.** The premises hold together, the run returns, and its
conclusion holds: one frame pushed and charged, every register `BlkSub` of the pointer argument, no
pending call arguments. -/
theorem wr9_initFn_post :
    ∃ fn l fr s' m1, localM.funcs[0]? = some fn ∧ (∀ x ∈ fn.paramAttrs, x = ({} : ParamAttrs)) ∧
      (haveI : Who := Who.main; (initFn {} localM 0 [p9] {} : M FnFrame)).run Orc.zero St.init =
        .ret l (.ok fr, s') ∧
      St.init.mem.pushFrameB {} 0 = .ok m1 ∧ s'.mem = m1 ∧
      (∀ v ∈ fr.env.toList, BlkSub p9 v) ∧ fr.callArgs = [] := by
  obtain ⟨fn, hf, hpa⟩ := wr9_fn
  obtain ⟨l, fr, s', h⟩ := okRun_eq wr9_init_ok
  obtain ⟨m1, h1, h2, h3, h4⟩ := @initFn_post Who.main {} localM 0 fn {} hf hpa (h := h)
  refine ⟨fn, l, fr, s', m1, hf, hpa, h, h1, h2, fun v hv => ?_, h4⟩
  obtain ⟨u, hu, hb⟩ := h3 v hv
  simp only [List.mem_singleton] at hu; subst hu; exact hb

end Equiv.Whole.UBFreeOracleIndepAReachInitExamples
