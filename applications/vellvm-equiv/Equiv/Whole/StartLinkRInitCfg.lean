import Equiv.Whole.StartLinkRInitBook
import Equiv.Whole.StartLinkLinkedShape

/-!
# R-init under (4): the shape and configuration facts

For the assembly of `StartLinkRInitAF.rel_init_stmt` (piece (c')).
Lemmas only, no new definition, no premise beyond `rel_init_stmt`'s.

* `mainPlain_of_corr`: `main`'s call is plain (`StartLinkPrologue.MainPlain`), from `CorrP`
  (`FuncRel.paramAttrs_empty`/`retAttrs_empty`/`cc` at `main`, as `fnShapeL_of_corr`).
* `reachL_of_silent`: silent linked steps stay reachable (`ReachL.step` with no event).
* `mrelA`/`mrelB`: `MRel` at the init pair's configurations (the call of `main` on `rootStack`
  against the linked call of `main` above the suspended start frame), for any renaming.
* `isStartSuspA`/`isStartSuspB`: the suspended start frames are `IsStartSusp`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkPrologue (MainPlain Silent startSuspA startSuspB argcV IsStartSusp
  StartShapeA StartShapeB)

namespace Equiv.Whole.StartLinkRInitBook
set_option autoImplicit false

/-- **`main`'s call is plain** (`MainPlain`: no parameter or return attributes, the default calling
convention), from `CorrP` on `main` (`InF6`'s definition facts). -/
theorem mainPlain_of_corr {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {main : Func}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hmo : Start.mainOf? m = some (f, main)) : MainPlain main := by
  have hg := StartLinkPrologue.mainOf?_get hmo
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨hpa0, hpa1, -⟩ :=
    Equiv.Corr.FactsF6.hA_of_inF6 hp.inF5.inF6 d (List.mem_of_getElem? hd)
  exact ⟨hR.paramAttrs_empty hpa1, hR.retAttrs_empty hpa0, hR.cc⟩

/-- **Silent steps stay reachable**: `ReachL` is closed under `Silent` (each step emits nothing). -/
theorem reachL_of_silent {lm : Module} {F : FnId} {a : M (List Val)} {o : Orc} :
    ∀ {N : Nat} {x y : MCfg}, ReachL lm F a o x → Silent lm o N x y → ReachL lm F a o y
  | 0, _, _, hx, hs => by cases hs; exact hx
  | _ + 1, _, _, hx, ⟨_, h1, hs⟩ => reachL_of_silent (ReachL.step hx h1) hs

/-- **`MRel` at the init pair, shape A**: `main`'s call with no argument, on `rootStack` and above
the suspended start frame. -/
theorem mrelA (ren : BlockId → BlockId) (lm : Module) (f : FnId) (main : Func) :
    MRel ren (startSuspA lm f main) (.call ⟨.fn f, [], [], {}⟩ rootStack)
      (.call ⟨.fn f, [], [], {}⟩ (.fn (startSuspA lm f main) :: rootStack)) :=
  ⟨⟨rfl, rfl, rfl, trivial⟩, [], rfl, rfl⟩

/-- **`MRel` at the init pair, shape B**: `main`'s call with `argc = 1` and the `argv` array
(the linked one is the unlinked one renamed), on `rootStack` and above the suspended start frame.
The argument types differ (`[]` against `[i32, ptr]`); `CallRel` ignores them at a `.fn` call. -/
theorem mrelB (ren : BlockId → BlockId) (lm : Module) (f : FnId) (main : Func) (arrU : Ptr) :
    MRel ren (startSuspB lm f main (renPtr ren arrU))
      (.call ⟨.fn f, [.int 32 (.val 1), .ptr (.val arrU)], [], {}⟩ rootStack)
      (.call ⟨.fn f, [argcV, .ptr (.val (renPtr ren arrU))], [.int 32, .ptr], {}⟩
        (.fn (startSuspB lm f main (renPtr ren arrU)) :: rootStack)) :=
  ⟨⟨rfl, by simp [argcV, renPPtr], rfl, trivial⟩, [], rfl, rfl⟩

/-- Shape A's suspended start frame is a start suspension. -/
theorem isStartSuspA {lm : Module} {f : FnId} {main : Func} (hS : StartShapeA lm f main)
    (hP : MainPlain main) : IsStartSusp lm (startSuspA lm f main) :=
  .inl ⟨f, main, hS, hP, rfl⟩

/-- Shape B's suspended start frame is a start suspension (any `argv` array). -/
theorem isStartSuspB {lm : Module} {n : Nat} {f : FnId} {main : Func} (hS : StartShapeB lm n f main)
    (hP : MainPlain main) (arr : Ptr) : IsStartSusp lm (startSuspB lm f main arr) :=
  .inr ⟨n, f, main, arr, hS, hP, rfl⟩

end Equiv.Whole.StartLinkRInitBook
