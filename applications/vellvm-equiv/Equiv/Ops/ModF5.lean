import Equiv.Ops.MemInvInitF4Mod
import Equiv.Corr.FragmentF5

/-!
# `ModF4` from F5

`memInv_init_F4_main0`/`memInv_init_F4_argc` (`MemInvInitF4`) and the F4 entry chain take
`ModF4 q m` as a premise. `modF4_of_inF4` (`MemInvInitF4Mod`) derives it from `InF4 p` and
`CorrP p m`. `modF4_of_inF5` derives it from `InF5 p` and `CorrP p m`, for the F5 entry.

`ModF4.ok` is a disjunction: F4's clause (`atomD2` initialisers at a
`LayoutMemTy.byteTy` type) or F5's clause (`atomD5` initialisers at a `memTyD5` type, which admits
`float` and `double` leaves). A global of F5 (`globalOkD5`, through lemma (c), `lower_F5`) is in
F5's clause:
* `ok`: `globalOkD5 (globNamesD q) g` gives `memTyD5 g.g_typ` and `atomD5 (globNamesD q) e` of its
  initialiser, with `globNamesD q = q.m_globals.map (·.g_ident)`;
* `nodup`: `f5frD?`'s `(declNamesD q ++ defNamesD q ++ globNamesD q).Nodup`, which is `ModF4`'s
  list;
* `globals`, `noKernel`: `Corr`'s.

The instances (a `double` global; the `ptr` global and `x86_fp80` mutations) are in
`ModF5Examples`.

**Status: proved.**
-/

set_option autoImplicit false

namespace Equiv.Ops.MemInvInitF4

/-- **`ModF4` from F5 and the correspondence**: for a program `p` of F5 whose lowering
`Corr`-relates to `m` (`CorrP p m`), `ModF4 (lower p) m`, through `ModF4.ok`'s F5 clause. -/
theorem modF4_of_inF5 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m) :
    ModF4 (Equiv.Corr.lower p) m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hq : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F5 p hp
  unfold Equiv.Corr.f5frD? at hq
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨-, hgl⟩, -⟩, -⟩, hnd⟩, -⟩, -⟩ := hq
  refine ⟨hw.globals, ?_, ?_, hw.kernels⟩
  · intro g hg
    have hok := hgl g hg
    simp only [Equiv.Corr.globalOkD5, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨-, hmt⟩, hx⟩, -⟩, -⟩ := hok
    refine .inr ⟨fun e he => ?_, hmt⟩
    rw [he] at hx
    exact hx
  · simpa [Equiv.Corr.declNamesD, Equiv.Corr.defNamesD, Equiv.Corr.globNamesD, List.map_append,
      List.map_map, Function.comp_def, List.append_assoc] using hnd

end Equiv.Ops.MemInvInitF4
