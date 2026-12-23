import FVM.Libraries.Memory.WeakModels.C11Ord
import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.C11Ord`

The classification of the orderings of `C11Ord`, each ordering checked, and its laws: a
sequentially consistent ordering or mode releases and acquires, and one that releases or acquires is
atomic; the modes with plain accesses (`Option C11Ord`) against the tests' own modes (`Mo`,
`FVM.Tests.Concurrency.Model.Support`): the map between them preserves the classification RC11
reads (`ModeClass.Preserves`), so the models give the same verdicts on both (`Cat.cons_mapMd`).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.C11Ord

open FVM.Concurrency FVM.Tests.Concurrency.Model

/-- Every ordering, weakest first. -/
def all : List C11Ord := [.relaxed, .acquire, .release, .acqRel, .seqCst]

#guard all.map (fun o => (ModeClass.atomic o, ModeClass.rel o, ModeClass.acq o, ModeClass.sc o)) ==
  [(true, false, false, false), (true, false, true, false), (true, true, false, false),
   (true, true, true, false), (true, true, true, true)]

#guard ([none] ++ all.map some).map (fun m : Option C11Ord => ModeClass.atomic m) ==
  [false, true, true, true, true, true]

#guard !ModeClass.rel (none : Option C11Ord) && !ModeClass.acq (none : Option C11Ord) &&
  !ModeClass.sc (none : Option C11Ord)

/-- The tests' modes as `Option C11Ord` modes, `none` for plain. -/
def ofMo : Mo → Option C11Ord
  | .na => none
  | .rlx => some .relaxed
  | .acq => some .acquire
  | .rel => some .release
  | .ar => some .acqRel
  | .sc => some .seqCst

/-- The map keeps the classification: the library's verdicts on a graph of `Mo` modes are those
on its image. -/
theorem ofMo_preserves : ModeClass.Preserves ofMo where
  atomic := by funext m; cases m <;> rfl
  rel := by funext m; cases m <;> rfl
  acq := by funext m; cases m <;> rfl
  sc := by funext m; cases m <;> rfl
  apart _ _ := rfl

example {o : C11Ord} (h : ModeClass.sc o = true) : ModeClass.rel o ∧ ModeClass.acq o :=
  ⟨C11Ord.sc_rel h, C11Ord.sc_acq h⟩

example : ModeClass.sc (some C11Ord.seqCst) = true ∧ ModeClass.atomic (some C11Ord.seqCst) = true :=
  ⟨rfl, C11Ord.opt_rel_atomic (C11Ord.opt_sc_rel rfl)⟩

example {m : Option C11Ord} (h : ModeClass.sc m = true) :
    ModeClass.acq m = true ∧ ModeClass.atomic m = true :=
  ⟨C11Ord.opt_sc_acq h, C11Ord.opt_acq_atomic (C11Ord.opt_sc_acq h)⟩

end FVM.Tests.Memory.WeakModels.C11Ord
