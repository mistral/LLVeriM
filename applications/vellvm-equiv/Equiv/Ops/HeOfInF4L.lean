import Equiv.Corr.FragmentF4
import Equiv.Corr.FragmentF4Examples
import LLVM2Lean.IR.Sem.Callback
import Equiv.Ops.AccessFreeF4Frames

/-!
# `he` from `InF4L`

`accessFree_builtin_F4` (`Equiv/Ops/AccessFreeF4.lean`) takes the premise
`he : e.attrs.mem.uniform?.getD .readwrite = .readwrite` for the environment frame `e` that a
declaration call pushes. That frame's attributes are `(dc.attrs.meet c.site).underExt ls`
(LLVM2Lean `Frame.lean`, `site := c.attrs` at `Step.lean`; `underExt` only sets `nosync`,
`Callback.lean`). F4's call sites have attributes `{}` (`callL4`), and `declL4` requires every
declaration's `memory` to be the default (`decl_mem_of_inF4L`, mirroring declOkD's `inertFnAttr`).
So `he` holds for every declaration of a module in `InF4L`: `he_of_inF4L`, which is
`AccessFreeF4Frames.he_of_meet` at `decl_mem_of_inF4L`; `he_needs_default_mem` is
`AccessFreeF4Frames.he_of_meet_read`.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR

/-- **`he` from `InF4L`**: a declaration of an F4 module, called from an F4 call site (attributes
`{}`), pushes a `readwrite` activation. -/
theorem he_of_inF4L {m : Module} (h : Equiv.Corr.InF4L m) {d : Nat} {dc : Decl}
    (hd : m.decls[d]? = some dc) (ls : List (Nat × ExtLimits)) :
    ((dc.attrs.meet ({} : FnAttrs)).underExt ls).mem.uniform?.getD .readwrite = .readwrite :=
  he_of_meet dc.attrs ls (Equiv.Corr.decl_mem_of_inF4L h hd)

/-- The same for `InF4frL`. -/
theorem he_of_inF4frL {m : Module} (h : Equiv.Corr.InF4frL m) {d : Nat} {dc : Decl}
    (hd : m.decls[d]? = some dc) (ls : List (Nat × ExtLimits)) :
    ((dc.attrs.meet ({} : FnAttrs)).underExt ls).mem.uniform?.getD .readwrite = .readwrite :=
  he_of_meet dc.attrs ls (Equiv.Corr.decl_mem_of_bodyL4 h.1 hd)

/-- The premise `InF4L` is needed: `memory(read)` on a declaration, met with `{}`, is not
`readwrite` (such a declaration is outside `InF4L`, `FragmentF4Examples.not_inF4L_dfreeMemNone`). -/
theorem he_needs_default_mem :
    ((({ mem := { other := .read, argmem := .read, inaccessiblemem := .read, errnomem := .read } }
      : FnAttrs).meet ({} : FnAttrs)).underExt []).mem.uniform?.getD .readwrite ≠ .readwrite :=
  he_of_meet_read

/-- Instance (rule 6): `lib_double_free.ll` (one of the 12 F4 pairs), its `malloc` declaration,
called from a call site with no attributes, pushes a `readwrite` activation. -/
theorem he_dfree_malloc {dc : Decl} (hd : Equiv.Corr.ExamplesHeap.dfreeM.decls[0]? = some dc) :
    ((dc.attrs.meet ({} : FnAttrs)).underExt []).mem.uniform?.getD .readwrite = .readwrite :=
  he_of_inF4L ⟨Equiv.Corr.FragmentF4Examples.bodyF4L_dfree_nosorry, by decide +kernel⟩ hd []

end Equiv.Ops
