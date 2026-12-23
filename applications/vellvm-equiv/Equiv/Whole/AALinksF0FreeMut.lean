import Equiv.Whole.AALinksF0Free
import Equiv.Whole.GlueF6AAExamples

/-!
# What `hZR` excludes, and where it is vacuous

Two companions of `AALinksF0Free.hZR_F0_bad` (`AALeaves`' `hZR`), for the reached instance
`AALinksF0FreeReached` on `zw_gep_malloc.ll`.

**(c) The mutation.** `FreeZeroOk p F R Bx` fails as soon as one reached, unexcused, log-closed `free`
head frees a local `(addr, some [aid])` with `addr = 0` and `R aid`:

* `not_freeZeroOk_of_head`: the generic refutation, its premises in `FreeZeroOk`'s own order.
* `relocR_of_mallocHead`: a reached `malloc` head whose next address (`nextAddr _ 8`) is `8 mod 16`
  puts its next allocation id in `relocR p F` (the constructor of `RelocTestAA.relocR`).
* `not_runHypF6AA_of_free0_relocR`: together with `hZR_F0_bad`, such a head at `F0 p` with
  `aid ∈ relocR p (F0 p)` refutes `RunHypF6AA p`. On `zw_gep_malloc.ll` (`%z = gep i8 %m, -ptrtoint
  %m`, `free(%z)`, Vellvm value `(0, some [aid of %m])`) this is the 8-mod-16 branch: if `%m`'s
  base is `8 mod 16`, `%m`'s id is in `relocR` and the program is outside `RunHypF6AA`; the run
  where it is `0 mod 16` is the one `hZR` holds on non-vacuously. This sentence describes the
  application in `AALinksF0FreeReached`; no declaration here proves it for `zw_gep_malloc.ll`.

**(d) The vacuity lemma.** `FreeZeroOk` only reads heads whose freed address is `0`:

* `freeZeroOk_of_ne0`: if every such head's freed address is non-zero, `FreeZeroOk p F E Bx` holds
  at **every** `E` (in particular `E := fun _ => True`), so it constrains nothing.
* `freeZeroOk_of_mallocBase`: the same when every freed address is a `malloc`/`alloca` base,
  `next_key_with_alignment M al` of some Vellvm memory `M` (`VMainF1.next_key_pos`: such a key is
  positive). This is why `witness_ret.ll`'s `free(%q)`/`free(%p)` exercise `hZR` only vacuously

Rule 6 (in this file):
* instance of (d): `freeZeroOk_ret1_true`, `freeZeroOk_of_ne0` at `E := fun _ => True` on `ret1.ll`
  (no `free` head is reached);
* mutation of (d): `not_freeZeroOk_true_of_head`, at a zero-address head, `E := True` fails
  (`not_freeZeroOk_of_head` at `R := True`), so (d)'s premise is what makes it hold;
* the reached instance of (c) on `zw_gep_malloc.ll` is the application of
  `not_freeZeroOk_of_head` for `AALinksF0FreeReached`. (c) is itself
  the mutation of the positive leaf `hZR_F0_bad`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Sim.VInstr (locals)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AALinksF0FreeMut

open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Whole.FreeSiteF6 (FreeZeroOk)

/-! ## (c) The mutation -/

/-- **(c) A zero-address `free` of an `R` id refutes `FreeZeroOk … R …`**: a reached, log-closed,
unexcused `free` head whose operand is a local `(addr, some [aid])` with `addr = 0` and `R aid`.
The premises are `FreeZeroOk`'s binders in order, followed by `R aid`. -/
theorem not_freeZeroOk_of_head {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    {Bx : VPos → Prop} {x : VPos} {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hR : Reach6 p F x) (hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x)
    (hB : ¬ Bx x) (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))))
    (hz : addr.toInt = 0) (hr : R aid) :
    ¬ FreeZeroOk p F R Bx :=
  fun h => h x t y addr aid hR hLC hB hhf hly hz hr

/-- **The 8-mod-16 branch puts the id in `relocR`**: a reached `malloc` head whose next address is
`8 mod 16` relocates its next allocation id (`RelocTestAA.relocR`'s constructor). -/
theorem relocR_of_mallocHead {p : Equiv.Fragment.Prog} {F : FTab} {x0 : VPos}
    (hR : Reach6 p F x0) (hm : (Equiv.Whole.GlueF4.headMalloc x0).isSome = true)
    (h8 : Equiv.Whole.RunHypF3.nextAddr x0.st.1 8 % 16 = 8) :
    Equiv.Whole.RelocTestAA.relocR p F
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x0.st.1.state_provenance) :=
  ⟨x0, hR, hm, rfl, h8⟩

/-- **(c) at the leaves**: a zero-address `free` head at `F0 p`, not excused by `Bad6AA`, whose id is
relocated, refutes `RunHypF6AA p` (through `hZR_F0_bad`). -/
theorem not_runHypF6AA_of_free0_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {x : VPos} {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hR : Reach6 p (Equiv.Whole.F6EntryF0.F0 p) x)
    (hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x)
    (hB : ¬ Bad6AA (Equiv.Corr.lower p) (Equiv.Whole.F6EntryF0.F0 p) x)
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))))
    (hz : addr.toInt = 0)
    (hr : Equiv.Whole.RelocTestAA.relocR p (Equiv.Whole.F6EntryF0.F0 p) aid) :
    ¬ Equiv.Whole.F6FullAA.RunHypF6AA p :=
  fun hA => not_freeZeroOk_of_head hR hLC hB hhf hly hz hr (Equiv.Whole.AALinksF0Free.hZR_F0_bad hp hA)

/-! ## (d) The vacuity lemma -/

/-- **(d) `FreeZeroOk` is vacuous where no freed address is `0`**: then it holds at every exemption
`E`, including `fun _ => True`. -/
theorem freeZeroOk_of_ne0 {p : Equiv.Fragment.Prog} {F : FTab} {Bx : VPos → Prop}
    (h : ∀ (x : VPos) (t : dtyp) (y : local_id) (addr : Z) (aid : N), Reach6 p F x →
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x → ¬ Bx x →
      Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
      Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) →
      addr.toInt ≠ 0)
    (E : N → Prop) : FreeZeroOk p F E Bx :=
  fun x t y addr aid hR hLC hB hhf hly hz => absurd hz (h x t y addr aid hR hLC hB hhf hly)

/-- **(d) at `malloc`/`alloca` bases**: if every freed address is `next_key_with_alignment M al` of
some Vellvm memory, it is positive (`VMainF1.next_key_pos`), and `FreeZeroOk` holds at every `E`. -/
theorem freeZeroOk_of_mallocBase {p : Equiv.Fragment.Prog} {F : FTab} {Bx : VPos → Prop}
    (h : ∀ (x : VPos) (t : dtyp) (y : local_id) (addr : Z) (aid : N), Reach6 p F x →
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x → ¬ Bx x →
      Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
      Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) →
      ∃ (M : memory) (al : N), addr = Vellvm.Semantics.Handlers.Memory.next_key_with_alignment M al)
    (E : N → Prop) : FreeZeroOk p F E Bx :=
  freeZeroOk_of_ne0 (fun x t y addr aid hR hLC hB hhf hly => by
    obtain ⟨M, al, rfl⟩ := h x t y addr aid hR hLC hB hhf hly
    have := Equiv.Sim.VMainF1.next_key_pos M al
    omega) E

/-! ## Rule 6 -/

/-- **Instance of (d)**: on `ret1.ll`, `FreeZeroOk` at `E := fun _ => True`, at every table and `Bx`
(no `free` head is reached). -/
theorem freeZeroOk_ret1_true (F : FTab) (Bx : VPos → Prop) :
    FreeZeroOk Equiv.Whole.ExamplesRunF1.ret1P F (fun _ => True) Bx :=
  freeZeroOk_of_ne0 (fun _ _ _ _ _ hR _ _ hhf _ => by
    simp [Equiv.Whole.GlueF4.headFree, Equiv.Whole.GlueF6AAExamples.code_nil_r1 hR] at hhf) _

/-- **Mutation of (d)**: at a zero-address head, `E := fun _ => True` fails, so (d)'s premise (no
freed address is `0`) is what makes `FreeZeroOk` hold at every `E`. -/
theorem not_freeZeroOk_true_of_head {p : Equiv.Fragment.Prog} {F : FTab} {Bx : VPos → Prop}
    {x : VPos} {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hR : Reach6 p F x) (hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x)
    (hB : ¬ Bx x) (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))))
    (hz : addr.toInt = 0) :
    ¬ FreeZeroOk p F (fun _ => True) Bx :=
  not_freeZeroOk_of_head hR hLC hB hhf hly hz trivial

end Equiv.Whole.AALinksF0FreeMut
