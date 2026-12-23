import Equiv.Whole.RelF4

/-!
# The per-head log guard `LogClosedAt`

The head-local relocation links (`RelocLinkHead`,
`FreeLinkHead`, `LoadLinkHead`, `RelocLinkPuts`) and the run-level premise predicates above them
(`ExemptHeadOpd`, `LoadFragHead`, `FreeZeroOk`, `PutsScanOk`) are asked only at reached heads `x`
where Vellvm's log is closed over the head's operands: `LogClosedAt q x`. The class proofs supply
it from `Mid6` at the same `x` (`MidBlockF6`'s `LocalsInLogG q x (argvOf d) ∧ MemInLogG q x`, and
the head instruction does not mention `argv`, `Equiv.Corr.instr_not_mentions_argv`), so the guard
adds no obligation for them; it makes the predicates weaker.

`ex` is the local excluded from `LocalsInLogG` (`argv`). It is tied to the head: the head
instruction does not mention it, so every operand local of the head is
covered by `LocalsInLogG`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AALogClosed

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (VPos)

/-- **The log guard at a head**: Vellvm's
log with the globals (`GlueF4.logG`) covers every allocation id carried by a local other than `ex`
(`RelF4.LocalsInLogG`) and by a pointer byte of a logged block (`GlueF4.MemInLogG`), where the head
instruction does not mention `ex`. -/
def LogClosedAt (q : mcfg dtyp) (x : VPos) : Prop :=
  ∃ ex : Option local_id,
    (∀ y, ex = some y → ∀ i c, x.top.code = i :: c → Equiv.Corr.instrMentionsD y i.1.2 = false) ∧
    Equiv.Whole.RelF4.LocalsInLogG q x ex ∧ Equiv.Whole.GlueF4.MemInLogG q x

/-- **The class-site discharge**: at a head `x.top.code = ins :: c` whose instruction does not
mention the excluded local, `LocalsInLogG` and `MemInLogG` (both in `Mid6`) give the guard. -/
theorem logClosedAt_of {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {ins : (instr_id × instr dtyp) × List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ins :: c) (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins.1.2 = false)
    (hLG : Equiv.Whole.RelF4.LocalsInLogG q x ex) (hMIL : Equiv.Whole.GlueF4.MemInLogG q x) :
    LogClosedAt q x :=
  ⟨ex, fun y hy i c' hc => by
    rw [hcode] at hc
    cases hc
    exact hxa y hy, hLG, hMIL⟩

/-- The `MidBlockF6` pair form (`hLGx x rfl` in `CallLibF6`). -/
theorem logClosedAt_of_pair {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {ins : (instr_id × instr dtyp) × List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ins :: c) (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins.1.2 = false)
    (h : Equiv.Whole.RelF4.LocalsInLogG q x ex ∧ Equiv.Whole.GlueF4.MemInLogG q x) :
    LogClosedAt q x :=
  logClosedAt_of hcode hxa h.1 h.2

end Equiv.Whole.AALogClosed
