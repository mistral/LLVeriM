import LLVM2Lean.IR.Refine.Mem
import LLVM2Lean.IR.Sem.State
import FVM.Core.Choice.Refine
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The state relation of LLVM refinement (docs: refinement, "The state relation")

`StRel j ss st` is the `Rs` the LLVM instance of `SemM.RefinedBy` uses: the memories related by
`MemRel j` (`Refine/Mem.lean`), the same environment counter, the addresses and caught exceptions
equal modulo `j`, and the rest of the state equal: the active functions (`St.active`), the
activations (`St.acts`), the next activation id (`St.nextAct`, so that both sides mint the same
roots, `PPtr.InjRefines` relating tags by equality), the fast-path flag (`St.tagged`), the
pointers the environment may hold (`St.envHeld`) and the exit state. The internal counter is
left free, as in `IntEqv`: each side reads its own internal oracle at its own position, and the
generic congruences re-align them (`Reloc`). So is a thread step's pending refusal
(`StG.deferWhy`), which no step at `Mem` notes.

**Activations under a non-identity `j`**: the activations are related by equality, so their "based
on" shadows' block ids (`ParamShadow.blk`) are equal, not mapped through `j`. It agrees with mapping
them through `j` only under `Inj.id`, or while no shadow exists; relating `acts` through `j`
(`ListRel ActRel j`) is left to the simulation lemmas (none of `checkEffect`, `bindRoots`,
`accessVerdict` has one).

Since `SemM.RefinedBy` has a single state relation for the whole run, `j` is fixed: it must already
map every block the two runs will allocate (the *predicted* allocation laws of `Refine/Mem.lean`).
`Inj.id` is the instance every optimisation of `LLVM2Lean/Tests/IR/Refine` uses; `StRel.of_intEqv` makes
`IntEqv`, the relation of `refines_refl` and of behaviour inclusion, a special case.
-/

namespace LLVM2Lean.IR
open FVM

/-- Where the module's entities live, equal modulo `j`. -/
def AddrsRel (j : Inj) (a a' : Addrs) : Prop :=
  ListRel (PtrInj j) a.globals.toList a'.globals.toList ∧
  ListRel (PtrInj j) a.funcs.toList a'.funcs.toList ∧
  ListRel (PtrInj j) a.decls.toList a'.decls.toList ∧
  ListRel (fun x y => x.1 = y.1 ∧ PtrInj j x.2 y.2) a.blocks a'.blocks

theorem AddrsRel.refl_id (a : Addrs) : AddrsRel Inj.id a a :=
  ⟨ListRel.refl (fun _ => PtrInj.id_iff.2 rfl) _, ListRel.refl (fun _ => PtrInj.id_iff.2 rfl) _,
   ListRel.refl (fun _ => PtrInj.id_iff.2 rfl) _, ListRel.refl (fun _ => ⟨rfl, PtrInj.id_iff.2 rfl⟩) _⟩

/-- **The state relation of LLVM refinement**: memories related by `MemRel j`, the same
environment counter (the internal counter is free, as in `IntEqv`: each side consumes its own
internal oracle), entity addresses and caught exceptions equal modulo `j`, the same active
functions, activations, next activation id, fast-path flag, pointers the environment may hold and
exit state. A thread step's pending refusal (`StG.deferWhy`, never noted at `Mem`) is free. -/
structure StRel (j : Inj) (ss st : St) : Prop where
  mem : MemRel j ss.mem st.mem
  env : ss.ticks.env = st.ticks.env
  addrs : AddrsRel j ss.addrs st.addrs
  active : ss.active = st.active
  eh : ListRel (PtrInj j) ss.eh st.eh
  /-- The activations' limits. Their marks are block counts, equal under the predicted
  injections a fixed `j` allows. -/
  acts : ss.acts = st.acts
  atexit : ss.atexit = st.atexit
  /-- The next activation id: both sides mint the same roots (`bindRoots`). -/
  nextAct : ss.nextAct = st.nextAct
  /-- Whether a root exists: both sides take the same fast path (`StG.accessFree`). -/
  tagged : ss.tagged = st.tagged
  /-- The pointers the environment may hold: both sides judge its accesses alike
  (`checkEnvStep`). Their block ids are equal, not mapped through `j`, as for `acts`. -/
  envHeld : ss.envHeld = st.envHeld

open SemM in
/-- States equal up to the internal counter are related under the identity injection. -/
theorem StRel.of_intEqv {ss st : St} (h : IntEqv ss st) : StRel Inj.id ss st := by
  have hm := congrArg StG.mem h
  have ht := congrArg (fun s => s.ticks.env) h
  have ha := congrArg StG.addrs h
  have hac := congrArg StG.active h
  have he := congrArg StG.eh h
  have hx := congrArg StG.acts h
  have hy := congrArg StG.atexit h
  have hn := congrArg StG.nextAct h
  have hg := congrArg StG.tagged h
  have hh := congrArg StG.envHeld h
  simp only [atInt, St.hasTicks_setTicks, St.mem_setTicks, St.addrs_setTicks, St.active_setTicks,
    St.eh_setTicks, St.acts_setTicks, St.atexit_setTicks, St.ticks_setTicks, St.nextAct_setTicks,
    St.tagged_setTicks, St.envHeld_setTicks, St.hasTicks_ticks] at hm ht ha hac he hx hy hn hg hh
  exact ⟨hm ▸ MemRel.refl_id _, ht, ha ▸ AddrsRel.refl_id _, hac,
    he ▸ ListRel.refl (fun _ => PtrInj.id_iff.2 rfl) _, hx, hy, hn, hg, hh⟩

end LLVM2Lean.IR
