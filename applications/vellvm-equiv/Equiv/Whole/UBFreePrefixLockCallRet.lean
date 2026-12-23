import Equiv.Whole.UBFreePrefixLockProofF4

/-!
# The call and return cases of the path

Proves `call_case_stmt` and `ret_case_stmt`
(`UBFreePrefixLockProofF4`) for an arbitrary lock state `Lk`,
from two kinds of premise, which are exactly what these cases need `Lk` (layer 4) to carry:

* **`Lk` follows the step** (`hLk`, in the `Done ∨ Lk z'` form): the
  lock's successor is given explicitly, `callLockNext z x'` (push the real new caller on the lock's
  callers) and `retLockNext z x'` (pop the lock's first caller); top frame, state and log are the
  real ones.
* **The call head walks one call node** (`hNW`, call case only): `NWalkOneCall F (denote_instr i
  x.top.va) x.st` at an `Ok` position whose head `i` is a call. `nwalkOneCall_of_okD4` gives it from
  `instrOkD4 … i.1 = true` (`VNormRunner.nwalkOneCall_call_instr`), so a code-in-fragment fact in
  `Ok` or `Lk` suffices.

`SimPos` is then discharged in full: for a call, the new caller is related to itself by the
`VStep.call` premise (`CallPrem`) and `hNW`; for a return, the real and lock tails are the tails of
`CallersSim`. Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockCallRet

open Equiv.Whole.UBFreePrefixLockProofF4
open Equiv.Whole.RunHypF3 (VCaller VStep VPos FTab VInstrT isCall)
open Equiv.Whole.VNormRunner (CallPrem NWalkOneCall)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The lock's position after a real call step `x ⟶ x'` from lock position `z`: the real top frame,
state and log, and the real new caller pushed on the lock's callers. -/
def callLockNext (z x' : VPos) : VPos :=
  ⟨x'.top, x'.callers.take 1 ++ z.callers, x'.st, x'.log⟩

/-- The lock's position after a real return step `x ⟶ x'` from lock position `z`: the real top
frame, state and log, and the lock's first caller popped. -/
def retLockNext (z x' : VPos) : VPos :=
  ⟨x'.top, z.callers.drop 1, x'.st, x'.log⟩

/-- A call head in the F4 decider walks one call node (`nwalkOneCall_call_instr`). -/
theorem nwalkOneCall_of_okD4 (F : FTab) {fr : Bool} {names libs : List function_id}
    {gl : List global_id} {ha : Bool} {i : VInstrT} (hc : isCall i = true)
    (hok : Equiv.Corr.instrOkD4 fr names libs gl ha i.1 = true)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (s : FusedS) :
    NWalkOneCall F (denote_instr i va) s := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call d args anns obs =>
    obtain ⟨dt, fe⟩ := d
    exact Equiv.Whole.VNormRunner.nwalkOneCall_call_instr F hok md va s
  | _ => simp [isCall] at hc

/-- **The call case** for any `Lk` that follows call steps (`hLk`) at positions whose call head
walks one call node (`hNW`), is the instruction before the rest of the code in the current block
(`hSite`, the call site that `CallerSim` pins), and is called in the state it starts from (`hS1`: an
F4 call head reads its arguments and callee without changing the state). -/
theorem call_case {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hNW : ∀ x, Ok x → ∀ i c, x.top.code = i :: c → isCall i = true →
      NWalkOneCall F (denote_instr i x.top.va) x.st)
    (hSite : ∀ x, Ok x → ∀ i c, x.top.code = i :: c → isCall i = true →
      ∃ (b : block dtyp) (pre : code dtyp), RM.find x.top.cur x.top.bmap = some b ∧ b.blk_code = pre ++ i :: c)
    (hS1 : ∀ x, Ok x → ∀ i c, x.top.code = i :: c → isCall i = true →
      ∀ dt cc fv args K s1, CallPrem F (denote_instr i x.top.va) x.st dt cc fv args K s1 → s1 = x.st)
    (hLk : ∀ x x' z, Ok x → Lk z → SimPos F x z → CallStep q F x x' → x'.st.2.2 = x.st.2.2 →
      Done ∨ Lk (callLockNext z x')) :
    call_case_stmt q F Ok Lk Done := by
  intro x x' z hx hz hs hstep hg
  rcases hLk x x' z hx hz hs hstep hg with hd | hl
  · exact .inl hd
  refine .inr ⟨_, hl, ?_⟩
  obtain ⟨hv, -, i0, c0, hc0, hi0⟩ := hstep
  obtain ⟨htop, hst, hlog, hcs⟩ := hs
  cases hv with
  | instr fr i c cs s s' log log' hc hic _ _ =>
    simp only at hc0; rw [hc] at hc0; cases hc0; rw [hic] at hi0; cases hi0
  | jump fr cs s s' s'' log tgt b hc _ _ _ =>
    simp only at hc0; rw [hc] at hc0; cases hc0
  | ret fr c cs s s2 s3 log v fm hc _ _ _ =>
    simp only at hc0; rw [hc] at hc0; cases hc0
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic hp _ _ _ _ =>
    have hw : NWalkOneCall F (denote_instr i fr.va) s := hNW _ hx i c hc hic
    obtain ⟨b, pre, hb, hbc⟩ := hSite _ hx i c hc hic
    have hp' : CallPrem F (denote_instr i fr.va) s dt cc fv args kV s1 := fun r hr k => hp r hr k
    have hs1 : s1 = s := hS1 _ hx i c hc hic dt cc fv args kV s1 hp'
    subst hs1
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [callLockNext, List.take, List.singleton_append, CallersSim]
    exact ⟨⟨rfl, rfl, b, pre, i, dt, cc, fv, args, hb, hbc, hp', hp', hw⟩, hcs⟩

/-- **The return case** for any `Lk` that follows return steps (`hLk`). -/
theorem ret_case {q : mcfg dtyp} {F : FTab} {Ok Lk : VPos → Prop} {Done : Prop}
    (hLk : ∀ x x' z, Ok x → Lk z → SimPos F x z → RetStep q F x x' → x'.st.2.2 = x.st.2.2 →
      Done ∨ Lk (retLockNext z x')) :
    ret_case_stmt q F Ok Lk Done := by
  intro x x' z hx hz hs hstep hg
  rcases hLk x x' z hx hz hs hstep hg with hd | hl
  · exact .inl hd
  refine .inr ⟨_, hl, rfl, rfl, rfl, ?_⟩
  obtain ⟨-, -, c, hc⟩ := hstep
  obtain ⟨-, -, -, hcs⟩ := hs
  rw [hc] at hcs
  simp only [retLockNext]
  match hz' : z.callers, hcs with
  | c' :: cs', hcs => exact hcs.2
  | [], hcs => exact hcs.elim

/-- **At a return, the lock's caller continues to the real state** (for layer 4):
if callers `c`, `c'` are `CallerSim`, the callee's return `y` in `s'` is a `CallSpec` of the call
`c` was suspended at (`hy`, read at `CallerSim`'s pinned site: the instruction `i` before `c.frm.code`
in the block at `c.frm.cur`, from `c.st`), and both continuations run from `s'`, they end in the
same state. -/
theorem callerSim_ret_runsTo {F : FTab} {c c' : VCaller} (h : CallerSim F c c')
    {y : exc ⊕ dvalue} {s' : FusedS}
    (hy : ∀ (b : block dtyp) (pre : code dtyp) (i : VInstrT) dt cc fv args,
      RM.find c.frm.cur c.frm.bmap = some b → b.blk_code = pre ++ i :: c.frm.code →
      CallPrem F (denote_instr i c.frm.va) c.st dt cc fv args c.kV c.st →
      CallSpec (mcfg_ctx F) (Call dt cc fv args) c.st y s')
    {s3 s3' : FusedS} (h3 : Equiv.Whole.RunHypF3.RunsTo F (c.kV y) s' () s3)
    (h3' : Equiv.Whole.RunHypF3.RunsTo F (c'.kV y) s' () s3') : s3 = s3' := by
  obtain ⟨-, hst, b, pre, i, dt, cc, fv, args, hb, hbc, hp, hp', -⟩ := h
  rw [← hst] at hp'
  exact Equiv.Whole.VNormRunner.vstep_call_kV_runsTo hp hp' (hy b pre i dt cc fv args hb hbc hp) h3 h3'

end Equiv.Whole.UBFreePrefixLockCallRet
