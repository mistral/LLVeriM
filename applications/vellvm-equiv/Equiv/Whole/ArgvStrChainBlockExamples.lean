import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.IntrF4Examples
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.LdstReachedF6

/-!
# Rule 6 for argc-drop C, case 2

`chainBlock2_F6`'s L side is a machine step `machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)`
at a case-2 head, concluding `l = []` and `y = (.exec (.fn {fr with pc := fr.pc + 1, env := ρ'}) st, s')`.
The two L bridges that produce this shape, `machineT_noncall_ok` (non-call) and `machineT_call_ok`
(intrinsic call), are applied here to real configurations: LLVM2Lean's run, after `initModule` and one
machine step (the call of `@main`), at the zero oracle `o0`. Every run fact is kernel evaluation.

**Instances**
* `g7_step`: `g7_roundtrip.ll` (`LdstReachedF6.g7M`). The first head of `@main` is the non-call
  `%a = alloca i32`. `machineT_noncall_ok` gives the machine's step to `pc + 1` with
  `env := fr.env.push v`, and no events.
* `var_step`: `memsetvar.ll` (`IntrF4Examples.varM`). The first head of `@main` is
  `call @llvm.memset.p0.i64`, whose callee is `.intrinsic`. `beginCall` returns `.inr v`, and
  `machineT_call_ok` gives the same shape.

**Mutations**
* `callchain_not_next` (`hcL` is load-bearing): `callchain.ll` (`ExamplesRunF1.callchainM`). The first
  head of `@main` is `call i32 @f(i32 4)`, whose callee is `.defined`. There, the machine's step is not a
  continuation of the same frame at `pc + 1`, so no `y` of case 2's shape exists, and `chainBlock2_F6`'s
  premise `hcL` excludes that head.
* `g7_step_env_ne` (the `ρ'` is the machine's): at `g7_step`'s configuration, the frame at `pc + 1` with
  the unchanged `fr.env` is not the machine's next configuration, since the step pushes one value.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainBlockExamples

open Equiv.Whole.ArgvStrEq

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- LLVM2Lean's set-up of a function `f` with no arguments: `initModule`, then the call. -/
def setupOf (m : Module) (f : FnId) : M CallTarget := letI : Who := Who.main; do
  initModule m
  return { code := .fn f, args := [] }

/-- Whether an instruction is a call. -/
def isCallB : Inst → Bool
  | .call _ => true
  | _ => false

/-! ## Instance: a non-call head -/

/-- After one machine step, the frame's head is a non-call instruction whose `instPre` succeeds with
no events. -/
def nonCallB (m : Module) (f : FnId) : Bool :=
  match Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 1 () with
  | (.outOfFuel _ (.exec (.fn fr) _, s), _) =>
    match m.funcs[fr.fn]? with
    | some fn => match fn.blocks[fr.blk]? with
      | some b => match b.insts[fr.pc]? with
        | some i => !isCallB i && (match (letI : Who := Who.main; (instPre {} m fn fr.blk fr.env i : M Val)).run o0 s with
            | .ret [] (.ok _, _) => true | _ => false)
        | none => false
      | none => false
    | none => false
  | _ => false

theorem g7_nonCallB : nonCallB Equiv.Whole.LdstReachedF6.g7M 0 = true := by decide +kernel

theorem of_nonCallB {m : Module} {f : FnId} (h : nonCallB m f = true) :
    ∃ evs fr st s fn b i v s',
      Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some i ∧
      (∀ c, i ≠ .call c) ∧
      (letI : Who := Who.main; (instPre {} m fn fr.blk fr.env i : M Val)).run o0 s = .ret [] (.ok v, s') := by
  unfold nonCallB at h
  split at h
  · rename_i evs fr st s u hr
    split at h <;> try cases h
    rename_i fn hf
    split at h <;> try cases h
    rename_i b hb
    split at h <;> try cases h
    rename_i i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, h⟩ := h
    split at h <;> try cases h
    rename_i v s' hP
    refine ⟨evs, fr, st, s, fn, b, i, v, s', ?_, hf, hb, hi, ?_, hP⟩
    · cases u; exact hr
    · intro c he; subst he; simp [isCallB] at hc
  · cases h

/-- **Instance, non-call** (`machineT_noncall_ok` on `g7_roundtrip.ll`): at the real configuration of
`@main`'s first head, a non-call, the machine steps to the same frame at `pc + 1` with `env :=
fr.env.push v`, with no events: case 2's L-side shape. -/
theorem g7_step : ∃ evs fr st s i v s',
    Exec.run {} Equiv.Whole.LdstReachedF6.g7M (setupOf Equiv.Whole.LdstReachedF6.g7M 0) o0
      (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    (∀ b, (Equiv.Whole.LdstReachedF6.g7M.funcs[fr.fn]?.bind (·.blocks[fr.blk]?)) = some b →
      b.insts[fr.pc]? = some i) ∧ (∀ c, i ≠ .call c) ∧
    machineT {} Equiv.Whole.LdstReachedF6.g7M o0 (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) st, s')) := by
  obtain ⟨evs, fr, st, s, fn, b, i, v, s', hr, hf, hb, hi, hc, hP⟩ := of_nonCallB g7_nonCallB
  refine ⟨evs, fr, st, s, i, v, s', hr, fun b' hb' => ?_, hc, machineT_noncall_ok hf hb hi hc hP⟩
  simp only [hf, Option.bind_some, hb, Option.some.injEq] at hb'
  subst hb'; exact hi

/-! ## Instance: an intrinsic call -/

/-- After one machine step, the frame's head is a call of an `.intrinsic` callee whose `beginCall`
returns `.inr v` with no events. -/
def intrCallB (m : Module) (f : FnId) : Bool :=
  match Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 1 () with
  | (.outOfFuel _ (.exec (.fn fr) _, s), _) =>
    match m.funcs[fr.fn]? with
    | some fn => match fn.blocks[fr.blk]? with
      | some b => match b.insts[fr.pc]? with
        | some (.call c) => (match c.callee with | .intrinsic _ => true | _ => false) &&
            (match (letI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o0 s with
            | .ret [] (.ok (.inr _), _) => true | _ => false)
        | _ => false
      | none => false
    | none => false
  | _ => false

theorem var_intrCallB : intrCallB Equiv.Whole.IntrF4Examples.varM 0 = true := by decide +kernel

theorem of_intrCallB {m : Module} {f : FnId} (h : intrCallB m f = true) :
    ∃ evs fr st s fn b c i v s',
      Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some (.call c) ∧
      c.callee = .intrinsic i ∧
      (letI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o0 s =
        .ret [] (.ok (.inr v), s') := by
  unfold intrCallB at h
  split at h
  · rename_i evs fr st s u hr
    split at h <;> try cases h
    rename_i fn hf
    split at h <;> try cases h
    rename_i b hb
    split at h <;> try cases h
    rename_i c hi
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, h⟩ := h
    split at hc <;> try cases hc
    rename_i i hci
    split at h <;> try cases h
    rename_i v s' hP
    exact ⟨evs, fr, st, s, fn, b, c, i, v, s', by cases u; exact hr, hf, hb, hi, hci, hP⟩
  · cases h

/-- **Instance, intrinsic call** (`machineT_call_ok` on `memsetvar.ll`): `@main`'s first head is a
`memset` call with an `.intrinsic` callee, and the machine steps to the same frame at `pc + 1` with
`env := fr.env.push v`, with no events: the shape `chainBlock_intr_F6` concludes. -/
theorem var_step : ∃ evs fr st s c i v s',
    Exec.run {} Equiv.Whole.IntrF4Examples.varM (setupOf Equiv.Whole.IntrF4Examples.varM 0) o0
      (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    (∀ b, (Equiv.Whole.IntrF4Examples.varM.funcs[fr.fn]?.bind (·.blocks[fr.blk]?)) = some b →
      b.insts[fr.pc]? = some (.call c)) ∧ c.callee = .intrinsic i ∧
    machineT {} Equiv.Whole.IntrF4Examples.varM o0 (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) st, s')) := by
  obtain ⟨evs, fr, st, s, fn, b, c, i, v, s', hr, hf, hb, hi, hci, hP⟩ := of_intrCallB var_intrCallB
  refine ⟨evs, fr, st, s, c, i, v, s', hr, fun b' hb' => ?_, hci, machineT_call_ok hf hb hi hP⟩
  simp only [hf, Option.bind_some, hb, Option.some.injEq] at hb'
  subst hb'; exact hi

/-! ## Mutation: a `.defined` callee (`hcL`) -/

/-- After one machine step, the frame's head is a call of a `.defined` callee, and the machine's next
step is not the same frame at `pc + 1` (same function, label and stack depth). -/
def notNextB (m : Module) (f : FnId) : Bool :=
  match Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 1 () with
  | (.outOfFuel _ (.exec (.fn fr) st, s), _) =>
    (match m.funcs[fr.fn]? with
     | some fn => match fn.blocks[fr.blk]? with
       | some b => match b.insts[fr.pc]? with
         | some (.call c) => match c.callee with | .defined _ => true | _ => false
         | _ => false
       | none => false
     | none => false) &&
    (match machineT {} m o0 (.exec (.fn fr) st, s) with
     | .ret _ (.inl (.exec (.fn fr') st', _)) =>
        !(fr'.fn == fr.fn && fr'.blk == fr.blk && fr'.pc == fr.pc + 1 && st'.length == st.length)
     | _ => true)
  | _ => false

/-- **Mutation, `hcL`** (`callchain.ll`): at `@main`'s first head, `call i32 @f(i32 4)` with a
`.defined` callee, the machine's step is not to the same frame at `pc + 1` above the same stack
(kernel evaluation; it is a `.call` configuration). So case 2's conclusion is false there for every
`ρ'`/`s'`, and `chainBlock2_F6`'s premise `hcL` (only `.intrinsic` callees) is needed. -/
theorem callchain_not_next : notNextB Equiv.Whole.ExamplesRunF1.callchainM 2 = true := by decide +kernel

/-! ## Mutation: a `ρ'` other than the machine's -/

/-- **Mutation, `ρ'`**: at `g7_step`'s configuration, the frame at `pc + 1` with the **unchanged**
registers `fr.env` is not the machine's next configuration: the step pushes one value, so case 2's
`ρ'` is pinned to the machine's. -/
theorem g7_step_env_ne : ∃ evs fr st s v s',
    Exec.run {} Equiv.Whole.LdstReachedF6.g7M (setupOf Equiv.Whole.LdstReachedF6.g7M 0) o0
      (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    machineT {} Equiv.Whole.LdstReachedF6.g7M o0 (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) st, s')) ∧
    ∀ s'', machineT {} Equiv.Whole.LdstReachedF6.g7M o0 (.exec (.fn fr) st, s) ≠
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env }) st, s'')) := by
  obtain ⟨evs, fr, st, s, i, v, s', hr, -, -, hm⟩ := g7_step
  refine ⟨evs, fr, st, s, v, s', hr, hm, fun s'' he => ?_⟩
  rw [hm] at he
  have h1 := congrArg (fun t => match t with
    | FVM.T.ret _ (Sum.inl (MState.exec (CallFrame.fn f') _, _)) => f'.env.size
    | _ => 0) he
  simp [Array.size_push] at h1

end Equiv.Whole.ArgvStrChainBlockExamples
