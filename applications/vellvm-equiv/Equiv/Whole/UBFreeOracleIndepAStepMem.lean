import Equiv.Whole.UBFreeOracleIndepAStepKind

/-!
# Oracle independence (A): the piece `StepSimAOn .mem`, reduced to its three instruction cases

The target is `UBFreeOracleIndepAStepKind.StepSimAOn .mem`. This file does not
restate it. It proves two reductions and leaves three named cases:

* `exec_of_mem`: a machine state of kind `.mem` is a function frame `.exec (.fn fr) st`
  (`stepKind` gives `.mem` only through `instKind`).
* `stepSimA_mem_of_fn : FnStepMemStmt → StepSimAOn .mem`: such a state's machine step is
  `execK st <$> fnStep {} m fr` (`mstep`, `sem`), and `execK` always continues. So `StepSimAOn .mem`
  follows from `FnStepMemStmt`, the same simulation stated on the run of `fnStep {} m fr` (`FnSim`:
  `oom` on one side, or the same events, results related by `ResRelU Eq`, and renamed states).
* `fnStepMem_of_cases : LoadCase → StoreCase → IntrCase → FnStepMemStmt`: at a `.mem` frame the
  function, the block and the instruction exist (`lookup_of_mem`), and the instruction is a `load`,
  a `store`, or a call of the intrinsic `memcpy`/`memmove`/`memset` (`instKind_mem`).

`stepSimA_mem_of_cases` composes the two. The three cases are `Prop`s, not proved here. Their
proofs need facts that hold at reached configurations; `UBFreeOracleIndepAStepMemAcc` bundles them
as `MemAccHyp` (`memAccHyp_of_reach`, `memAccReach_of`) and names each:

* `MemJ4 A` (`.c2`): the memory is placed (`Mem.Placed`) and holds no pointer fragment outside the
  argv blocks `A`.
  * `A` is fixed once per run, for all oracles, by `ArgvStartStmt` (`UBFreeOracleIndepAStepMemArgv
    .argvStart`, proved: the argv blocks of `setup_memJ` at one returning oracle, carried to the
    others by `setup_ren`).
  * `Placed` is `WfReach`, which `wfReach_of_aux` reduces to `UBFreeOracleIndepAAux`'s `auxReach_stmt`
    (`UBFreeOracleIndepAAux`, `Mem.Wf.placed`).
  * No fragment outside `A` is `NoFragReach`, a `ReachL` invariant proved in `UBFreeOracleIndepANoFrag`
    (`UBFreeOracleIndepANoFragAll.noFragReach_of_inv`, every `UBFreeOracleIndepANoFrag` case discharged), from
    `AddrsReach` and `EnvAvoidReach` among others.
* the accessed pointer is live (`PLive`, from `InvOwn4`'s `VOwned` registers).

With those, a case follows (B)'s pattern (`UBFreeOracleIndepBInst.inst_ok`, load and store arms):
the effect check through `check_ren_vlive` (`.c1`), the access through `loadLeaf4`/`storeLeaf4`
(`.c2`), and for the intrinsics `MemCopyOk` (`.mem`).

**Status: statements and proofs** of the two reductions, with no `sorry`. The
three cases are open here; `LoadCase` is proved under `MemAccHyp` in
`UBFreeOracleIndepAStepMemLoadCase`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-! ## The frame-level statement -/

/-- **One `fnStep` at two oracles**: a run of `fnStep {} m fr` at `o` from `s` ends in `oom`, or
the run at `Orc.zero` from `s'` does, or the run at `Orc.zero` has the same events, a result related
by `ResRelU Eq` and a renamed final state. -/
def FnSim (m : Module) (fr : FnFrame) (o : Orc) (s s' : St) : Prop :=
  ∀ (l : List Event) (r : Except Outcome StepRes) (t : St),
    (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (r, t) →
      r = .error .oom ∨
        (∃ l' t', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run Orc.zero s' =
          .ret l' (.error .oom, t')) ∨
        ∃ r' t', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run Orc.zero s' =
          .ret l (r', t') ∧ ResRelU Eq r r' ∧ StRen t t'

/-- **`StepSimAOn .mem` at the frame**: `StepSimAOn .mem`'s premises at a function frame, with the
conclusion `FnSim` on `fnStep`. -/
def FnStepMemStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      stepKind m (.exec (.fn fr) st) = .mem → StRen s s' →
      InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      FnSim m fr o s s'

/-! ## A `.mem` state is a function frame -/

theorem termKind_ne_mem (t : Term) : termKind t ≠ .mem := by
  cases t <;> simp [termKind]

/-- A machine state of kind `.mem` is a function frame. -/
theorem exec_of_mem {m : Module} {c : MState CallTarget CallFrame Ret} (h : stepKind m c = .mem) :
    ∃ fr st, c = .exec (.fn fr) st := by
  rcases c with ⟨c, st⟩ | ⟨fr, st⟩ | ⟨r, st⟩
  · simp [stepKind] at h
  · rcases fr with fr | e
    · exact ⟨fr, st, rfl⟩
    · simp only [stepKind] at h
      split at h
      · cases h
      · split at h
        · split at h <;> cases h
        · cases h
  · rcases st with _ | ⟨_, _⟩ <;> simp [stepKind] at h

/-! ## The machine step of a function frame -/

/-- The machine step of a function frame is the run of `fnStep`, rearranged by `execK`. -/
theorem machineT_fn (m : Module) (o : Orc) (fr : FnFrame) (st : List CallFrame) (s : St) :
    machineT {} m o (.exec (.fn fr) st, s) =
      FVM.route <$> (haveI : Who := Who.main;
        (FVM.execK st <$> (fnStep {} m fr : M StepRes) :
          M (MState CallTarget CallFrame Ret ⊕ Ret))).run o s := rfl

/-- **The reduction to the frame**: `FnStepMemStmt` gives `StepSimAOn .mem`. -/
theorem stepSimA_mem_of_fn (h : FnStepMemStmt) : StepSimAOn .mem := by
  intro p m file hs hg f args hst o hl x x' hx hx' h1 hk hr hi hi' l y hy
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h1 hk hr
  subst h1
  obtain ⟨fr, st, rfl⟩ := exec_of_mem hk
  have hF := h p m file hs hg f args hst o hl fr st s s' hx hx' hk hr hi hi'
  rw [machineT_fn, SemM.run_map] at hy
  rw [machineT_fn, SemM.run_map]
  cases hrun : (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s with
  | div d =>
    rw [hrun] at hy
    cases hy
  | ret l0 q =>
    obtain ⟨r, t⟩ := q
    rw [hrun, T.map_ret, T.map_ret] at hy
    injection hy with hl hy
    subst hl
    subst hy
    rcases hF l0 r t hrun with hoom | ⟨l', t', hz⟩ | ⟨r', t', hz, hR, ht⟩
    · subst hoom
      exact .inl ⟨t, rfl⟩
    · refine .inr (.inl ⟨l', t', ?_⟩)
      rw [hz, T.map_ret, T.map_ret]
      rfl
    · refine .inr (.inr ⟨FVM.route (Except.map (FVM.execK st) r', t'), ?_, ?_⟩)
      · rw [hz, T.map_ret, T.map_ret]
      · cases r with
        | error e0 =>
          cases r' with
          | ok _ => exact hR.elim
          | error e1 => exact ⟨hR, ht⟩
        | ok a =>
          cases r' with
          | error _ => exact hR.elim
          | ok b =>
            cases hR
            rcases a with fr' | r0 | ⟨c0, su⟩
            · exact ⟨rfl, ht⟩
            · exact ⟨rfl, ht⟩
            · exact ⟨rfl, ht⟩

/-! ## The three instruction cases -/

/-- A `load`. -/
def IsLoad : Inst → Prop
  | .load .. => True
  | _ => False

/-- A `store`. -/
def IsStore : Inst → Prop
  | .store .. => True
  | _ => False

/-- A call of the intrinsic `memcpy`, `memmove` or `memset` (run inline by `beginCall`). -/
def IsMemIntr : Inst → Prop
  | .call c => c.callee = .intrinsic .memcpy ∨ c.callee = .intrinsic .memmove ∨
      c.callee = .intrinsic .memset
  | _ => False

/-- An instruction of kind `.mem` is a `load`, a `store` or a call of a memory intrinsic. -/
theorem instKind_mem {i : Inst} (h : instKind i = .mem) : IsLoad i ∨ IsStore i ∨ IsMemIntr i := by
  cases i <;> simp only [instKind] at h <;> try cases h
  · exact .inl trivial
  · exact .inr (.inl trivial)
  · rename_i c
    simp only [IsMemIntr]
    split at h
    · rename_i hc; exact .inr (.inr (.inl hc))
    · rename_i hc; exact .inr (.inr (.inr (.inl hc)))
    · rename_i hc; exact .inr (.inr (.inr (.inr hc)))
    · cases h
    · cases h
    · cases h

theorem instKind_of_load {i : Inst} (h : IsLoad i) : instKind i = .mem := by
  cases i <;> first | rfl | exact h.elim

theorem instKind_of_store {i : Inst} (h : IsStore i) : instKind i = .mem := by
  cases i <;> first | rfl | exact h.elim

theorem instKind_of_intr {i : Inst} (h : IsMemIntr i) : instKind i = .mem := by
  cases i <;> try exact h.elim
  rename_i c
  rcases h with h | h | h <;> simp only [instKind, h]

/-- At a `.mem` function frame, the function, the block and the instruction exist, and the
instruction is of kind `.mem`. -/
theorem lookup_of_mem {m : Module} {fr : FnFrame} {st : List CallFrame}
    (h : stepKind m (.exec (.fn fr) st) = .mem) :
    ∃ fn b i, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some i ∧ instKind i = .mem := by
  simp only [stepKind] at h
  split at h
  · cases h
  · rename_i fn hfn
    split at h
    · cases h
    · rename_i b hb
      split at h
      · rename_i i hi
        exact ⟨fn, b, i, hfn, hb, hi, h⟩
      · exact absurd h (termKind_ne_mem _)

/-- **One case**: `FnStepMemStmt` at a frame whose instruction satisfies `P`. -/
def MemCase (P : Inst → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      StRen s s' → InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      ∀ (fn : Func) (b : Block) (i : Inst), m.funcs[fr.fn]? = some fn →
        fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i → P i →
        FnSim m fr o s s'

/-- The `load` case. -/
abbrev LoadCase : Prop := MemCase IsLoad
/-- The `store` case. -/
abbrev StoreCase : Prop := MemCase IsStore
/-- The memory-intrinsic case. -/
abbrev IntrCase : Prop := MemCase IsMemIntr

/-- **The case split**: the three cases give `FnStepMemStmt`. -/
theorem fnStepMem_of_cases (hL : LoadCase) (hS : StoreCase) (hI : IntrCase) : FnStepMemStmt := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hk hr hi hi'
  obtain ⟨fn, b, i, hfn, hb, hin, hik⟩ := lookup_of_mem hk
  rcases instKind_mem hik with h | h | h
  · exact hL p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin h
  · exact hS p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin h
  · exact hI p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin h

/-- **`StepSimAOn .mem` from its three cases.** -/
theorem stepSimA_mem_of_cases (hL : LoadCase) (hS : StoreCase) (hI : IntrCase) :
    StepSimAOn .mem :=
  stepSimA_mem_of_fn (fnStepMem_of_cases hL hS hI)

/-- **The cases lose nothing**: each is a consequence of `FnStepMemStmt`. -/
theorem cases_of_fnStepMem (h : FnStepMemStmt) : LoadCase ∧ StoreCase ∧ IntrCase := by
  have hk : ∀ {m : Module} {fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block} {i : Inst},
      m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i →
      instKind i = .mem → stepKind m (.exec (.fn fr) st) = .mem := by
    intro m fr st fn b i hfn hb hin hi
    simp only [stepKind, hfn, hb, hin, hi]
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hP
    refine h p m file hs hg f args hst o hl fr st s s' hx hx' (hk hfn hb hin ?_) hr hi hi'
    first | exact instKind_of_load hP | exact instKind_of_store hP | exact instKind_of_intr hP

end Equiv.Whole.UBFreeOracleIndepAStepMem
