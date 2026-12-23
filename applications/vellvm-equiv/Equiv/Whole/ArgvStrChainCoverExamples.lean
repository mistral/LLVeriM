import Equiv.Whole.ArgvStrChainCover
import Equiv.Whole.ArgvStrChainBlockExamples
import Equiv.Whole.ArgvStrLockExamples

/-!
# Rule 6 for argc-drop C coverage

`chainCases_cover` classifies every configuration that has a related `ChainF6` clause and an `.inl`
machine step. Its only non-syntactic step is refuting an `.indirect` head from `ChainF6`. These
examples run the classification on real LLVM2Lean configurations: LLVM2Lean's run of the module
after `initModule` and the machine steps (at the zero oracle `o0`, or along a whole run from
`argcArgsL`'s start). Every run fact is kernel evaluation.

**Instance**
* `g7_case2`: `g7_roundtrip.ll`, `@main`'s first head (`%a = alloca i32`). The configuration has
  an `.inl` step and is in case 2. That is the disjunct `chainCases_cover` picks for a non-call
  head.
* `mf0_cover` (malloc0_free.ll at `oMF`, `oracleOf6`'s shape) and `g_cover` (argc_store.ll at
  `LockEx.oG`): along each whole run from `argcArgsL`'s start, every `ReachL` configuration with an
  `.inl` step is in exactly one of the cases 2 to 6, the class `caseOf` gives it (`cover_of`:
  the trace is closed under steps, then `caseN_iff`). `mf0_cases` and `g_cases` list the classes
  in run order; together every case 2 to 6 occurs at a reached step.

**Mutation**
* `ind_not_cases` (the `ChainF6` refutation is load-bearing): `indirect_call.ll`, `@main`'s second
  head is `call i32 %f()`, an `.indirect` callee. The machine has an `.inl` step from this
  configuration, yet the configuration is in none of the cases 2 to 6. So without
  `chainF6_head_not_indirect`, coverage would be false for this configuration. Nothing else in
  the proof excludes it.
* `mf0_not_cover_no6` and `mf0_not_cover_no4` (no case is redundant): on malloc0_free.ll's run,
  `@malloc`'s environment frame is in case 6 only and the start configuration in case 4 only, and
  both step on. A cut without case 6, or without case 4, does not cover the run.

**Owed** (as in `ArgvStrChainBlockExamples`): `chainCases_cover` itself applied at a reached
`ChainF6` configuration needs `ChainStart` (case 1) at a concrete program. The
instances above cover the cut's classification at every reached step, without `ChainF6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainCoverExamples

open Equiv.Whole.ArgvStrEq Equiv.Whole.ArgvStrChainBlockExamples

/-! ## Instance: a case-2 configuration -/

/-- **Instance** (`g7_roundtrip.ll`): `@main`'s first head, a non-call, is in case 2, and the
machine has an `.inl` step from it. -/
theorem g7_case2 : ∃ evs fr st s l y',
    Exec.run {} Equiv.Whole.LdstReachedF6.g7M (setupOf Equiv.Whole.LdstReachedF6.g7M 0) o0
      (fun _ _ _ => ()) 1 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    machineT {} Equiv.Whole.LdstReachedF6.g7M o0 (.exec (.fn fr) st, s) = .ret l (.inl y') ∧
    ChainCase2 Equiv.Whole.LdstReachedF6.g7M (.exec (.fn fr) st, s) := by
  obtain ⟨evs, fr, st, s, fn, b, i, v, s', hr, hf, hb, hi, hc, hP⟩ := of_nonCallB g7_nonCallB
  refine ⟨evs, fr, st, s, [], _, hr, machineT_noncall_ok hf hb hi hc hP,
    fr, st, i, rfl, ?_, fun c he => absurd he (hc c)⟩
  simp [headInst, hf, hb, hi]

/-! ## The cut as a classifier -/

/-- The case of `x` in the cut, by its shape: 2 to 6, or 0 for none (an `.indirect` head, a pending
call of a `.block` code, a return with no frame left). -/
def caseOf (m : Module) (x : MCfg) : Nat :=
  match x.1 with
  | .call c _ => match c.code with
    | .fn _ => 4
    | .decl _ => 6
    | .block _ _ => 0
  | .exec (.fn fr) _ => match headInst m fr with
    | none => 3
    | some (.call c) => match c.callee with
      | .defined _ => 4
      | .external _ => 4
      | .intrinsic _ => 2
      | .indirect _ => 0
    | some _ => 2
  | .exec (.env _) _ => 6
  | .ret _ (.fn _ :: _) => 5
  | .ret _ (.env _ :: _) => 6
  | .ret _ [] => 0

/-- The cut's case `k` as a `Prop` (`False` outside 2 to 6). -/
def CaseN (m : Module) : Nat → MCfg → Prop
  | 2, x => ChainCase2 m x
  | 3, x => ChainCase3 m x
  | 4, x => ChainCase4 m x
  | 5, x => ChainCase5 x
  | 6, x => ChainCase6 x
  | _, _ => False

theorem caseOf_of_caseN {m : Module} {x : MCfg} :
    ∀ {k : Nat}, CaseN m k x → caseOf m x = k
  | 2, ⟨fr, st, i, he, hh, hi⟩ => by
    obtain ⟨ms, s⟩ := x
    simp only at he; subst he
    cases i with
    | call c =>
      obtain ⟨ii, hii⟩ := hi c rfl
      simp only [caseOf, hh, hii]
    | _ => simp only [caseOf, hh]
  | 3, ⟨fr, st, he, hh⟩ => by
    obtain ⟨ms, s⟩ := x; simp only at he; subst he; simp only [caseOf, hh]
  | 4, .inl ⟨fr, st, c, he, hh, hc⟩ => by
    obtain ⟨ms, s⟩ := x; simp only at he; subst he
    rcases hc with ⟨g, hg⟩ | ⟨d, hd⟩
    · simp only [caseOf, hh, hg]
    · simp only [caseOf, hh, hd]
  | 4, .inr ⟨c, st, g, he, hc⟩ => by
    obtain ⟨ms, s⟩ := x; simp only at he; subst he; simp only [caseOf, hc]
  | 5, ⟨r, fr, st, he⟩ => by obtain ⟨ms, s⟩ := x; simp only at he; subst he; rfl
  | 6, .inl ⟨c, st, d, he, hc⟩ => by
    obtain ⟨ms, s⟩ := x; simp only at he; subst he; simp only [caseOf, hc]
  | 6, .inr (.inl ⟨e, st, he⟩) => by obtain ⟨ms, s⟩ := x; simp only at he; subst he; rfl
  | 6, .inr (.inr ⟨r, e, st, he⟩) => by obtain ⟨ms, s⟩ := x; simp only at he; subst he; rfl

theorem caseN_of_caseOf {m : Module} {x : MCfg} (h : caseOf m x ≠ 0) :
    CaseN m (caseOf m x) x := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | call c st =>
    cases hc : c.code with
    | fn g => simp only [caseOf, hc, CaseN]; exact .inr ⟨c, st, g, rfl, hc⟩
    | decl d => simp only [caseOf, hc, CaseN]; exact .inl ⟨c, st, d, rfl, hc⟩
    | block f l => simp [caseOf, hc] at h
  | exec fr st =>
    cases fr with
    | fn fr =>
      cases hh : headInst m fr with
      | none => simp only [caseOf, hh, CaseN]; exact ⟨fr, st, rfl, hh⟩
      | some i =>
        cases i with
        | call c =>
          cases hc : c.callee with
          | defined g =>
            simp only [caseOf, hh, hc, CaseN]; exact .inl ⟨fr, st, c, rfl, hh, .inl ⟨g, hc⟩⟩
          | external d =>
            simp only [caseOf, hh, hc, CaseN]; exact .inl ⟨fr, st, c, rfl, hh, .inr ⟨d, hc⟩⟩
          | intrinsic ii =>
            simp only [caseOf, hh, hc, CaseN]
            exact ⟨fr, st, _, rfl, hh, fun c' he => by cases he; exact ⟨ii, hc⟩⟩
          | indirect q => simp [caseOf, hh, hc] at h
        | _ =>
          simp only [caseOf, hh, CaseN]
          exact ⟨fr, st, _, rfl, hh, fun c' he => by cases he⟩
    | env e => simp only [caseOf, CaseN]; exact .inr (.inl ⟨e, st, rfl⟩)
  | ret r st =>
    cases st with
    | nil => simp [caseOf] at h
    | cons f st =>
      cases f with
      | fn fr => simp only [caseOf, CaseN]; exact ⟨r, fr, st, rfl⟩
      | env e => simp only [caseOf, CaseN]; exact .inr (.inr ⟨r, e, st, rfl⟩)

/-- On a configuration that `caseOf` classifies, the cases are exactly its class: `x` is in case `k`
if and only if `k = caseOf m x`. So it is in exactly one of the cases 2 to 6. -/
theorem caseN_iff {m : Module} {x : MCfg} (h : caseOf m x ≠ 0) (k : Nat) :
    CaseN m k x ↔ k = caseOf m x :=
  ⟨fun hk => (caseOf_of_caseN hk).symm, fun hk => hk ▸ caseN_of_caseOf h⟩

/-! ## Instance: every reached step of two argc runs -/

open Equiv.Whole.ArgvStrEq.LockEx (start? step? step?_eq step?_of_eq trace closedB reach_mem
  mem_trace reach_start at? reach_at gM oG)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- The run at `file` in at most `fuel` steps is closed under steps, and `caseOf` classifies each of
its configurations that has a continuing step. -/
def coverB (m : Module) (o : Orc) (file : String) (fuel : Nat) : Bool :=
  match start? m file o with
  | some x0 => closedB m o (trace m o fuel x0) &&
      (trace m o fuel x0).all fun x => (step? m o x).isNone || caseOf m x != 0
  | none => false

/-- The classes of the run's configurations that step, in run order. -/
def casesSeq (m : Module) (o : Orc) (file : String) (fuel : Nat) : List Nat :=
  match start? m file o with
  | some x0 => ((trace m o fuel x0).filter fun x => (step? m o x).isSome).map (caseOf m)
  | none => []

theorem cover_of {m : Module} {o : Orc} {file : String} {fuel : Nat}
    (h : coverB m o file fuel = true) :
    ∀ x y l, ReachL m 0 (argcArgsL file) o x → machineT {} m o x = .ret l (.inl y) →
      caseOf m x ≠ 0 ∧ ∀ k, CaseN m k x ↔ k = caseOf m x := by
  unfold coverB at h
  split at h
  · rename_i x0 h0
    simp only [Bool.and_eq_true] at h
    intro x y l hx hs
    have hm := reach_mem h0 (mem_trace fuel x0) h.1 x hx
    have hc := List.all_eq_true.mp h.2 x hm
    rw [step?_of_eq hs] at hc
    simp only [Option.isNone_some, Bool.false_or, bne_iff_ne, ne_eq] at hc
    exact ⟨hc, caseN_iff hc⟩
  · cases h

/-- malloc0_free.ll: `%p = call ptr @malloc(i64 0)`, `call void @free(ptr %p)`,
`ret i32 0`, in an argc `@main`. Its run has pending calls of a function and of declarations,
environment frames and returns into both kinds of frame. -/
def mf0M : Module := ll_file% "fixtures/memory-layout/malloc0_free.ll"

/-- `oracleOf6`'s shape at malloc0_free.ll (`ArgvStrSimExamples.oM`'s pattern): `initModule`'s
four answers `0` (`initTicks mf0M = 4`), then `argv`'s two, `argvLow` and `argvLow + 2^33`. -/
def oMF : Orc :=
  ⟨fun n => if n = 4 then Equiv.Whole.F6.argvLow else
    if n = 5 then Equiv.Whole.F6.argvLow + 2^33 else 0, fun _ => 0⟩

theorem mf0_coverB : coverB mf0M oMF "todo" 30 = true := by decide +kernel
theorem g_coverB : coverB gM oG "todo" 30 = true := by decide +kernel

/-- **Instance** (malloc0_free.ll at `oMF`): every reached configuration with a continuing step is
in exactly one of the cases 2 to 6, the class `caseOf` gives it. -/
theorem mf0_cover : ∀ x y l, ReachL mf0M 0 (argcArgsL "todo") oMF x →
    machineT {} mf0M oMF x = .ret l (.inl y) →
      caseOf mf0M x ≠ 0 ∧ ∀ k, CaseN mf0M k x ↔ k = caseOf mf0M x :=
  cover_of mf0_coverB

/-- **Instance** (argc_store.ll at `LockEx.oG`): the same, on a run with non-call heads. -/
theorem g_cover : ∀ x y l, ReachL gM 0 (argcArgsL "todo") oG x →
    machineT {} gM oG x = .ret l (.inl y) →
      caseOf gM x ≠ 0 ∧ ∀ k, CaseN gM k x ↔ k = caseOf gM x :=
  cover_of g_coverB

/-- The classes along malloc0_free.ll's run: the start (4), `@main`'s `malloc` call (4), the pending
call of `@malloc` (6), its environment frame (6), the return into `@main` (5), the same for `@free`,
the terminator (3), the return into the root frame (6) and the root frame's exit (6). -/
theorem mf0_cases : casesSeq mf0M oMF "todo" 30 = [4, 4, 6, 6, 5, 4, 6, 6, 5, 3, 6, 6] := by
  decide +kernel

/-- The classes along argc_store.ll's run: a store and a load (2) between the start and the
terminator. Together with `mf0_cases`, every case 2 to 6 occurs at a reached step. -/
theorem g_cases : casesSeq gM oG "todo" 30 = [4, 2, 2, 3, 6, 6] := by decide +kernel

/-! ## Mutations: a cover without case 6, a cover without case 4 -/

/-- The configuration `n` steps into the run steps on, and its class is `k`. -/
def atCaseB (m : Module) (o : Orc) (file : String) (n k : Nat) : Bool :=
  match at? m file o n with
  | some x => (step? m o x).isSome && caseOf m x == k
  | none => false

theorem of_atCaseB {m : Module} {o : Orc} {file : String} {n k : Nat}
    (h : atCaseB m o file n k = true) (hk : k ≠ 0) :
    ∃ x y l, ReachL m 0 (argcArgsL file) o x ∧ machineT {} m o x = .ret l (.inl y) ∧
      CaseN m k x ∧ ∀ k', k' ≠ k → ¬ CaseN m k' x := by
  unfold atCaseB at h
  split at h
  · rename_i x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨⟨l, y⟩, hs⟩ := Option.isSome_iff_exists.1 h1
    have h0 : caseOf m x ≠ 0 := h2 ▸ hk
    exact ⟨x, y, l, reach_at hx, step?_eq hs, (caseN_iff h0 k).2 h2.symm,
      fun k' hk' hc => hk' (((caseN_iff h0 k').1 hc).trans h2)⟩
  · cases h

theorem mf0_env : atCaseB mf0M oMF "todo" 3 6 = true := by decide +kernel
theorem mf0_start : atCaseB mf0M oMF "todo" 0 4 = true := by decide +kernel

/-- **Mutation, a cover without case 6** (malloc0_free.ll): `@malloc`'s environment frame is
reached and steps on, but is in none of the cases 2 to 5. Coverage by cases 2 to 5 alone is
false. -/
theorem mf0_not_cover_no6 : ∃ x y l, ReachL mf0M 0 (argcArgsL "todo") oMF x ∧
    machineT {} mf0M oMF x = .ret l (.inl y) ∧ ChainCase6 x ∧
    ¬ (ChainCase2 mf0M x ∨ ChainCase3 mf0M x ∨ ChainCase4 mf0M x ∨ ChainCase5 x) := by
  obtain ⟨x, y, l, hr, hs, h6, hn⟩ := of_atCaseB mf0_env (by decide)
  exact ⟨x, y, l, hr, hs, h6, fun h => by
    rcases h with h | h | h | h
    · exact hn 2 (by decide) h
    · exact hn 3 (by decide) h
    · exact hn 4 (by decide) h
    · exact hn 5 (by decide) h⟩

/-- **Mutation, a cover without case 4** (malloc0_free.ll): the start configuration, `@main`'s
pending call, is reached and steps on, but is in none of the cases 2, 3, 5 and 6. Coverage
without case 4 is false. -/
theorem mf0_not_cover_no4 : ∃ x y l, ReachL mf0M 0 (argcArgsL "todo") oMF x ∧
    machineT {} mf0M oMF x = .ret l (.inl y) ∧ ChainCase4 mf0M x ∧
    ¬ (ChainCase2 mf0M x ∨ ChainCase3 mf0M x ∨ ChainCase5 x ∨ ChainCase6 x) := by
  obtain ⟨x, y, l, hr, hs, h4, hn⟩ := of_atCaseB mf0_start (by decide)
  exact ⟨x, y, l, hr, hs, h4, fun h => by
    rcases h with h | h | h | h
    · exact hn 2 (by decide) h
    · exact hn 3 (by decide) h
    · exact hn 5 (by decide) h
    · exact hn 6 (by decide) h⟩

/-! ## Mutation: an `.indirect` head -/

/-- `indirect_call.ll`: `@main` (function 1) calls `@callee` through a `select`ed pointer. -/
def indM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-cover/indirect_call.ll"

/-- After two machine steps (the call of `@main`, the `select`), the frame's head is a call of an
`.indirect` callee, and the machine has an `.inl` step from it. -/
def indB (m : Module) (f : FnId) : Bool :=
  match Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 2 () with
  | (.outOfFuel _ (.exec (.fn fr) st, s), _) =>
    (match headInst m fr with
     | some (.call c) => match c.callee with | .indirect _ => true | _ => false
     | _ => false) &&
    (match machineT {} m o0 (.exec (.fn fr) st, s) with
     | .ret _ (.inl _) => true
     | _ => false)
  | _ => false

theorem ind_indB : indB indM 1 = true := by decide +kernel

theorem of_indB {m : Module} {f : FnId} (h : indB m f = true) :
    ∃ evs fr st s c q l y',
      Exec.run {} m (setupOf m f) o0 (fun _ _ _ => ()) 2 () =
        (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      headInst m fr = some (.call c) ∧ c.callee = .indirect q ∧
      machineT {} m o0 (.exec (.fn fr) st, s) = .ret l (.inl y') := by
  unfold indB at h
  split at h
  · rename_i evs fr st s u hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1 <;> try cases h1
    rename_i c hh
    split at h1 <;> try cases h1
    rename_i q hq
    split at h2 <;> try cases h2
    rename_i l y' hm
    exact ⟨evs, fr, st, s, c, q, l, y', by cases u; exact hr, hh, hq, hm⟩
  · cases h

/-- **Mutation, the `.indirect` refutation** (`indirect_call.ll`): at a real configuration whose
head is a call of an `.indirect` callee, the machine has an `.inl` step, but the configuration is
in none of the cases 2 to 6. `chainCases_cover` excludes it only through `ChainF6`
(`chainF6_head_not_indirect`). -/
theorem ind_not_cases : ∃ evs fr st s c q l y',
    Exec.run {} indM (setupOf indM 1) o0 (fun _ _ _ => ()) 2 () =
      (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    headInst indM fr = some (.call c) ∧ c.callee = .indirect q ∧
    machineT {} indM o0 (.exec (.fn fr) st, s) = .ret l (.inl y') ∧
    ¬ (ChainCase2 indM (.exec (.fn fr) st, s) ∨ ChainCase3 indM (.exec (.fn fr) st, s) ∨
      ChainCase4 indM (.exec (.fn fr) st, s) ∨ ChainCase5 (.exec (.fn fr) st, s) ∨
      ChainCase6 (.exec (.fn fr) st, s)) := by
  obtain ⟨evs, fr, st, s, c, q, l, y', hr, hh, hq, hm⟩ := of_indB ind_indB
  refine ⟨evs, fr, st, s, c, q, l, y', hr, hh, hq, hm, ?_⟩
  rintro (⟨fr', st', i, he, hh', hi⟩ | ⟨fr', st', he, hh'⟩ |
    (⟨fr', st', c', he, hh', hc'⟩ | ⟨c', st', g, he, -⟩) | ⟨r, fr', st', he⟩ |
    ⟨c', st', d, he, -⟩ | ⟨e, st', he⟩ | ⟨r, e, st', he⟩) <;>
    simp only [MState.exec.injEq, CallFrame.fn.injEq, reduceCtorEq, false_and] at he
  · obtain ⟨rfl, rfl⟩ := he
    rw [hh] at hh'; cases hh'
    obtain ⟨ii, hii⟩ := hi c rfl
    rw [hq] at hii; cases hii
  · obtain ⟨rfl, rfl⟩ := he
    rw [hh] at hh'; cases hh'
  · obtain ⟨rfl, rfl⟩ := he
    rw [hh] at hh'; cases hh'
    rcases hc' with ⟨g, hg⟩ | ⟨d, hd⟩
    · rw [hq] at hg; cases hg
    · rw [hq] at hd; cases hd

end Equiv.Whole.ArgvStrChainCoverExamples
