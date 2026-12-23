import LLVM2Lean.IR.Concurrency.Safety

/-!
# Kit: refuting LLVM's safety judgement for threads from one evaluated run

`Module.SafeThreads` (`IR/Concurrency/Safety.lean`) asks, at every redrawable choice function `pick`
(`Pick.Redraw`), every
pool oracle `po`, that no run with silenced threads that LLVM's whole-run judgement accepts
(`llvmWhole`: the model as a whole, and the graph's judgements of address reuse and `nofree`) has a
fault of kind `ub` (`ReportsJ (Judge.ubAlways notWrite notAccess p po)`, `LlvmSafe`). One evaluated
run refutes it (its evaluation a hypothesis: the kernel does not reduce the guessing heap's reads,
so a proof file checks it by `#guard`):
* `reportsTU_of_runN`: a run of `runN` that ends at a thread's fault of kind `ub`, whose log the
  model accepts, is a report of `ReportsJ (Judge.ubAlways keep drop p po)`: the run up to the
  faulting move is a `Reach` (`runN_sound`), and the faulting move's events are judged whole
  (`Judge.ubAlways`'s first case);
* `not_safeThreads_of_runN`: so `Module.SafeThreads` fails at `pick`, whatever the module
  conditions, when `pick` is redrawable. A case study evaluates its run at `pickSCO`, which is
  redrawable (`pickSCO_redraw`) and runs as the sequentially consistent `pickSC` where the oracle
  answers `0`.

A refutation says that some reading of the faulting moves has UB, not that the module has UB:
`Module.SafeThreads` judges each faulting move by any reading of what it keeps (its writes, and
the accesses of a move UB whatever its oracle), chosen per move (`IR/Concurrency/Safety.lean`, *The
exact verdict*). **UB under every reading** (`Module.ThreadsUB`) follows from the same evaluated
run when its faulting move logs no memory access, so every reading judges it whole, and the module
has no volatile access (`Module.noVolatile`, decided by the kernel) (`threadsUB_of_runN_step`: the
run of `n` steps and the faulting step evaluated apart, so the move's events are known); `runN_succ_of_step` and `runN_add_of_inr` relate that split to a longer run's
log, which the acceptance hypothesis of a case study names.
-/

namespace CaseStudies.Kit.Refute

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

section Generic

variable {σ μ ε E C R M : Type}

/-- **A run of `runN` that ends at a thread's fault of kind `ub`, its log accepted by `Mdl`, is a
report of `ReportsJ (Judge.ubAlways keep drop p po)`**, whatever the filters: the run up to the
faulting move is reached (`runN_sound`), and the faulting move's events are kept whole. -/
theorem reportsTU_of_runN {keep drop : Ev E M → Bool} {Mdl : RunModel (Ev E M)}
    {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k' : Cfg σ μ E C R} {n : Nat} {l : List (Ev E M)}
    {i : Tid} {f : Fault ε}
    (h : runN p po n (0, k₀) = .ret l (.inr (.error (i, f), k')))
    (hk : f.kind p.kind p.poolKinds = .ub)
    (hm : Mdl (.fin l)) : ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ := by
  obtain ⟨k, l₁, l₂, hr, he, hl⟩ := runN_sound p po k₀ 0 n l _ h
  rw [List.nil_append] at hl
  subst hl
  exact ⟨_, i, f, hk, ⟨_, .reach (.fault hk hr.toLetterFirst.toKeep.ubAlways_of_keep (fun _ h => by cases h) he (.inl rfl)),
    List.mem_singleton_self _⟩, hm⟩

/-- **A bounded run whose `n` steps reached `y` and whose next step ended** ends after `n + 1`
steps, with both steps' events. -/
theorem runN_succ_of_step {p : Prog σ μ ε E C R M} {po : POrc} {x y : Nat × Cfg σ μ E C R}
    {n : Nat} {l₁ l₂ : List (Ev E M)} {o : Out σ μ ε E C R}
    (h : runN p po n x = .ret l₁ (.inl y)) (hs : poolStep p po y = .ret l₂ (.inr o)) :
    runN p po (n + 1) x = .ret (l₁ ++ l₂) (.inr o) := by
  rw [runN_succ]
  rw [h, T.ret_bind]
  dsimp only
  rw [hs, T.prepend_ret]

/-- **A bounded run that ended stays ended**: more steps add no event. -/
theorem runN_add_of_inr {p : Prog σ μ ε E C R M} {po : POrc} {x : Nat × Cfg σ μ E C R}
    {n : Nat} {l : List (Ev E M)} {o : Out σ μ ε E C R} (h : runN p po n x = .ret l (.inr o)) :
    ∀ d, runN p po (n + d) x = .ret l (.inr o)
  | 0 => h
  | d + 1 => by
    show runN p po (n + d + 1) x = _
    rw [runN_succ]
    rw [runN_add_of_inr h d, T.ret_bind]
    dsimp only
    rw [T.prepend_ret, List.append_nil]

end Generic

/-- **LLVM's safety judgement fails on a module with a run of `runN` over the guessing heap at a
redrawable `pick` that ends at a thread's fault of kind `ub` and whose log LLVM's whole-run judgement accepts**
(`llvmWhole`), from the judgement's start (`gThreadsInit`, `entrySetup`). The module conditions
play no part. -/
theorem not_safeThreads_of_runN {O : Type} {m : Module} {T : AATable}
    {sm : SplitModel ByteMode ByteLoc Byte O}
    {race : LlvmRule O} {obs : Event → Option O} {cfg : SemCfg} {fn : FnId}
    {args : List Val} (pick : Pick) (hp : Pick.Redraw pick) (po : POrc) {n : Nat}
    {l : BLog Event} {i : Tid}
    {f : Fault Outcome} {k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    (h : runN (tprogG (H := GMem pick) cfg m) po n
        (0, gThreadsInit pick (entrySetup m fn args) m.spawns) = .ret l (.inr (.error (i, f), k')))
    (hk : f.kind (tprogG (H := GMem pick) cfg m).kind
      (tprogG (H := GMem pick) cfg m).poolKinds = .ub)
    (hm : llvmWhole sm race obs (.fin l)) :
    ¬ m.SafeThreads T sm race obs cfg fn args :=
  fun hs => (hs.2.2.2 pick hp).1 po (reportsTU_of_runN h hk hm)

/-- **UB under every reading from one evaluated run** (`Module.ThreadsUB`): a run of `runN` over the
guessing heap at a redrawable `pick` that reaches `(j, k)` in `n` steps from the judgement's start, then a pool
step that ends at a thread's fault of kind `ub` whose move logs no memory access, so that every
reading judges it whole (`reportsEvery_of_runN_step`), with a log that LLVM's whole-run judgement
accepts, in a module with no volatile access (`hv`, by default decided by the kernel). The module
conditions of `Module.SafeThreads` play no part. -/
theorem threadsUB_of_runN_step {O : Type} {m : Module} {sm : SplitModel ByteMode ByteLoc Byte O}
    {race : LlvmRule O} {obs : Event → Option O} {cfg : SemCfg} {fn : FnId}
    {args : List Val} (pick : Pick) (hp : Pick.Redraw pick) (po : POrc) {n j : Nat}
    {l₁ l₂ : BLog Event} {i : Tid}
    {f : Fault Outcome} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    (h : runN (tprogG (H := GMem pick) cfg m) po n
        (0, gThreadsInit pick (entrySetup m fn args) m.spawns) = .ret l₁ (.inl (j, k)))
    (hs : poolStep (tprogG (H := GMem pick) cfg m) po (j, k) = .ret l₂ (.inr (.error (i, f), k')))
    (hk : f.kind (tprogG (H := GMem pick) cfg m).kind
      (tprogG (H := GMem pick) cfg m).poolKinds = .ub)
    (hfix : l₂.all (fun e => Binding.notWrite e && Binding.notAccess e) = true)
    (hm : llvmWhole sm race obs (.fin (l₁ ++ l₂)))
    (hv : m.noVolatile = true := by decide +kernel) :
    m.ThreadsUB sm race obs cfg fn args :=
  Module.threadsUB_of_reportsEvery hp (reportsEvery_of_runN_step h hs hk hfix hm) hv

end CaseStudies.Kit.Refute
