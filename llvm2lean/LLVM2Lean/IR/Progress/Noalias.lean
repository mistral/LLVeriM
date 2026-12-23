import LLVM2Lean.IR.Progress.Budget

/-!
# The exact `noalias` check as a change of configuration

(docs: attributes and operand bundles, "noalias")

`SemCfg.noaliasExact` turns LangRef's `noalias` on a definition's parameters (`LangRef
c46feed:1511-1520`) from an assumption on the caller into a check: entering the definition roots a
`noalias` parameter (`ParamAttrs.rooted`) and gives its shadow a ledger (`rootArgs`), which every
access during the call updates and which makes an access UB once a byte is modified and accessed both
through the parameter and not (`naAccess`). The sequential semantics reads the flag there only, on
the parameters of the definition a call enters (`initFn`'s `bindRoots`, over `Func.paramAttrs`).

**The default is exact.** The flag's default is `true`: the default configuration `{}`
(`SemCfg.exact` names it) checks `noalias`, and `SemCfg.relaxed` is the one that leaves it an
assumption on the caller (docs: attributes and operand bundles, "noalias"). The claims at the
default configuration without alias metadata are `SafeCallStrip` (`SafeCallAt {}`) and
`SafeCallWithinStrip` within a stack budget; the claim with it is `SafeCall`
(`IR/Progress/AliasMd.lean`). The relaxation is `SafeCallRelaxed` (`SafeCallAt SemCfg.relaxed`), the
claim of `llvm2lean-run --relaxed`.

**Transfer.** In a module none of whose definitions has a `noalias` parameter
(`Module.noNoaliasParams`, decidable) the two configurations are the same semantics
(`sem_withNoalias`), so every statement about one is a statement about the other: the triples of
`Module.call` (`Module.call_withNoalias`), `SafeCallAt` (`safeCallAt_withNoalias`) and
`SafeCallWithinAt` (`safeCallWithinAt_withNoalias`), along `Progress/Budget.lean`'s
`*_withBudget` lemmas. So a relaxed proof of such a module is an exact one
(`SafeCallStrip.of_relaxed`, `SafeCallWithinStrip.of_relaxed`) and conversely
(`SafeCallStrip.relaxed`).

**Proofs at the default.** A proof at `{}` is a proof under the exact check, by the same rules
(`safeCallAt_of_wp_total`); for a module without `noalias` parameters nothing in it changes. B2's
`copy`, whose parameters are `noalias`, is proved so, natively over
owned memory (`LLVM2Lean/Tests/Bench/B2/CopyExact.lean`, `copy_local`, `copy_safeX`): the entry rules hold
at every configuration (`ltripleL_enterFn`, `Spec.enterFnR`), the entered activation admits each
`noalias` parameter's accesses with its ledger empty (`WriterInvNA.enter`, over
`ArgNA.ofEntered`), and each access's effect check is the access policy's request, which the
callee's own shadows let pass with the parameter's ledger updated (`WriterInvNA.polR`, `.polW`,
`polPass_of_admitsPtr`, `IR/Own/Noalias.lean`). Over the whole state, the body's cut map carries
each `noalias` parameter's ledger from the entry (`ArgNA.ofEntered`) through the ledger specs
(`EffectNA`, `ArgNA.effectNA`, `IR/Spec/Mem.lean`). Out of reach of both: any rooted callee
called while an exact `noalias` activation is live, whatever blocks it touches. The entry facts
(`ArgNA.ofEntered`,
`ArgPassR.ofEntered`, `EnteredR.passes`) take the caller's `StG.CallerPasses`, whose
`StG.passesPtr` refuses every exact `noalias` shadow (`ParamShadow.passes`). A C++ function that
returns a class by value has a `noalias` `sret` parameter, even at `-O0`, so under `SemCfg.exact`
its calls of rooted callees are out of reach. A `StG.passesOnPtr` form of `CallerPasses` would
narrow this to the callees that access an outer `noalias` block, which change that ledger while the
call relations keep the activations equal; the ownership logic over LLVM's access policy (docs: what
LLVM2Lean takes from FVM, "The access policy") is where this is to be lifted. Also out of reach: a
call of a declared external function (no spec in either mode). At the relaxed configuration
`noalias` on a definition stays an assumption on its callers that nothing checks (docs: attributes
and operand bundles, "noalias as a caller assumption"): there `SafeCallRelaxed` may hold of a call
that violates it (`accum_alias_safe`), which the default configuration refutes
(`accum_alias_unsafeX`, `LLVM2Lean/Tests/CaseStudies/RedTeam/RestrictAlias.lean`).

**Not covered here.** The threaded semantics reads the flag once more, to keep the accesses that a
later `noalias` entry judges (`tstepR`, `Reg.trackAcc`); `Module.SafeThreads` judges a `noalias`
parameter across threads on the graph under the exact check (`NoXViol`, `Bind/XThread.lean`) and,
at the relaxed configuration, leaves it an assumption, as `SafeCallRelaxed` does; no transfer
between the two is stated.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

section
variable [Who]

/-- `cfg` with the exact `noalias` check on (`x = true`) or off. -/
abbrev SemCfg.withNoalias (cfg : SemCfg) (x : Bool) : SemCfg := { cfg with noaliasExact := x }

/-- **The configuration of safety claims**: the default one, whose `noalias` check
is exact (`SemCfg.noaliasExact`'s default), named. -/
abbrev SemCfg.exact : SemCfg := {}

/-- **No definition of `m` has a `noalias` parameter**: the exact `noalias` check changes nothing
in its sequential semantics (`sem_withNoalias`). Decidable; `decide` or `rfl` on a literal
module. -/
def Module.noNoaliasParams (m : Module) : Bool :=
  m.funcs.all fun fn => fn.paramAttrs.all (!·.noalias)

/-- **The claim without alias metadata**: `SafeCallAt` at the default
configuration, exact `noalias` included (`SemCfg.exact`), for a binary built from the module
without its alias metadata (`strip M`). `SafeCall` adds the metadata's judgement
(`IR/Progress/AliasMd.lean`). From a relaxed proof when the module has no `noalias` parameter
(`SafeCallStrip.of_relaxed`). -/
abbrev SafeCallStrip (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallAt SemCfg.exact m c s₀

/-- **The same within `b` bytes of stack**: `SafeCallWithinAt` under `SemCfg.exact`. -/
abbrev SafeCallWithinStrip (b : Nat) (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallWithinAt SemCfg.exact b m c s₀

/-- **The relaxed claim**: `SafeCallAt` at `SemCfg.relaxed`, where `noalias` on a definition's
parameters is an assumption on its callers that nothing checks (docs: attributes and operand
bundles, "noalias as a caller assumption"), the claim of `llvm2lean-run --relaxed`. It may hold of a
call that breaks `noalias` (`accum_alias_safe`); for a module without `noalias` parameters it is
`SafeCallStrip` (`SafeCallStrip.of_relaxed`, `SafeCallStrip.relaxed`). -/
abbrev SafeCallRelaxed (m : Module) (c : CallTarget) (s₀ : St) : Prop :=
  SafeCallAt SemCfg.relaxed m c s₀

end

/-! ## The primitives that read the flag -/

section
variable {w : Who} (cfg : SemCfg) (x : Bool)

theorem ParamAttrs.rooted_withNoalias {a : ParamAttrs} (h : a.noalias = false) :
    a.rooted (cfg.withNoalias x) = a.rooted cfg := by
  simp [ParamAttrs.rooted, h]

theorem needsRoot_withNoalias (kinds : Bool) (v : Val) {a : ParamAttrs} (h : a.noalias = false) :
    needsRoot (cfg.withNoalias x) kinds v a = needsRoot cfg kinds v a := by
  simp only [needsRoot, ParamAttrs.rooted_withNoalias cfg x h]

theorem rootArgs_withNoalias (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ i (l : List (Val × ParamAttrs)), l.all (fun p => !p.2.noalias) = true →
      rootArgs (cfg.withNoalias x) kinds acts act i l = rootArgs cfg kinds acts act i l
  | _, [], _ => rfl
  | i, (v, a) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [rootArgs, rootArgs_withNoalias kinds acts act (i + 1) rest h.2, needsRoot,
      ParamAttrs.rooted, h.1, Bool.and_false]

theorem any_needsRoot_withNoalias (kinds : Bool) :
    ∀ l : List (Val × ParamAttrs), l.all (fun p => !p.2.noalias) = true →
      l.any (fun (v, a) => needsRoot (cfg.withNoalias x) kinds v a) =
        l.any (fun (v, a) => needsRoot cfg kinds v a)
  | [], _ => rfl
  | (v, a) :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [List.any_cons, needsRoot_withNoalias cfg x kinds v h.1,
      any_needsRoot_withNoalias kinds l h.2]

/-- **Entering a definition without `noalias` parameters roots its arguments as before.** -/
theorem bindRoots_withNoalias (eff : MemEffects) {ps : List ParamAttrs}
    (hps : ps.all (!·.noalias) = true) (args : List Val) :
    (bindRoots (cfg.withNoalias x) eff ps args : M (List Val)) = bindRoots cfg eff ps args := by
  have hpairs : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).all
      (fun p => !p.2.noalias) = true := by
    refine List.all_eq_true.mpr fun p hp => ?_
    have h2 := (List.of_mem_zip hp).2
    rcases List.mem_append.mp h2 with h2 | h2
    · exact List.all_eq_true.mp hps _ h2
    · rw [List.eq_of_mem_replicate h2]; rfl
  have hroot : ∀ kinds acts act, rootArgs (cfg.withNoalias x) kinds acts act 0
      (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))) =
      rootArgs cfg kinds acts act 0
      (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))) := fun kinds acts act =>
    rootArgs_withNoalias cfg x kinds acts act 0 _ hpairs
  simp only [bindRoots, any_needsRoot_withNoalias cfg x _ _ hpairs, hroot, St.liveActsFor_eq]

theorem fnStep_withNoalias (m : Module) (fr : FnFrame) :
    (fnStep (cfg.withNoalias x) m fr : M _) = fnStep cfg m fr := rfl

theorem envStep_withNoalias (m : Module) (e : EnvFrame) :
    (envStep (cfg.withNoalias x) m e : M _) = envStep cfg m e := rfl

/-- The definition a call enters has no `noalias` parameter when the module has none. -/
theorem Module.noNoaliasParams_get {m : Module} (hm : m.noNoaliasParams = true) {f : FnId}
    {fn : Func} (hf : m.funcs[f]? = some fn) : fn.paramAttrs.all (!·.noalias) = true :=
  (Array.all_eq_true_iff_forall_mem.mp hm) fn (Array.mem_of_getElem? hf)

/-- The frame push reads the budget and the frame costs only. -/
theorem access_pushFrame_withNoalias (f : Nat) :
    (LHeap.access w (.pushFrame (cfg.withNoalias x) f) : M Unit) =
      LHeap.access w (.pushFrame cfg f) := rfl

/-- Two continuations of `Module.func?` that agree on the module's function `f` give the same
computation. -/
theorem Module.func?_bind_congr {α : Type} {m : Module} {f : FnId} {k k' : Func → M α}
    (h : ∀ fn, m.funcs[f]? = some fn → k fn = k' fn) : (m.func? f >>= k) = (m.func? f >>= k') := by
  unfold Module.func?
  cases hf : m.funcs[f]? with
  | none => rfl
  | some fn => simp only [pure_bind, h fn hf]

theorem initFn_withNoalias {m : Module} (hm : m.noNoaliasParams = true) (f : FnId)
    (args : List Val) (site : FnAttrs) :
    (initFn (cfg.withNoalias x) m f args site : M FnFrame) = initFn cfg m f args site := by
  unfold initFn
  refine Module.func?_bind_congr fun fn hf => ?_
  simp only [bindRoots_withNoalias cfg x _ (Module.noNoaliasParams_get hm hf),
    access_pushFrame_withNoalias]

theorem vaInit_withNoalias {m : Module} (hm : m.noNoaliasParams = true) (f : FnId)
    (args : List Val) (site : FnAttrs) :
    (vaInit (cfg.withNoalias x) m f args site : M FnFrame) = vaInit cfg m f args site := by
  unfold vaInit
  simp only [initFn_withNoalias cfg x hm]

theorem init_withNoalias {m : Module} (hm : m.noNoaliasParams = true) :
    (init (cfg.withNoalias x) m : CallTarget → M CallFrame) = init cfg m := by
  funext c
  unfold init
  split
  · simp only [initFn_withNoalias cfg x hm, vaInit_withNoalias cfg x hm]
  · rfl
  · rfl

/-- **The two configurations are one semantics** for a module without `noalias` parameters. -/
theorem sem_withNoalias {m : Module} (hm : m.noNoaliasParams = true) :
    (sem (cfg.withNoalias x) m : FrameSem M CallTarget CallFrame Ret) = sem cfg m := by
  unfold sem
  simp only [init_withNoalias cfg x hm, fnStep_withNoalias, envStep_withNoalias]

theorem Module.call_withNoalias {m : Module} (hm : m.noNoaliasParams = true) :
    (Module.call (cfg.withNoalias x) m : CallTarget → M Ret) = Module.call cfg m := by
  unfold Module.call; rw [sem_withNoalias cfg x hm]

theorem safeCallAt_withNoalias {m : Module} (hm : m.noNoaliasParams = true) (c : CallTarget)
    (s₀ : St) : SafeCallAt (cfg.withNoalias x) m c s₀ ↔ SafeCallAt cfg m c s₀ := by
  simp only [SafeCallAt, HasUB, HaltsBad, MPViol, LoopMPViol, WillRetViol, MPInfViol,
    sem_withNoalias cfg x hm]

theorem safeCallWithinAt_withNoalias {m : Module} (hm : m.noNoaliasParams = true) (b : Nat)
    (c : CallTarget) (s₀ : St) :
    SafeCallWithinAt (cfg.withNoalias x) b m c s₀ ↔ SafeCallWithinAt cfg b m c s₀ := by
  simp only [SafeCallWithinAt, HaltsOverflow, SemCfg.withBudget]
  rw [show ({ cfg with noaliasExact := x, budget := some b } : SemCfg) =
    ({ cfg with budget := some b } : SemCfg).withNoalias x from rfl,
    safeCallAt_withNoalias _ x hm, sem_withNoalias _ x hm]

/-- **A relaxed proof is an exact one** for a module without `noalias` parameters (decision
12's transfer). -/
theorem SafeCallStrip.of_relaxed {m : Module} (hm : m.noNoaliasParams = true) {c : CallTarget}
    {s₀ : St} (h : SafeCallRelaxed m c s₀) : SafeCallStrip m c s₀ :=
  (safeCallAt_withNoalias SemCfg.relaxed true hm c s₀).mpr h

/-- The same within a stack budget. -/
theorem SafeCallWithinStrip.of_relaxed {m : Module} (hm : m.noNoaliasParams = true) {b : Nat}
    {c : CallTarget} {s₀ : St} (h : SafeCallWithinAt SemCfg.relaxed b m c s₀) :
    SafeCallWithinStrip b m c s₀ :=
  (safeCallWithinAt_withNoalias SemCfg.relaxed true hm b c s₀).mpr h

theorem SafeCallStrip.relaxed {m : Module} (hm : m.noNoaliasParams = true) {c : CallTarget}
    {s₀ : St} (h : SafeCallStrip m c s₀) : SafeCallRelaxed m c s₀ :=
  (safeCallAt_withNoalias SemCfg.relaxed true hm c s₀).mp h

end

end LLVM2Lean.IR
