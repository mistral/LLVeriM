import LLVM2Lean.IR.Own.Guarded

/-!
# Callee contracts from attributes: the activation part

A callee entered with roots (default `-O1`) runs under its own activation, built from its
declaration's attributes (`rootAct`): `memory(argmem: …)`, and per pointer parameter `noalias`,
`readonly`, `writeonly`, `readnone`, `initializes`. Whether an access through a parameter passes
that activation (`Act.passesArg`) is then a question about the declaration, which a contract's
author would otherwise answer by hand at each entry (`ArgPassR.ofEntered` with a `root_simp` side
goal).

* `argGrants fn site w`: the accesses of kind `w` (a write when `w`) through the pointer
  parameters that the declaration grants under the callee's own activation, computed from the
  attributes alone (`decide` evaluates it on a literal declaration);
* `rootAct_passesArg_of_argGrants`: its correctness, for every argument list, caller state and
  parameter index: a grant is a pass of the activation;
* `argGrants_argmem_read`, `rootAct_passesArg_write_argmem_read`: under `memory(argmem: read)`, no
  write is granted, and the activation indeed refuses one;
* `WriterInvG.ofAttrs`: the writer's invariant at the entry (`WriterInvG`: inside the call, the
  reads and writes through the rooted first argument passing), from the entered state, the
  caller's verdicts and the two grants; the walk's policy facts follow from it
  (`WriterInvG.polR`, `WriterInvG.polW`: `PolPass` with the policy state unchanged).

**What it does not claim.** The grant is conservative: it reads every parameter's attributes, so a
`noalias`, `readnone` or `initializes` parameter, a `readonly` one for a write, a `writeonly` one
for a read, a `memory(argmem: …)` that does not allow the access, or a write under an activation
that tracks writes withholds it (`argGrants_argmem_read`: under `memory(argmem: read)` no write is
granted, and the activation indeed refuses one, `rootAct_passesArg_write_argmem_read`). Such a
callee's accesses go through the policy's state-changing verdicts (`PolPass` with a new policy
state), which this generator does not build. The access guards are not the attributes' either:
`nonnull`, `dereferenceable(N)` and `align(A)` are checks of the call's entry (a violation is UB),
not facts on the block's static fields or its `hidden` flag; the guards travel with the guarded
array the caller hands over (`ownIntsG`, `IR/Own/Guarded.lean`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR MemInst

/-- **What one parameter's attributes leave of an access of kind `w`** through a parameter of the
same activation: no `noalias` (an exact shadow judges such accesses), no `readnone`, not `readonly`
for a write, not `writeonly` for a read, no `initializes`. -/
def ParamAttrs.leaves (w : Bool) (pa : ParamAttrs) : Bool :=
  !pa.noalias &&
    !(pa.readnone || (pa.readonly && w) || (pa.writeonly && !w) || !pa.initializes.isEmpty ||
      ((pa.deadOnReturn || pa.deadOnUnwind) && w))

/-- **The accesses of kind `w` through the pointer parameters that a declaration grants under its
own activation**, read off the attributes (with the call site's, `site`): `memory(argmem: …)`
allows `w`; every parameter's attributes leave it (`ParamAttrs.leaves`); and a write needs an
activation that does not track writes (no `memory(…: write)` and no `writeonly` parameter). -/
def argGrants (fn : Func) (site : FnAttrs) (w : Bool) : Bool :=
  ((fn.attrs.meet site).act 0).argmem.allows w && fn.paramAttrs.all (ParamAttrs.leaves w) &&
    (!w || !(((fn.attrs.meet site).act 0).mem == .write ||
      ((fn.attrs.meet site).act 0).argmem == .write ||
      ((fn.attrs.meet site).act 0).errnomem == .write || fn.paramAttrs.any (·.writeonly)))

section
variable {w : Who}

/-- **The shadows `rootArgs` makes carry their parameter's attributes**: each comes from one of the
arguments' attributes. -/
theorem rootArgs_shadow (cfg : SemCfg) (k : Bool) (acts : List Act) (act : Nat) :
    ∀ (i : Nat) (ps : List (Val × ParamAttrs)) (sh : ParamShadow),
      sh ∈ (rootArgs cfg k acts act i ps).2 → ∃ pa ∈ ps.map Prod.snd,
        sh.noalias = (cfg.noaliasExact && pa.noalias) ∧ sh.readonly = pa.readonly ∧
          sh.writeonly = pa.writeonly ∧ sh.readnone = pa.readnone ∧
          sh.inits.isEmpty = pa.initializes.isEmpty ∧ sh.dead = (pa.deadOnReturn || pa.deadOnUnwind)
  | _, [], sh, h => by simp at h
  | i, (v, a) :: rest, sh, h => by
    have hsub : sh ∈ (rootArgs cfg k acts act (i + 1) rest).2 → ∃ pa ∈ ((v, a) :: rest).map Prod.snd,
        sh.noalias = (cfg.noaliasExact && pa.noalias) ∧ sh.readonly = pa.readonly ∧
          sh.writeonly = pa.writeonly ∧ sh.readnone = pa.readnone ∧
          sh.inits.isEmpty = pa.initializes.isEmpty ∧
          sh.dead = (pa.deadOnReturn || pa.deadOnUnwind) := fun h' =>
      let ⟨pa, hm, hs⟩ := rootArgs_shadow cfg k acts act (i + 1) rest sh h'
      ⟨pa, List.mem_cons_of_mem _ hm, hs⟩
    simp only [rootArgs] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨a, by simp, rfl, rfl, rfl, rfl, by simp, rfl⟩
        · exact hsub h
      · exact hsub h
    · exact hsub h

/-- An argument's attributes are a parameter's, or the default of an argument past the
parameters. -/
theorem mem_argPairs_snd {ps : List ParamAttrs} {args : List Val} {pa : ParamAttrs}
    (h : pa ∈ (argPairs ps args).map Prod.snd) : pa ∈ ps ∨ pa = {} := by
  obtain ⟨⟨v, pa'⟩, hm, rfl⟩ := List.mem_map.mp h
  have := (List.of_mem_zip hm).2
  rcases List.mem_append.mp this with h | h
  · exact .inl h
  · exact .inr (List.eq_of_mem_replicate h)

/-- **The grant is a pass of the callee's own activation** (`argGrants`' correctness): for
every argument list, caller state and parameter `i`, an access of kind `w` through parameter `i`
passes the activation the entry pushes (`rootAct`). -/
theorem rootAct_passesArg_of_argGrants {cfg : SemCfg} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ : St} {wr : Bool} (h : argGrants fn site wr = true) (i : Nat) :
    (rootAct cfg fn site args s₀).passesArg i wr = true := by
  simp only [argGrants, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  -- each shadow comes from a parameter (or the default) whose attributes leave the access
  have hsh : ∀ pr ∈ (rootAct cfg fn site args s₀).params, ∃ pa, ParamAttrs.leaves wr pa = true ∧
      (wr = true → pa.writeonly = false) ∧
      pr.noalias = (cfg.noaliasExact && pa.noalias) ∧ pr.readonly = pa.readonly ∧
      pr.writeonly = pa.writeonly ∧ pr.readnone = pa.readnone ∧
      pr.inits.isEmpty = pa.initializes.isEmpty ∧ pr.dead = (pa.deadOnReturn || pa.deadOnUnwind) := by
    intro pr hpr
    obtain ⟨pa, hm, hs⟩ := rootArgs_shadow cfg _ _ _ 0 _ pr hpr
    rcases mem_argPairs_snd hm with hm | rfl
    · refine ⟨pa, h2 pa hm, fun hw => ?_, hs⟩
      subst hw
      have h3' : (fn.paramAttrs.any (·.writeonly)) = false := by
        revert h3; cases fn.paramAttrs.any (·.writeonly) <;> simp
      simpa using (List.any_eq_false.mp h3') pa hm
    · exact ⟨{}, by cases wr <;> rfl, fun _ => rfl, hs⟩
  simp only [Act.passesArg, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨h1, fun pr hpr => ?_⟩, ?_⟩
  · obtain ⟨pa, hl, -, hna, hro, hwo, hrn, hin, hd⟩ := hsh pr hpr
    simp only [ParamAttrs.leaves, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
      at hl
    obtain ⟨hn, ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩ := hl
    simp only [hna, hn, Bool.and_false, Bool.not_false, hrn, hr1, hro, hr2, hwo, hr3, hin, hd,
      Bool.or_false, Bool.false_or, Bool.and_false]
    revert hr4 hr5
    cases pa.initializes.isEmpty <;> cases pa.deadOnReturn <;> cases pa.deadOnUnwind <;> cases wr <;>
      simp
  · cases wr with
    | false => rfl
    | true =>
      have hp : ((rootAct cfg fn site args s₀).params.any (·.writeonly)) = false :=
        List.any_eq_false.mpr fun pr hpr => by
          obtain ⟨pa, -, hw, -, -, hwo, -⟩ := hsh pr hpr
          rw [hwo, hw rfl]; decide
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff] at h3
      simp only [Act.tracksWrites, hp, Bool.or_false, Bool.not_true, Bool.false_or,
        Bool.not_eq_true', Bool.or_eq_false_iff]
      exact h3.1

/-- **Under `memory(argmem: read)`, no write through a pointer parameter is granted**
(`argGrants`). -/
theorem argGrants_argmem_read {fn : Func} {site : FnAttrs}
    (h : ((fn.attrs.meet site).act 0).argmem = .read) : argGrants fn site true = false := by
  unfold argGrants
  rw [h]
  rfl

/-- **…and the callee's own activation refuses one**: under `memory(argmem: read)`, a write through
any parameter does not pass the activation the entry pushes (`rootAct`), whatever the arguments
and the caller's state. -/
theorem rootAct_passesArg_write_argmem_read (cfg : SemCfg) {fn : Func} {site : FnAttrs}
    (args : List Val) (s₀ : St) (i : Nat) (h : ((fn.attrs.meet site).act 0).argmem = .read) :
    (rootAct cfg fn site args s₀).passesArg i true = false := by
  have h' : (rootAct cfg fn site args s₀).argmem = .read := h
  unfold Act.passesArg
  rw [h']
  rfl


/-- **The writer's invariant at the entry, from the attributes**: entered with roots from `s₀`
(`EnteredR`, no block made), the first argument `p` the body receives (`q`'s block, `q`'s roots
pruned, under the new root of parameter 0: `rootVals`), a caller whose activations let a read and
a write through `q` pass, and a declaration that grants reads and writes through its pointer
parameters (`argGrants`, `decide` on a literal declaration): inside the call, the reads and the
writes through `p` pass (`WriterInvG`). -/
theorem WriterInvG.ofAttrs {cfg : SemCfg} {g : FnId} {fn : Func} {site : FnAttrs}
    {args : List Val} {s₀ s : St} (he : EnteredR cfg g fn site args s₀ s)
    (hm : s.mem.blocks = s₀.mem.blocks) {q : Ptr}
    (hc : s₀.CallerPasses q false ∧ s₀.CallerPasses q true) {acts : List Act}
    (hacts : ∀ c ∈ s₀.acts, c ∈ acts) {keep : Keep} {p : Ptr}
    (hpt : p.tags = .arg s₀.nextAct 0 keep :: (q.pruneRoots acts).tags) (hpb : p.blk = q.blk)
    (hR : argGrants fn site false = true) (hW : argGrants fn site true = true) :
    WriterInvG g s₀ p s :=
  ⟨InCallG.enter he hm, ArgPassR.ofEntered he hc.1 hacts hpt hpb (rootAct_passesArg_of_argGrants hR 0),
    ArgPassR.ofEntered he hc.2 hacts hpt hpb (rootAct_passesArg_of_argGrants hW 0)⟩

end

end LLVM2Lean.IR.Own
