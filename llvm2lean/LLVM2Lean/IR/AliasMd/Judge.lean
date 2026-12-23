import LLVM2Lean.IR.AliasMd.Rec

/-!
# The alias judgement over runs: `AAOkAt`

(docs: metadata, "The alias judgement"; metadata, "Alias metadata")

`AAOkAt cfg m T c s₀ sh₀`: at every oracle, the run of `c` from `s₀` under `cfg`, read with the
alias table `T` from the history `sh₀` (what the bytes saw before `s₀`; empty, `{}`, from a
program's start), never executes two tagged accesses on a common byte of one block whose tags are
not provably aliasing, and never fires a trigger (`AATrig`: a kind the judgement does not decide
yet, a constant-flagged access, a tag on a call, an access it cannot place).

**Why this is the whole check for a safety claim.** LangRef's rule, "If memory accesses alias even
though they are noalias according to `!tbaa` metadata, the behavior is undefined"
(`LangRef c46feed:7598-7600`), counts every pair of memory accesses with `noalias` tags on a common
byte of one allocated object, loads included (docs: metadata, "The alias judgement"; readings of
LangRef, "TBAA"); LICM acts on two stores (`corpus/llvm-readings/c78-tbaa-two-stores.ll`). A pair
whose tags' relation depends on a reading is `unsupported`. Every such pair is two tagged accesses
on a common byte of one block, and blocks are never reused (`Mem` never reuses block ids:
accesses separated by `free` and a reuse of the address are two objects, which never pair). So "no
UB pair and no ambiguity" is exactly
"no two tagged accesses on a common byte with tags that are not `alias`": the judgement needs no
order, no untagged writes, no poison masks, no lifetime events and no happens-before. Splitting the
pairs into UB and `unsupported` is the interpreter's (`llvm2lean-run`, `AAWhat.tier`); a safety
claim excludes both.

**State** (`AAState`): per byte of each block, the tags of the accesses that touched it
(`seen`, a set kept as a list), and the violations so far (`viol`). One step adds the record's
accesses byte by byte, each checked against the tags already seen on its byte, then its
triggers (`AAState.step`); the violations only grow (`AAState.viol_step`). The state is a
function of the run, not part of the machine: the base semantics never reads it.

**Runs** (`AAReach`): the configurations and states reachable from `(x₀, h₀)` by completed steps
of `SemM.machineStep (sem cfg m) o`, each folding the record of the step it takes (`AARec.of`). A step
that ends the run adds no record: its outcome is the base semantics' (`SafeCallAt`).

**Rules.** `aaOk_of_noTags`: a table with no statement judges nothing. `AAOk.of_inv`: an
invariant of the reachable pairs that implies no violation proves the judgement, the rule an
ownership logic would instantiate (a `tagged` ghost standing for the `seen` sets).
`AAOk.of_clean`: the same with an invariant over the configuration and `seen` only, each step
adding no violation.
`AAReach.star` and `AAReach.of_star`: the reachable configurations are the machine's.
`AAOkFrom` is the judgement of one run, at fixed oracles: `AAOkFrom.of_halt` decides it from the
fold at the run's end, as the interpreter computes it, and `AAOk.of_halts` lifts halting runs to
the judgement.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## Violations and the state -/

/-- **What a violation is**: two accesses with tags `seen` (an earlier one) and `now` on byte
`off` of block `blk`, whose relation `rel` is not `alias`; or a trigger. -/
inductive AAWhat where
  | pair (blk : BlockId) (off : Nat) (seen now : TagRef) (rel : TagRel)
  | trig (t : AATrig)
  deriving DecidableEq, Repr, Inhabited

/-- **A violation**: the position of the statement whose step made it, and what it is. -/
structure AAViol where
  pos : StmtPos
  what : AAWhat
  deriving DecidableEq, Repr, Inhabited

/-- The tags each byte has seen: per block, per offset, a set kept as a list. -/
abbrev AASeen := BlockId → Nat → List TagRef

namespace AATable

/-- **The tags of `ts` that a new access with tag `t` clashes with**: those whose relation to it
is not `alias` (`noalias`, or `undecided`, an `unknown` tag included). -/
def clash (T : AATable) (ts : List TagRef) (t : TagRef) : List TagRef :=
  ts.filter fun u => T.rel u t != .alias

theorem clash_eq_nil {T : AATable} {ts : List TagRef} {t : TagRef} :
    T.clash ts t = [] ↔ ∀ u ∈ ts, T.rel u t = .alias := by
  simp [clash, List.filter_eq_nil_iff]

end AATable

/-- A tag added to a set kept as a list. -/
def addTag (t : TagRef) (ts : List TagRef) : List TagRef := if ts.contains t then ts else t :: ts

theorem mem_addTag {t u : TagRef} {ts : List TagRef} : u ∈ addTag t ts ↔ u = t ∨ u ∈ ts := by
  unfold addTag
  split
  · rename_i h
    simp only [List.contains_iff_mem] at h
    constructor
    · exact .inr
    · rintro (rfl | h') <;> assumption
  · simp

/-- `seen` with byte `(b, i)` set to `ts`. -/
def AASeen.set (sn : AASeen) (b : BlockId) (i : Nat) (ts : List TagRef) : AASeen :=
  fun b' j => if b' = b ∧ j = i then ts else sn b' j

/-- **One byte of an access**: byte `i` of block `b` touched by the access with tag `t` of the
statement at `p`: the violations its earlier tags make with `t`, then `t` added to them. -/
def touchByte (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef) :
    AASeen × List AAViol → Nat → AASeen × List AAViol
  | (sn, vs), i =>
    let ts := sn b i
    (sn.set b i (addTag t ts), vs ++ (T.clash ts t).map fun u => ⟨p, .pair b i u t (T.rel u t)⟩)

/-- **One access**: its bytes in order. -/
def touchAcc (T : AATable) (p : StmtPos) (acc : AASeen × List AAViol) (a : AAAcc) :
    AASeen × List AAViol :=
  a.loc.offs.foldl (touchByte T p a.loc.blk a.tag) acc

/-- **One record over `seen`**: its accesses in order, then its triggers. The new `seen` and the
violations the record makes. -/
def recordSeen (T : AATable) (r : AARec) (sn : AASeen) : AASeen × List AAViol :=
  let (sn', vs) := r.accs.foldl (touchAcc T r.pos) (sn, [])
  (sn', vs ++ r.trigs.map fun tr => ⟨r.pos, .trig tr⟩)

/-- **The judgement's state**: the tags each byte has seen and the violations so far. The empty
state `{}` is a program's start. -/
structure AAState where
  seen : AASeen := fun _ _ => []
  viol : List AAViol := []

namespace AAState

/-- **The judgement's step**: fold the step's record, if it has one. -/
def step (T : AATable) (h : AAState) : Option AARec → AAState
  | none => h
  | some r => { seen := (recordSeen T r h.seen).1, viol := h.viol ++ (recordSeen T r h.seen).2 }

@[simp] theorem step_none (T : AATable) (h : AAState) : h.step T none = h := rfl

theorem step_some (T : AATable) (h : AAState) (r : AARec) :
    h.step T (some r) =
      { seen := (recordSeen T r h.seen).1, viol := h.viol ++ (recordSeen T r h.seen).2 } := rfl

/-- **The violations only grow.** -/
theorem viol_step (T : AATable) (h : AAState) (r : Option AARec) :
    ∃ vs, (h.step T r).viol = h.viol ++ vs := by
  cases r with
  | none => exact ⟨[], by simp⟩
  | some r => exact ⟨_, rfl⟩

/-- A state without violations came from one without. -/
theorem viol_nil_of_step {T : AATable} {h : AAState} {r : Option AARec}
    (hn : (h.step T r).viol = []) : h.viol = [] := by
  obtain ⟨vs, hv⟩ := viol_step T h r
  rw [hv] at hn
  exact (List.append_eq_nil_iff.mp hn).1

/-- The step's `seen` reads the state's `seen` only. -/
theorem seen_step_congr (T : AATable) {h h' : AAState} (hs : h.seen = h'.seen)
    (r : Option AARec) : (h.step T r).seen = (h'.step T r).seen := by
  cases r <;> simp [step, hs]

/-- **A step adds no violation** exactly when its record, read over `seen`, makes none. -/
theorem step_viol_eq_iff (T : AATable) (h : AAState) (r : Option AARec) :
    (h.step T r).viol = h.viol ↔ ∀ r', r = some r' → (recordSeen T r' h.seen).2 = [] := by
  cases r with
  | none => simp
  | some r => simp [step]

end AAState

/-! ## Records that make no violation -/

theorem touchByte_viol (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef)
    (acc : AASeen × List AAViol) (i : Nat) :
    ∃ vs, (touchByte T p b t acc i).2 = acc.2 ++ vs := ⟨_, rfl⟩

theorem foldl_touchByte_viol (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef) :
    ∀ (is : List Nat) (acc : AASeen × List AAViol),
      ∃ vs, (is.foldl (touchByte T p b t) acc).2 = acc.2 ++ vs
  | [], acc => ⟨[], by simp⟩
  | i :: is, acc => by
    obtain ⟨vs, h⟩ := foldl_touchByte_viol T p b t is (touchByte T p b t acc i)
    obtain ⟨vs₁, h₁⟩ := touchByte_viol T p b t acc i
    exact ⟨vs₁ ++ vs, by rw [List.foldl_cons, h, h₁, List.append_assoc]⟩

/-- An access whose bytes, in order, each see only tags that alias its own adds no violation. -/
theorem foldl_touchByte_clean (T : AATable) (p : StmtPos) (b : BlockId) (t : TagRef)
    (ht : T.rel t t = .alias) :
    ∀ (is : List Nat) (sn : AASeen) (vs : List AAViol),
      (∀ i ∈ is, ∀ u ∈ sn b i, T.rel u t = .alias) →
      (is.foldl (touchByte T p b t) (sn, vs)).2 = vs
  | [], _, _, _ => rfl
  | i :: is, sn, vs, h => by
    rw [List.foldl_cons]
    have hc : T.clash (sn b i) t = [] :=
      AATable.clash_eq_nil.mpr (h i (List.mem_cons_self ..))
    simp only [touchByte, hc, List.map_nil, List.append_nil]
    refine foldl_touchByte_clean T p b t ht is _ vs fun j hj u hu => ?_
    simp only [AASeen.set] at hu
    split at hu
    · rename_i hji
      obtain ⟨-, rfl⟩ := hji
      rcases mem_addTag.mp hu with rfl | hu
      · exact ht
      · exact h j (List.mem_cons_self ..) u hu
    · exact h j (List.mem_cons_of_mem _ hj) u hu

/-- **A one-access record adds no violation** when it fires no trigger, its tag aliases itself
(every tag does, an `unknown` node included: `AATable.rel_refl`), and every tag its bytes have seen
aliases it. The form a `load` or a `store` takes. -/
theorem recordSeen_single_clean {T : AATable} {p : StmtPos} {a : AAAcc} {sn : AASeen}
    (ht : T.rel a.tag a.tag = .alias)
    (h : ∀ i ∈ a.loc.offs, ∀ u ∈ sn a.loc.blk i, T.rel u a.tag = .alias) :
    (recordSeen T { pos := p, accs := [a], trigs := [] } sn).2 = [] := by
  simp only [recordSeen, List.foldl_cons, List.foldl_nil, touchAcc, List.map_nil,
    List.append_nil]
  exact foldl_touchByte_clean T p a.loc.blk a.tag ht _ sn [] h

/-- A record that fires a trigger makes a violation. -/
theorem recordSeen_trig_ne_nil {T : AATable} {r : AARec} {sn : AASeen} (h : r.trigs ≠ []) :
    (recordSeen T r sn).2 ≠ [] := by
  simp only [recordSeen, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
  exact fun hn => h hn.2

/-! ## Runs -/

section
variable [Who]

/-- **The pairs reachable from `(x₀, h₀)`** by completed machine steps at oracles `o`, each
folding the record of the step it takes (`AARec.of`). -/
inductive AAReach (cfg : SemCfg) (m : Module) (T : AATable) (o : Orc) (x₀ : MCfg)
    (h₀ : AAState) : MCfg → AAState → Prop where
  | start : AAReach cfg m T o x₀ h₀ x₀ h₀
  | step {x : MCfg} {h : AAState} {es : List Event} {x' : MCfg} :
      AAReach cfg m T o x₀ h₀ x h → SemM.machineStep (sem cfg m) o x = (es, .inl x') →
      AAReach cfg m T o x₀ h₀ x' (h.step T (AARec.of T m o x))

/-- **The judgement of one run**: at oracles `o`, every pair reachable from `(x₀, h₀)` has no
violation. What the interpreter decides of the run it computes (`AAOkFrom.of_halt`). -/
def AAOkFrom (cfg : SemCfg) (m : Module) (T : AATable) (o : Orc) (x₀ : MCfg) (h₀ : AAState) :
    Prop :=
  ∀ x h, AAReach cfg m T o x₀ h₀ x h → h.viol = []

/-- **The alias judgement** (module doc): at every oracle, every state reachable from the call
`c` at `s₀`, with history `sh₀`, has no violation. -/
def AAOkAt (cfg : SemCfg) (m : Module) (T : AATable) (c : CallTarget) (s₀ : St)
    (sh₀ : AAState) : Prop :=
  ∀ o, AAOkFrom cfg m T o (.call c [], s₀) sh₀

variable {cfg : SemCfg} {m : Module} {T : AATable} {o : Orc} {x₀ : MCfg} {h₀ : AAState}

/-- A step before a reachable pair. -/
theorem AAReach.cons {x₁ : MCfg} {es : List Event} (h₁ : SemM.machineStep (sem cfg m) o x₀ = (es, .inl x₁))
    {x : MCfg} {h : AAState} (hr : AAReach cfg m T o x₁ (h₀.step T (AARec.of T m o x₀)) x h) :
    AAReach cfg m T o x₀ h₀ x h := by
  induction hr with
  | start => exact .step .start h₁
  | step _ hs ih => exact .step ih hs

/-- **A reachable pair's configuration is reachable by the machine.** -/
theorem AAReach.star {x : MCfg} {h : AAState} (hr : AAReach cfg m T o x₀ h₀ x h) :
    ∃ t, (SemM.machineStep (sem cfg m) o).Star x₀ t x := by
  induction hr with
  | start => exact ⟨[], .refl _⟩
  | step _ hs ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, ht.trans (TStep.Star.single hs)⟩

/-- **Every configuration the machine reaches has a state**: the fold along the steps. -/
theorem AAReach.of_star {t : List Event} {x : MCfg}
    (hs : (SemM.machineStep (sem cfg m) o).Star x₀ t x) : ∃ h, AAReach cfg m T o x₀ h₀ x h := by
  induction hs generalizing h₀ with
  | refl => exact ⟨h₀, .start⟩
  | next s s' s'' es t hst _ ih =>
    obtain ⟨h, hr⟩ := ih (h₀ := h₀.step T (AARec.of T m o s))
    exact ⟨h, AAReach.cons hst hr⟩

/-- Along a run, the violations only grow. -/
theorem AAReach.viol_prefix {x : MCfg} {h : AAState} (hr : AAReach cfg m T o x₀ h₀ x h) :
    ∃ vs, h.viol = h₀.viol ++ vs := by
  induction hr with
  | start => exact ⟨[], by simp⟩
  | step _ _ ih =>
    obtain ⟨vs, hv⟩ := ih
    obtain ⟨vs', hv'⟩ := AAState.viol_step T _ (AARec.of T m o _)
    exact ⟨vs ++ vs', by rw [hv', hv, List.append_assoc]⟩

/-- **A table with no statement leaves the state unchanged** along every run. -/
theorem AAReach.eq_of_noTags (hT : T.noTags = true) {x : MCfg} {h : AAState}
    (hr : AAReach cfg m T o x₀ h₀ x h) : h = h₀ := by
  induction hr with
  | start => rfl
  | step _ _ ih => rw [AARec.of_noTags hT, AAState.step_none, ih]

variable {c : CallTarget} {s₀ : St} {sh₀ : AAState}

/-- **A table with no statement judges nothing**: from a history without violations, the
judgement holds of every call. -/
theorem aaOk_of_noTags (hT : T.noTags = true) (h₀ : sh₀.viol = []) :
    AAOkAt cfg m T c s₀ sh₀ := fun _ _ _ hr => by rw [AAReach.eq_of_noTags hT hr]; exact h₀

/-- **The invariant rule**: an invariant of the reachable pairs, holding at the start and kept by
every completed step, that implies no violation proves the judgement. -/
theorem AAOk.of_inv (I : Orc → MCfg → AAState → Prop)
    (h0 : ∀ o, I o (.call c [], s₀) sh₀)
    (hstep : ∀ o x h es x', I o x h → SemM.machineStep (sem cfg m) o x = (es, .inl x') →
      I o x' (h.step T (AARec.of T m o x)))
    (hok : ∀ o x h, I o x h → h.viol = []) : AAOkAt cfg m T c s₀ sh₀ := by
  intro o x h hr
  refine hok o x h ?_
  induction hr with
  | start => exact h0 o
  | step _ hs ih => exact hstep o _ _ _ _ ih hs

/-- **The invariant rule over `seen`**: an invariant of the reachable configurations and the
bytes' tags, under which every completed step's record makes no violation, proves the judgement
from a history without violations. The form an ownership logic would instantiate, a `tagged` ghost
standing for `seen`. -/
theorem AAOk.of_clean (I : Orc → MCfg → AASeen → Prop) (h₀ : sh₀.viol = [])
    (h0 : ∀ o, I o (.call c [], s₀) sh₀.seen)
    (hstep : ∀ o x sn es x', I o x sn → SemM.machineStep (sem cfg m) o x = (es, .inl x') →
      (∀ r, AARec.of T m o x = some r → (recordSeen T r sn).2 = []) ∧
      I o x' ((({ seen := sn } : AAState).step T (AARec.of T m o x)).seen)) :
    AAOkAt cfg m T c s₀ sh₀ := by
  refine AAOk.of_inv (fun o x h => I o x h.seen ∧ h.viol = []) (fun o => ⟨h0 o, h₀⟩)
    (fun o x h es x' ⟨hi, hv⟩ hs => ?_) (fun _ _ _ hi => hi.2)
  obtain ⟨hc, hi'⟩ := hstep o x h.seen es x' hi hs
  refine ⟨?_, ?_⟩
  · rw [AAState.seen_step_congr T (h := h) (h' := { seen := h.seen }) rfl]; exact hi'
  · rw [((AAState.step_viol_eq_iff T h _).mpr hc), hv]

/-! ### Finite runs -/

/-- **A run that halts**: from `x`, the completed steps are those from the configurations `xs`, in
order (the first is `x`), and the step after them ends the run. -/
inductive AAHalts (cfg : SemCfg) (m : Module) (o : Orc) : MCfg → List MCfg → Prop where
  | halt {x : MCfg} {es : List Event} {r : MEnd} :
      SemM.machineStep (sem cfg m) o x = (es, .inr r) → AAHalts cfg m o x []
  | next {x : MCfg} {es : List Event} {x' : MCfg} {xs : List MCfg} :
      SemM.machineStep (sem cfg m) o x = (es, .inl x') → AAHalts cfg m o x' xs →
      AAHalts cfg m o x (x :: xs)

/-- The judgement's state after the steps from the configurations `xs`, from `h`. -/
def AAState.fold (T : AATable) (m : Module) (o : Orc) (h : AAState) (xs : List MCfg) : AAState :=
  xs.foldl (fun h x => h.step T (AARec.of T m o x)) h

theorem AAState.fold_viol (T : AATable) (m : Module) (o : Orc) :
    ∀ (xs : List MCfg) (h : AAState), ∃ vs, (h.fold T m o xs).viol = h.viol ++ vs
  | [], h => ⟨[], by simp [fold]⟩
  | x :: xs, h => by
    obtain ⟨vs, hv⟩ := fold_viol T m o xs (h.step T (AARec.of T m o x))
    obtain ⟨vs', hv'⟩ := AAState.viol_step T h (AARec.of T m o x)
    exact ⟨vs' ++ vs, by
      simp only [fold, List.foldl_cons] at hv ⊢; rw [hv, hv', List.append_assoc]⟩

/-- Along a halting run, every reachable pair folds to the run's final state. -/
theorem AAReach.fold_eq {xs : List MCfg} (hp : AAHalts cfg m o x₀ xs) {x : MCfg} {h : AAState}
    (hr : AAReach cfg m T o x₀ h₀ x h) :
    ∃ ys, AAHalts cfg m o x ys ∧ h.fold T m o ys = h₀.fold T m o xs := by
  induction hr with
  | start => exact ⟨xs, hp, rfl⟩
  | step _ hs ih =>
    obtain ⟨ys, hys, hf⟩ := ih
    cases hys with
    | halt hst => rw [hs] at hst; cases hst
    | next hst hys' =>
      rw [hs] at hst
      cases hst
      exact ⟨_, hys', by simpa [AAState.fold] using hf⟩

/-- **The judgement of a halting run**: the run from `x₀` halts after the steps from `xs`, and the
fold of their records has no violation. -/
theorem AAOkFrom.of_fold {xs : List MCfg} (hp : AAHalts cfg m o x₀ xs)
    (hv : (h₀.fold T m o xs).viol = []) : AAOkFrom cfg m T o x₀ h₀ := by
  intro x h hr
  obtain ⟨ys, -, hf⟩ := hr.fold_eq hp
  obtain ⟨vs, hvs⟩ := AAState.fold_viol T m o ys h
  rw [hf, hv] at hvs
  exact (List.append_eq_nil_iff.mp hvs.symm).1

/-- A reachable pair is the fold of the configurations stepped from, and every halting run from
its configuration continues the run from `x₀`. -/
theorem AAReach.prefix {x : MCfg} {h : AAState} (hr : AAReach cfg m T o x₀ h₀ x h) :
    ∃ xs, (∀ ys, AAHalts cfg m o x ys → AAHalts cfg m o x₀ (xs ++ ys)) ∧ h = h₀.fold T m o xs := by
  induction hr with
  | start => exact ⟨[], fun ys hy => hy, rfl⟩
  | @step x h es x' _ hs ih =>
    obtain ⟨xs, hxs, rfl⟩ := ih
    refine ⟨xs ++ [x], fun ys hy => ?_, ?_⟩
    · simpa using hxs (x :: ys) (.next hs hy)
    · simp [AAState.fold, List.foldl_append]

/-- **The judgement of a run, from its end** (the interpreter's adequacy shape): a reachable pair
whose configuration ends the run, without violations, decides the run. -/
theorem AAOkFrom.of_halt {x : MCfg} {h : AAState} {es : List Event} {r : MEnd}
    (hr : AAReach cfg m T o x₀ h₀ x h) (hs : SemM.machineStep (sem cfg m) o x = (es, .inr r))
    (hv : h.viol = []) : AAOkFrom cfg m T o x₀ h₀ := by
  obtain ⟨xs, hxs, rfl⟩ := hr.prefix
  exact AAOkFrom.of_fold (by simpa using hxs [] (.halt hs)) hv

/-- **The judgement on halting runs**: when at every oracle the run of the call halts and its
final state has no violation, the judgement holds. -/
theorem AAOk.of_halts
    (hp : ∀ o, ∃ xs, AAHalts cfg m o (.call c [], s₀) xs ∧ (sh₀.fold T m o xs).viol = []) :
    AAOkAt cfg m T c s₀ sh₀ := fun o => by
  obtain ⟨xs, hxs, hv⟩ := hp o
  exact AAOkFrom.of_fold hxs hv

/-- **A violation refutes the judgement of the run**: a reachable pair whose state has one. -/
theorem not_aaOkFrom_of_reach {x : MCfg} {h : AAState} (hr : AAReach cfg m T o x₀ h₀ x h)
    (hv : h.viol ≠ []) : ¬ AAOkFrom cfg m T o x₀ h₀ := fun hok => hv (hok x h hr)

/-- **A violation refutes the judgement**: a reachable pair whose state has one. -/
theorem not_aaOk_of_reach {o : Orc} {x : MCfg} {h : AAState}
    (hr : AAReach cfg m T o (.call c [], s₀) sh₀ x h) (hv : h.viol ≠ []) :
    ¬ AAOkAt cfg m T c s₀ sh₀ := fun hok => hv (hok o x h hr)

end

end LLVM2Lean.IR
