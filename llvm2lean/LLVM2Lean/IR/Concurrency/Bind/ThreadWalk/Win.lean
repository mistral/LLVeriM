import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlState
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink
import FVM.Libraries.Concurrency.Pool.Births

/-!
# Which function each thread is inside

The module conditions (`OneThreadFns`, `RootApart`, decided by `decide`), with the root's creating
function (`Module.creatorOf`): `f₀` itself, or the one function `f₀` reaches once
(`Module.OnceVia`), as `main` from the start link's start function. Then `winAuto`'s reading
lemmas, its births (`winBirths`), its invariant (`WinInv`) and start (`winAuto_init`), and the graph
fact (`fnsOneThread_of_win`). The invariant `WinInv`, the start and the two `Follows`
(`winAuto_followsB`, `winAuto_follows_apart`) are `ThreadWalk/WinFollows.lean`'s. A child's start is
tied to its parent's reading by FVM's births (`ThreadAuto.Births`, `ThreadAuto.Births.Follows`,
`RunJ.births`, `Pool/Births.lean`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! ## The module conditions (decided by `decide`) -/

namespace LLVM2Lean.IR

/-- **`f`'s closure is closed under direct calls**: what `Module.fnClosure` computed is the whole
closure. -/
def Module.closureClosed (m : Module) (f : FnId) : Bool :=
  (m.fnClosure f).all fun g => (m.directCallees g).all fun h => (m.fnClosure f).contains h

/-- **The closures of `a` and `b` share no function.** -/
def Module.closuresApart (m : Module) (a b : FnId) : Bool :=
  (m.fnClosure a).all fun g => !(m.fnClosure b).contains g

/-- **Only `f₀` creates threads.** -/
def Module.createsOnlyIn (m : Module) (f₀ : FnId) : Bool :=
  (List.range m.funcs.size).all fun g => g == f₀ || (m.fnCalls g).all fun c => !m.isCreate c

/-- **No function calls `f₀`.** -/
def Module.notCalled (m : Module) (f₀ : FnId) : Bool :=
  (List.range m.funcs.size).all fun g => !(m.directCallees g).contains f₀

/-- `n` rounds of reachability among `fn`'s blocks (`Func.succs`), from the labels `s`. -/
def Func.reachN (fn : Func) : Nat → List Label → List Label
  | 0, s => s
  | n + 1, s => fn.reachN n (s ++ (s.flatMap fn.succs).filter fun l => !s.contains l)

/-- **Block `l` of `fn` is on a CFG cycle**: reachable from its own successors. -/
def Func.onCycle (fn : Func) (l : Label) : Bool := (fn.reachN fn.blocks.size (fn.succs l)).contains l

/-- **Every create site of `f₀` is on no CFG cycle** of `f₀`'s body. -/
def Module.createsAcyclic (m : Module) (f₀ : FnId) : Bool :=
  match m.funcs[f₀]? with
  | some fn => (List.range fn.blocks.size).all fun l =>
      (fn.blocks[l]?.map fun b => b.calls.all fun c => !m.isCreate c).getD true || !fn.onCycle l
  | none => true

/-- The defined function that point `i` of block `b` calls directly: its `i`-th instruction, or
its terminator (an `invoke`) at `i = b.insts.length`; `none` otherwise. -/
def Block.calleeAt (b : Block) (i : Nat) : Option FnId :=
  match b.insts[i]? with
  | some (.call c) => c.defined?
  | some _ => none
  | none => if i = b.insts.length then
      match b.term with
      | .invoke c .. => c.defined?
      | _ => none
    else none

/-- **The points of `fn`'s body that call `g` directly**, as (block, index) pairs
(`Block.calleeAt`). -/
def Func.callPoints (fn : Func) (g : FnId) : List (Label × Nat) :=
  (List.range fn.blocks.size).flatMap fun l => match fn.blocks[l]? with
    | some b => ((List.range (b.insts.length + 1)).filter fun i => b.calleeAt i == some g).map
        fun i => (l, i)
    | none => []

/-- **The root's creating function**: the first definition that calls `pthread_create`, or `f₀`
when none does. In a module the start link has not seen, the module conditions make it `f₀`; in a
linked one, `main`, which the start function calls once (`Module.OnceVia`). -/
def Module.creatorOf (m : Module) (f₀ : FnId) : FnId :=
  ((List.range m.funcs.size).find? fun g => (m.fnCalls g).any m.isCreate).getD f₀

/-- **`f₀` reaches `fc` once**: `fc` is `f₀`; or `f₀` calls `fc` at one point of its body
(`Func.callPoints`), on no CFG cycle of `f₀`, and no other function calls `fc`, `fc` included.
The start link's start function meets it with `main` (`Start.startFunc`: one block, which jumps
nowhere). -/
def Module.OnceVia (m : Module) (f₀ fc : FnId) : Bool :=
  f₀ == fc ||
    ((m.funcs[f₀]?.map fun fn => (fn.callPoints fc).length == 1 &&
        (fn.callPoints fc).all fun p => !fn.onCycle p.1).getD false &&
      (List.range m.funcs.size).all fun g => g == f₀ || !(m.directCallees g).contains fc)

/-- **The closures of `f₀` and of the start routines are pairwise apart**, distinct start routines
counted once. -/
def Module.rootsApart (m : Module) (f₀ : FnId) : Bool :=
  (f₀ :: m.startRoutines).all fun a => (f₀ :: m.startRoutines).all fun b =>
    a == b || m.closuresApart a b

/-- **`Module.OneThreadFns`**: every call names an intrinsic, a defined function directly, or
a thread-library or built-in declaration that calls no module function; every `pthread_create`
takes a constant start routine; the closures of `f₀` and of the start routines are closed and
pairwise disjoint, `f₀` not a start routine; each start routine has one create site
(`startRoutines` has no duplicate), on no CFG cycle, in the root's creating function
`m.creatorOf f₀`, which is in `f₀`'s closure and which `f₀` reaches once (`Module.OnceVia`); no
function calls `f₀`. `f₀` is either the creating function itself, or the start link's start
function, whose one call is of `main`. -/
def Module.OneThreadFns (m : Module) (f₀ : FnId) : Bool :=
  m.callsOk && !m.startRoutines.contains f₀ && (f₀ :: m.startRoutines).all m.closureClosed &&
    m.rootsApart f₀ && decide m.startRoutines.Nodup && m.createsOnlyIn (m.creatorOf f₀) &&
    m.createsAcyclic (m.creatorOf f₀) && m.notCalled f₀ &&
    (m.fnClosure f₀).contains (m.creatorOf f₀) && m.OnceVia f₀ (m.creatorOf f₀)

/-- **The root's functions are apart** (the armed-children route, Spinlock): as `OneThreadFns`
without the one-site conditions: the closure of `f₀` is disjoint from every start routine's (two
start routines' may meet), creates only in the root's creating function, which is in `f₀`'s
closure, direct calls only. -/
def Module.RootApart (m : Module) (f₀ : FnId) : Bool :=
  m.callsOk && !m.startRoutines.contains f₀ && (f₀ :: m.startRoutines).all m.closureClosed &&
    m.startRoutines.all (m.closuresApart f₀) && m.createsOnlyIn (m.creatorOf f₀) &&
    m.notCalled f₀ && (m.fnClosure f₀).contains (m.creatorOf f₀)

/-- The parts of `OneThreadFns`. -/
theorem Module.OneThreadFns.parts {m : Module} {f₀ : FnId} (h : m.OneThreadFns f₀ = true) :
    m.callsOk = true ∧ f₀ ∉ m.startRoutines ∧
      (∀ a ∈ f₀ :: m.startRoutines, m.closureClosed a = true) ∧ m.rootsApart f₀ = true ∧
      m.startRoutines.Nodup ∧ m.createsOnlyIn (m.creatorOf f₀) = true ∧
      m.createsAcyclic (m.creatorOf f₀) = true ∧ m.notCalled f₀ = true ∧
      m.creatorOf f₀ ∈ m.fnClosure f₀ ∧ m.OnceVia f₀ (m.creatorOf f₀) = true := by
  simp only [Module.OneThreadFns, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, fun hm => by simp [hm] at h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The parts of `RootApart`. -/
theorem Module.RootApart.parts {m : Module} {f₀ : FnId} (h : m.RootApart f₀ = true) :
    m.callsOk = true ∧ f₀ ∉ m.startRoutines ∧
      (∀ a ∈ f₀ :: m.startRoutines, m.closureClosed a = true) ∧
      (∀ s ∈ m.startRoutines, m.closuresApart f₀ s = true) ∧
      m.createsOnlyIn (m.creatorOf f₀) = true ∧ m.notCalled f₀ = true ∧
      m.creatorOf f₀ ∈ m.fnClosure f₀ := by
  simp only [Module.RootApart, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, fun hm => by simp [hm] at h2, h3, h4, h5, h6, h7⟩

theorem Module.OneThreadFns.not_start {m : Module} {f₀ : FnId} (h : m.OneThreadFns f₀ = true) :
    f₀ ∉ m.startRoutines :=
  (Module.OneThreadFns.parts h).2.1

theorem Module.OneThreadFns.apart {m : Module} {f₀ : FnId} (h : m.OneThreadFns f₀ = true)
    {a b g : FnId} (ha : a ∈ f₀ :: m.startRoutines) (hb : b ∈ f₀ :: m.startRoutines)
    (hga : g ∈ m.fnClosure a) (hgb : g ∈ m.fnClosure b) : a = b := by
  have hr := (Module.OneThreadFns.parts h).2.2.2.1
  simp only [Module.rootsApart, Module.closuresApart, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hr
  rcases hr a ha b hb with h' | h'
  · exact h'
  · have := h' g hga
    simp [hgb] at this

theorem Module.RootApart.not_start {m : Module} {f₀ : FnId} (h : m.RootApart f₀ = true) :
    f₀ ∉ m.startRoutines :=
  (Module.RootApart.parts h).2.1

/-- **Under `RootApart`, the root's closure meets no start routine's** (a function is in its own
closure, so `g = f₀` and `g = s` are cases of the closures'). -/
theorem Module.RootApart.apart {m : Module} {f₀ : FnId} (h : m.RootApart f₀ = true) {s g : FnId}
    (hs : s ∈ m.startRoutines) (h₀ : g = f₀ ∨ g ∈ m.fnClosure f₀) (h₁ : g = s ∨ g ∈ m.fnClosure s) :
    False := by
  have hg₀ : g ∈ m.fnClosure f₀ := h₀.elim (fun e => e ▸ Module.mem_fnClosure_self m f₀) id
  have hgs : g ∈ m.fnClosure s := h₁.elim (fun e => e ▸ Module.mem_fnClosure_self m s) id
  have := (Module.RootApart.parts h).2.2.2.1 s hs
  simp only [Module.closuresApart, List.all_eq_true, Bool.not_eq_true'] at this
  have := this g hg₀
  simp [hgs] at this

/-- **Each closure the conditions read is closed under direct calls.** -/
theorem Module.RootApart.closed {m : Module} {f₀ : FnId} (h : m.RootApart f₀ = true) {a : FnId}
    (ha : a ∈ f₀ :: m.startRoutines) : m.closureClosed a = true :=
  (Module.RootApart.parts h).2.2.1 a ha

theorem Module.OneThreadFns.closed {m : Module} {f₀ : FnId} (h : m.OneThreadFns f₀ = true) {a : FnId}
    (ha : a ∈ f₀ :: m.startRoutines) : m.closureClosed a = true :=
  (Module.OneThreadFns.parts h).2.2.1 a ha

end LLVM2Lean.IR


namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-! ## What `winAuto` keeps along a reading -/

section Reads
variable {m : Module} {f₀ : FnId} {once : Bool}

/-- **The reading's shape**: the root, once entered, is the start; children are given only once the
root is `f₀`'s (`given ≠ [] → root = some f₀`). -/
def WinQ.Shape (f₀ : FnId) (q : WinQ) : Prop :=
  (q.root = none ∨ q.root = q.start) ∧ (q.given ≠ [] → q.root = some f₀)

theorem winAuto_step_start {q q' : WinQ} {l : BLab O} (h : (winAuto (O := O) m f₀ once).step q l q') :
    q'.start = q.start := by
  simp only [winAuto] at h
  split at h
  · split at h
    · split at h
      · rw [h.2]
      · rw [h.2]
    · rw [h]
  · obtain ⟨-, s, -, -, rfl⟩ := h; rfl
  · rw [h]

theorem winAuto_step_given {q q' : WinQ} {l : BLab O} (h : (winAuto (O := O) m f₀ once).step q l q') :
    q'.given = q.given ∨ ∃ u s, s ∈ m.startRoutines ∧ (once = true → s ∉ q.given.map Prod.snd) ∧
      q.root = some f₀ ∧ q'.given = (u, s) :: q.given ∧ q'.root = q.root := by
  simp only [winAuto] at h
  split at h
  · split at h
    · split at h
      · exact .inl (by rw [h.2])
      · exact .inl (by rw [h.2])
    · exact .inl (by rw [h])
  · rename_i u _
    obtain ⟨hr, s, hs, ho, rfl⟩ := h
    exact .inr ⟨u, s, hs, ho, hr, rfl, rfl⟩
  · exact .inl (by rw [h])

theorem winAuto_step_shape {q q' : WinQ} {l : BLab O} (h : (winAuto (O := O) m f₀ once).step q l q')
    (hq : q.Shape f₀) : q'.Shape f₀ := by
  obtain ⟨hr, hg⟩ := hq
  simp only [winAuto] at h
  split at h
  · split at h
    · split at h
      · rename_i hrn
        obtain ⟨hs, rfl⟩ := h
        refine ⟨.inr hs.symm, fun hne => absurd (hg hne) (by simp [hrn])⟩
      · rw [h.2]; exact ⟨hr, hg⟩
    · rw [h]; exact ⟨hr, hg⟩
  · obtain ⟨hf, s, -, -, rfl⟩ := h
    exact ⟨hr, fun _ => hf⟩
  · rw [h]; exact ⟨hr, hg⟩

theorem winAuto_step_nodup {q q' : WinQ} {l : BLab O}
    (h : (winAuto (O := O) m f₀ true).step q l q') (hq : (q.given.map Prod.snd).Nodup) :
    (q'.given.map Prod.snd).Nodup := by
  rcases winAuto_step_given h with hg | ⟨u, s, -, ho, -, hg, -⟩
  · rw [hg]; exact hq
  · rw [hg]; exact List.nodup_cons.mpr ⟨ho rfl, hq⟩

/-- **A window entry a thread's reading accepts is of a function in its start's closure.** -/
theorem winAuto_reads_entry {q q' : WinQ} {w : List (BLab O)}
    (h : (winAuto (O := O) m f₀ once).Reads q w q') (hq : q.Shape f₀) :
    ∀ md, (Lab.fence md : BLab O) ∈ w → ∀ n f, fnWinEntryOfLoc md.md md.acc = some (n, f) →
      ∃ s, q.start = some s ∧ f ∈ m.fnClosure s := by
  induction h with
  | nil => intro md hm; cases hm
  | cons hs _ ih =>
    rename_i q₀ q₁ q₂ a w'
    intro md hm n f hf
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [winAuto] at hs
      rw [hf] at hs
      simp only at hs
      split at hs
      · exact ⟨f, hs.1, Module.mem_fnClosure_self m f⟩
      · rename_i r hr
        rcases hq.1 with h' | h'
        · rw [h'] at hr; cases hr
        · rw [hr] at h'
          exact ⟨r, h'.symm, hs.1⟩
    · obtain ⟨s, hs', hf'⟩ := ih (winAuto_step_shape hs hq) md hm n f hf
      exact ⟨s, by rw [← winAuto_step_start hs]; exact hs', hf'⟩

theorem winAuto_reads_start {q q' : WinQ} {w : List (BLab O)}
    (h : (winAuto (O := O) m f₀ once).Reads q w q') : q'.start = q.start := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (winAuto_step_start hs)

theorem winAuto_reads_shape {q q' : WinQ} {w : List (BLab O)}
    (h : (winAuto (O := O) m f₀ once).Reads q w q') (hq : q.Shape f₀) : q'.Shape f₀ := by
  induction h with
  | nil => exact hq
  | cons hs _ ih => exact ih (winAuto_step_shape hs hq)

theorem winAuto_reads_nodup {q q' : WinQ} {w : List (BLab O)}
    (h : (winAuto (O := O) m f₀ true).Reads q w q') (hq : (q.given.map Prod.snd).Nodup) :
    (q'.given.map Prod.snd).Nodup := by
  induction h with
  | nil => exact hq
  | cons hs _ ih => exact ih (winAuto_step_nodup hs hq)

/-! ### `winAuto` reads views

`winAuto` reads a label only through its view (`LView.of`): a window entry, a spawn, or nothing.
So the per-move views (`MoveViews`, value-free) give its steps, and a `misc` view is a step that
stays. -/

/-- **`winAuto` over views.** -/
def winStepV (m : Module) (f₀ : FnId) (once : Bool) (q : WinQ) (v : LView) (q' : WinQ) : Prop :=
  match v with
  | .winIn _ f => match q.root with
    | none => q.start = some f ∧ q' = { q with root := some f }
    | some r => f ∈ m.fnClosure r ∧ q' = q
  | .spawn u => q.root = some f₀ ∧
      ∃ s ∈ m.startRoutines, (once = true → s ∉ q.given.map Prod.snd) ∧
        q' = { q with given := (u, s) :: q.given }
  | _ => q' = q

def winAutoV (m : Module) (f₀ : FnId) (once : Bool) : ThreadAuto LView WinQ where
  init := (winAuto (O := Unit) m f₀ once).init
  step := winStepV m f₀ once

theorem winAuto_step_iff {q q' : WinQ} {l : BLab O} :
    (winAuto (O := O) m f₀ once).step q l q' ↔ winStepV m f₀ once q (LView.of l) q' := by
  cases l with
  | fence md =>
    cases hf : fnWinEntryOfLoc md.md md.acc with
    | some x =>
      obtain ⟨w, f⟩ := x
      simp only [winAuto, LView.of, hf, winStepV]
      obtain ⟨st, rt, gv⟩ := q
      cases rt <;> exact Iff.rfl
    | none =>
      cases hx : fnWinExitOfLoc md.md md.acc with
      | some w => simp only [winAuto, LView.of, hf, hx, winStepV, iff_self]
      | none => simp only [winAuto, LView.of, hf, hx]; split <;> simp only [winStepV, iff_self]
  | rd md c v => simp only [winAuto, LView.of]; split <;> simp only [winStepV, iff_self]
  | wr md c v => simp only [winAuto, LView.of]; split <;> simp only [winStepV, iff_self]
  | upd md c v v' => simp only [winAuto, LView.of]; split <;> simp only [winStepV, iff_self]
  | spawn u k => simp only [winAuto, LView.of, winStepV, iff_self]
  | join u => simp only [winAuto, LView.of, winStepV, iff_self]
  | _ => simp only [winAuto, LView.of, winStepV, iff_self]

/-- **`winAuto` reads labels as `winAutoV` reads their views.** -/
theorem winAuto_reads_iff {q q' : WinQ} {w : List (BLab O)} :
    (winAuto (O := O) m f₀ once).Reads q w q' ↔ (winAutoV m f₀ once).Reads q (w.map LView.of) q' := by
  induction w generalizing q with
  | nil => exact ⟨fun h => by cases h; exact .nil _, fun h => by cases h; exact .nil _⟩
  | cons a w ih =>
    constructor
    · intro h; cases h with
      | cons hs hr => exact .cons (winAuto_step_iff.mp hs) (ih.mp hr)
    · intro h; cases h with
      | cons hs hr => exact .cons (winAuto_step_iff.mpr hs) (ih.mpr hr)

/-- **A `misc` view is a step that stays**, so `winAutoV` reads a signature (the views, `misc`
dropped, as `movSig` drops them) as it reads the views. -/
theorem winAutoV_reads_filter {q q' : WinQ} {vs : List LView} :
    (winAutoV m f₀ once).Reads q (vs.filter fun v => !v.isMisc) q' ↔
      (winAutoV m f₀ once).Reads q vs q' := by
  induction vs generalizing q with
  | nil => exact Iff.rfl
  | cons v vs ih =>
    cases v with
    | misc =>
      simp only [List.filter_cons, LView.isMisc, Bool.not_true]
      constructor
      · intro h; exact .cons (by simp only [winAutoV, winStepV]) (ih.mp h)
      · intro h; cases h with
        | cons hs hr =>
          simp only [winAutoV, winStepV] at hs
          subst hs; exact ih.mpr hr
    | _ =>
      simp only [List.filter_cons, LView.isMisc, Bool.not_false, ite_true]
      constructor
      · intro h; cases h with
        | cons hs hr => exact .cons hs (ih.mp hr)
      · intro h; cases h with
        | cons hs hr => exact .cons hs (ih.mpr hr)

variable (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O) (obs : Event → Option O) in
/-- **A move's events, as the lifted `winAuto` reads them, are its signature** (`movSig`, the
per-move views' contract modulo `misc`). -/
theorem liftA_winAuto_reads_movSig {q q' : WinQ} {l : List (Ev Event BAcc)} :
    ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
        q (l.map Prod.snd) q' ↔
      (winAutoV m f₀ once).Reads q (movSig sm race obs l) q' := by
  rw [ThreadAuto.reads_comap, winAuto_reads_iff, movSig, winAutoV_reads_filter]
  rfl

/-- **A prefix of a signature `winAutoV` reads is read** (a faulting move's, `MoveSigP`). -/
theorem winAutoV_reads_prefix {q q' : WinQ} {vs ws : List LView}
    (h : (winAutoV m f₀ once).Reads q ws q') (hp : vs <+: ws) :
    ∃ q'', (winAutoV m f₀ once).Reads q vs q'' := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨q₁, h₁, -⟩ := h.of_append
  exact ⟨q₁, h₁⟩

end Reads

/-- Entries of a list whose images have no duplicate are told apart by their images. -/
theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hd, x, y, hx, hy, hf => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, by assumption, hf.symm⟩ : f x ∈ l.map f) hd.1
    · exact absurd (List.mem_map.mpr ⟨x, by assumption, hf⟩ : f y ∈ l.map f) hd.1
    · exact nodup_map_inj hd.2 hx hy hf

/-- **The births of `winAuto`**: a parent gives child `t` the start routine it recorded at `t`'s
first spawn (the oldest entry of `given`, which later spawns leave first); a thread's tag is its
start. -/
def winBirths (m : Module) (f₀ : FnId) :
    ((winAuto (O := O) m f₀ true).comap (llvmBinding sm race obs).plab).Births FnId where
  give q t := (q.given.reverse.find? (·.1 = (llvmBinding sm race obs).thr t)).map Prod.snd
  tag q := q.start
  keep := by
    intro q q' a h t c hc
    simp only [ThreadAuto.comap] at h
    split at h
    · rcases winAuto_step_given h with hg | ⟨u, s, -, -, -, hg, -⟩
      · rw [hg]; exact hc
      · rw [hg, List.reverse_cons, List.find?_append]
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
        rw [hx]; rfl
    · rw [h]; exact hc

/-! ## The invariant -/

section Inv
variable {H : Type} [LShared H]

/-- The defined functions of a stack of frames (an environment frame names none). -/
def framesFns (st : List CallFrame) : List FnId :=
  st.filterMap fun | .fn f => some f.fn | .env _ => none

/-- The defined function a call target enters, if any. -/
def codeFn? : Code → Option FnId
  | .fn f => some f
  | .block f _ => some f
  | .decl _ => none

/-- **The functions a control is inside**: its pending call's target, its running and suspended
frames; `none` at the set-up (`TCtlG.init`). -/
def ctlFns : TCtlG H → Option (List FnId)
  | .init _ => none
  | .mach (.call ct st) => some ((codeFn? ct.code).toList ++ framesFns st)
  | .mach (.exec fr st) => some (framesFns (fr :: st))
  | .mach (.ret _ st) => some (framesFns st)
  | .answer _ _ st => some (framesFns st)
  | .sync _ _ st => some (framesFns st)
  | .wait _ k => ctlFns k

/-- **A control's bottom frame**: the frame of the thread's start (or of `f₀` at the root), which no
call re-enters (`Module.notCalled`); `none` before it is set up. -/
def ctlBottom : TCtlG H → Option CallFrame
  | .init _ => none
  | .mach (.call _ st) => st.getLast?
  | .mach (.exec fr st) => (fr :: st).getLast?
  | .mach (.ret _ st) => st.getLast?
  | .answer _ _ st => st.getLast?
  | .sync _ _ st => st.getLast?
  | .wait _ k => ctlBottom k

end Inv

/-- The start routine block `b`'s `i`-th instruction (`b.insts.length`: its terminator) gives the
thread it creates, if it is a `pthread_create` with a constant one. -/
def siteAt (m : Module) (b : Block) (i : Nat) : Option FnId :=
  if h : i < b.insts.length then
    match b.insts[i] with
    | .call c => m.createdFn? c
    | _ => none
  else match b.term with
    | .invoke c .. => m.createdFn? c
    | _ => none

/-- **A create site of `s` in `f₀` is ahead of point (`blk`, `pc`)**: later in the same block,
or in a block reachable from its successors. -/
def siteAhead (m : Module) (f₀ s : FnId) (blk : Label) (pc : Nat) : Bool :=
  match m.funcs[f₀]? with
  | none => false
  | some fn =>
    (List.range fn.blocks.size).any fun l => match fn.blocks[l]? with
      | none => false
      | some b => (List.range (b.insts.length + 1)).any fun i =>
          siteAt m b i == some s &&
            ((l == blk && decide (pc < i)) || (fn.reachN fn.blocks.size (fn.succs blk)).contains l)

/-! ## On the graph -/

/-- **Each function's windows are on one thread** (`FnsOneThread`). -/
def FnsOneThread (G : Graph ByteMode ByteLoc Byte O) : Prop :=
  ∀ n ∈ G.events, ∀ n' ∈ G.events, ∀ w w' f,
    fnWinEntryOf G n = some (w, f) → fnWinEntryOf G n' = some (w', f) → n.tid = n'.tid

/-- **Accepted threads with births give `FnsOneThread`**: a function is in at most one start's
closure (`OneThreadFns`), a start routine is given at most once (the root's `given`), and a child's
start is what its parent gave it (FVM's `RunJ.births`). -/
theorem fnsOneThread_of_win {m : Module} {f₀ : FnId} (h : m.OneThreadFns f₀ = true)
    (L : List (Ev Event BAcc)) (W : Tid → WinQ × WinQ)
    (hacc : ∀ t, labsOf sm race obs L t = [] ∨
      ((winAuto (O := O) m f₀ true).init t (W t).1 ∧
        (winAuto m f₀ true).Reads (W t).1 (labsOf sm race obs L t) (W t).2))
    (hborn : ∀ t, t ≠ Tid.root → labsOf sm race obs L t ≠ [] → ∃ i c,
      (winBirths sm race obs m f₀).give (W i).2 t = some c ∧ (W t).1.start = some c ∧
        (winAuto (O := O) m f₀ true).init i (W i).1 ∧
        (winAuto m f₀ true).Reads (W i).1 (labsOf sm race obs L i) (W i).2) :
    FnsOneThread ((llvmBinding sm race obs).graph L) := by
  -- each window entry of a thread is in the closure of its start
  have hent : ∀ n ∈ ((llvmBinding sm race obs).graph L).events, ∀ w f,
      fnWinEntryOf ((llvmBinding sm race obs).graph L) n = some (w, f) →
      ∃ t s, n.tid = (llvmBinding sm race obs).thr t ∧ labsOf sm race obs L t ≠ [] ∧
        (W t).1.start = some s ∧ f ∈ m.fnClosure s ∧
        (winAuto (O := O) m f₀ true).init t (W t).1 ∧
        (winAuto m f₀ true).Reads (W t).1 (labsOf sm race obs L t) (W t).2 := by
    intro n hn w f he
    obtain ⟨t, ht, hl⟩ := graph_lab_of_mem sm race obs L hn
    simp only [fnWinEntryOf, fenceAt] at he
    split at he
    · rename_i md hmd
      simp only [Option.bind_some] at he
      rw [hl] at hmd
      have hmem : (Lab.fence md : BLab O) ∈ labsOf sm race obs L t := List.mem_of_getElem? hmd
      have hne : labsOf sm race obs L t ≠ [] := List.ne_nil_of_mem hmem
      rcases hacc t with h0 | ⟨hi, hr⟩
      · exact absurd h0 hne
      · obtain ⟨s, hs, hf⟩ := winAuto_reads_entry hr ⟨.inl hi.1, fun hg => absurd hi.2.1 hg⟩ md hmem w f he
        exact ⟨t, s, ht, hne, hs, hf, hi, hr⟩
    · cases he
  -- a thread's start is `f₀` at the root, a start routine elsewhere
  have hroots : ∀ t s, (winAuto (O := O) m f₀ true).init t (W t).1 → (W t).1.start = some s →
      s ∈ f₀ :: m.startRoutines ∧ (t = Tid.root ↔ s = f₀) := by
    intro t s hi hs
    by_cases ht : t = Tid.root
    · have := hi.2.2.1 ht; rw [hs] at this; cases this
      exact ⟨List.mem_cons_self, by simp [ht]⟩
    · obtain ⟨s', hs', he'⟩ := hi.2.2.2 ht
      rw [hs] at he'; cases he'
      refine ⟨List.mem_cons_of_mem _ hs', ⟨fun h' => absurd h' ht, fun h' => ?_⟩⟩
      subst h'; exact absurd hs' (Module.OneThreadFns.not_start h)
  -- a thread that gives a child its start is the root, which gives each start routine once
  have hgive : ∀ i t c, (winAuto (O := O) m f₀ true).init i (W i).1 →
      (winAuto m f₀ true).Reads (W i).1 (labsOf sm race obs L i) (W i).2 →
      (winBirths sm race obs m f₀).give (W i).2 t = some c →
      i = Tid.root ∧ ∃ x ∈ (W i).2.given, x.1 = (llvmBinding sm race obs).thr t ∧ x.2 = c := by
    intro i t c hi hr hc
    simp only [winBirths] at hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hxm : x ∈ (W i).2.given := List.mem_reverse.mp (List.mem_of_find?_eq_some hx)
    have hx1 : x.1 = (llvmBinding sm race obs).thr t := by simpa using List.find?_some hx
    have hsh := winAuto_reads_shape hr ⟨.inl hi.1, fun hg => absurd hi.2.1 hg⟩
    have hroot := hsh.2 (List.ne_nil_of_mem hxm)
    have hst : (W i).1.start = some f₀ := by
      rw [← winAuto_reads_start hr]
      rcases hsh.1 with h' | h'
      · rw [h'] at hroot; cases hroot
      · rw [← h', hroot]
    exact ⟨(hroots i f₀ hi hst).2.mpr rfl, x, hxm, hx1, rfl⟩
  intro n hn n' hn' w w' f he he'
  obtain ⟨t, s, ht, hne, hs, hf, hi, hr⟩ := hent n hn w f he
  obtain ⟨t', s', ht', hne', hs', hf', hi', hr'⟩ := hent n' hn' w' f he'
  obtain ⟨hsm, hsr⟩ := hroots t s hi hs
  obtain ⟨hsm', hsr'⟩ := hroots t' s' hi' hs'
  have hss : s = s' := Module.OneThreadFns.apart h hsm hsm' hf hf'
  subst hss
  rw [ht, ht']
  congr 1
  by_cases hrt : t = Tid.root
  · by_cases hrt' : t' = Tid.root
    · rw [hrt, hrt']
    · exact absurd (hsr'.mpr (hsr.mp hrt)) hrt'
  · by_cases hrt' : t' = Tid.root
    · exact absurd (hsr.mpr (hsr'.mp hrt')) hrt
    · obtain ⟨i, c, hc, hsc, hii, hri⟩ := hborn t hrt hne
      obtain ⟨i', c', hc', hsc', hii', hri'⟩ := hborn t' hrt' hne'
      rw [hs] at hsc; cases hsc
      rw [hs'] at hsc'; cases hsc'
      obtain ⟨rfl, x, hx, hx1, hx2⟩ := hgive i t _ hii hri hc
      obtain ⟨rfl, x', hx', hx1', hx2'⟩ := hgive i' t' _ hii' hri' hc'
      have hnd := winAuto_reads_nodup hri (by rw [hii.2.1]; exact List.nodup_nil)
      have hxx : x = x' := nodup_map_inj hnd hx hx' (hx2.trans hx2'.symm)
      subst hxx
      exact thr_inj sm race obs (hx1.symm.trans hx1')


end LLVM2Lean.IR.ThreadWalk
