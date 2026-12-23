import Equiv.Ops.AccessFreeF4
import Equiv.Ops.HeapCallClose

/-!
# Plain activations along F4's steps: the kit

`Equiv.Ops.HeapSite.PlainActs acts` (no parameter shadows, no external limits, kinds-free) is the
activation fact the `.env` arms of the start-link simulation take (`ActsReachU_stmt`). It is carried
here as a `Bool` state predicate next to `accessFree`, so the Core's `FixesFrom` walks it:

* `plainB a`: `a.params = []`, `a.ext = none`, `a.kindsFree`;
* `PF s := s.accessFree && s.acts.all plainB`; `plainActs_of_PF`, `accessFree_of_PF`;
* `KeepsPF x := FixesFrom PF true x`, with the combinators of `KeepsFree` (`KeepsPF.of_afProj`:
  every `Fixes afProj` step keeps `PF`, since `PF` reads only `tagged`, the activations and the
  `errno` object), `keepsPF_modify`, `keepsPF_checkEffect`, and the `pf_steps` macro;
* the writers of the activations met on F4's function steps: `keepsPF_pushAct` (an inert
  attribute record, `mem = {}`: `FnAttrs.act` has no shadows and no limits), `keepsPF_bindRoots`
  (`{}` parameters: no root, the state unchanged), `keepsPF_popFrame` (a tail);
* `FixesFrom.and`: two `Bool` invariants kept from `true` keep their conjunction (for the
  `PF && lastNF` instance).

The library leaves (`withLimits`, `exitLimits`, `setCbLate`, `vaNoteCall`, the exit of parameters,
`beginExit`, `errno`, `Libc.exec` at F4) are in `PlainActsF4Leaves`; the walk along `ReachL`,
generic in the state predicate, is `Equiv.Whole.PlainActsWalk`.
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM

/-! ## The predicate -/

/-- A plain activation: no parameter shadows, no external limits, full rights on the location
kinds no block holds (`Act.kindsFree`). -/
def plainB (a : Act) : Bool := a.params.isEmpty && a.ext.isNone && a.kindsFree

theorem plainB_iff (a : Act) :
    plainB a = true ↔ a.params = [] ∧ a.ext = none ∧ a.kindsFree = true := by
  simp [plainB, List.isEmpty_iff, Option.isNone_iff_eq_none, and_assoc]

/-- **The fast path with plain activations.** -/
def PF (s : St) : Bool := s.accessFree && s.acts.all plainB

theorem PF_iff (s : St) : PF s = true ↔ s.accessFree = true ∧ ∀ a ∈ s.acts, plainB a = true := by
  simp [PF]

theorem accessFree_of_PF {s : St} (h : PF s = true) : s.accessFree = true :=
  ((PF_iff s).1 h).1

theorem plainB_of_PF {s : St} (h : PF s = true) {a : Act} (ha : a ∈ s.acts) : plainB a = true :=
  ((PF_iff s).1 h).2 a ha

/-- **`PF` gives `PlainActs`** (`HeapCallClose`). -/
theorem plainActs_of_PF {s : St} (h : PF s = true) : HeapSite.PlainActs s.acts :=
  fun a ha => (plainB_iff a).1 (plainB_of_PF h ha)

theorem PF_of_afProj {s s' : St} (h : afProj s' = afProj s) : PF s' = PF s := by
  have h1 := accessFree_of_afProj h
  simp only [afProj, Prod.mk.injEq] at h
  simp only [PF, h1, h.2.1]

/-- **`PF` carries over** to a state with the same `tagged` and `errno` object whose activations
are each one of the old state's or a fresh plain one `readwrite` on both rights. -/
theorem pf_of_acts {s s' : St} (h : PF s = true) (ht : s'.tagged = s.tagged)
    (hE : s'.addrs.errno = s.addrs.errno)
    (ha : ∀ a ∈ s'.acts, a ∈ s.acts ∨
      (a.mem = .readwrite ∧ a.errnomem = .readwrite ∧ plainB a = true)) :
    PF s' = true := by
  refine (PF_iff s').2 ⟨accessFree_of_acts (accessFree_of_PF h) ht hE fun a hm => ?_, fun a hm => ?_⟩
  · rcases ha a hm with hm | hm
    · exact .inl hm
    · exact .inr ⟨hm.1, hm.2.1⟩
  · rcases ha a hm with hm | hm
    · exact plainB_of_PF h hm
    · exact hm.2.2

theorem PF_setActs_cons {s : St} {a : Act} (ha : a.mem = .readwrite)
    (he : a.errnomem = .readwrite) (hp : plainB a = true) (h : PF s = true) :
    PF (s.setActs (a :: s.acts)) = true := by
  refine pf_of_acts h rfl rfl fun b hb => ?_
  simp only [StG.setActs, List.mem_cons] at hb
  rcases hb with rfl | hb
  · exact .inr ⟨ha, he, hp⟩
  · exact .inl hb

theorem PF_setActs_tail {s : St} (h : PF s = true) : PF (s.setActs s.acts.tail) = true :=
  pf_of_acts h rfl rfl fun _ hb => .inl (List.mem_of_mem_tail hb)

/-! ## Keeping it -/

/-- **`x` keeps `PF`**: every run from a state with `PF` that ends, with a value or an outcome,
ends in one with `PF`. -/
abbrev KeepsPF {α : Type} (x : M α) : Prop := FixesFrom PF true x

/-- **Two `Bool` invariants kept from `true` keep their conjunction.** -/
theorem FixesFrom.and {ε σ E α : Type} {f g : σ → Bool} {x : SemM ε σ E α}
    (hf : FixesFrom f true x) (hg : FixesFrom g true x) :
    FixesFrom (fun s => f s && g s) true x := by
  intro o s l r s' hv hr
  simp only [Bool.and_eq_true] at hv ⊢
  exact ⟨hf o s l r s' hv.1 hr, hg o s l r s' hv.2 hr⟩

theorem KeepsPF.of_afProj {α : Type} {x : M α} (h : Fixes afProj x) : KeepsPF x :=
  fun _ _ _ _ _ hv hr => (PF_of_afProj (h.run hr)).trans hv

theorem KeepsPF.map {α β : Type} {x : M α} {g : α → β} (h : KeepsPF x) :
    KeepsPF (g <$> x) := by
  rw [map_eq_pure_bind]
  exact FixesFrom.bind h fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem KeepsPF.discard {α : Type} {x : M α} (h : KeepsPF x) :
    KeepsPF (Functor.discard x) := by
  unfold Functor.discard; rw [map_const]; exact h.map

theorem KeepsPF.seq_right {α β : Type} {x : M α} {y : M β} (hx : KeepsPF x)
    (hy : KeepsPF y) : KeepsPF (x *> y) := by
  rw [seqRight_eq_bind]; exact FixesFrom.bind hx fun _ => hy

/-- `KeepsPF` gives `KeepsFree`'s statement at the end state's `accessFree`. -/
theorem KeepsPF.accessFree {α : Type} {x : M α} (h : KeepsPF x) {o : Orc} {s s' : St}
    {l : List Event} {r : Except Outcome α} (hs : PF s = true) (hr : x.run o s = .ret l (r, s')) :
    s'.accessFree = true :=
  accessFree_of_PF (h o s l r s' hs hr)

theorem keepsPF_checkEffect {p : PPtr} {n : Nat} {write defer : Bool} :
    KeepsPF (checkEffect p n write defer : M (List Nat)) := by
  intro o s l r s' hv hr
  rw [run_checkEffect_free (accessFree_of_PF hv)] at hr
  cases hr; exact hv

theorem keepsPF_modify {g : St → St} (hg : ∀ s, PF s = true → PF (g s) = true) :
    KeepsPF (modify g : M Unit) := by
  intro o s l r s' hv hr
  have : (modify g : M Unit).run o s = .ret [] (.ok (), g s) := rfl
  rw [this] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hg s hv

theorem keepsPF_throw_bind {α β : Type} (e : Outcome) (g : α → M β) :
    KeepsPF ((throw e : M α) >>= g) := by
  intro o s l r s' hv hr
  rw [SemM.run_bind, SemM.run_throw] at hr
  simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]; exact hv

theorem keepsPF_nh {α : Type} {x : M α} (h : Fixes StG.nonHeap x) : KeepsPF x :=
  KeepsPF.of_afProj (Fixes.afProj_of_nonHeap h)

/-- **A proof of `KeepsPF` that follows the code**: binds, `checkEffect`, and `Fixes afProj`
for the rest (`kf_steps`' twin). -/
syntax "pf_steps" : tactic
macro_rules
  | `(tactic| pf_steps) => `(tactic| repeat' (first
    | with_reducible exact keepsPF_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPF.map ?_
    | with_reducible refine KeepsPF.seq_right ?_ ?_
    | with_reducible refine KeepsPF.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPF.of_afProj ?_; af_fixes; done)))

/-! ## The function steps' writers of the activations -/

/-- **A defined function's activation at an inert attribute record** (`mem = {}`) is plain and
`readwrite` on both rights. -/
theorem FnAttrs.act_plain {a : FnAttrs} (h : a.mem = {}) (k : Nat) : plainB (a.act k) = true := by
  simp [plainB, FnAttrs.act, h, Act.kindsFree]

/-- **A builtin's activation** (`withLimits`'s `FnAttrs.envAct`) under limits whose uniform
`memory(...)` is `readwrite` is plain. -/
theorem FnAttrs.envAct_plain {a : FnAttrs} (h : a.mem.uniform?.getD .readwrite = .readwrite)
    (k : Nat) : plainB (a.envAct k) = true := by
  simp [plainB, FnAttrs.envAct, FnAttrs.act, h, Act.kindsFree]

section
variable [Who]

theorem keepsPF_pushAct (a : FnAttrs) (ha : a.mem = {}) : KeepsPF (pushAct a : M Unit) := by
  have hk : KeepsPF (do
      let mark ← LHeap.access ‹Who› (CReq.actMark a.nofree)
      modify fun s => s.setActs (a.act mark :: s.acts) : M Unit) := by
    refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
      fun mark => keepsPF_modify fun s h =>
        PF_setActs_cons (FnAttrs.act_rw ha mark).1 (FnAttrs.act_rw ha mark).2
          (FnAttrs.act_plain ha mark) h
  unfold pushAct
  dsimp only
  split
  · exact FixesFrom.bind (keepsPF_nh (fixes_unsupported _)) fun _ => hk
  · exact hk

theorem keepsPF_popFrame : KeepsPF (popFrame : M Unit) := by
  unfold popFrame
  refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
    fun _ => ?_
  refine keepsPF_modify fun s h => ?_
  have h' : PF (s.setActive s.active.tail) = true := by
    rw [← h]; exact PF_of_afProj rfl
  exact PF_setActs_tail h'

end

theorem needsRoot_empty' (cfg : SemCfg) (v : Val) : needsRoot cfg false v {} = false := by
  unfold needsRoot; split
  · simp [ParamAttrs.rooted]
  · rfl

/-- **`bindRoots` at `{}` parameters** keeps the state (no argument needs a root). -/
theorem keepsPF_bindRoots (cfg : SemCfg) (ps : List ParamAttrs) (args : List Val)
    (hps : ∀ a ∈ ps, a = {}) :
    KeepsPF (bindRoots cfg ({} : MemEffects) ps args : M (List Val)) := by
  intro o s l r s' hv hr
  rw [bindRoots_run] at hr
  simp only [T.ret.injEq, Prod.mk.injEq] at hr
  rw [← hr.2.2]
  have h : (argPairs ps args).any (fun (v, a) => needsRoot cfg false v a) = false := by
    rw [List.any_eq_false]
    rintro ⟨v, a⟩ hp
    have ha := List.of_mem_zip hp |>.2
    have : a = {} := by
      rcases List.mem_append.1 ha with h | h
      · exact hps a h
      · exact List.eq_of_mem_replicate h
    subst this
    simp [needsRoot_empty']
  unfold bindRootsSt
  have : ({} : MemEffects).rootKinds (s.errnoArg args) = false := by
    cases s.errnoArg args <;> decide
  rw [this, h]; exact hv

end Equiv.Ops
