import Equiv.Whole.StartLinkErrnoStep
import Equiv.Whole.StartLinkErrnoPrelude
import Equiv.Whole.StartLinkErrnoPreludeG

/-!
# (d3) `envStepGA_stmt`: the built-in step at full rights (proof)

Proof of `Step.envStepGA_stmt` (StartLinkErrnoStep.lean:63): a
built-in's environment step commutes with `withErrno (some q)` from the states with `G q Ni Ne`
when its attributes' uniform `memory(...)` is `readwrite`.

Route (`envStepGA_of`), along `envStep`'s built-in arm (`Sem/Env.lean:107-158`):
* `exit = none`, the declaration (`CallOk.decl`), `DeclsBuiltin` (malloc/free/puts/putchar, so
  `replaces? = none` by `rfl`) and `started = false` select the arm.
* `Libc.prelude`: `cw_prelude` (no guard). After it, `G` still holds (`preludeG_stmt`,
  StartLinkErrnoPreludeG.lean) and a defined `i64` head of its result is `e.args`' head
  (`Prelude.rets_prelude_head64`), so `CallOk.maxAlloc` applies.
* The `get` of the activations: its continuation reads `acts` only (`rfl`).
* `withLimits`: `ce_withLimits_BG`, at the guard `BG` (`GA`, both counters, a block). `actMark`
  keeps the state, and the pushed activation is `readwrite` on both rights (`he`, `envAct_rw`).
  `G` gives `BG` (`GA_of_G`: `PlainActs`' `kindsFree` gives `errnomem = readwrite`;
  `0 < size` from `q.blk < size`).
* The built-ins under `BG`: `ce_execMalloc` (`CallOk.intOk`, `maxAlloc`), `ce_execFree`,
  `Stdio.ce_execStdio` (`CallOk.envOk`).
* The result: `builtinResult`, `Libc.pending` (a pure read of the saved activations),
  `beginExit` and the trap commute with no guard (`cwalk`).

`envStepGA_of` takes `preludeG_stmt` as a hypothesis; `envStepGA : envStepGA_stmt` discharges it
with `PreludeG.postAt_G_prelude`. No premise beyond `envStepGA_stmt`'s binders.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.EnvStep
set_option autoImplicit false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves Equiv.Whole.StartLinkErrno.Step

attribute [local semwalk] cw_pure cw_throw cw_throwThe cw_bind cw_get_bind cw_modify cw_map cw_emit
  cw_liftExcept cw_ub cw_unsupported cw_throwIllFormed cw_builtinResult cw_beginExit

/-- The prelude keeps `G` (proved as `PreludeG.postAt_G_prelude`). -/
def preludeG_stmt : Prop :=
  ∀ [Who] (q : Ptr) (o : Orc) (Ni Ne : Nat) (f : Libc.Fn) (e : EnvFrame) (dc : Decl),
    PostAt o (G q Ni Ne) (Libc.prelude f e dc : M (List Val)) fun _ t => G q Ni Ne t

/-- The guard inside the built-in's limits: `GA`, both counters and a block. -/
def BG (Ni Ne : Nat) (t : St) : Prop :=
  GA t ∧ HasTicks.tick t .int = Ni ∧ HasTicks.tick t .env = Ne ∧ 0 < t.mem.blocks.size

theorem postAt_actMark {P : St → Prop} (w : Who) (nf : Bool) {o : Orc} :
    PostAt o P (LHeap.access (H := Mem) w (.actMark nf) : M Nat) fun _ t => P t := by
  intro s l a t hs hr
  rw [run_access_actMark] at hr
  cases hr; exact hs

/-- **`withLimits` under `BG`**: the body commutes under `BG`; `GA` across the pushed activation
needs the attributes' uniform `memory(...)` to be `readwrite`. Nothing after the body needs a guard. -/
theorem ce_withLimits_BG [Who] {α : Type} {q : Ptr} {o : Orc} {Ni Ne : Nat} (e : EnvFrame) {x : M α}
    (st : α → Bool) (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite)
    (hx : CE q o (BG Ni Ne) x) : CE q o (BG Ni Ne) (withLimits e x st) := by
  unfold withLimits
  refine ce_bind (ce_of_cw (cw_access _ _)) (postAt_actMark _ _) fun mark => ?_
  refine ce_bind (ce_of_cw (cw_modify fun _ => rfl)) (PostAt.modify (Q := fun _ t => BG Ni Ne t)
    fun s h => ⟨GA_setActs_cons (Equiv.Ops.FnAttrs.envAct_rw he mark).1
      (Equiv.Ops.FnAttrs.envAct_rw he mark).2 h.1, h.2.1, h.2.2.1, h.2.2.2⟩) fun _ => ?_
  refine ce_bind (Q := fun _ _ => True) hx (fun _ _ _ _ _ _ => trivial) fun r => ?_
  exact ce_of_cw (cw_bind (cw_exitLimits _) fun _ => cw_pure _)

/-- `GA` from `G`'s fast path and plain activations. -/
theorem GA_of_G {q : Ptr} {Ni Ne : Nat} {t : St} (h : G q Ni Ne t) : GA t := by
  refine ⟨h.2.1, List.all_eq_true.2 fun a ha => ?_⟩
  have := (h.2.2.1 a ha).2.2
  simp only [Act.kindsFree, Bool.and_eq_true] at this
  exact this.2

theorem envStepGA_of (hPre : preludeG_stmt) : envStepGA_stmt := by
  intro m o e st dc q Ni Ne hC he
  letI : Who := Who.main
  refine CommAt.stepM_env ?_
  obtain ⟨fn, hbi, hf⟩ := hC.builtin _ _ hC.decl
  have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
  simp only [envStep, hC.exit, Module.decl?, hC.decl, hbi, hr, hC.started, pure_bind,
    Bool.false_eq_true, ↓reduceIte]
  let Hd : List Val → Prop := fun args => ∀ w : BitVec 64,
    args.head? = some (.int 64 (.val w)) → e.args.head? = some (.int 64 (.val w))
  refine ce_bind (Q := fun args t => G q Ni Ne t ∧ Hd args) (ce_of_cw (cw_prelude _ _ _))
    (fun s l a t hs hr => ⟨hPre q o Ni Ne fn e dc s l a t hs hr,
      Equiv.Whole.StartLinkErrno.Prelude.rets_prelude_head64 fn e dc o s l a t hr⟩) fun args => ?_
  by_cases hH : Hd args
  case neg => exact fun s hs => absurd hs.2 hH
  refine CommAt.get_bind' (fun _ _ => rfl) fun s0 _ => ?_
  refine ce_bind (Q := fun _ _ => True) ?_ (fun _ _ _ _ _ _ => trivial) fun r => ?_
  · refine ce_mono (ce_withLimits_BG e _ he ?_) fun t ht =>
      ⟨GA_of_G ht.1, ht.1.2.2.2.2.1, ht.1.2.2.2.2.2, Nat.lt_of_le_of_lt (Nat.zero_le _) ht.1.2.2.2.1⟩
    rcases hf with rfl | rfl | rfl | rfl
    · refine ce_mono (ce_execMalloc q o Ni e dc args (hC.intOk hbi) fun w hw => ?_) fun t ht =>
        ⟨ht.2.1, ht.2.2.2⟩
      exact hC.maxAlloc w hbi (hH w hw)
    · exact ce_mono (ce_execFree e dc args) fun t ht => ht.1
    · exact ce_mono (Stdio.ce_execStdio q o Ne _ (.inl rfl) e dc args (hC.envOk (.inl hbi)))
        fun t ht => ⟨ht.1, ht.2.2.1⟩
    · exact ce_mono (Stdio.ce_execStdio q o Ne _ (.inr rfl) e dc args (hC.envOk (.inr hbi)))
        fun t ht => ⟨ht.1, ht.2.2.1⟩
  · refine ce_of_cw ?_
    rcases r <;> cwalk

/-- `preludeG_stmt` holds: `PreludeG.postAt_G_prelude`. -/
theorem preludeG : preludeG_stmt := fun q o Ni Ne f e dc =>
  PreludeG.postAt_G_prelude q o Ni Ne f e dc

/-- (d3) The built-in step at full rights: `Step.envStepGA_stmt`, with no hypothesis. -/
theorem envStepGA : envStepGA_stmt := envStepGA_of preludeG

end Equiv.Whole.StartLinkErrno.EnvStep
