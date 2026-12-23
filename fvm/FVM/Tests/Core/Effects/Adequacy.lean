import FVM.Core.Effects.Adequacy
import FVM.Core.Effects.Walk
import FVM.Core.Logic.Floyd
import FVM.Core.Machine.SmallStep
import FVM.Tests.Core.Effects.Toy

/-!
# Tests for `FVM.Core.Effects.Adequacy`

On the toy language over `SemM String Unit Nat` (`FVM.Tests.Core.Effects.Toy`), at every oracle:
* its primitives never diverge (`toy_primsNoDivAll`), by one walk of each primitive's body
  (`semwalk`), with the toy's abort, tick and instruction step registered as leaves;
* a loop that only a measure bounds, which the walk leaves open: its total-correctness triple
  (`iter_total`) gives `SemM.NoDiv` at every oracle through the trace layer's
  `SemT.noDiv_of_triple` (`ReaderT.triple_run_iff`, `SemM.noDiv_iff`), and, registered, closes a
  walk that uses the loop;
* the lift of the trace layer's adequacy to every oracle (docs: bases, "One theorem on four
  monads"): fix the oracles (`machineStep_at`, `SemM.run_eq_semB`, `callBig_run_reader`), then
  apply the `SemT` theorem to `F.at o` with `PrimsNoDivAll.at`: the big step is the run of the
  machine's event step (`callBig_run_eq`), and `spin`, which reaches a silent divergence, has a
  big step that diverges with a finite trace (`spin_finite`);
* a machine step read off its primitive's run (`machineStep_eq_of_run`); since `machineStep F o`
  is `SemT.machineStep (F.at o)` by definition, the trace layer's lemmas on a step apply to it as
  they stand (`SemT.machineStep_exec_eq`, `SemT.machineStep_depth`, `SemT.machineStep_upByOne`);
* the bridges to fixed oracles (`machineStep_at`, `cstep_mstep_at`, `mstep_run_reader`, `mstep_at`,
  `FrameSem.PrimsNoDivAll.at`, `FrameSem.primsNoDivAll_iff`, `SemM.noDiv_iff`), checked by
  evaluation (`#guard`) at the zero oracles.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Effects.Adequacy

open FVM FVM.SemM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy

/-! ## The toy's primitives never diverge, by the walk -/

/-- The toy's abort is an outcome: a leaf of the walk. -/
@[semwalk] theorem noDiv_fail {α : Type} (w : String) (o : Orc) : (ToyEff.fail w : TM α).NoDiv o :=
  SemM.noDiv_throw w o

/-- The toy's tick emits an event: a leaf of the walk. -/
@[semwalk] theorem noDiv_tick (v : Nat) (o : Orc) : (ToyEff.tick v : TM Unit).NoDiv o :=
  SemM.noDiv_emit v o

/-- An instruction's step, by the walk of its body; registered, it ends the walk of `fstep`. -/
@[semwalk] theorem noDiv_instrStep (fr : Frame) (i : Instr) (o : Orc) :
    (i.step fr : TM _).NoDiv o := by
  unfold Instr.step; semwalk

theorem noDiv_fstep (fr : Frame) (o : Orc) : (fstep prog fr : TM _).NoDiv o := by
  unfold fstep; semwalk

theorem noDiv_init (c : Call) (o : Orc) : (init prog c : TM _).NoDiv o := by
  unfold init; semwalk

/-- **The toy's primitives never diverge**, at every oracle: the part of rule 2 that adequacy
uses. -/
theorem toy_primsNoDivAll : (sem prog : FrameSem TM _ _ _).PrimsNoDivAll where
  init c o := noDiv_init c o
  fstep fr o := noDiv_fstep fr o
  resume _ _ o := SemM.noDiv_pure _ o

/-! ## A loop that only a measure bounds, by a total triple -/

/-- A countdown that emits its counter at each step: a loop of `iter`, for which the walk has no
rule. -/
def countdown : Nat → TM Unit :=
  iter fun n => if n = 0 then pure (.inr ()) else SemM.emit n >>= fun _ => pure (.inl (n - 1))

/-- **The countdown's total-correctness triple**, by its measure, the counter (`iter_total`). -/
theorem countdown_total (n : Nat) :
    Triple (countdown n) (fun _ _ _ => True) (fun _ _ _ _ => True)
      ((fun _ _ _ => True, DivPost.total) : SemM.EPost String Unit Nat) := by
  refine iter_total (Pred := Assn Unit Nat) (fun _ _ _ _ => True) id (fun s => ?_) n
  rw [SemM.triple_iff]
  intro o st h _
  rw [SemM.wp_eq]
  by_cases hs : s = 0
  · simp only [hs, ite_true]
    trivial
  · simp only [hs, ite_false, SemM.run_bind, SemM.run_emit, SemM.run_pure, T.ret_bind,
      T.prepend_ret, meet_apply, CompleteLattice.ofProp_apply, meet_prop_eq_and, ofProp_prop_eq, id]
    exact ⟨by omega, trivial⟩

/-- **The total-triple route**: the triple at each oracle (`ReaderT.triple_run_iff`) is a total
triple of the trace layer's monad, which gives `SemT.NoDiv` (`SemT.noDiv_of_triple`), that is
`SemM.NoDiv` at that oracle (`SemM.noDiv_iff`). Registered, it is a leaf of the walk. -/
@[semwalk] theorem noDiv_countdown (n : Nat) (o : Orc) : (countdown n).NoDiv o :=
  SemM.noDiv_iff.mpr
    (SemT.noDiv_of_triple ((_root_.ReaderT.triple_run_iff _ _ _ _).mp (countdown_total n) o))

/-- A computation that uses the countdown: the walk closes it at the registered leaf. -/
example (o : Orc) : (SemM.emit 0 >>= fun _ => countdown 3 : TM Unit).NoDiv o := by
  semwalk

#guard obsTM ((fun _ => 0) <$> countdown 3) == some ([3, 2, 1], .inr 0)

/-! ## The trace layer's adequacy at every oracle, by the lift -/

/-- **The lift of adequacy**: `SemT.callBig_run_eq` at every oracle. The first rewrite fixes the
oracles in the event step, the second in the run, the third in the big step; the trace layer's
theorem then applies to the specialised frame semantics. -/
theorem toy_callBig_run_eq (o : Orc) (c : Call) (s₀ : Unit) :
    (callBig (sem prog : FrameSem TM _ _ _) c).run o s₀ =
      (machineStep (sem prog : FrameSem TM _ _ _) o).run (.call c [], s₀) := by
  rw [machineStep_at, SemM.run_eq_semB, callBig_run_reader]
  exact SemT.callBig_run_eq (toy_primsNoDivAll.at o) c s₀

/-- **`spin` reaches a silent divergence**: its step sequence ends in a silent self-loop. -/
theorem spin_reachesSilentDiv (o : Orc) :
    (machineStep (sem prog : FrameSem TM _ _ _) o).ReachesSilentDiv (.call (4, []) [], ()) := by
  let fr : Frame := ⟨4, 0, 0, initRegs [], 0⟩
  have h₀ : machineStep (sem prog : FrameSem TM _ _ _) o (.call (4, []) [], ()) =
      ([], .inl (.exec fr [], ())) := rfl
  have h₁ : machineStep (sem prog : FrameSem TM _ _ _) o (.exec fr [], ()) =
      ([], .inl (.exec fr [], ())) := rfl
  refine ⟨[], (.exec fr [], ()), .next _ _ _ [] [] h₀ (.refl _), ?_⟩
  exact TStep.SilentForever.coinduct _ (fun p => p = (.exec fr [], ())) (fun p hp => by
    subst hp; exact ⟨_, h₁, rfl⟩) _ rfl

/-- ... so its big-step call diverges with a finite trace, at every oracle:
`SemT.callBig_reachesSilentDiv_iff_finite`, lifted. -/
theorem spin_finite (o : Orc) :
    ∃ t, (callBig (sem prog : FrameSem TM _ _ _) (4, [])).run o () = .div (Str.ofList t) := by
  rw [SemM.run_eq_semB, callBig_run_reader]
  exact (SemT.callBig_reachesSilentDiv_iff_finite (toy_primsNoDivAll.at o) _ ()).mp
    (spin_reachesSilentDiv o)

/-! ## A machine step read off its primitive's run -/

/-- The `tick 2` of `fact`'s recursive block, with `fact 1` in register 2. -/
def frTick : Frame := ⟨0, 2, 2, fun r => if r = 2 then 1 else 0, 2⟩

example (o : Orc) (st : List Frame) :
    machineStep (sem prog : FrameSem TM _ _ _) o (.exec frTick st, ()) =
      ([1], route ((Except.ok (Sum.inl frTick.next) : Except String _).map (execK st), ())) :=
  SemT.machineStep_exec_eq rfl

/-- Entering `fact 2`: a silent step from the call to its first frame, at every oracle. -/
theorem enter_step (o : Orc) :
    machineStep (sem prog : FrameSem TM _ _ _) o (.call (0, [2]) [], ()) =
      ([], .inl (.exec ⟨0, 0, 0, initRegs [2], 0⟩ [], ())) :=
  machineStep_eq_of_run (l := [])
    (r := .ok (.inl (.exec (⟨0, 0, 0, initRegs [2], 0⟩ : Frame) []))) (σ' := ()) rfl

/-- ... which changes the depth by at most one. -/
example (o : Orc) := SemT.machineStep_depth ((sem prog : FrameSem TM _ _ _).at o) (enter_step o)

example (o : Orc) : (machineStep (sem prog : FrameSem TM _ _ _) o).UpByOne (·.1.depth) :=
  SemT.machineStep_upByOne _

/-! ## Bridges to fixed oracles -/

/-- At each oracle, the toy's event step is the reader-free one of the specialised semantics, so
the `SemT` theorems apply to it, by `rfl`. -/
example (o : Orc) : machineStep (sem prog : FrameSem TM _ _ _) o =
    SemT.machineStep ((sem prog : FrameSem TM _ _ _).at o) :=
  machineStep_at _ o

/-- `SemM.cstep` is the step on pairs of `SemB` (`SemB.cstep`) applied to the step at the oracle,
by `rfl`. -/
example (step : Nat → TM (Nat ⊕ Nat)) (o : Orc) :
    cstep step o = SemB.cstep (fun s => ReaderT.run (step s) o) := rfl

example (o : Orc) : cstep (mstep (sem prog : FrameSem TM _ _ _)) o =
    SemB.cstep (mstep ((sem prog : FrameSem TM _ _ _).at o)) :=
  cstep_mstep_at _ o

example (o : Orc) (s : MState Call Frame Nat) :
    ReaderT.run (mstep (sem prog : FrameSem TM _ _ _) s) o = mstep ((sem prog).at o) s :=
  mstep_run_reader _ o s

/-- The same read the other way, to rewrite a step of the specialised semantics (`mstep_at`). -/
example (o : Orc) (s : MState Call Frame Nat) :
    mstep ((sem prog : FrameSem TM _ _ _).at o) s = ReaderT.run (mstep (sem prog) s) o :=
  mstep_at _ o s

example (o : Orc) : ((sem prog : FrameSem TM _ _ _).at o).PrimsNoDiv := toy_primsNoDivAll.at o

example : (sem prog : FrameSem TM _ _ _).PrimsNoDivAll ↔ ∀ o, ((sem prog : FrameSem TM _ _ _).at o).PrimsNoDiv :=
  FrameSem.primsNoDivAll_iff

example (c : Call) (o : Orc) :
    (init prog c : TM _).NoDiv o ↔ SemT.NoDiv (ReaderT.run (init prog c : TM _) o) :=
  SemM.noDiv_iff

-- The step sequence at the zero oracles computes the big step's trace.
#guard ((machineStep (sem prog : FrameSem TM _ _ _) Orc.zero).run (.call (0, [3]) [], ())).toOption.map
  (·.1) == some [1, 1, 2]
#guard (((callBig (sem prog : FrameSem TM _ _ _) (0, [3])).run Orc.zero ()).toOption.map (·.1)) ==
  some [1, 1, 2]

end FVM.Tests.Core.Effects.Adequacy
