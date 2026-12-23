import FVM.Libraries.Concurrency.Pool.Run

/-!
# The pool's run in place

The executable pool run (`runExec`, `Pool.Run`) holds the shared memory twice while a thread's step
runs, so compiled code copies the memory at the step's first write, even when the language's
requests update it in place (docs: building a language on FVM, "Running fast"). Three parts of the
run hold it. The pool step keeps the configuration across the move, to give it back when the
picked thread has no move (`poolStep`). A move runs the step while the configuration still holds
the memory and the thread's language state, and reads the memory from before the step once the
step has run, for the program's memory events (`move`, `Cfg.answer`). And a thread's entry keeps
the language state its last step ended in, memory component included (`Cfg.save`), so that after
a step the memory sits both in the configuration's own field and in that entry, and an equal
configuration cannot be updated in place. This module gives a run that holds the memory once,
`runExecIn`, and proves it equal to `runExec` up to the memory components of the threads'
language states, which the pool never reads:

1. **Hollow entries** (`Thr.hollow`, `Cfg.hollow`): a thread's language state with its memory
   component replaced by a placeholder, a fixed memory `blank` that the language chooses. A hollow
   configuration offers the same threads to the scheduler (`Cfg.readyList_hollow`), and a wake-up
   from it is the wake-up, hollowed (`Cfg.resume_hollow`).
2. **A move in place** (`moveIn`): the configuration taken apart at the moving thread's first
   entry (`cutThr`), the entry's language state apart from its other fields (`Thr.noSt`), a summary
   `π` of the memory taken before the step, the step run on the memory and the state taken out,
   and its answer built from the parts (`answerIn`), with the memory events read off the summary and
   the memory after the step, and the new entry, and a spawned child's, stored hollow. A thread
   that does not step moves as `move` does. When the program's memory events depend on the memory
   before the step only through the summary (`p.ext m m' = after (π m) m'`), a move in place from a
   hollow configuration is the move, hollowed (`moveIn_hollow`).
3. **The run in place** (`poolStepIn`: the configuration given back with no move, and
   `runExecIn`: the pool step in place in the trace layer's fuelled loop, from the configuration
   hollowed): the pool step and the executable run, hollowed (`poolStepIn_hollow`,
   `runExecIn_eq`), so that a run in place that finishes within its fuel is the pool's run, its
   configuration hollowed (`runExecIn_done`).
4. **What the run in place serves**: every observation of a run's end that filling the threads'
   entries leaves unchanged, but not an entry's language state as the entry holds it. The run in
   place ends as the executable run does, with the same events, outcome and step
   (`runExecIn_done_iff`, `runExecIn_outOfFuel_iff`, `runExecIn_stuck_iff`), and a finished run is
   reachable (`runExecIn_sound`). Its configurations differ from the executable run's only in the
   memory components of the threads' language states: a thread's state as the pool gives it is the
   same (`Cfg.stateOf_hollow`), and so is what a reader that ignores the memory component reads,
   such as the oracle counters a replay records (`Cfg.get_map_st_hollow`). With every entry's
   state as the pool gives it (`Cfg.fill`), the two runs' ends are equal (`runExecIn_fill`), so an
   observation of an end that filling leaves unchanged is the same of both (`runExecIn_serves`):
   the events, the outcome, the threads' results, a graph of the run, a replay recorded off its
   end. An entry's memory component, as the entry holds it, is not: the executable run keeps there
   the memory the thread's last step ended in, for a finished thread the memory it finished at,
   and the run in place keeps the placeholder. No theorem about the pool reads it. A run in place
   resumed from its end out of fuel is the executable run resumed from its end, hollowed
   (`Cfg.hollow_hollow`, `runExecIn_hollow`).

**What stays outside the logic.** No theorem says that the run updates in place: compiled code is
not in the logic. Compiled, a step in place holds the only reference to the memory and to the
thread's language state when the configuration it was given held the only one, the language's
requests update in place (`FVM.Core.Memory.InPlace`), and the summary keeps no part of the memory.
The tests check it as Lean's interpreter runs a pool (`FVM.Tests.Concurrency.Pool.Run.InPlace`).

**Credits.** The placeholder follows Lean's `Array.modifyM`, which puts one in an array's cell
before it updates the cell's element, so that the element is held once (docs: credits, "Lean").
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Hollow entries -/

/-- **A thread's entry, hollow**: its language state with the memory component replaced by the
placeholder `blank`. The pool never reads that component (`Cfg.stateOf` puts the shared memory
there). -/
def Thr.hollow (p : Prog σ μ ε E C R M) (blank : μ) (th : Thr σ μ E C R) : Thr σ μ E C R :=
  { th with st := p.L.set blank th.st }

/-- **A configuration, hollow**: every thread's entry hollow (`Thr.hollow`). -/
def Cfg.hollow (p : Prog σ μ ε E C R M) (blank : μ) (k : Cfg σ μ E C R) : Cfg σ μ E C R :=
  { k with thr := k.thr.map (Thr.hollow p blank) }

/-- A move's answer with its configuration hollow. -/
def MoveT.hollow (p : Prog σ μ ε E C R M) (blank : μ) : MoveT σ μ ε E C R M → MoveT σ μ ε E C R M
  | .ret l (r, k) => .ret l (r, k.hollow p blank)
  | .div s => .div s

section Hollow

variable (p : Prog σ μ ε E C R M) (blank : μ)

@[simp] theorem Thr.hollow_id (th : Thr σ μ E C R) : (th.hollow p blank).id = th.id := rfl

@[simp] theorem Thr.hollow_status (th : Thr σ μ E C R) :
    (th.hollow p blank).status = th.status := rfl

@[simp] theorem Thr.hollow_next (th : Thr σ μ E C R) : (th.hollow p blank).next = th.next := rfl

@[simp] theorem Thr.hollow_hist (th : Thr σ μ E C R) : (th.hollow p blank).hist = th.hist := rfl

@[simp] theorem Thr.hollow_joined (th : Thr σ μ E C R) :
    (th.hollow p blank).joined = th.joined := rfl

@[simp] theorem Thr.hollow_detached (th : Thr σ μ E C R) :
    (th.hollow p blank).detached = th.detached := rfl

@[simp] theorem Thr.hollow_kids (th : Thr σ μ E C R) : (th.hollow p blank).kids = th.kids := rfl

@[simp] theorem Cfg.hollow_mem (k : Cfg σ μ E C R) : (k.hollow p blank).mem = k.mem := rfl

@[simp] theorem Cfg.hollow_bars (k : Cfg σ μ E C R) : (k.hollow p blank).bars = k.bars := rfl

@[simp] theorem Cfg.bar?_hollow (k : Cfg σ μ E C R) (b : Tid) :
    (k.hollow p blank).bar? b = k.bar? b := rfl

/-- A hollow configuration has the same rendezvous objects. -/
@[simp] theorem Cfg.hollow_rdvs (k : Cfg σ μ E C R) : (k.hollow p blank).rdvs = k.rdvs := rfl

/-- A hollow configuration finds the same rendezvous objects. -/
@[simp] theorem Cfg.rdv?_hollow (k : Cfg σ μ E C R) (r : Tid) :
    (k.hollow p blank).rdv? r = k.rdv? r := rfl

/-- A thread's entry in a hollow configuration is its entry, hollow. -/
theorem Cfg.get_hollow (k : Cfg σ μ E C R) (t : Tid) :
    (k.hollow p blank).get t = (k.get t).map (Thr.hollow p blank) := by
  simp only [Cfg.get, Cfg.hollow, List.find?_map]
  rfl

/-- An update of a hollow configuration by a hollow entry is the update, hollowed. -/
theorem Cfg.upd_hollow (k : Cfg σ μ E C R) (t : Tid) (th : Thr σ μ E C R) :
    (k.hollow p blank).upd t (th.hollow p blank) = (k.upd t th).hollow p blank := by
  simp only [Cfg.upd, Cfg.hollow, List.map_map]
  congr 2
  funext u
  by_cases hu : u.id = t <;> simp [hu]

theorem Cfg.setBar_hollow (k : Cfg σ μ E C R) (o : Bar) :
    (k.hollow p blank).setBar o = (k.setBar o).hollow p blank := rfl

theorem Cfg.unblock_hollow (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (c : C) :
    (k.hollow p blank).unblock i (th.hollow p blank) c = (k.unblock i th c).hollow p blank :=
  Cfg.upd_hollow p blank k i { th with status := .run c }

theorem Cfg.wake_hollow (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.hollow p blank).wake i t (th.hollow p blank) (u.hollow p blank) c =
      (k.wake i t th u c).hollow p blank := by
  show ((k.hollow p blank).upd t (Thr.hollow p blank { u with joined := true })).upd i
      (Thr.hollow p blank { th with status := .run c }) = _
  rw [Cfg.upd_hollow, Cfg.upd_hollow]
  rfl

theorem Cfg.detachT_hollow (k : Cfg σ μ E C R) (i t : Tid) (th u : Thr σ μ E C R) (c : C) :
    (k.hollow p blank).detachT i t (th.hollow p blank) (u.hollow p blank) c =
      (k.detachT i t th u c).hollow p blank := by
  unfold Cfg.detachT
  split
  · exact Cfg.upd_hollow p blank k i { th with detached := true, status := .run c }
  · show ((k.hollow p blank).upd t (Thr.hollow p blank { u with detached := true })).upd i
        (Thr.hollow p blank { th with status := .run c }) = _
    rw [Cfg.upd_hollow, Cfg.upd_hollow]

theorem Cfg.create_hollow (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (n : Nat) (s : Bool)
    (c : C) (eo : Bool) :
    (k.hollow p blank).create i (th.hollow p blank) n s c eo =
      (k.create i th n s c eo).hollow p blank := by
  show ({ (k.hollow p blank).upd i
      (Thr.hollow p blank { th with kids := th.kids + 1, status := .run c }) with
        bars := k.bars ++ [Bar.mk' th.next n s eo] } : Cfg σ μ E C R) = _
  rw [Cfg.upd_hollow]
  rfl

/-- **A rendezvous's creation from a hollow configuration is the creation, hollowed.** -/
theorem Cfg.createRdv_hollow (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (s : Bool)
    (c : C) (eo : Bool) :
    (k.hollow p blank).createRdv i (th.hollow p blank) s c eo =
      (k.createRdv i th s c eo).hollow p blank := by
  show ({ (k.hollow p blank).upd i
      (Thr.hollow p blank { th with kids := th.kids + 1, status := .run c }) with
        rdvs := k.rdvs ++ [Rdv.mk' th.next s eo] } : Cfg σ μ E C R) = _
  rw [Cfg.upd_hollow]
  rfl

/-- **Hollowing a configuration keeps whether two joins of a thread are pending**: it keeps every
thread's status. -/
theorem Cfg.joinPending_hollow (k : Cfg σ μ E C R) (t : Tid) :
    (k.hollow p blank).joinPending t = k.joinPending t :=
  Cfg.joinPending_congr (fun a => by rw [Cfg.get_hollow]; cases k.get a <;> rfl) t

theorem Cfg.joinWakes_hollow (k : Cfg σ μ E C R) (t : Tid) :
    (k.hollow p blank).joinWakes t = k.joinWakes t := by
  unfold Cfg.joinWakes
  rw [Cfg.get_hollow, Cfg.joinPending_hollow]
  cases k.get t <;> rfl

theorem Cfg.live_hollow (k : Cfg σ μ E C R) (s : Status μ C R) :
    (k.hollow p blank).live s = k.live s := by
  cases s with
  | blocked w =>
    cases w with
    | join t f => exact Cfg.joinWakes_hollow p blank k t
    | bar r =>
      cases r with
      | rdv q => cases q <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem Cfg.stuck_hollow (k : Cfg σ μ E C R) : (k.hollow p blank).stuck = k.stuck := by
  have hth : ∀ th : Thr σ μ E C R,
      ((k.hollow p blank).get th.id).all (fun u => !(k.hollow p blank).live u.status) =
        (k.get th.id).all (fun u => !k.live u.status) := by
    intro th
    rw [Cfg.get_hollow]
    cases k.get th.id <;> simp [Cfg.live_hollow]
  show ((k.thr.map (Thr.hollow p blank)).all fun th =>
      ((k.hollow p blank).get th.id).all fun u => !(k.hollow p blank).live u.status) = k.stuck
  simp only [List.all_map, Function.comp_def, Thr.hollow_id, hth]
  rfl

theorem Cfg.wakes_hollow (k : Cfg σ μ E C R) (w : Wait μ C R) :
    (k.hollow p blank).wakes w = k.wakes w := by
  cases w with
  | join t f => exact Cfg.joinWakes_hollow p blank k t
  | bar r =>
    cases r with
    | phase b n c => simp only [Cfg.wakes, Cfg.bar?_hollow, Cfg.stuck_hollow]
    | rdv q =>
      cases q with
      | gathered r n _ c => simp only [Cfg.wakes, Cfg.rdv?_hollow, Cfg.stuck_hollow]
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem Cfg.ready_hollow (k : Cfg σ μ E C R) (t : Tid) :
    (k.hollow p blank).ready t = k.ready t := by
  unfold Cfg.ready
  rw [Cfg.get_hollow]
  cases k.get t with
  | none => rfl
  | some th => cases hs : th.status <;> simp [hs, Cfg.wakes_hollow]

/-- **A hollow configuration offers the scheduler the same threads.** -/
theorem Cfg.readyList_hollow (k : Cfg σ μ E C R) :
    (k.hollow p blank).readyList = k.readyList := by
  have hr : (k.hollow p blank).ready = k.ready := funext (Cfg.ready_hollow p blank k)
  unfold Cfg.readyList
  rw [hr]
  simp only [Cfg.hollow, List.map_map]
  rfl

theorem Cfg.pick_hollow (k : Cfg σ μ E C R) (a : Nat) : (k.hollow p blank).pick a = k.pick a := by
  simp only [Cfg.pick, Cfg.readyList_hollow]

/-- **A barrier operation from a hollow configuration is the operation, hollowed.** -/
theorem Cfg.barMove_hollow (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C) :
    (k.hollow p blank).barMove (ε := ε) (M := M) i (th.hollow p blank) r =
      (k.barMove i th r).map (MoveT.hollow p blank) := by
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.map_some, MoveT.hollow, Thr.hollow_next, Cfg.create_hollow]
  | arrive b key c opt =>
    simp only [Cfg.barMove, Cfg.bar?_hollow]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      cases o.arrive i (opt.arr key) with
      | error why => rfl
      | ok o' =>
        simp only [Option.map_some, MoveT.hollow]
        show some (T.ret _ (Except.ok (), ((k.setBar o').hollow p blank).upd i
          (Thr.hollow p blank { th with status := opt.after b o.phase c }))) = _
        rw [Cfg.upd_hollow]
  | phase b n c =>
    simp only [Cfg.barMove, Cfg.bar?_hollow, Cfg.stuck_hollow]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      split
      · simp only [Option.map_some, MoveT.hollow, Cfg.unblock_hollow]
      · split <;> rfl
  | drop b kd c =>
    simp only [Cfg.barMove, Cfg.bar?_hollow]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      cases o.drop i with
      | error why => rfl
      | ok o' =>
        simp only [Option.map_some, MoveT.hollow]
        show some (T.ret _ (Except.ok (),
          ((k.setBar o').hollow p blank).unblock i (th.hollow p blank) c)) = _
        rw [Cfg.unblock_hollow]
  | test b sel f =>
    simp only [Cfg.barMove, Cfg.bar?_hollow]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      split
      · rfl
      simp only [Option.map_some, MoveT.hollow]
      show some (T.ret _ (Except.ok (),
        ((k.setBar (o.observe sel)).hollow p blank).unblock i (th.hollow p blank) _)) = _
      rw [Cfg.unblock_hollow]
  | free b c =>
    simp only [Cfg.barMove, Cfg.bar?_hollow]
    cases k.bar? b with
    | none => rfl
    | some o =>
      dsimp only
      split
      · rfl
      simp only [Option.map_some, MoveT.hollow]
      show some (T.ret _ (Except.ok (),
        ((k.setBar { o with freed := true }).hollow p blank).unblock i (th.hollow p blank) c)) = _
      rw [Cfg.unblock_hollow]
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.map_some, MoveT.hollow, Thr.hollow_next,
        Cfg.createRdv_hollow]
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove, Cfg.rdv?_hollow]
      cases k.rdv? r with
      | none => rfl
      | some o =>
        dsimp only
        cases o.meet i key ms v with
        | error why => rfl
        | ok x =>
          obtain ⟨o', n⟩ := x
          simp only [Option.map_some, MoveT.hollow]
          show some (T.ret _ (Except.ok (), ((k.setRdv o').hollow p blank).upd i
            (Thr.hollow p blank
              { th with status := .blocked (.bar (.rdv (.gathered r n v f))) }))) = _
          rw [Cfg.upd_hollow]
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove, Cfg.rdv?_hollow, Cfg.stuck_hollow]
      cases k.rdv? r with
      | none => rfl
      | some o =>
        dsimp only
        cases o.result n with
        | some g => simp only [Option.map_some, MoveT.hollow, Cfg.unblock_hollow]
        | none => dsimp only; split <;> rfl
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove, Cfg.rdv?_hollow]
      cases k.rdv? r with
      | none => rfl
      | some o =>
        dsimp only
        cases o.quit i with
        | error why => rfl
        | ok o' =>
          simp only [Option.map_some, MoveT.hollow]
          show some (T.ret _ (Except.ok (),
            ((k.setRdv o').hollow p blank).unblock i (th.hollow p blank) c)) = _
          rw [Cfg.unblock_hollow]

/-- **A wake-up from a hollow configuration is the wake-up, hollowed.** -/
theorem Cfg.resume_hollow (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (w : Wait μ C R) :
    (k.hollow p blank).resume (ε := ε) (M := M) i (th.hollow p blank) w =
      (k.resume i th w).map (MoveT.hollow p blank) := by
  cases w with
  | join t f =>
    simp only [Cfg.resume, Cfg.get_hollow]
    cases k.get t with
    | none => rfl
    | some u =>
      simp only [Option.map_some]
      cases hs : u.status with
      | done r =>
        simp only [Thr.hollow_status, hs]
        show (if u.joined = true then _ else _) = _
        split
        · rfl
        · show (if u.detached = true then _ else _) = _
          split
          · rfl
          · simp only [Option.map_some, MoveT.hollow, Cfg.wake_hollow]
      | run _ | blocked _ =>
        simp only [Thr.hollow_status, hs]
        show (if u.detached = true then _ else _) = _
        split
        · rfl
        · rw [Cfg.joinPending_hollow]
          split <;> rfl
  | cond q c =>
    simp only [Cfg.resume, Cfg.hollow_mem]
    by_cases hq : q k.mem <;> simp [hq, MoveT.hollow, Cfg.unblock_hollow]
  | bar r => exact Cfg.barMove_hollow p blank k i th r
  | detach t c =>
    simp only [Cfg.resume, Cfg.get_hollow]
    cases k.get t with
    | none => rfl
    | some u =>
      simp only [Option.map_some]
      show (if u.joined = true then _ else _) = _
      split
      · rfl
      · show (if u.detached = true then _ else _) = _
        split
        · rfl
        · simp only [Option.map_some, MoveT.hollow, Cfg.detachT_hollow]

end Hollow

/-! ## A move in place -/

/-- **Thread `i`'s first entry in a list of entries**, with the entries before it and those after
it; none when no entry has id `i`. Compiled, from a list held once, it reuses the list's cells and
leaves the entry held once. -/
def cutThr (i : Tid) : List (Thr σ μ E C R) →
    Option (List (Thr σ μ E C R) × Thr σ μ E C R × List (Thr σ μ E C R))
  | [] => none
  | u :: us =>
    if u.id == i then some ([], u, us)
    else
      match cutThr i us with
      | none => none
      | some (a, t, b) => some (u :: a, t, b)

theorem cutThr_none {i : Tid} : ∀ {l : List (Thr σ μ E C R)}, cutThr i l = none →
    l.find? (·.id == i) = none
  | [], _ => rfl
  | u :: us, h => by
    simp only [cutThr] at h
    split at h
    · cases h
    · rename_i hu
      simp only [List.find?_cons, hu]
      split at h
      · rename_i hc; exact cutThr_none hc
      · cases h

theorem cutThr_some {i : Tid} : ∀ {l a b : List (Thr σ μ E C R)} {t : Thr σ μ E C R},
    cutThr i l = some (a, t, b) → l = a ++ t :: b ∧ l.find? (·.id == i) = some t
  | [], _, _, _, h => by cases h
  | u :: us, a, b, t, h => by
    simp only [cutThr] at h
    split at h
    · rename_i hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [hu]
    · rename_i hu
      split at h
      · cases h
      · rename_i a' t' b' hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := cutThr_some hc
        refine ⟨by rw [h1]; rfl, ?_⟩
        simp only [List.find?_cons, hu]
        exact h2

/-- Cutting a list of entries mapped by a function that keeps ids is cutting the list, mapped. -/
theorem cutThr_map (f : Thr σ μ E C R → Thr σ μ E C R) (hf : ∀ u, (f u).id = u.id) (i : Tid) :
    ∀ l : List (Thr σ μ E C R), cutThr i (l.map f) =
      (cutThr i l).map fun x => (x.1.map f, f x.2.1, x.2.2.map f)
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, cutThr, hf]
    split
    · rfl
    · rw [cutThr_map f hf i us]
      cases cutThr i us <;> rfl

/-- A thread's entry without its language state: its other fields. -/
def Thr.noSt (th : Thr σ μ E C R) : Thr Unit μ E C R :=
  ⟨th.id, (), th.status, th.hist, th.joined, th.detached, th.kids⟩

/-- The entry of fields `u` and language state `s`. -/
def Thr.withSt (u : Thr Unit μ E C R) (s : σ) : Thr σ μ E C R :=
  ⟨u.id, s, u.status, u.hist, u.joined, u.detached, u.kids⟩

@[simp] theorem Thr.withSt_noSt (th : Thr σ μ E C R) : th.noSt.withSt th.st = th := rfl

@[simp] theorem Thr.noSt_status (th : Thr σ μ E C R) : th.noSt.status = th.status := rfl

/-- **The answer to thread `i`'s step in place**, from the parts of the configuration around the
thread's entry: the entries before it (`pre`) and after it (`post`), the barriers and rendezvous
objects, the entry's fields but its language state (`u`), and the memory events `evs` of the memory
after the step. As `Cfg.answer`, with the memory after the step read once, its events read off it by
`evs`, and the new entry, and a spawned child's, stored hollow. -/
def answerIn (p : Prog σ μ ε E C R M) (blank : μ) (i : Tid) (pre post : List (Thr σ μ E C R))
    (bars : List Bar) (rdvs : List Rdv) (u : Thr Unit μ E C R) (evs : μ → List M) (l : List E) :
    Except ε (Next σ μ C R) × σ → MoveT σ μ ε E C R M
  | (r, s') =>
    let m' := p.L.get s'
    let sh := p.L.set blank s'
    let ev : List (Ev E M) := tagEv i l ++ tagAccs i (evs m')
    let put (e : Thr σ μ E C R) : List (Thr σ μ E C R) :=
      pre.map (fun v => if v.id = i then e else v) ++
        e :: post.map (fun v => if v.id = i then e else v)
    match r with
    | .error e =>
      .ret ev (.error (.err e),
        ⟨m', put ⟨u.id, sh, u.status, u.hist ++ l, u.joined, u.detached, u.kids⟩, bars, rdvs⟩)
    | .ok nx =>
      match nx.fault i with
      | some f =>
        .ret (ev ++ f.evs i) (.error f,
          ⟨m', put ⟨u.id, sh, u.status, u.hist ++ l, u.joined, u.detached, u.kids⟩, bars, rdvs⟩)
      | none =>
        .ret (ev ++ nx.evs i u.next) (.ok (),
          ⟨m', put ⟨u.id, sh, nx.status u.next, u.hist ++ l, u.joined, u.detached,
            nx.kids u.kids⟩ ++ (nx.child u.next).map (Thr.hollow p blank), bars, rdvs⟩)

/-- `answerIn` for a step's run that may diverge: a diverging step diverges the pool with its
tagged stream, as `Cfg.answerT`. -/
def answerTIn (p : Prog σ μ ε E C R M) (blank : μ) (i : Tid) (pre post : List (Thr σ μ E C R))
    (bars : List Bar) (rdvs : List Rdv) (u : Thr Unit μ E C R) (evs : μ → List M) :
    T E (Except ε (Next σ μ C R) × σ) → MoveT σ μ ε E C R M
  | .ret l x => answerIn p blank i pre post bars rdvs u evs l x
  | .div s => .div (tagStr i s)

/-- **A move of thread `i` in place**, or the configuration given back when the thread has no
move. The configuration is taken apart at the thread's first entry (`cutThr`), and the entry's
language state apart from its other fields (`Thr.noSt`). A running thread's step runs on the memory
and the state so taken out, after the summary `π` of the memory is taken; its answer is built from
the parts (`answerTIn`), with the memory events `after` of the summary and the memory after the
step. Any other thread moves as `move` does, from the configuration put back together. Equal to the
move, hollowed, from a hollow configuration (`moveIn_hollow`). -/
def moveIn (p : Prog σ μ ε E C R M) (po : POrc) (blank : μ) {P : Type} (π : μ → P)
    (after : P → μ → List M) (k : Cfg σ μ E C R) (i : Tid) :
    Cfg σ μ E C R ⊕ MoveT σ μ ε E C R M :=
  match k with
  | ⟨mem, thr, bars, rdvs⟩ =>
    match cutThr i thr with
    | none => .inl ⟨mem, thr, bars, rdvs⟩
    | some (pre, th, post) =>
      let st := th.st
      let u := th.noSt
      match u.status with
      | .run c =>
        let px := π mem
        .inr (answerTIn p blank i pre post bars rdvs u (after px)
          ((p.step i c).run (po.thr i) (p.L.set mem st)))
      | _ =>
        let k' : Cfg σ μ E C R := ⟨mem, pre ++ u.withSt st :: post, bars, rdvs⟩
        match move p po k' i with
        | none => .inl k'
        | some x => .inr x

section MoveIn

variable {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P} {after : P → μ → List M}

/-- **The answer in place is the answer, hollowed**, for a configuration whose threads are `pre`,
then thread `i`'s entry `th`, then `post`, with the program's memory events read through the
summary. -/
theorem answerTIn_eq (hx : ∀ m m', p.ext m m' = after (π m) m') (k : Cfg σ μ E C R) {i : Tid}
    {pre post : List (Thr σ μ E C R)} {th : Thr σ μ E C R} (hk : k.thr = pre ++ th :: post)
    (hi : th.id = i) (y : T E (Except ε (Next σ μ C R) × σ)) :
    answerTIn p blank i (pre.map (Thr.hollow p blank)) (post.map (Thr.hollow p blank)) k.bars
        k.rdvs (th.hollow p blank).noSt (after (π k.mem)) y =
      MoveT.hollow p blank (k.answerT p i th y) := by
  cases y with
  | div s => rfl
  | ret l x =>
    obtain ⟨r, s'⟩ := x
    -- the entries of the answer: the update of `k`'s threads, hollowed
    have hput : ∀ e : Thr σ μ E C R,
        (pre.map (Thr.hollow p blank)).map (fun v => if v.id = i then e.hollow p blank else v) ++
            e.hollow p blank :: (post.map (Thr.hollow p blank)).map
              (fun v => if v.id = i then e.hollow p blank else v) =
          ((k.upd i e).thr).map (Thr.hollow p blank) := by
      intro e
      simp only [Cfg.upd, hk, List.map_append, List.map_cons, List.map_map, hi, ↓reduceIte]
      congr 1
      · congr 1; funext v; by_cases hv : v.id = i <;> simp [hv]
      · congr 1; congr 1; funext v; by_cases hv : v.id = i <;> simp [hv]
    have htm : (tagMem p i k.mem (p.L.get s') : List (Ev E M)) =
        tagAccs i (after (π k.mem) (p.L.get s')) := by
      simp only [tagMem, hx]
    cases r with
    | error e =>
      simp only [answerTIn, answerIn, Cfg.answerT, Cfg.answer, MoveT.hollow, htm]
      congr 2
      simp only [Cfg.save, Cfg.hollow, ← hput]
      rfl
    | ok nx =>
      simp only [answerTIn, answerIn, Cfg.answerT, Cfg.answer]
      cases hf : nx.fault i with
      | some f =>
        simp only [MoveT.hollow, htm]
        congr 2
        simp only [Cfg.save, Cfg.hollow, ← hput]
        rfl
      | none =>
        simp only [MoveT.hollow, htm, Thr.noSt]
        congr 2
        simp only [Cfg.after, Cfg.save, Cfg.hollow, ← hput, List.map_append]
        rfl

/-- **A move in place from a hollow configuration is the move, hollowed**, or the configuration
given back, hollow, when the thread has no move; for a program whose memory events read the memory
before the step through the summary. -/
theorem moveIn_hollow (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (k : Cfg σ μ E C R) (i : Tid) :
    moveIn p po blank π after (k.hollow p blank) i =
      match move p po k i with
      | none => .inl (k.hollow p blank)
      | some x => .inr (MoveT.hollow p blank x) := by
  obtain ⟨mem, thr, bars, rdvs⟩ := k
  simp only [moveIn, Cfg.hollow]
  rw [cutThr_map (Thr.hollow p blank) (fun _ => rfl)]
  cases hc : cutThr i thr with
  | none =>
    have hg : (Cfg.mk mem thr bars rdvs : Cfg σ μ E C R).get i = none := cutThr_none hc
    simp only [Option.map_none, move, hg]
  | some x =>
    obtain ⟨pre, th, post⟩ := x
    obtain ⟨hk, hg⟩ := cutThr_some hc
    have hg' : (Cfg.mk mem thr bars rdvs : Cfg σ μ E C R).get i = some th := hg
    have hi : th.id = i := Cfg.get_id hg'
    simp only [Option.map_some]
    -- the configuration put back together is the configuration, hollowed
    have hback : (⟨mem, pre.map (Thr.hollow p blank) ++
        (th.hollow p blank).noSt.withSt (th.hollow p blank).st ::
          post.map (Thr.hollow p blank), bars, rdvs⟩ : Cfg σ μ E C R) =
        (Cfg.mk mem thr bars rdvs).hollow p blank := by
      simp only [Thr.withSt_noSt, Cfg.hollow, hk, List.map_append, List.map_cons]
    cases hs : th.status with
    | run c =>
      simp only [Thr.noSt_status, Thr.hollow_status, hs]
      simp only [move, hg', hs]
      have hst : p.L.set mem (th.hollow p blank).st = Cfg.stateOf p ⟨mem, thr, bars, rdvs⟩ th := by
        simp only [Thr.hollow, Cfg.stateOf, Lens.set_set]
      rw [hst]
      congr 1
      exact answerTIn_eq (blank := blank) hx ⟨mem, thr, bars, rdvs⟩ hk hi _
    | done r =>
      simp only [Thr.noSt_status, Thr.hollow_status, hs]
      rw [hback]
      simp only [move, Cfg.get_hollow, hg', Option.map_some, Thr.hollow_status, hs]
      rfl
    | blocked w =>
      simp only [Thr.noSt_status, Thr.hollow_status, hs]
      rw [hback]
      simp only [move, Cfg.get_hollow, hg', Option.map_some, Thr.hollow_status, hs,
        Cfg.resume_hollow]
      cases (Cfg.mk mem thr bars rdvs : Cfg σ μ E C R).resume (ε := ε) (M := M) i th w <;> rfl

end MoveIn

/-! ## The run in place -/

/-- **Pool step `n` in place**: as `poolStep`, with the move in place (`moveIn`), which gives the
configuration back when the picked thread has no move, so that the step holds no other reference
to the configuration while the move runs. -/
def poolStepIn (p : Prog σ μ ε E C R M) (po : POrc) (blank : μ) {P : Type} (π : μ → P)
    (after : P → μ → List M) :
    Nat × Cfg σ μ E C R → T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R)
  | (n, k) =>
    match k.pick (po.sched n) with
    | none => .ret [] (.inr (.ok (), k))
    | some i =>
      match moveIn p po blank π after k i with
      | .inl k => .ret [] (.inr (.ok (), k))
      | .inr x => onMove n i <$> x

/-- A pool step's result with its configuration hollow. -/
def stepHollow (p : Prog σ μ ε E C R M) (blank : μ) :
    T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) →
      T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R)
  | .ret l (.inl (n, k)) => .ret l (.inl (n, k.hollow p blank))
  | .ret l (.inr (r, k)) => .ret l (.inr (r, k.hollow p blank))
  | .div s => .div s

/-- **The pool step in place from a hollow configuration is the pool step, hollowed**, for a
program whose memory events read the memory before the step through the summary. -/
theorem poolStepIn_hollow {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (n : Nat)
    (k : Cfg σ μ E C R) :
    poolStepIn p po blank π after (n, k.hollow p blank) =
      stepHollow p blank (poolStep p po (n, k)) := by
  simp only [poolStepIn, poolStep, Cfg.pick_hollow]
  cases k.pick (po.sched n) with
  | none => rfl
  | some i =>
    simp only [moveIn_hollow hx po k i]
    cases move p po k i with
    | none => rfl
    | some x =>
      cases x with
      | div s => rfl
      | ret l q =>
        obtain ⟨r, k'⟩ := q
        simp only [MoveT.hollow, T.map_ret]
        cases r with
        | ok u =>
          simp only [onMove, Cfg.readyList_hollow]
          split <;> rfl
        | error f => rfl

/-- **The executable pool run in place**: at most `fuel` pool steps in place (`poolStepIn`) from
`k` hollowed, in the trace layer's fuelled loop with no observer. Its events and end are those of
`runExec`, its configurations hollow (`runExecIn_eq`), for a program whose memory events read the
memory before a step through the summary `π`: `p.ext m m' = after (π m) m'`. A program with no
memory events takes `π := fun _ => ()` and `after := fun _ _ => []`. Compiled, it updates the memory
in place only under a summary that keeps no part of the memory: under `π := id`, which keeps it
whole, each step copies it, as the executable run's steps do. -/
def runExecIn (p : Prog σ μ ε E C R M) (po : POrc) (blank : μ) {P : Type} (π : μ → P)
    (after : P → μ → List M) (fuel : Nat) (k : Cfg σ μ E C R) :
    Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) :=
  (Exec.loop (poolStepIn p po blank π after) (fun _ => ()) (fun _ _ _ => ()) fuel #[] ()
    (0, k.hollow p blank)).1

/-- An executable pool run's end with its configuration hollow. -/
def haltHollow (p : Prog σ μ ε E C R M) (blank : μ) :
    Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) →
      Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R)
  | .done evs (r, k) => .done evs (r, k.hollow p blank)
  | .outOfFuel evs (n, k) => .outOfFuel evs (n, k.hollow p blank)
  | .stuck evs => .stuck evs

theorem loop_hollow {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) :
    ∀ (fuel : Nat) (acc : Array (Ev E M)) (n : Nat) (k : Cfg σ μ E C R),
      (Exec.loop (poolStepIn p po blank π after) (fun _ => ()) (fun _ _ _ => ()) fuel acc ()
          (n, k.hollow p blank)).1 =
        haltHollow p blank
          (Exec.loop (poolStep p po) (fun _ => ()) (fun _ _ _ => ()) fuel acc () (n, k)).1
  | 0, _, _, _ => rfl
  | fuel + 1, acc, n, k => by
    simp only [Exec.loop, poolStepIn_hollow hx po n k]
    cases poolStep p po (n, k) with
    | div s => rfl
    | ret l y =>
      cases y with
      | inl x =>
        obtain ⟨n', k'⟩ := x
        exact loop_hollow hx po fuel _ n' k'
      | inr o =>
        obtain ⟨r, k'⟩ := o
        rfl

/-- **The run in place is the executable run, hollowed**: the same events and the same end, its
configurations hollow. -/
theorem runExecIn_eq {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) :
    runExecIn p po blank π after fuel k = haltHollow p blank (runExec p po fuel k) :=
  loop_hollow hx po fuel #[] 0 k

/-- **A run in place that finishes within its fuel is the pool's run** (`run`), with the same
events and end, its configuration hollow. -/
theorem runExecIn_done {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P}
    {after : P → μ → List M} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) {out : Array (Ev E M)} {y : Out σ μ ε E C R}
    (h : runExecIn p po blank π after fuel k = .done out y) :
    ∃ k', run p po k = .ret out.toList (y.1, k') ∧ y.2 = k'.hollow p blank := by
  rw [runExecIn_eq hx] at h
  cases hr : runExec p po fuel k with
  | done evs o =>
    obtain ⟨r, k'⟩ := o
    rw [hr] at h
    simp only [haltHollow, Exec.Halt.done.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k', runExec_done p po fuel k hr, rfl⟩
  | outOfFuel evs x => obtain ⟨n, k'⟩ := x; rw [hr] at h; cases h
  | stuck evs => rw [hr] at h; cases h

/-! ## What the run in place serves -/

section Serves

variable {p : Prog σ μ ε E C R M} {blank : μ} {P : Type} {π : μ → P} {after : P → μ → List M}

/-- **A finished run in place is a finished executable run**: the same events and the same outcome,
its configuration hollow. -/
theorem runExecIn_done_iff (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) {out : Array (Ev E M)} {r : Except (Tid × Fault ε) Unit}
    {k' : Cfg σ μ E C R} :
    runExecIn p po blank π after fuel k = .done out (r, k') ↔
      ∃ k₁, runExec p po fuel k = .done out (r, k₁) ∧ k' = k₁.hollow p blank := by
  rw [runExecIn_eq hx]
  cases runExec p po fuel k with
  | done evs o =>
    obtain ⟨r₁, k₁⟩ := o
    simp only [haltHollow, Exec.Halt.done.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨k₁, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨k₂, ⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | outOfFuel evs x => obtain ⟨n, k₁⟩ := x; simp [haltHollow]
  | stuck evs => simp [haltHollow]

/-- **A run in place out of fuel is an executable run out of fuel**: the same events, at the same
pool step, its configuration hollow. -/
theorem runExecIn_outOfFuel_iff (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (fuel : Nat) (k : Cfg σ μ E C R) {out : Array (Ev E M)} {n : Nat} {k' : Cfg σ μ E C R} :
    runExecIn p po blank π after fuel k = .outOfFuel out (n, k') ↔
      ∃ k₁, runExec p po fuel k = .outOfFuel out (n, k₁) ∧ k' = k₁.hollow p blank := by
  rw [runExecIn_eq hx]
  cases runExec p po fuel k with
  | done evs o => obtain ⟨r₁, k₁⟩ := o; simp [haltHollow]
  | outOfFuel evs x =>
    obtain ⟨n₁, k₁⟩ := x
    simp only [haltHollow, Exec.Halt.outOfFuel.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨k₁, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨k₂, ⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | stuck evs => simp [haltHollow]

/-- **A run in place stops at a diverging step exactly when the executable run does**, with the
same events. -/
theorem runExecIn_stuck_iff (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) {out : Array (Ev E M)} :
    runExecIn p po blank π after fuel k = .stuck out ↔ runExec p po fuel k = .stuck out := by
  rw [runExecIn_eq hx]
  cases runExec p po fuel k with
  | done evs o => obtain ⟨r₁, k₁⟩ := o; simp [haltHollow]
  | outOfFuel evs x => obtain ⟨n₁, k₁⟩ := x; simp [haltHollow]
  | stuck evs => simp [haltHollow]

/-- **A finished run in place is reachable**: it stops where no thread can move, or in a thread's
fault, after an interleaving of the threads' moves with its events, at a configuration that its end
hollows (`runExec_sound`). -/
theorem runExecIn_sound (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) {out : Array (Ev E M)} {r : Except (Tid × Fault ε) Unit}
    {k' : Cfg σ μ E C R} (h : runExecIn p po blank π after fuel k = .done out (r, k')) :
    ∃ k₁, StepResultSound p po k [] out.toList (.inr (r, k₁)) ∧ k' = k₁.hollow p blank := by
  obtain ⟨k₁, h₁, rfl⟩ := (runExecIn_done_iff hx po fuel k).1 h
  exact ⟨k₁, runExec_sound p po fuel k h₁, rfl⟩

variable (p blank)

/-- **A thread's state as the pool gives it** (`Cfg.stateOf`) is the same in a hollow
configuration. -/
@[simp] theorem Cfg.stateOf_hollow (k : Cfg σ μ E C R) (th : Thr σ μ E C R) :
    (k.hollow p blank).stateOf p (th.hollow p blank) = k.stateOf p th := by
  simp only [Cfg.stateOf, Cfg.hollow_mem, Thr.hollow, p.L.set_set]

/-- **What a reader of language states that ignores the memory component reads of a thread** is
the same in a hollow configuration: for instance the counters of a thread's oracles
(`Prog.TickLocal`), from which a replay records the answers the thread read (`POrc.record`). -/
theorem Cfg.get_map_st_hollow {β : Type} (f : σ → β) (hf : ∀ m s, f (p.L.set m s) = f s)
    (k : Cfg σ μ E C R) (t : Tid) :
    ((k.hollow p blank).get t).map (fun th => f th.st) = (k.get t).map (fun th => f th.st) := by
  rw [Cfg.get_hollow]
  cases k.get t <;> simp [Thr.hollow, hf]

@[simp] theorem Cfg.hist_hollow (k : Cfg σ μ E C R) (j : Tid) :
    (k.hollow p blank).hist j = k.hist j := by
  simp only [Cfg.hist, Cfg.get_hollow]
  cases k.get j <;> rfl

/-- **A hollow configuration, hollowed again**, is the configuration hollowed with the second
placeholder, which overwrites the first. -/
@[simp] theorem Cfg.hollow_hollow (k : Cfg σ μ E C R) (blank' : μ) :
    (k.hollow p blank).hollow p blank' = k.hollow p blank' := by
  simp only [Cfg.hollow, List.map_map]
  congr 1
  apply List.map_congr_left
  intro th _
  simp [Thr.hollow, p.L.set_set]

/-- **A configuration, filled**: every thread's entry with the state the pool gives the thread, the
shared memory in its memory component (`Cfg.stateOf`). It reads each thread's state as the pool
does, so a hollow configuration and the configuration fill alike (`Cfg.fill_hollow`). -/
def Cfg.fill (k : Cfg σ μ E C R) : Cfg σ μ E C R :=
  { k with thr := k.thr.map fun th => { th with st := k.stateOf p th } }

/-- **Filling is hollowing with the shared memory as the placeholder.** -/
theorem Cfg.fill_eq_hollow (k : Cfg σ μ E C R) : k.fill p = k.hollow p k.mem := rfl

/-- **A hollow configuration, filled, is the configuration, filled.** -/
@[simp] theorem Cfg.fill_hollow (k : Cfg σ μ E C R) : (k.hollow p blank).fill p = k.fill p := by
  simp only [Cfg.fill_eq_hollow, Cfg.hollow_mem, Cfg.hollow_hollow]

/-- **Filling twice is filling once.** -/
@[simp] theorem Cfg.fill_fill (k : Cfg σ μ E C R) : (k.fill p).fill p = k.fill p := by
  simp only [Cfg.fill_eq_hollow, Cfg.hollow_mem, Cfg.hollow_hollow]

/-- An executable pool run's end with its configuration filled (`Cfg.fill`). -/
def haltFill :
    Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) →
      Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R)
  | .done evs (r, k) => .done evs (r, k.fill p)
  | .outOfFuel evs (n, k) => .outOfFuel evs (n, k.fill p)
  | .stuck evs => .stuck evs

@[simp] theorem haltFill_hollow (h : Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R)) :
    haltFill p (haltHollow p blank h) = haltFill p h := by
  rcases h with ⟨evs, ⟨r, k⟩⟩ | ⟨evs, ⟨n, k⟩⟩ | evs <;> simp [haltFill, haltHollow]

@[simp] theorem haltFill_haltFill
    (h : Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R)) :
    haltFill p (haltFill p h) = haltFill p h := by
  rcases h with ⟨evs, ⟨r, k⟩⟩ | ⟨evs, ⟨n, k⟩⟩ | evs <;> simp [haltFill]

variable {p blank}

/-- **The run in place and the executable run are the same, filled**: the same events, the same
end, and every thread's state as the pool gives it. -/
theorem runExecIn_fill (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc) (fuel : Nat)
    (k : Cfg σ μ E C R) :
    haltFill p (runExecIn p po blank π after fuel k) = haltFill p (runExec p po fuel k) := by
  rw [runExecIn_eq hx, haltFill_hollow]

/-- **The run in place serves every observation that filling leaves unchanged**: an observation of
a run's end that reads the threads' states as the pool gives them, so that filling the end
(`haltFill`) does not change it, is the same of the run in place and of the executable run. Such
are the events, the outcome, the step at which the fuel ran out, the shared memory, the barriers
and rendezvous objects, every field of a thread's entry but its language state, and that state as
`Cfg.stateOf` gives it, and so what is built from them: the threads' results, a graph of the run, a
replay recorded off its end. Not served is the memory component of an entry's language state as the
entry holds it: the memory the thread's last step ended in through the executable run, for a
finished thread the memory it finished at, and the placeholder through the run in place. No theorem
about the pool reads it. -/
theorem runExecIn_serves {β : Type} (hx : ∀ m m', p.ext m m' = after (π m) m') (po : POrc)
    (fuel : Nat) (k : Cfg σ μ E C R)
    (f : Exec.Halt (Ev E M) (Nat × Cfg σ μ E C R) (Out σ μ ε E C R) → β)
    (hf : ∀ h, f (haltFill p h) = f h) :
    f (runExecIn p po blank π after fuel k) = f (runExec p po fuel k) := by
  have h := congrArg f (runExecIn_fill (blank := blank) hx po fuel k)
  rwa [hf, hf] at h

/-- **A run in place from a hollow configuration is the run in place from the configuration it
hollows**: a run in place resumed from its end out of fuel is the executable run resumed from that
run's end, hollowed (`runExecIn_outOfFuel_iff`, `runExecIn_eq`), so a language may run its pool in
fuelled chunks. -/
theorem runExecIn_hollow (po : POrc) (fuel : Nat) (k : Cfg σ μ E C R) :
    runExecIn p po blank π after fuel (k.hollow p blank) = runExecIn p po blank π after fuel k := by
  simp only [runExecIn, Cfg.hollow_hollow]

end Serves

end FVM.Concurrency
