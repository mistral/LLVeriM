import FVM.Libraries.Concurrency.Pool.PostUB
import FVM.Libraries.Concurrency.Pool.Blind
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.PostUB`

On the toy language (`FVM.Tests.Concurrency.Pool.Toy`): a thread that stores out of block 0's
four cells faults. Its run ending in the fault is a run of arbitrary continuation with that fault
(`stop_arb`); under a prefix-closed model both rules report it (`rules_coincide`); and arbitrary
continuation's soundness applies to every replacement of the toy's erroring steps (`arb_sound`), for
instance the one that skips the store (`Prog.replWith`).

**Only UB is reported.** With the store's error classified as a trap (`progT`), the run that ends
in it is a run with a fault but no report, for every model (`progT_no_ub`), and `arb_sound` then
says that every consistent run of a replacement that ends in a fault ends in the program's trap.
A program that spawns, joins and exits (`xprog`): the main thread spawns a child, stores the
message `1`, joins the child and exits (a fault of kind `trap`, as an instance's process ends); the
child emits what it read and has UB if it read `0`. Under the model `seen` (no thread emits `0`:
the child sees the store), the run that exits is consistent (`exit_run`, `seen_exit`), the
interleaving where the child reads first has UB (`ub_run`), and no UB is reported (`xno`, through
an invariant of the reachable configurations, `xok_reach`, and the first-fault cut,
`PostUB.Reports.first_ub`). So `arb_sound` applies: a consistent run of any replacement of the child's UB
that ends in a fault is the program's exit.

A run with a fault of a thread that spawns a child is not closed under re-interleaving: the main
thread spawns a child that emits an event, then stores out of bounds; the re-interleaving that
puts the child's event first is no run, since the first event of every run is a thread of the start
(`PostUB.Reach.head_has`), so `ReinterleaveClosed (SameThreads Prod.fst)` fails (`not_closed`): a
re-interleaving must keep the common-thread order (`FVM.Libraries.Concurrency.Pool.Reinterleave`).
Closure under the identity always holds, and with it `rules_coincide'` is `rules_coincide`.

A thread error has the kind its classifier gives it, and a join or a barrier fault the kind the
program's kinds of the pool's faults give it (`Prog.poolKinds`). Under the default kinds a join
fault is `ub`, and so is every barrier fault but one against the barrier's exit order, which is
`unsupported`, whatever the thread classifier. Kinds that make every barrier fault `ub` make that
one `ub` too; kinds that make a pool stuck at a strict barrier `unsupported` leave the others as
they were; kinds that make a bad join a defined error (`trap`) make its run end there, never
continued. Under the default kinds, the closures' condition on the pool's faults after undefined
behaviour (`NoPoolEndAfterUB`) is `NoUnsupportedBarAfterUB`; with every join and barrier fault `ub`
it always holds.
-/

namespace FVM.Tests.Concurrency.Pool.PostUB

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Concurrency.Pool.Toy

/-- One thread that stores at cell `9` of block `0`, which has four. -/
def bad : Cfg TM TM Nat Ctl Nat := start [[.st 9 1]]

/-- **The store faults**: the run of one move ends in the thread's error. -/
theorem bad_faults : ∃ L e, PostUB.FaultRun (ε := TErr) .stop prog (orc []) bad L .root (.err e) :=
  ⟨_, _, [], bad, _, _, .refl _, rfl, rfl⟩

/-- Truncation's run is a run of arbitrary continuation. -/
example : ∃ L f, PostUB.FaultRun (ε := TErr) .arb prog (orc []) bad L .root f :=
  let ⟨L, e, h⟩ := bad_faults; ⟨L, .err e, stop_arb h⟩

/-- Under a prefix-closed model (every run consistent), both rules report the fault. -/
example : PostUB.Reports (ε := TErr) .stop (fun _ : Run (Ev Nat Unit) => True) prog (orc []) bad ∧
    PostUB.Reports (ε := TErr) .arb (fun _ : Run (Ev Nat Unit) => True) prog (orc []) bad := by
  obtain ⟨L, e, h⟩ := bad_faults
  have hs : PostUB.Reports (ε := TErr) .stop (fun _ : Run (Ev Nat Unit) => True) prog (orc []) bad :=
    ⟨L, .root, .err e, rfl, h, trivial⟩
  exact ⟨hs, (rules_coincide (fun _ _ _ => trivial) prog (orc []) bad).mp hs⟩

/-- Under `stop`, reachability is the pool's. -/
example (k : Cfg TM TM Nat Ctl Nat) (l : List (Ev Nat Unit)) :
    PostUB.Reach (ε := TErr) .stop prog (orc []) bad l k [] ↔
      Reach prog (orc []) bad l k ∧ True := by
  rw [PostUB.Reach.stop_iff]; simp

/-- **Arbitrary continuation is sound** for every replacement of the toy's erroring steps: when
it reports no fault, a consistent run of the replacement is a fault-free run of the toy. -/
example (step' : Tid → Ctl → SemM TErr TM Nat (Next TM TM Ctl Nat)) (hR : prog.Repl step')
    (Mdl : RunModel (Ev Nat Unit)) (k₀ k : Cfg TM TM Nat Ctl Nat) (L : List (Ev Nat Unit))
    (hno : ¬ PostUB.Reports (ε := TErr) .arb Mdl prog (orc []) k₀)
    (h : Reach { prog with step := step' } (orc []) k₀ L k) (hm : Mdl (.fin L)) :
    Reach prog (orc []) k₀ L k :=
  (arb_sound hR (fun _ => rfl) hno).1 L k h hm


/-! ## Only UB is continued -/

/-- Under the toy's default classification (every error `ub`), the faulting store is continued: a
run of arbitrary continuation has thread `0`'s fault taken. -/
example : ∃ L k f, PostUB.Reach (ε := TErr) .arb prog (orc []) bad L k [(.root, f)] := by
  obtain ⟨L, e, l, k, l', k', hr, he, rfl⟩ := bad_faults
  exact ⟨_, _, .err e, .fault rfl rfl hr.toPostUB (fun _ h => by cases h) he⟩

/-- The toy with its errors classified as traps, defined failures. -/
def progT : Prog TM TM TErr Nat Ctl Nat Unit := { prog with kind := fun _ => .trap }

/-- The store faults in `progT` as in `prog`. -/
theorem badT_faults : ∃ L e, PostUB.FaultRun .stop progT (orc []) bad L .root (.err e) :=
  ⟨_, _, [], bad, _, _, .refl _, rfl, rfl⟩

/-- **A trap is never continued, nor a fault against a barrier's exit order**: every fault taken
under arbitrary continuation is a join fault or a barrier fault for another reason
(`PostUB.Reach.kind_ub`). -/
theorem progT_taken {po : POrc} {k₀ k : Cfg TM TM Nat Ctl Nat} {L : List (Ev Nat Unit)}
    {A : List (Tid × Fault TErr)} (h : PostUB.Reach .arb progT po k₀ L k A) :
    ∀ x ∈ A, (∃ t w, x.2 = .join t w) ∨ ∃ b why, why ≠ .exit ∧ x.2 = .bar b why := by
  rintro ⟨i, f⟩ hx
  have := h.kind_ub _ hx
  cases f with
  | err e => cases this
  | join t w => exact .inl ⟨t, w, rfl⟩
  | bar b why =>
    refine .inr ⟨b, why, ?_, rfl⟩
    rintro rfl
    cases this

/-- **The trap ends its run under arbitrary continuation**, as under truncation: the run with the
store's fault is a run of arbitrary continuation (`stop_arb`), and every such run ends in the
faulting move (`PostUB.FaultRun.arb_end`). -/
example : ∃ L e, PostUB.FaultRun .arb progT (orc []) bad L .root (.err e) ∧
    ∃ l k A l' k', PostUB.Reach .arb progT (orc []) bad l k A ∧
      MoveFault progT (orc []) k .root l' (.err e) k' ∧ L = l ++ l' := by
  obtain ⟨L, e, h⟩ := badT_faults
  exact ⟨L, e, stop_arb h, (stop_arb h).arb_end fun h => by cases h⟩

/-- `bad`'s one move is the store's error. -/
theorem badT_move :
    (match move progT (orc []) bad .root with
      | some (.ret _ (.error (.err _), _)) => true
      | _ => false) = true := by decide +kernel

/-- `bad`'s only thread is the main thread. -/
theorem bad_get {i : Tid} {th : Thr TM TM Nat Ctl Nat} (h : bad.get i = some th) : i = .root := by
  have := Cfg.get_id h
  have hm := Cfg.get_mem h
  simp [bad, start, startId] at hm
  rw [← this, hm]

/-- No move of `bad` goes on: the only thread's move is its error. -/
theorem badT_stuck {i : Tid} {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat Ctl Nat}
    (h : MoveOk progT (orc []) bad i l k) : False := by
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp h.cases.has
  obtain rfl := bad_get hth
  have := badT_move
  unfold MoveOk at h; rw [h] at this; simp at this

theorem reachT_bad {k₀ k : Cfg TM TM Nat Ctl Nat} {l : List (Ev Nat Unit)}
    (h : Reach progT (orc []) k₀ l k) (h₀ : k₀ = bad) : k = bad := by
  induction h with
  | refl => exact h₀
  | tail _ hs ih => subst ih; exact (badT_stuck hs).elim

/-- **A trap is not reported**, for every model: were every fault counted, the model that accepts
every run would report this trap, and `arb_sound`'s hypothesis would be false for `progT`. -/
theorem progT_no_ub (Mdl : RunModel (Ev Nat Unit)) : ¬ PostUB.Reports .arb Mdl progT (orc []) bad := by
  intro h
  obtain ⟨_, i, f, _, hk, ⟨l, k, l', k', hr, he, -⟩, -⟩ := h.first_ub
  cases reachT_bad hr rfl
  obtain ⟨hi, -⟩ := move_tags he
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hi
  obtain rfl := bad_get hth
  cases f with
  | err e => cases hk
  | join t => have := badT_move; unfold MoveFault at he; rw [he] at this; simp at this
  | bar b why => have := badT_move; unfold MoveFault at he; rw [he] at this; simp at this

/-- **So arbitrary continuation is sound for `progT`**, for every model: a consistent run of a
replacement (the program itself here: it has no UB to replace) that ends in a fault ends in a trap
of the program. -/
example (Mdl : RunModel (Ev Nat Unit)) (L : List (Ev Nat Unit)) (i : Tid) (f : Fault TErr)
    (h : PostUB.FaultRun .stop { progT with step := progT.step } (orc []) bad L i f) (hm : Mdl (.fin L)) :
    f.kind progT.kind progT.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop progT (orc []) bad L i f :=
  (arb_sound (fun _ _ _ _ => .inl rfl) (fun _ => rfl) (progT_no_ub Mdl)).2 L i f h hm

/-! ## A concrete replacement of the erroring store -/

/-- The toy with its erroring steps ending at the next instruction instead. -/
def skipBad : Tid → Ctl → SemM TErr TM Nat (Next TM TM Ctl Nat) :=
  prog.replWith fun _ c _ => .cont c.next

/-- **Arbitrary continuation is sound for the replacement that skips the erroring store**: when it
reports no fault for a model, a consistent run of the replacement is a run of the toy. -/
example (Mdl : RunModel (Ev Nat Unit)) (k₀ k : Cfg TM TM Nat Ctl Nat) (L : List (Ev Nat Unit))
    (hno : ¬ PostUB.Reports (ε := TErr) .arb Mdl prog (orc []) k₀)
    (h : Reach { prog with step := skipBad } (orc []) k₀ L k) (hm : Mdl (.fin L)) :
    Reach prog (orc []) k₀ L k :=
  (arb_sound (prog.replWith_repl _) (fun _ => rfl) hno).1 L k h hm

/-- The replacement does skip the store: from `bad`, its one move goes on. -/
example : ∃ l k, MoveOk { prog with step := skipBad } (orc []) bad .root l k := by
  have : (match move { prog with step := skipBad } (orc []) bad .root with
      | some (.ret _ (.ok (), _)) => true
      | _ => false) = true := by decide +kernel
  split at this
  · rename_i l k h; exact ⟨l, k, h⟩
  · cases this

/-! ## Runs with a fault are not closed under re-interleaving -/

section Reinterleave

/-! ## The concrete program -/

/-- The main thread spawns a child that emits `0`, then stores out of bounds (cell 9 of 4). -/
def code0 : List Ins := [.spawn 2 [.out 0], .st 9 1]

/-- The main thread alone, at `code0`. -/
def k₀ : Cfg TM TM Nat Ctl Nat := start [code0]

/-- The schedule: the spawn, then the child's `out`, then the parent's faulting store. -/
def po2 : POrc := orc [0, 1, 0]

/-- The log and the faulting thread of a run that ends in a thread's error. -/
def faultLog : T (Ev Nat Unit) ((Nat × Cfg TM TM Nat Ctl Nat) ⊕ Out TM TM TErr Nat Ctl Nat) →
    Option (List (Ev Nat Unit) × Tid)
  | .ret l (.inr (.error (i, .err _), _)) => some (l, i)
  | _ => none

/-- The log of the run with the fault: the spawn, then the child's event. -/
def L : List (Ev Nat Unit) := [([], .spawn [0]), ([0], .ev 0)]
/-- Its re-interleaving with the child's event first. -/
def L' : List (Ev Nat Unit) := [([0], .ev 0), ([], .spawn [0])]

theorem run_fault : faultLog (runN prog po2 3 (0, k₀)) = some (L, .root) := by decide +kernel

theorem faultRun_L : ∃ e, PostUB.FaultRun (ε := TErr) .stop prog po2 k₀ L .root (.err e) := by
  have h := run_fault
  cases hr : runN prog po2 3 (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound prog po2 k₀ 0 3 l r hr
    match r, hs, h with
    | .inr (.error (i, .err e), k'), hs, h =>
      simp only [faultLog, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨e, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inr (.error (_, .join _ _), _), _, h => simp [faultLog] at h
    | .inr (.error (_, .bar _ _), _), _, h => simp [faultLog] at h
    | .inl _, _, h => simp [faultLog] at h
    | .inr (.ok (), _), _, h => simp [faultLog] at h

theorem same : SameThreads Prod.fst L L' := by
  intro t
  by_cases h0 : t = []
  · subst h0; decide
  · by_cases h1 : t = [0]
    · subst h1; decide
    · simp [projThr, L, L', Ne.symm h0, Ne.symm h1]

/-- The child does not exist at the start. -/
theorem k₀_has_child : k₀.has [0] = false := by decide

theorem no_run_L' (i : Tid) (f : Fault TErr) : ¬ PostUB.FaultRun .arb prog po2 k₀ L' i f := by
  rintro ⟨A, hr, -⟩
  generalize hL : L' = M at hr
  cases hr with
  | reach hr =>
    have := hr.head_has.2 ([0], .ev 0) (by rw [← hL]; rfl)
    rw [k₀_has_child] at this; cases this
  | @ends l l' k k' A j g hr _ he =>
    -- the run before the faulting move is empty or starts with the child's event
    have hh := hr.head_has
    obtain ⟨hj, ht, -⟩ := move_tags he
    have hfirst : (l ++ l').head? = some ([0], PoolEv.ev 0) := by rw [← hL]; rfl
    cases l with
    | cons a l =>
      have ha : a = ([0], .ev 0) := by simpa using hfirst
      have := hh.2 a rfl
      rw [ha, k₀_has_child] at this; cases this
    | nil =>
      simp only [List.nil_append] at hfirst
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hfirst
      have hj' : j = [0] := (ht _ (List.mem_cons_self ..)).symm
      rw [hj', hh.1 rfl, k₀_has_child] at hj; cases hj

/-- **The pool's runs with a fault are not closed under re-interleaving** (`SameThreads`): the
child's event may move before its `spawn`. -/
theorem not_closed : ¬ ReinterleaveClosed (ε := TErr) (SameThreads Prod.fst) prog po2 k₀ := by
  intro h
  obtain ⟨e, hf⟩ := faultRun_L
  obtain ⟨i', f', -, hf'⟩ := h L L' .root (.err e) rfl (stop_arb hf) same
  exact no_run_L' i' f' hf'

/-- Both rules report this fault for the model that accepts every run (`rules_coincide`), though
the closure under re-interleaving fails. -/
example : PostUB.Reports (ε := TErr) .stop (fun _ : Run (Ev Nat Unit) => True) prog po2 k₀ := by
  obtain ⟨e, hf⟩ := faultRun_L
  exact ⟨L, .root, .err e, rfl, hf, trivial⟩


end Reinterleave

/-- The identity is a relation the runs with a fault are closed under, and under which a
prefix-closed model is prefix-reachable: `rules_coincide'` with it is `rules_coincide`. -/
example : PostUB.Reports (ε := TErr) .arb (fun _ : Run (Ev Nat Unit) => True) prog (orc []) bad := by
  obtain ⟨L, e, h⟩ := bad_faults
  exact (rules_coincide' (PrefixReachableBy.eq_iff.mpr fun _ _ _ => trivial)
    ReinterleaveClosed.eq).mp ⟨L, .root, .err e, rfl, h, trivial⟩

/-! ## Only UB is reported: a program that spawns, joins and exits

The main thread spawns a child, stores the message `1`, joins the child and returns, which exits
the process with the child's result: a fault of kind `trap`, as an instance's process ends when its
main thread returns. The child reads the memory, emits what it read, and has UB if it read `0`, on
the interleavings where it runs before the store. -/

/-- The errors: the process's exit with a code (a defined end) and undefined behaviour. -/
inductive XErr where
  /-- the process exits with code `c` -/
  | exit (c : Nat)
  /-- undefined behaviour -/
  | ub
  deriving DecidableEq

/-- The exit is a defined end (`trap`, as an instance classifies an exit); `ub` is UB. -/
def XErr.kind : XErr → ErrKind
  | .exit _ => .trap
  | .ub => .ub

/-- The controls: the main thread's steps, and the child's one. -/
inductive XC where
  /-- the main thread spawns the child -/
  | spawn
  /-- the main thread stores the message -/
  | store
  /-- the main thread joins the child -/
  | join
  /-- the main thread returns `r`, which exits the process -/
  | ret (r : Nat)
  /-- the child reads the message -/
  | child

/-- One step: `spawn`, the `store` of the message, the `join` of the child (`[0]`), the `ret`urn
that exits, and the child's read, which has UB if it reads `0`. -/
def xstep (_ : Tid) (c : XC) : SemM XErr Nat Nat (Next Nat Nat XC Nat) :=
  fun _ => ExceptT.mk fun s => match c with
    | .spawn => T.ret [] (.ok (.spawn .child 0 fun _ => .store), s)
    | .store => T.ret [] (.ok (.cont .join), 1)
    | .join => T.ret [] (.ok (.block (.join [0] .ret)), s)
    | .ret r => T.ret [] (.error (.exit r), s)
    | .child => T.ret [s] (if s = 0 then .error .ub else .ok (.done s), s)

/-- The program, its exit a `trap`. -/
def xprog : Prog Nat Nat XErr Nat XC Nat Unit :=
  { L := Lens.self Nat, step := xstep, kind := XErr.kind }

/-- The main thread alone, the memory `0`. -/
def xk₀ : Cfg Nat Nat Nat XC Nat := Cfg.init 0 0 .spawn

/-- The zero oracles (the program reads none; the schedule is not part of reachability). -/
def xpo : POrc := ⟨fun _ => Orc.zero, fun _ => 0⟩

/-- **The model**: no thread emits `0`, so the child sees the store. Every UB run is rejected, the
run that exits is not. -/
def seen : RunModel (Ev Nat Unit)
  | .fin L => ∀ j, (j, PoolEv.ev 0) ∉ L
  | .inf _ => True

/-- The log of the run that exits: the spawn, the child's read of `1`, the join. -/
def Lx : List (Ev Nat Unit) := [([], .spawn [0]), ([0], .ev 1), ([], .join [0])]

/-- **The run that exits**: spawn, store, the child's read, the join (a silent block, then the
wake-up), then the return's exit. -/
theorem exit_run : PostUB.FaultRun .stop xprog xpo xk₀ Lx .root (.err (.exit 1)) := by
  have h1 := Reach.tail (Reach.refl (p := xprog) (po := xpo) xk₀) (i := .root)
    (l' := [([], .spawn [0])]) rfl
  have h2 := Reach.tail h1 (i := .root) (l' := []) rfl
  have h3 := Reach.tail h2 (i := [0]) (l' := [([0], .ev 1)]) rfl
  have h4 := Reach.tail h3 (i := .root) (l' := []) rfl
  have h5 := Reach.tail h4 (i := .root) (l' := [([], .join [0])]) rfl
  exact ⟨_, _, [], _, h5, rfl, rfl⟩

/-- **The UB run**: the child reads before the store. -/
theorem ub_run : PostUB.FaultRun .stop xprog xpo xk₀ [([], .spawn [0]), ([0], .ev 0)] [0] (.err .ub) := by
  have h1 := Reach.tail (Reach.refl (p := xprog) (po := xpo) xk₀) (i := .root)
    (l' := [([], .spawn [0])]) rfl
  exact ⟨_, _, _, _, h1, rfl, rfl⟩

/-- The main thread's statuses, with whether the child has been joined or detached. -/
def MainOk : Status Nat XC Nat → Bool → Prop
  | .run .store, j | .run .join, j => j = false
  | .blocked (.join t f), j => t = [0] ∧ j = false ∧ ∀ r, f r = .ret r
  | .run (.ret _), _ => True
  | _, _ => False

/-- The child's statuses. -/
def ChildOk : Status Nat XC Nat → Prop
  | .run .child => True
  | .done _ => True
  | _ => False

/-- The configurations reached from `xk₀`: the main thread alone before its spawn, or the main
thread (`root`, one child spawned) and the child (`[0]`). -/
def XOk (k : Cfg Nat Nat Nat XC Nat) : Prop :=
  (∃ a, k.thr = [a] ∧ a.id = .root ∧ a.kids = 0 ∧ a.status = .run .spawn) ∨
    ∃ a b, k.thr = [a, b] ∧ a.id = .root ∧ a.kids = 1 ∧ b.id = [0] ∧
      MainOk a.status (b.joined || b.detached) ∧ ChildOk b.status

/-- The start is such a configuration. -/
theorem xok_init : XOk xk₀ := .inl ⟨_, rfl, rfl, rfl, rfl⟩

theorem mem_two {α : Type} {x a b : α} (h : x ∈ [a, b]) : x = a ∨ x = b := by simpa using h

/-- In such a configuration, the thread found is the main thread or the child. -/
theorem xget {m : Nat} {ts : List (Thr Nat Nat Nat XC Nat)} {bs : List Bar} {rs : List Rdv}
    {i : Tid} {th : Thr Nat Nat Nat XC Nat}
    (h : ({ mem := m, thr := ts, bars := bs, rdvs := rs } : Cfg Nat Nat Nat XC Nat).get i =
      some th) :
    th ∈ ts ∧ th.id = i :=
  ⟨Cfg.get_mem h, Cfg.get_id h⟩

/-- A step of the first of two threads that spawns nothing: its new entry, the other kept. -/
theorem after_fst {mem : Nat} {bs : List Bar} {rs : List Rdv} {a b : Thr Nat Nat Nat XC Nat}
    {i : Tid} (hid : a.id = i) (hb : b.id ≠ i) (l : List Nat) (s' : Nat) (nx : Next Nat Nat XC Nat)
    (hc : nx.child (E := Nat) a.next = []) :
    (({ mem := mem, thr := [a, b], bars := bs, rdvs := rs } : Cfg Nat Nat Nat XC Nat).after xprog
        i a l s' nx).thr =
      [{ a with kids := nx.kids a.kids, st := s', hist := a.hist ++ l, status := nx.status a.next },
        b] := by
  simp [Cfg.after, Cfg.save, Cfg.upd, hid, hb, hc]

/-- A step of the second of two threads that spawns nothing. -/
theorem after_snd {mem : Nat} {bs : List Bar} {rs : List Rdv} {a b : Thr Nat Nat Nat XC Nat}
    {i : Tid} (hid : b.id = i) (ha : a.id ≠ i) (l : List Nat) (s' : Nat) (nx : Next Nat Nat XC Nat)
    (hc : nx.child (E := Nat) b.next = []) :
    (({ mem := mem, thr := [a, b], bars := bs, rdvs := rs } : Cfg Nat Nat Nat XC Nat).after xprog
        i b l s' nx).thr =
      [a, { b with kids := nx.kids b.kids, st := s', hist := b.hist ++ l,
                   status := nx.status b.next }] := by
  simp [Cfg.after, Cfg.save, Cfg.upd, hid, ha, hc]

/-- The main thread's join of the child. -/
theorem wake_two {mem : Nat} {bs : List Bar} {rs : List Rdv} {a b : Thr Nat Nat Nat XC Nat}
    (ha : a.id = .root) (hb : b.id = [0]) (c : XC) :
    (({ mem := mem, thr := [a, b], bars := bs, rdvs := rs } : Cfg Nat Nat Nat XC Nat).wake .root
        [0] a b c).thr =
      [{ a with status := .run c }, { b with joined := true }] := by
  simp [Cfg.wake, Cfg.upd, ha, hb, Tid.root]

/-- Every move keeps it: the child is spawned once, the main thread blocks on the child only
before joining it, and only the main thread blocks. -/
theorem xok_step {k k' : Cfg Nat Nat Nat XC Nat} {i : Tid} {l : List (Ev Nat Unit)}
    (hk : XOk k) (h : MoveOk xprog xpo k i l k') : XOk k' := by
  obtain ⟨mem, thr⟩ := k
  rcases hk with ⟨a, rfl, hai, hak, ha⟩ | ⟨a, b, rfl, hai, hak, hbi, ha, hb⟩
  · rcases h.cases with @⟨th, c, l₁, nx, s', hth, hst, hrun, hf⟩ | @⟨th, u, t, f, r, hth, hst⟩ |
      @⟨th, q, c, hth, hst⟩ | ⟨hth, hst, -⟩ | ⟨hth, hst, -⟩
    · obtain ⟨hm, hid⟩ := xget hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [ha] at hst; cases hst
      simp [xprog, xstep, SemM.run] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      obtain rfl := hid
      refine .inr ⟨_, _, rfl, ?_, ?_, ?_, ?_, trivial⟩
      · simp [hai]
      · simp [Next.kids, hak]
      · simp [Thr.next, Tid.child, hai, hak, Tid.root]
      · simp [Next.status, MainOk]
    · obtain ⟨hm, -⟩ := xget hth
      simp only [List.mem_singleton] at hm; subst hm; rw [ha] at hst; cases hst
    · obtain ⟨hm, -⟩ := xget hth
      simp only [List.mem_singleton] at hm; subst hm; rw [ha] at hst; cases hst
    · obtain ⟨hm, -⟩ := xget hth
      simp only [List.mem_singleton] at hm; subst hm; rw [ha] at hst; cases hst
    · obtain ⟨hm, -⟩ := xget hth
      simp only [List.mem_singleton] at hm; subst hm; rw [ha] at hst; cases hst
  · have hab : a.id ≠ b.id := by rw [hai, hbi]; simp [Tid.root]
    rcases h.cases with @⟨th, c, l₁, nx, s', hth, hst, hrun, hf⟩ |
      @⟨th, u, t, f, r, hth, hst, hu, hus, hj⟩ | @⟨th, q, c, hth, hst⟩ | ⟨hth, hst, -⟩ |
      ⟨hth, hst, -⟩
    · obtain ⟨hm, hid⟩ := xget hth
      rcases mem_two hm with rfl | rfl
      · rw [hst] at ha
        have hbi' : b.id ≠ i := by rw [hbi, ← hid, hai]; simp [Tid.root]
        cases c with
        | store =>
          simp [xprog, xstep, SemM.run] at hrun
          obtain ⟨rfl, rfl, rfl⟩ := hrun
          refine .inr ⟨_, _, after_fst hid hbi' _ _ _ (by simp [Next.child]), ?_, ?_, hbi, ?_, hb⟩
          all_goals simp_all [Next.kids, Next.status, MainOk]
        | join =>
          simp [xprog, xstep, SemM.run] at hrun
          obtain ⟨rfl, rfl, rfl⟩ := hrun
          refine .inr ⟨_, _, after_fst hid hbi' _ _ _ (by simp [Next.child]), ?_, ?_, hbi, ?_, hb⟩
          all_goals simp_all [Next.kids, Next.status, MainOk]
        | ret r => simp [xprog, xstep, SemM.run] at hrun
        | spawn => cases ha
        | child => cases ha
      · rw [hst] at hb
        have hai' : a.id ≠ i := by rw [hai, ← hid, hbi]; simp [Tid.root]
        cases c with
        | child =>
          simp [xprog, xstep, SemM.run] at hrun
          split at hrun
          · simp at hrun
          · simp at hrun
            obtain ⟨rfl, rfl, rfl⟩ := hrun
            refine .inr ⟨_, _, after_snd hid hai' _ _ _ (by simp [Next.child]), hai, hak, hbi, ha,
              trivial⟩
        | _ => cases hb
    · obtain ⟨hm, hid⟩ := xget hth
      obtain ⟨hmu, hidu⟩ := xget hu
      rcases mem_two hm with rfl | rfl
      · rw [hst] at ha
        obtain ⟨rfl, hj', hf⟩ := ha
        obtain rfl : i = .root := hid.symm.trans hai
        rcases mem_two hmu with rfl | rfl
        · exact absurd (hidu.symm.trans hai) (by simp [Tid.root])
        · refine .inr ⟨_, _, wake_two hai hbi (f r), hai, hak, hbi, by simp [hf, MainOk], ?_⟩
          show ChildOk u.status
          rw [hus]; trivial
      · rw [hst] at hb; cases hb
    · obtain ⟨hm, -⟩ := xget hth
      rcases mem_two hm with rfl | rfl
      · rw [hst] at ha; cases ha
      · rw [hst] at hb; cases hb
    · obtain ⟨hm, -⟩ := xget hth
      rcases mem_two hm with rfl | rfl
      · rw [hst] at ha; cases ha
      · rw [hst] at hb; cases hb
    · obtain ⟨hm, -⟩ := xget hth
      rcases mem_two hm with rfl | rfl
      · rw [hst] at ha; cases ha
      · rw [hst] at hb; cases hb

/-- Every reachable configuration is such a configuration. -/
theorem xok_reach {k₀ k : Cfg Nat Nat Nat XC Nat} {l : List (Ev Nat Unit)} (h₀ : XOk k₀)
    (h : Reach xprog xpo k₀ l k) : XOk k := by
  induction h with
  | refl => exact h₀
  | tail _ hs ih => exact xok_step ih hs

/-- **A `ub` fault from such a configuration emits `0`**: it is the child's read of `0` (no join
faults: the child exists, is not joined or detached, and no other thread waits to join it while
the main thread joins it). -/
theorem xok_ub {k k' : Cfg Nat Nat Nat XC Nat} {i : Tid} {l : List (Ev Nat Unit)} {f : Fault XErr}
    (hk : XOk k) (h : MoveFault xprog xpo k i l f k')
    (hu : f.kind xprog.kind xprog.poolKinds = .ub) :
    (i, PoolEv.ev 0) ∈ l := by
  obtain ⟨mem, thr, bars, rdvs⟩ := k
  obtain ⟨hi, -⟩ := move_tags h
  obtain ⟨th, hth⟩ := Cfg.has_iff.mp hi
  obtain ⟨hm, hid⟩ := xget hth
  unfold MoveFault move at h
  rw [hth] at h
  dsimp only at h
  rcases hk with ⟨a, rfl, hai, hak, ha⟩ | ⟨a, b, rfl, hai, hak, hbi, ha, hb⟩
  · simp only [List.mem_singleton] at hm; subst hm
    simp [ha, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer, Next.fault] at h
  · rcases mem_two hm with rfl | rfl
    · cases hsa : th.status with
      | run c =>
        rw [hsa] at ha
        cases c with
        | ret r =>
          simp [hsa, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer] at h
          obtain ⟨-, rfl, -⟩ := h
          cases hu
        | store => simp [hsa, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer, Next.fault] at h
        | join =>
          simp only [hsa, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer, Next.fault] at h
          have hne : ([0] : Tid) ≠ i := by rw [← hid, hai]; simp [Tid.root]
          simp [hne] at h
        | spawn => cases ha
        | child => cases ha
      | done r => rw [hsa] at ha; cases ha
      | blocked w =>
        rw [hsa] at ha
        cases w with
        | join t g =>
          obtain ⟨rfl, hjd, -⟩ := ha
          obtain ⟨hj, hd⟩ := Bool.or_eq_false_iff.mp hjd
          have hgb :
              ({ mem := mem, thr := [th, b], bars := bars, rdvs := rdvs } :
                  Cfg Nat Nat Nat XC Nat).get [0] = some b := by
            simp [Cfg.get, hai, hbi, Tid.root]
          cases hsb : b.status with
          | done r => simp [hsa, hsb, hj, hd, Cfg.resume, hgb] at h
          | run c =>
            -- the child runs, so no other thread waits to join it
            have hnp : ¬ ({ mem := mem, thr := [th, b], bars := bars, rdvs := rdvs } :
                Cfg Nat Nat Nat XC Nat).joinPending [0] = true := fun hp => by
              obtain ⟨x, y, u, v, hxy, hu, hv, hju, hjv⟩ := Cfg.joinPending_iff.mp hp
              obtain ⟨hum, hux⟩ := xget hu
              obtain ⟨hvm, hvy⟩ := xget hv
              rcases mem_two hum with rfl | rfl <;> rcases mem_two hvm with rfl | rfl
              · exact hxy (hux.symm.trans hvy)
              all_goals simp [hsb, Status.joins] at hju hjv
            simp [hsa, hsb, hd, Cfg.resume, hgb, hnp] at h
          | blocked w => rw [hsb] at hb; cases hb
        | cond q c => cases ha
        | bar r => cases ha
        | detach t c => cases ha
    · cases hsb : th.status with
      | run c =>
        rw [hsb] at hb
        cases c with
        | child =>
          by_cases hm0 : mem = 0
          · subst hm0
            simp [hsb, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer, Cfg.stateOf, Lens.self] at h
            obtain ⟨rfl, -, -⟩ := h
            simp [tagEv]
          · simp [hm0, hsb, xprog, xstep, SemM.run, Cfg.answerT, Cfg.answer, Cfg.stateOf,
              Lens.self, Next.fault] at h
        | _ => cases hb
      | done r => simp [hsb] at h
      | blocked w => rw [hsb] at hb; cases hb

/-- **The program reports no UB for the model**, though one of its interleavings has UB
(`ub_run`) and the run that exits is consistent (`exit_run`). -/
theorem xno : ¬ PostUB.Reports .arb seen xprog xpo xk₀ := by
  intro h
  obtain ⟨L₁, i, f, R, hk, ⟨l, k, l', k', hr, he, rfl⟩, hm⟩ := h.first_ub
  exact hm i (by simp [xok_ub (xok_reach xok_init hr) he hk])

/-- The run that exits is consistent: were every fault counted, it would be a report, and
`arb_sound` would say nothing about this program. -/
theorem seen_exit : seen (.fin Lx) := by
  intro j h; simp [Lx] at h

/-- **Arbitrary continuation is sound for this program**: a consistent run of the
replacement that ends the child's UB step in `done 0` and ends in a fault is the program's run, its
fault the exit. -/
example : ∀ L i f,
    PostUB.FaultRun .stop { xprog with step := xprog.replWith fun _ _ _ => .done 0 } xpo xk₀ L i f →
    seen (.fin L) →
      f.kind xprog.kind xprog.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop xprog xpo xk₀ L i f :=
  (arb_sound (xprog.replWith_repl _) (fun _ => rfl) xno).2

/-! ## The kind of a fault -/

-- under a classifier that calls every error a trap, a join fault is still `ub` under the default
-- kinds of the pool's faults, and so is a barrier fault
#guard (Fault.join (ε := TErr) [0] .absent).kind (fun _ => .trap) {} = .ub
#guard (Fault.bar (ε := TErr) [1] .absent).kind (fun _ => .trap) {} = .ub
-- but for a fault against a barrier's exit order, `unsupported` by default under every thread
-- classifier, even one that calls every error `ub`: the run leaves what the model describes
#guard (Fault.bar (ε := TErr) [1] .exit).kind (fun _ => .trap) {} = .unsupported
#guard (Fault.bar (ε := TErr) [1] .exit).kind (fun _ => .ub) {} = .unsupported
#guard (Fault.bar (ε := TErr) [1] .diverge).kind (fun _ => .ub) {} = .ub
-- a program that gives no kinds of the pool's faults has the defaults: a join fault is `ub`
-- whatever its reason, and of the barrier faults only the breach of exit order is not
#guard [JoinFail.self, .absent, .joined, .detached, .pending].all
  (fun why => (Fault.join (ε := TErr) [0] why).kind prog.kind prog.poolKinds == .ub)
#guard [BarFail.absent, .gone, .diverge, .exit, .stuck, .count].map
    (fun why => (Fault.bar (ε := TErr) [1] why).kind prog.kind prog.poolKinds) =
  [.ub, .ub, .ub, .unsupported, .ub, .ub]
-- a thread error has its classifier's kind: the toy memory's, every error a trap (`progT`), or the
-- default `ub` of `prog`
#guard (Fault.err TErr.oom).kind TErr.kind {} = .exhausted
#guard (Fault.err TErr.trap).kind progT.kind progT.poolKinds = .trap
#guard (Fault.err TErr.oom).kind prog.kind prog.poolKinds = .ub

/-- A program that gives no kinds of the pool's faults has the defaults. -/
example : prog.poolKinds = {} := rfl

/-- The named defaults are the fields' defaults: `PoolKinds.default` is `{}`, its join kind
`JoinFail.defaultKind` and its barrier kind `BarFail.defaultKind`. -/
example : PoolKinds.default = {} := rfl
example : PoolKinds.default.join = JoinFail.defaultKind := rfl
example : PoolKinds.default.bar = BarFail.defaultKind := rfl
example : prog.poolKinds = .default := rfl

/-- A program that gives no thread classifier has FVM's default, every error `ub`. -/
example : prog.kind = Prog.defaultKind := rfl

/-- **Under the default kinds, a fault against a barrier's exit order is never of kind `ub`**,
whatever the thread classifier (`Fault.kind_eq_ub_iff`), so arbitrary continuation never takes it:
it ends its run (`PostUB.FaultRun.arb_end`). -/
example (κ : TErr → ErrKind) (b : Tid) : (Fault.bar b .exit).kind κ {} ≠ .ub :=
  fun h => absurd ((Fault.kind_eq_ub_iff.mp h).2.2 b .exit rfl) (by decide)

/-- **Under the default kinds, every other barrier fault is of kind `ub`** (`Fault.kind_bar`,
`BarFail.defaultKind_eq_ub_iff`), **and so is a join fault** (`Fault.kind_join`). -/
example (κ : TErr → ErrKind) (b : Tid) (why : BarFail) (h : why ≠ .exit) :
    (Fault.bar b why).kind κ {} = .ub := by
  rw [Fault.kind_bar, BarFail.defaultKind_eq_ub_iff]
  exact h

example (κ : TErr → ErrKind) (t : Tid) (why : JoinFail) :
    (Fault.join t why).kind κ .default = .ub :=
  Fault.kind_join

/-- With every thread error of kind `ub`, every fault is, but one against a barrier's exit order
under the default kinds (`Fault.kind_ub`). -/
example (f : Fault TErr) (hf : ∀ b, f ≠ .bar b .exit) : f.kind prog.kind prog.poolKinds = .ub :=
  Fault.kind_ub (fun _ => rfl) f fun hne => by
    cases f with
    | err e => exact absurd rfl (hne e)
    | join _ _ => rfl
    | bar b why => exact BarFail.defaultKind_eq_ub_iff.mpr fun hw => hf b (by rw [hw])

/-! ## A language's kinds of the pool's faults -/

/-- The toy, for a language whose definition makes a breach of a barrier's exit order undefined
behaviour: every barrier fault is of kind `ub`. -/
def progU : Prog TM TM TErr Nat Ctl Nat Unit := { prog with poolKinds := { bar := fun _ => .ub } }

/-- The toy, for a language whose definition leaves what a pool stuck at a strict barrier does to
what the model does not describe: that fault is `unsupported`, every other barrier fault has the
default's kind. -/
def progS : Prog TM TM TErr Nat Ctl Nat Unit :=
  { prog with
    poolKinds := { bar := fun why => if why = .stuck then .unsupported else why.defaultKind } }

/-- The toy, for a language whose definition makes a bad join a defined error, which ends the run:
a join fault is of kind `trap`. -/
def progJ : Prog TM TM TErr Nat Ctl Nat Unit :=
  { prog with poolKinds := { join := fun _ => .trap } }

/-- The toy, for a language whose definition makes a join of the joining thread itself a defined
error and leaves every other bad join or detach undefined: the kind of a join fault is read by its
reason. -/
def progJS : Prog TM TM TErr Nat Ctl Nat Unit :=
  { prog with poolKinds := { join := fun | .self => .trap | _ => .ub } }

-- under `progU`, a breach of exit order is `ub` like every other barrier fault
#guard (Fault.bar (ε := TErr) [1] .exit).kind progU.kind progU.poolKinds = .ub
#guard [BarFail.absent, .gone, .diverge, .exit, .stuck, .count].all
  (fun why => (Fault.bar (ε := TErr) [1] why).kind progU.kind progU.poolKinds == .ub)
-- under `progS`, a stuck pool is `unsupported`, a breach of exit order stays `unsupported`, and
-- the others stay `ub`
#guard [BarFail.absent, .gone, .diverge, .exit, .stuck, .count].map
    (fun why => (Fault.bar (ε := TErr) [1] why).kind progS.kind progS.poolKinds) =
  [.ub, .ub, .ub, .unsupported, .unsupported, .ub]
-- under `progJ`, a join fault is a `trap`, and the barrier faults keep the default's kinds
#guard (Fault.join (ε := TErr) [0] .absent).kind progJ.kind progJ.poolKinds = .trap
-- under `progJS`, a self-join is a `trap` and every other join fault stays `ub`
#guard [JoinFail.self, .absent, .joined, .detached].map
    (fun why => (Fault.join (ε := TErr) [0] why).kind progJS.kind progJS.poolKinds) =
  [.trap, .ub, .ub, .ub]
#guard (Fault.bar (ε := TErr) [1] .diverge).kind progJ.kind progJ.poolKinds = .ub

/-- The main thread joins the thread its register `1` names, itself: a bad join. -/
def selfJoin : Cfg TM TM Nat Ctl Nat := start [[.join 0 1]]

-- Its run ends in the join fault, the same run under both programs (no move reads the kinds): of
-- kind `ub` by default, `trap` under `progJ`.
#guard (match run prog (orc []) selfJoin, run progJ (orc []) selfJoin with
  | .ret l (.error (i, f), _), .ret l' (.error (i', f'), _) =>
    l == l' && i == i' && f == .join .root .self && f' == f &&
      f.kind prog.kind prog.poolKinds == .ub && f.kind progJ.kind progJ.poolKinds == .trap
  | _, _ => false)

/-- **Under `progJ`, a bad join is never continued**: every fault taken under arbitrary continuation
is of kind `ub` (`PostUB.Reach.kind_ub`), and a join fault is a `trap`, so a run with a bad join ends
there (`PostUB.FaultRun.arb_end`). -/
theorem progJ_taken {po : POrc} {k₀ k : Cfg TM TM Nat Ctl Nat} {L : List (Ev Nat Unit)}
    {A : List (Tid × Fault TErr)} (h : PostUB.Reach .arb progJ po k₀ L k A) :
    ∀ x ∈ A, ∀ t w, x.2 ≠ .join t w := by
  rintro ⟨i, f⟩ hx t w rfl
  have hk : ErrKind.trap = .ub := h.kind_ub _ hx
  cases hk

/-- **A fault is of kind `ub` exactly when its kinds say so** (`Fault.kind_eq_ub_iff`): under
`progU`, a breach of exit order is. -/
example (b : Tid) : (Fault.bar (ε := TErr) b .exit).kind progU.kind progU.poolKinds = .ub :=
  Fault.kind_eq_ub_iff.mpr ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

/-- With every thread error, join fault and barrier fault of kind `ub`, every fault is
(`Fault.kind_ub`). -/
example (f : Fault TErr) : f.kind progU.kind progU.poolKinds = .ub :=
  Fault.kind_ub (fun _ => rfl) f fun hne => by
    cases f with
    | err e => exact absurd rfl (hne e)
    | _ => rfl

/-- **Under kinds that make every join and barrier fault `ub`, the closures' condition on the pool's
faults after undefined behaviour always holds** (`NoPoolEndAfterUB.of_kinds_ub`), from any
start. -/
example (po : POrc) (k₀ : Cfg TM TM Nat Ctl Nat) : NoPoolEndAfterUB progU po k₀ :=
  NoPoolEndAfterUB.of_kinds_ub (fun _ => rfl) fun _ => rfl

/-- **Under the default kinds, it is `NoUnsupportedBarAfterUB`** (`noPoolEndAfterUB_default_iff`).
-/
example (po : POrc) (k₀ : Cfg TM TM Nat Ctl Nat) :
    NoPoolEndAfterUB prog po k₀ ↔ NoUnsupportedBarAfterUB prog po k₀ :=
  noPoolEndAfterUB_default_iff rfl

/-- Not under `progJS`, whose self-join is a `trap`: the default form asks for the defaults. -/
example : progJS.poolKinds ≠ .default := fun h =>
  absurd (congrArg (fun π => π.join .self) h) (by decide)

end FVM.Tests.Concurrency.Pool.PostUB
