import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Concurrency.Model.SC
import FVM.Libraries.Memory.WeakModels.Infinite
import FVM.Tests.Concurrency.PoolGraph.Reach
import FVM.Libraries.Memory.Binding.Pool

/-!
# Tests of `FVM.Libraries.Memory.Binding.Basic`

The `TruncExact` corollary of `logCons_prefixReachable` on the spawn-and-join log of the
`PoolGraph.Reach` tests (a log that lists thread `2`'s join and its read of `x = 1` before thread
`1` spawns `3` and writes `x := 1`).

Decoder completeness is label-level: a binding whose only request is an allocation, answered by a
counter with no access, is lawful (`bA_lawful`), though the decoder cannot reach every address;
one whose error depends on the choice is not (`err_indep`).
A binding that reads every pool thread as the model's thread `0` maps the threads `spawn` and
`join` name too. The toy bindings are tested in `FVM.Tests.Memory.Binding.Toy` and `.Pool`.

**Waking a waiting thread** (`Binding.wake`, `Lawful.wake_ok`): the allocation binding whose
wake-up test says whether the next address is one the thread waits for is lawful (`bAw_lawful`);
in `waitP` the main thread spawns a thread, waits for an address at least `1`, is woken once the
other thread has allocated `0`, allocates `1` and ends with it (`waitP_wakes`). The same binding
with a test that always says no is not lawful (`bAn_not_lawful`), and the main thread stays blocked
(`waitP_blocks`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Basic

open FVM.Concurrency FVM.Tests.Concurrency.Graph
  FVM.Tests.Concurrency.PoolGraph.Reach

/-- SC as a split model at the litmus labels. -/
abbrev scS : SplitModel Unit Nat Nat Empty := SC.split .forbidden

/-- **The `TruncExact` corollary**: SC's log image is prefix-reachable, so the log that reads
before its write has a re-interleaving every prefix of which SC accepts. (Its consistency, under
the litmus tests' SC, is proved in `FVM.Tests.Concurrency.PoolGraph.Reach`.) -/
example (h : LogCons (fun p : Nat × Lbl => some p.2) Prod.fst scS.toModel logJ) :
    ∃ L', SameThreads Prod.fst logJ L' ∧
      ∀ n, LogCons (fun p : Nat × Lbl => some p.2) Prod.fst scS.toModel (L'.take n) :=
  (SC.truncExact .forbidden).logCons_prefixReachable _ _ logJ h

/-! ## An unlabelled request with many answers -/

/-- One request, an allocation answered with a fresh address and no access. -/
inductive AReq : Type → Type where
  | alloc : AReq Nat

def aDec : Decode AReq AReq where
  Ch _ := Unit
  dec q _ := q
  erase q := q
  erase_dec _ _ := rfl

def arun : {β : Type} → AReq β → Nat → Except Empty (β × Nat)
  | _, .alloc, n => .ok (n, n + 1)

def bA : Binding AReq Empty Empty Unit Nat Nat Empty where
  model := SC.split .forbidden
  obs _ := none
  Op := AReq
  μ := Nat
  D := aDec
  run := arun
  init := 0
  AMd := Unit
  mode := id
  K := Nat
  rsrc _ := none
  wkey _ := none
  acc _ _ _ _ := []
  σ := Nat
  runSeq := arun
  initSeq := 0
  qlab _ _ := []
  choose _ _ _ _ _ := True
  rule := RaceRule.none

-- **A binding names its race rule**: the field has no default, so `bA` without it is refused.
/-- error: Fields missing: `rule` -/
#guard_msgs in
example : Binding AReq Empty Empty Unit Nat Nat Empty where
  model := SC.split .forbidden
  obs _ := none
  Op := AReq
  μ := Nat
  D := aDec
  run := arun
  init := 0
  AMd := Unit
  mode := id
  K := Nat
  rsrc _ := none
  wkey _ := none
  acc _ _ _ _ := []
  σ := Nat
  runSeq := arun
  initSeq := 0
  qlab _ _ := []
  choose _ _ _ _ _ := True

theorem cons_nil : bA.Cons [] := fun n => by
  rw [List.take_nil]
  exact ⟨bA.graph_nil_wf, Cat.cons_empty _ _ bA.graph_nil_wf bA.graph_nil_mem, trivial⟩

theorem grun_iff : ∀ (tr : List (ReqAns AReq)) (s s' : Nat),
    bA.SeqRun s tr s' ↔ bA.GRun .root s [] tr s' []
  | [], s, s' => ⟨fun h => by cases h; exact .nil _ _, fun h => by cases h; exact .nil _⟩
  | ⟨_, .alloc, v⟩ :: tr, s, s' => by
    constructor
    · intro h; cases h with
      | cons h1 h2 => exact .cons () h1 ((grun_iff tr _ s').mp h2)
    · intro h; cases h with
      | cons c h1 h2 => exact .cons h1 ((grun_iff tr _ s').mpr h2)

theorem grun_nil {tr : List (ReqAns AReq)} {s s' : Nat} {H H' : bA.Log}
    (h : bA.GRun .root s H tr s' H') : H' = H := by
  induction h with
  | nil => rfl
  | cons c _ _ ih => exact ih.trans (List.append_nil _)

/-- **A binding with an unlabelled request of many answers is lawful** under label-level
decoder completeness. -/
instance bA_lawful : bA.Lawful where
  one_thread tr := ⟨fun ⟨s, h⟩ => ⟨s, [], (grun_iff tr _ s).mp h, cons_nil⟩,
    fun ⟨m, H, h, _⟩ => by obtain rfl := grun_nil h; exact ⟨m, (grun_iff tr 0 m).mpr h⟩⟩
  one_thread_err _ _ _ e := e.elim
  err_indep _ _ _ _ _ _ _ _ e := e.elim
  choose_sound H _ _ _ _ _ _ _ _ hP _ _ := by
    show bA.Pre (H ++ [])
    rw [List.append_nil]; exact hP
  choose_nonempty _ _ _ _ _ _ _ _ := ⟨(), trivial⟩
  lab_faithful _ _ _ _ _ _ := rfl
  choose_onto _ _ _ _ _ _ _ := fun ⟨c, v', m', h⟩ _ => ⟨c, v', m', trivial, h, rfl⟩
  trunc_exact := SC.truncExact .forbidden

/-! ## Errors that depend on the choice -/

/-- An allocation whose choice decides whether it fails: a guessing memory whose error depends on
an oracle choice. -/
def erun : {β : Type} → AReq β → Nat → Except Unit (β × Nat)
  | _, .alloc, n => .ok (n, n + 1)

def eDec : Decode AReq (fun β => AReq β × Bool) where
  Ch _ := Bool
  dec q c := (q, c)
  erase o := o.1
  erase_dec _ _ := rfl

def bE : Binding AReq Unit Empty Unit Nat Nat Empty where
  model := SC.split .forbidden
  obs _ := none
  Op β := AReq β × Bool
  μ := Nat
  D := eDec
  run o n := if o.2 then .error () else erun o.1 n
  init := 0
  AMd := Unit
  mode := id
  K := Nat
  rsrc _ := none
  wkey _ := none
  acc _ _ _ _ := []
  σ := Nat
  runSeq := erun
  initSeq := 0
  qlab _ _ := []
  choose _ _ _ _ _ := True
  rule := RaceRule.none

/-- **A guessing memory whose error depends on the choice is not lawful** (`err_indep`): its
fault would be reported from a choice no model judges. -/
example : ¬ bE.Lawful := fun h => by
  have hP : bE.Pre [] := fun n => by
    rw [List.take_nil]
    exact ⟨bE.graph_nil_wf, Cat.cons_empty _ _ bE.graph_nil_wf bE.graph_nil_mem⟩
  have := h.err_indep [] bE.init .nil hP AReq.alloc true false () rfl
  simp [bE, eDec, erun] at this

/-! ## Threads read through `thr` -/

/-- The allocation binding, reading every pool thread as the model's thread `0`. -/
def bA0 : Binding AReq Empty Empty Unit Nat Nat Empty := { bA with thr := fun _ => 0 }

/-- **A `join` names the model's thread of the joined pool thread**, as the event's own thread
is the model's: thread `[3]`'s join of thread `[1]` is thread `0`'s join of thread `0`. -/
example : bA0.lab ([3], .join [1]) = some (.join 0) ∧
    bA0.mlog [([3], .join [1])] = [(0, .join [1])] :=
  ⟨rfl, rfl⟩

/-- By default, the model's thread of a pool thread is the code of its id (`Tid.enc`): thread
`[1]` is the model's thread `2`. -/
example : bA.lab ([3], .join [1]) = some (.join 2) := rfl

/-! ## Waking a waiting thread -/

/-- The allocation binding whose wake-up test reads the next address: the answer an allocation
gives in state `m` is `m`. -/
def bAw : Binding AReq Empty Empty Unit Nat Nat Empty :=
  { bA with wake := fun q ready m => match q with | .alloc => ready m }

/-- **It is lawful**: its test holds whenever the answer is one the waiting thread accepts. -/
instance bAw_lawful : bAw.Lawful where
  one_thread := bA_lawful.one_thread
  one_thread_err := bA_lawful.one_thread_err
  err_indep := bA_lawful.err_indep
  choose_sound := bA_lawful.choose_sound
  choose_nonempty := bA_lawful.choose_nonempty
  lab_faithful := bA_lawful.lab_faithful
  choose_onto := bA_lawful.choose_onto
  trunc_exact := bA_lawful.trunc_exact
  wake_ok _ _ _ _ _ _ q _ _ _ _ _ hr hv := by
    cases q
    simp only [bAw, bA, aDec, arun, Except.ok.injEq] at hr ⊢
    obtain ⟨rfl, -⟩ := hr
    exact hv

/-- The allocation binding whose wake-up test always says no. -/
def bAn : Binding AReq Empty Empty Unit Nat Nat Empty := { bA with wake := fun _ _ _ => false }

/-- **It is not lawful** (`wake_ok`): from the start, an allocation answers `0`, which a thread
waiting for any address accepts. -/
theorem bAn_not_lawful : ¬ bAn.Lawful := fun h => by
  have hP : bAn.Pre [] := fun n => by
    rw [List.take_nil]
    exact ⟨bAn.graph_nil_wf, Cat.cons_empty _ _ bAn.graph_nil_wf bAn.graph_nil_mem⟩
  exact Bool.false_ne_true
    (h.wake_ok [] bAn.init .nil hP .root AReq.alloc (fun _ => true) () 0 _ trivial rfl rfl)

/-- The controls of `waitP`. -/
inductive WC where
  /-- the main thread before the spawn -/
  | m0
  /-- before its wait -/
  | m1
  /-- woken, before its allocation -/
  | m2
  /-- having allocated `v` -/
  | m3 (v : Nat)
  /-- the spawned thread before its allocation -/
  | c0
  /-- after it -/
  | c1

/-- The main thread spawns a thread, waits until an allocation would answer at least `1`, then
allocates and ends with the address; the spawned thread allocates once. -/
def waitP : RProg AReq WC Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .await .alloc (fun v => decide (1 ≤ v)) .m2
    | .m2 => .req .alloc fun v => .m3 v
    | .m3 v => .done v
    | .c0 => .req .alloc fun _ => .c1
    | .c1 => .done 0

/-- The only choice of an allocation. -/
def pickW : {β : Type} → (q : AReq β) → Nat → bAw.D.Ch q := fun _ _ => ()

/-- The same, for `bAn`. -/
def pickN : {β : Type} → (q : AReq β) → Nat → bAn.D.Ch q := fun _ _ => ()

/-- The scheduler always runs the first ready thread. -/
def poW : POrc := ⟨fun _ => ⟨fun _ => 0, fun _ => 0⟩, fun _ => 0⟩

/-- The configuration a pool run stops in without a fault. -/
def endOf {σ μ ε E C R M : Type} :
    FVM.T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) → Option (Cfg σ μ E C R)
  | .ret _ (.inr (.ok (), k)) => some k
  | _ => none

/-- The main thread has ended with `r`. -/
def rootDone {σ μ C R E : Type} [BEq R] (r : R) (k : Cfg σ μ E C R) : Bool :=
  match k.get .root with
  | some th => match th.status with
    | .done r' => r' == r
    | _ => false
  | none => false

/-- The main thread is blocked. -/
def rootBlocked {σ μ C R E : Type} (k : Cfg σ μ E C R) : Bool :=
  match k.get .root with
  | some th => match th.status with
    | .blocked _ => true
    | _ => false
  | none => false

/-- **The waiting thread wakes and goes on**: it blocks while the next address is `0`, the spawned
thread allocates `0`, then it wakes, allocates `1` and ends with it. -/
theorem waitP_wakes : ((endOf (runN (bAw.prog waitP pickW) poW 10 (0, bAw.initCfg .m0))).map
    (rootDone (σ := bAw.TSt) (C := WC) (E := Empty) 1)) = some true := by decide +kernel

/-- **With the test that always says no, it never wakes**: the pool stops with it blocked. -/
theorem waitP_blocks : ((endOf (runN (bAn.prog waitP pickN) poW 10 (0, bAn.initCfg .m0))).map
    (rootBlocked (σ := bAn.TSt) (C := WC) (R := Nat) (E := Empty))) = some true := by
  decide +kernel

end FVM.Tests.Memory.Binding.Basic
