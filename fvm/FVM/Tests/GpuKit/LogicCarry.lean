import FVM.Libraries.GpuKit.LogicSync
import FVM.Libraries.GpuKit.Book
import FVM.Tests.Concurrency.PoolLogic.Logic

/-!
# Tests of `FVM.GpuKit.LaunchSpec`: launch barrier phases that carry observer rights

The launch (`toy`), over the memory layer's toy: the host creates one strict barrier `B` of three
members, without exit order, spawns three threads and joins them; thread `i` holds slot `i` of `B`
(`tl.slot`). `B`'s protocol (`protoB`): two phases, both of level 1, nothing handed in or taken out
as resources.

* **Thread 0** creates a barrier `A` of one member (`protoA`: one phase, of level 0, no completion
  right, two observer rights, nothing handed in). It checks the id the pool gave `A`: if it is
  `a₀`, it goes on; otherwise it spins for ever and never arrives at `B`. It arrives at `A` and
  waits, completing the phase alone, and leaves it; it arrives at phase 0 of `B` handing in both
  observer rights of `A` for the phase to carry (`BarSpec.carryIn`), waits and leaves; it arrives at
  phase 1 of `B`, waits, and at its leave takes both rights back (`BarSpec.carryOut`). It then holds
  every entry of `A` there is (`BarView.HoldsAll`): its slot, whose phase is over, and both
  observer rights, past every phase; so it frees `A` (`BarReq.free`) and resumes without them
  (`BarView.clear`), holding its slot of `B` alone, past both phases. It finishes with `0`, its view
  idle (`BarView.Idle`).
* **The siblings**, threads 1 and 2: thread `i` arrives at phase 0 of `B` handing in nothing, and at
  its leave takes out observer right `i - 1` of `A` (`BarProtocol.oIdx`); it tests phase 0 of `A`
  with it, as an observer, until the answer is true; it arrives at phase 1 of `B` handing the right
  back, waits, leaves and finishes with `0`.

The level rule holds at each wait: thread 0 waits at phase 0 of `A` (level 0) holding its slot of
`B` idle at phase 0 (level 1); every other wait is at `B` with no other slot whose phases are not
over.

**What `B`'s phases carry**, keyed by the protocol (`cin`, `cout`): at phase 0, slot 0 hands in both
observer rights of `a₀` and slot `s` of 1 and 2 takes out right `s - 1`; at phase 1, slot `s` of 1
and 2 hands in right `s - 1` and slot 0 takes out both; any other protocol carries nothing. The
share-out (`split`) is the threads' obligation.

**The ids.** In every run the pool gives thread 0's first creation the id `a₀`, the first child of
thread 0's id (`a₀_eq`: a launched thread starts with no child), and the host's first creation, `B`,
the id `Tid.root.child 0`. The logic sees neither: its creation clause holds for every fresh id, and
a thread's start for every list of the launch's barriers. So thread 0 checks the id it got, a check
that is never false in a run but that the logic cannot see is true. A sibling names `A` by `a₀`
though its sibling created it, and needs no guard of its own: the leave (`BarSpec.leave`) says that
the share a phase of `B` hands it holds observer rights of other barriers only (`BarView.Carried`),
so `B` is not `a₀` once a sibling holds a right of `a₀`, which is then a new entry of its view.

The threads' specification (`tspec`, a `BarSpec` of the thread program alone, with `cin`, `cout`
and `split`) and the launch's (`tl`, a `LaunchSpec`) give, under every interleaving, by the launch
rule (`LaunchSpec.toSync`, which passes the carry through): no barrier fault, `stuck` included
(`toy_no_bar_fault`), no join fault (`toy_no_join_fault`), and the host's end with `0` and the
shared resource back (`toy_done_of`): no request reaches `A` once it is freed, since a request
needs an entry of `A` and thread 0 freed it holding them all. Runs under three schedules end with
every thread finished with `0` (`outs`).

**A program that breaks the rule** (`toyF`): thread 0 frees `A` as soon as it has left `A`'s
phase, before it arrives at `B`, and then hands in at phase 0 of `B` the observer rights the free
took from it; the logic gives no assertion at that free (`f0`). Each sibling tests `A` after its
leave of phase 0 of `B`, so after the free, and under each of the three schedules the run stops in
a sibling's fault `absent` at `a₀` (`faultF`). The theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicCarry

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA mem₀_wf)

/-! ## The launch -/

/-- **`A`'s id in every run**: thread 0's first creation, the first child of thread 0's id
(`a₀_eq`). -/
def a₀ : Tid := (Tid.root.child 1).child 0

/-- A thread's controls: thread 0's (`t0` to `a4`), a sibling's (`s0` to `s3`), each with `B`'s id
`b`, the spin of a thread that got an id it does not expect, and thread 0's early free of the
variant that breaks the rule (`f0`). -/
inductive TC where
  /-- thread 0 creates `A` -/
  | t0 (b : Tid)
  /-- a thread spins for ever -/
  | spin
  /-- thread 0 arrives at `A` -/
  | a0 (b : Tid)
  /-- thread 0 arrives at phase 0 of `B`, handing in both observer rights of `A` -/
  | a1 (b : Tid)
  /-- thread 0 arrives at phase 1 of `B` -/
  | a2 (b : Tid)
  /-- thread 0 frees `A` -/
  | a3 (b : Tid)
  /-- thread 0 finishes -/
  | a4 (b : Tid)
  /-- a sibling arrives at phase 0 of `B` -/
  | s0 (b : Tid)
  /-- a sibling tests phase 0 of `A`, as an observer -/
  | s1 (b : Tid)
  /-- a sibling arrives at phase 1 of `B`, handing its observer right back -/
  | s2 (b : Tid)
  /-- a sibling finishes -/
  | s3 (b : Tid)
  /-- thread 0 frees `A` before it arrives at `B`: the variant `toyF` only, the launch `toy` never
  comes here -/
  | f0 (b : Tid)

/-- A thread's step. Thread 0 checks the id of the barrier it creates: at `a₀` it goes on, at
another id it spins; it frees `A` once phase 1 of `B` handed both observer rights back. A sibling's
test of `A` loops back while the answer is false. -/
def tstep : Tid → TC → SemM TErr TM Nat (Next TM TM TC Nat)
  | _, .t0 b => pure (.block (.bar (.new 1 true (fun a => if a = a₀ then .a0 b else .spin) false)))
  | _, .spin => pure (.cont .spin)
  | _, .a0 b => pure (.block (.bar (.arrive a₀ [0] (.a1 b))))
  | _, .a1 b => pure (.block (.bar (.arrive b [0] (.a2 b))))
  | _, .a2 b => pure (.block (.bar (.arrive b [0] (.a3 b))))
  | _, .a3 b => pure (.block (.bar (.free a₀ (.a4 b))))
  | _, .a4 _ => pure (.done 0)
  | _, .s0 b => pure (.block (.bar (.arrive b [0] (.s1 b))))
  | _, .s1 b => pure (.block (.bar (.test a₀ (.phase 0) fun t => if t then .s2 b else .s1 b)))
  | _, .s2 b => pure (.block (.bar (.arrive b [0] (.s3 b))))
  | _, .s3 _ => pure (.done 0)
  | _, .f0 b => pure (.block (.bar (.free a₀ (.a1 b))))

/-- The thread program. -/
def tprog : Prog TM TM TErr Nat TC Nat Unit := { L := L, step := tstep, kind := TErr.kind }

/-- **The launch**: one strict barrier `B` of three members, three threads; thread 0 starts at its
creation of `A`, a sibling at its arrival at `B`. -/
def toy : Launch TM TM TErr Nat TC Nat Unit where
  plan := [{ size := 3, strict := true, exitOrd := false }]
  threads := 3
  tp := tprog
  init i bars := if i = 0 then .t0 (bars.getD 0 .root) else .s0 (bars.getD 0 .root)
  st _ _ := mem₀
  ok := 0
  check := none

/-- **`a₀` is thread 0's first child**, the id the pool gives its first creation. -/
theorem a₀_eq : a₀ = (toy.tid 0).child 0 := rfl

/-! ## The protocols and the views -/

/-- **Barrier `A`**: one slot, one phase of level 0, strict, key `[0]`, no completion right, two
observer rights (entries 1 and 2, `BarProtocol.oIdx`), nothing handed in. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 0
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  observers := 2

/-- **Barrier `B`**: three slots, two phases of level 1, strict, key `[0]`, nothing handed in. -/
def protoB : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 3
  phases := 2
  level _ := 1
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- Observer right `c` of `A` is its entry `c + 1`. -/
theorem oIdx_A (c : Nat) : protoA.oIdx c = c + 1 := by
  simp only [BarProtocol.oIdx, protoA]; omega

/-- The observer right of `a₀` at entry `s` (right `s - 1`), past `A`'s phase. -/
def ob (s : Nat) : BV := fun b' s' => if b' = a₀ ∧ s' = s then some (protoA, 2) else none

/-- Both observer rights of `a₀`, entries 1 and 2, past `A`'s phase. -/
def ob2 : BV := fun b' s' => if b' = a₀ ∧ (s' = 1 ∨ s' = 2) then some (protoA, 2) else none

/-- **Thread `x`'s view of `B`**: slot `x` of `b` at entry `e`, and the observer right of `a₀` at
entry `x` while `o` (a sibling's, right `x - 1`). Thread 0's view at its start is `sv b 0 0 false`.
-/
def sv (b : Tid) (x e : Nat) (o : Bool) : BV := fun b' s =>
  if b' = b ∧ s = x then some (protoB, e)
  else if b' = a₀ ∧ s = x ∧ o = true then some (protoA, 2) else none

/-- **Thread 0's view once `A` exists**: slot 0 of `a₀` at entry `ea`, both observer rights while
`o`, slot 0 of `b` at entry `eb`. -/
def tv (b : Tid) (ea eb : Nat) (o : Bool) : BV := fun b' s =>
  if b' = a₀ then
    (if s = 0 then some (protoA, ea) else if (s = 1 ∨ s = 2) ∧ o = true then some (protoA, 2)
      else none)
  else if b' = b ∧ s = 0 then some (protoB, eb) else none

/-! ## What `B`'s phases carry -/

/-- **What slot `s` hands in at phase `n`** of a barrier of protocol `π`: at a barrier of three
slots, slot 0 both observer rights of `a₀` at phase 0, slot `s` of 1 and 2 right `s - 1` at phase
1; nothing otherwise. -/
def gIn (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) : BV :=
  if π.slots = 3 ∧ n = 0 ∧ s = 0 then ob2
  else if π.slots = 3 ∧ n = 1 ∧ (s = 1 ∨ s = 2) then ob s
  else BarView.empty

/-- **What slot `s` takes out at its leave of phase `n`** of a barrier of protocol `π`: at a barrier
of three slots, slot `s` of 1 and 2 right `s - 1` of `a₀` at phase 0, slot 0 both rights at phase
1; nothing otherwise. -/
def gOut (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) : BV :=
  if π.slots = 3 ∧ n = 0 ∧ (s = 1 ∨ s = 2) then ob s
  else if π.slots = 3 ∧ n = 1 ∧ s = 0 then ob2
  else BarView.empty

/-- **What a slot may hand in** (`BarSpec.carryIn`): `gIn`. -/
def cin (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) (W : BV) : Prop := W = gIn π n s

/-- **What a slot takes out** (`BarSpec.carryOut`): `gOut`, whatever the slots handed in. -/
def cout (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n s : Nat) (_ : Nat → BV) (G : BV) : Prop :=
  G = gOut π n s

/-- An entry a slot hands in is an observer right of `a₀` at entry 1 or 2: both from slot 0 at
phase 0, its own from slot `s` at phase 1. -/
theorem gIn_some {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n s : Nat} {b' : Tid} {s' : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : gIn π n s b' s' = some y) :
    π.slots = 3 ∧ b' = a₀ ∧ y = (protoA, 2) ∧ (s' = 1 ∨ s' = 2) ∧
      ((n = 0 ∧ s = 0) ∨ (n = 1 ∧ s = s')) := by
  unfold gIn at h
  split at h
  · rename_i hc
    unfold ob2 at h; split at h
    · rename_i he; cases h; exact ⟨hc.1, he.1, rfl, he.2, .inl hc.2⟩
    · cases h
  · split at h
    · rename_i _ hc
      unfold ob at h; split at h
      · rename_i he; cases h
        exact ⟨hc.1, he.1, rfl, he.2 ▸ hc.2.2, .inr ⟨hc.2.1, he.2.symm⟩⟩
      · cases h
    · cases h

/-- An entry a slot takes out is an observer right of `a₀` at entry 1 or 2: its own by slot `s` at
phase 0, both by slot 0 at phase 1. -/
theorem gOut_some {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n s : Nat} {b' : Tid} {s' : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : gOut π n s b' s' = some y) :
    π.slots = 3 ∧ b' = a₀ ∧ y = (protoA, 2) ∧ (s' = 1 ∨ s' = 2) ∧
      ((n = 0 ∧ s = s') ∨ (n = 1 ∧ s = 0)) := by
  unfold gOut at h
  split at h
  · rename_i hc
    unfold ob at h; split at h
    · rename_i he; cases h
      exact ⟨hc.1, he.1, rfl, he.2 ▸ hc.2.2, .inl ⟨hc.2.1, he.2.symm⟩⟩
    · cases h
  · split at h
    · rename_i _ hc
      unfold ob2 at h; split at h
      · rename_i he; cases h; exact ⟨hc.1, he.1, rfl, he.2, .inr hc.2⟩
      · cases h
    · cases h

/-- At a barrier of three slots, slot 0 hands in both rights at phase 0. -/
theorem gIn_0 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 1 ∨ s' = 2) : gIn π 0 0 a₀ s' = some (protoA, 2) := by
  simp [gIn, ob2, h3, hs]

/-- At a barrier of three slots, slot `s'` of 1 and 2 hands in its right at phase 1. -/
theorem gIn_1 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 1 ∨ s' = 2) : gIn π 1 s' a₀ s' = some (protoA, 2) := by
  simp [gIn, ob, h3, hs]

/-- At a barrier of three slots, slot `s'` of 1 and 2 takes out its right at phase 0. -/
theorem gOut_0 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 1 ∨ s' = 2) : gOut π 0 s' a₀ s' = some (protoA, 2) := by
  simp [gOut, ob, h3, hs]

/-- At a barrier of three slots, slot 0 takes out both rights at phase 1. -/
theorem gOut_1 {π : BarProtocol Nat (Nat × Nat) Nat Nat} (h3 : π.slots = 3) {s' : Nat}
    (hs : s' = 1 ∨ s' = 2) : gOut π 1 0 a₀ s' = some (protoA, 2) := by
  simp [gOut, ob2, h3, hs]

/-- **The share-out** (`BarSpec.carry_split`): what each slot takes out (`gOut`) partitions what the
slots handed in (`gIn`): at phase 0 slot 0's two rights go one to each sibling's slot, at phase 1
the siblings' rights go both to slot 0. -/
theorem split (π : BarProtocol Nat (Nat × Nat) Nat Nat) (n : Nat) (Ws : Nat → BV)
    (_ : n < π.phases) (h : ∀ s, s < π.slots → cin π n s (Ws s)) :
    ∃ G, BarView.Shares π.slots Ws G ∧ ∀ s, s < π.slots → cout π n s Ws (G s) := by
  refine ⟨gOut π n, ⟨fun s _ b' s' y hy => ?_, fun s₀ hs₀ b' s' y hy => ?_,
    fun s₁ s₂ _ _ hne b' s' => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨h3, rfl, rfl, hs', hc⟩ := gOut_some hy
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, by omega, by rw [h 0 (by omega)]; exact gIn_0 h3 hs'⟩
    · exact ⟨s', by omega, by rw [h s' (by omega)]; exact gIn_1 h3 hs'⟩
  · rw [h s₀ hs₀] at hy
    obtain ⟨h3, rfl, rfl, hs', hc⟩ := gIn_some hy
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨s', by omega, gOut_0 h3 hs'⟩
    · exact ⟨0, by omega, gOut_1 h3 hs'⟩
  · cases h₁ : gOut π n s₁ b' s' with
    | none => exact .inl rfl
    | some y₁ =>
      cases h₂ : gOut π n s₂ b' s' with
      | none => exact .inr rfl
      | some y₂ =>
        obtain ⟨-, -, -, -, c₁⟩ := gOut_some h₁
        obtain ⟨-, -, -, -, c₂⟩ := gOut_some h₂
        omega

/-! ## The views' lemmas -/

section Views

variable {b : Tid}

/-- A barrier with no entry in a view of a slot of `b` is not `b`. -/
theorem sv_fresh {a : Tid} {x : Nat} (h : ∀ sl, sv b x 0 false a sl = none) : a ≠ b := by
  rintro rfl; have := h x; simp [sv] at this

/-- **Thread 0's view after the creation of `A`** (`BarView.add`): every entry of `A` beside its
slot of `B`. -/
theorem add_A : (sv b 0 0 false).add a₀ protoA = tv b 0 0 true := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    have e1 : protoA.slots + protoA.rights = 1 := rfl
    have e2 : protoA.slots + 2 * protoA.rights = 1 := rfl
    have e3 : protoA.observers = 2 := rfl
    have e4 : protoA.obsAt 0 = 2 := rfl
    simp only [BarView.add, tv, ite_true, e1, e2, e3, e4]
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | rfl | h
    · rfl
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  · simp [BarView.add, tv, sv, h1]

/-- Thread 0's view with its slot of `A` set. -/
theorem tv_setA (ea ea' eb : Nat) (o : Bool) :
    (tv b ea eb o).set a₀ 0 (some (protoA, ea')) = tv b ea' eb o := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1; by_cases h2 : s = 0 <;> simp [BarView.set, tv, h2]
  · simp [BarView.set, tv, h1]

/-- Thread 0's view with its slot of `B` set. -/
theorem tv_setB (hb : a₀ ≠ b) (ea eb eb' : Nat) (o : Bool) :
    (tv b ea eb o).set b 0 (some (protoB, eb')) = tv b ea eb' o := by
  funext b' s
  by_cases h1 : b' = b ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.set, tv, Ne.symm hb]
  · simp only [BarView.set, h1, ite_false]
    unfold tv
    by_cases h2 : b' = a₀
    · simp [h2]
    · simp [h2, h1]

/-- Thread 0's view without both observer rights. -/
theorem tv_without (ea eb : Nat) : (tv b ea eb true).without ob2 = tv b ea eb false := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    by_cases h2 : s = 1 ∨ s = 2
    · rcases h2 with rfl | rfl <;> simp [BarView.without, ob2, tv]
    · simp [BarView.without, ob2, tv, h2]
  · simp [BarView.without, ob2, tv, h1]

/-- **Thread 0's view with what `B` carried back to it**: both observer rights rejoin it. -/
theorem tv_union (hb : a₀ ≠ b) (ea eb : Nat) : (tv b ea eb false).union ob2 = tv b ea eb true := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1
    by_cases h2 : s = 1 ∨ s = 2
    · rcases h2 with rfl | rfl <;> simp [BarView.union, ob2, tv]
    · by_cases h3 : s = 0
      · subst h3; simp [BarView.union, tv]
      · simp [BarView.union, ob2, tv, h2, h3]
  · by_cases h2 : b' = b ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h2; simp [BarView.union, tv, h1]
    · simp [BarView.union, ob2, tv, h1, h2]

/-- Thread 0's entries of `B`: its slot 0, alone. -/
theorem tv_at_b (hb : a₀ ≠ b) {ea eb : Nat} {o : Bool} {sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : tv b ea eb o b sl = some y) :
    sl = 0 ∧ y = (protoB, eb) := by
  simp only [tv, Ne.symm hb, ite_false, true_and] at h
  split at h
  · rename_i h0; cases h; exact ⟨h0, rfl⟩
  · cases h

/-- Thread 0's entries of `A`: its slot 0 at entry `ea`, or an observer right past the phase. -/
theorem tv_at_a {ea eb : Nat} {o : Bool} {sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : tv b ea eb o a₀ sl = some y) :
    (sl = 0 ∧ y = (protoA, ea)) ∨ y = (protoA, 2) := by
  simp only [tv, ite_true] at h
  split at h
  · rename_i h0; cases h; exact .inl ⟨h0, rfl⟩
  · split at h
    · cases h; exact .inr rfl
    · cases h

/-- **The level rule at `A`**, for thread 0: its slot of `B`, idle at phase 0, is of a higher level;
its observer rights are past every phase. -/
theorem tv_level_A : (tv b 0 0 true).LevelOk a₀ 0 (protoA.level 0) := by
  intro b' s' π' n' hne h hn
  unfold tv at h
  by_cases h1 : b' = a₀
  · rw [ite_eq_left h1] at h
    split at h
    · rename_i h0; exact absurd ⟨h1, h0⟩ hne
    · split at h
      · cases h; exact absurd hn (by decide)
      · cases h
  · rw [ite_eq_right h1] at h
    split at h
    · cases h; show 0 < 1; decide
    · cases h

/-- **The level rule at `B`**, for thread 0 once it has left `A`: its entries of `A` are past every
phase. -/
theorem tv_level_B (hb : a₀ ≠ b) (eb : Nat) (o : Bool) (lv : Nat) :
    (tv b 1 eb o).LevelOk b 0 lv := by
  intro b' s' π' n' hne h hn
  by_cases h1 : b' = a₀
  · subst h1
    rcases tv_at_a h with ⟨-, e⟩ | e <;> cases e <;> exact absurd hn (by decide)
  · by_cases h2 : b' = b
    · subst h2; obtain ⟨rfl, -⟩ := tv_at_b hb h; exact absurd ⟨rfl, rfl⟩ hne
    · simp [tv, h1, h2] at h

/-- **Thread 0 holds every entry of `A`** once phase 1 of `B` handed both observer rights back
(`BarView.HoldsAll`): its slot 0 at entry 1, the end of `A`'s phase, and both observer rights,
`A`'s entries 1 and 2, at entry 2, past it. -/
theorem tv_holdsAll (eb : Nat) : (tv b 1 eb true).HoldsAll a₀ protoA := by
  refine ⟨Nat.one_pos, fun s hs => ?_, fun c hc => ?_⟩
  · obtain rfl : s = 0 := by change s < 1 at hs; omega
    show tv b 1 eb true a₀ 0 = some (protoA, 1)
    simp [tv]
  · show tv b 1 eb true a₀ (protoA.oIdx c) = some (protoA, 2)
    rw [oIdx_A]
    rcases (show c = 0 ∨ c = 1 by change c < 2 at hc; omega) with rfl | rfl <;> simp [tv]

/-- **Thread 0's view once it freed `A`** (`BarView.clear`): its slot of `B` alone, as a view of a
slot of `B` with no observer right. -/
theorem tv_clear (hb : a₀ ≠ b) (ea eb : Nat) (o : Bool) :
    (tv b ea eb o).clear a₀ = sv b 0 eb false := by
  funext b' s
  by_cases h1 : b' = a₀
  · subst h1; simp [BarView.clear, sv, hb]
  · simp [BarView.clear, tv, sv, h1]

/-- What thread 0 hands in at phase 0 of `B`: both observer rights, in its view, of another
barrier. -/
theorem ob2_in (hb : a₀ ≠ b) : ob2.Sub (tv b 1 0 true) ∧ ob2.Carried b := by
  refine ⟨fun b' s y hy => ?_, fun s => ?_, fun b' s π' e hy => ?_⟩
  · unfold ob2 at hy
    split at hy
    · rename_i he; obtain ⟨rfl, hs⟩ := he; cases hy
      rcases hs with rfl | rfl <;> simp [tv]
    · cases hy
  · simp [ob2, Ne.symm hb]
  · unfold ob2 at hy
    split at hy
    · cases hy; rfl
    · cases hy

/-- A sibling's view with its slot of `B` set. -/
theorem sv_set (x e e' : Nat) (o : Bool) :
    (sv b x e o).set b x (some (protoB, e')) = sv b x e' o := by
  funext b' s
  by_cases h1 : b' = b ∧ s = x
  · simp [BarView.set, sv, h1]
  · simp only [BarView.set, h1, ite_false]; unfold sv; rw [ite_eq_right h1, ite_eq_right h1]

/-- A sibling's view without its observer right. -/
theorem sv_without (hb : a₀ ≠ b) (x e : Nat) : (sv b x e true).without (ob x) = sv b x e false := by
  funext b' s
  by_cases h1 : b' = a₀ ∧ s = x
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.without, ob, sv, hb]
  · simp only [BarView.without, ob, h1, ite_false, Option.isSome_none, Bool.false_eq_true]
    unfold sv
    split
    · rfl
    · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right (fun h => by simp at h)]

/-- **A sibling's view with what `B` carried to it**: its observer right joins it. -/
theorem sv_union (hb : a₀ ≠ b) (x e : Nat) : (sv b x e false).union (ob x) = sv b x e true := by
  funext b' s
  by_cases h1 : b' = b ∧ s = x
  · obtain ⟨rfl, rfl⟩ := h1; simp [BarView.union, sv]
  · by_cases h2 : b' = a₀ ∧ s = x
    · obtain ⟨rfl, rfl⟩ := h2; simp [BarView.union, sv, ob, hb]
    · simp only [BarView.union, sv, h1, ite_false]
      rw [ite_eq_right (fun h => by simp at h), ite_eq_right (fun h => h2 ⟨h.1, h.2.1⟩)]
      simp only [ob, ite_eq_right h2]

/-- A sibling's entries of `B`: its slot `x`, alone. -/
theorem sv_at_b (hb : a₀ ≠ b) {x e : Nat} {o : Bool} {sl : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : sv b x e o b sl = some y) :
    sl = x ∧ y = (protoB, e) := by
  unfold sv at h
  split at h
  · rename_i h0; cases h; exact ⟨h0.2, rfl⟩
  · rw [ite_eq_right (fun h => hb h.1.symm)] at h; cases h

/-- A sibling's view without its observer right has at `b` its slot alone, whatever `b` is. -/
theorem sv_at_b_off {x e : Nat} {sl : Nat} {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat}
    (h : sv b x e false b sl = some y) : sl = x ∧ y = (protoB, e) := by
  unfold sv at h
  split at h
  · rename_i h0; cases h; exact ⟨h0.2, rfl⟩
  · simp at h

/-- **The level rule at `B`**, for a sibling: its observer right is past every phase. -/
theorem sv_level (x e : Nat) (o : Bool) (lv : Nat) : (sv b x e o).LevelOk b x lv := by
  intro b' s' π' n' hne h hn
  unfold sv at h
  rw [ite_eq_right hne] at h
  split at h
  · cases h; exact absurd hn (by decide)
  · cases h

/-- A sibling's view at its end has every slot's phases over. -/
theorem sv_idle (x : Nat) (o : Bool) : (sv b x 2 o).Idle := by
  intro b' s π n h
  unfold sv at h
  split at h
  · cases h; decide
  · split at h
    · cases h; decide
    · cases h

/-- A sibling holds observer right `x - 1` of `A` once `B` carried it. -/
theorem sv_obs (hb : a₀ ≠ b) {x : Nat} (hx : x = 1 ∨ x = 2) (e : Nat) :
    sv b x e true a₀ (protoA.oIdx (x - 1)) = some (protoA, protoA.phases + 1) := by
  rw [oIdx_A, show x - 1 + 1 = x by omega]
  simp [sv, hb]; rfl

/-- What a sibling hands back at phase 1 of `B`: its observer right, in its view, of another
barrier. -/
theorem ob_in (hb : a₀ ≠ b) (x : Nat) : (ob x).Sub (sv b x 1 true) ∧ (ob x).Carried b := by
  refine ⟨fun b' s y hy => ?_, fun s => ?_, fun b' s π' e hy => ?_⟩
  · unfold ob at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [sv, hb]
    · cases hy
  · simp [ob, Ne.symm hb]
  · unfold ob at hy
    split at hy
    · cases hy; rfl
    · cases hy

end Views

/-! ## The threads' specification -/

/-- What a thread knows and owns at a control, for its index `x`: its view; a sibling's index is 1
or 2, and a thread past its start knows that `B` is not `a₀`. Thread 0, once it freed `A`, holds its
slot of `B` alone. The variant's early free (`f0`) has no assertion: there thread 0 has still to
hand in at `B` the observer rights the free would take from it. -/
def IvR : Nat → BV → TC → MP
  | _, V, .t0 b => fun r => V = sv b 0 0 false ∧ emp r
  | _, _, .spin => emp
  | _, V, .a0 b => fun r => (a₀ ≠ b ∧ V = tv b 0 0 true) ∧ emp r
  | _, V, .a1 b => fun r => (a₀ ≠ b ∧ V = tv b 1 0 true) ∧ emp r
  | _, V, .a2 b => fun r => (a₀ ≠ b ∧ V = tv b 1 1 false) ∧ emp r
  | _, V, .a3 b => fun r => (a₀ ≠ b ∧ V = tv b 1 2 true) ∧ emp r
  | _, V, .a4 b => fun r => V = sv b 0 2 false ∧ emp r
  | x, V, .s0 b => fun r => ((x = 1 ∨ x = 2) ∧ V = sv b x 0 false) ∧ emp r
  | x, V, .s1 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 1 true) ∧ emp r
  | x, V, .s2 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 1 true) ∧ emp r
  | x, V, .s3 b => fun r => ((x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 2 false) ∧ emp r
  | _, _, .f0 _ => fun _ => False

/-- The threads' assertions: `IvR`, reading no memory. -/
def Iv (_ : Tid) (x : Nat) (_ : Perms Nat) (V : BV) (c : TC) : SA := fun _ _ _ => IvR x V c

/-- The waits: thread 0 at phase 0 of `A`, then at phases 0 and 1 of `B`; a sibling at phases 0
and 1 of `B`. -/
def WtP : Nat → BV → Wait TM TC Nat → Prop
  | _, V, .bar (.phase b' n (.a1 b)) => n = 0 ∧ b' = a₀ ∧ a₀ ≠ b ∧ V = tv b 1 0 true
  | _, V, .bar (.phase b' n (.a2 b)) => n = 0 ∧ b' = b ∧ a₀ ≠ b ∧ V = tv b 1 1 false
  | _, V, .bar (.phase b' n (.a3 b)) => n = 1 ∧ b' = b ∧ a₀ ≠ b ∧ V = tv b 1 2 false
  | x, V, .bar (.phase b' n (.s1 b)) =>
      n = 0 ∧ b' = b ∧ (x = 1 ∨ x = 2) ∧ V = sv b x 1 false
  | x, V, .bar (.phase b' n (.s3 b)) =>
      n = 1 ∧ b' = b ∧ (x = 1 ∨ x = 2) ∧ a₀ ≠ b ∧ V = sv b x 2 false
  | _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Nat) (_ : Perms Nat) (V : BV) (w : Wait TM TC Nat) : SA :=
  fun _ _ _ r => WtP x V w ∧ emp r

/-- Every thread finishes owning nothing. -/
def Po (_ : Tid) (_ : Nat) (_ : Nat) : SA := fun _ _ _ r => emp r

/-- No shared resource. -/
def S0 : TM → MProp Nat (Nat × Nat) Nat Nat := fun _ => emp

/-- No shared resource around an assertion is the assertion. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- A step that returns `a` at once, by its postcondition at `a`. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A resource joined with the empty one. -/
theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Nat) (P : Perms Nat) (V : BV) (c : TC)
    (nx : Next TM TM TC Nat) (hs : tstep i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r → barNextAssn Iv Po Wt' cin L i x P V nx o s hi r) :
    LTriple L (tstep i c) (Iv i x P V c) (barNextAssn Iv Po Wt' cin L i x P V)
      (fun _ _ _ _ => False) (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **The threads' specification**, of the thread program alone: thread 0 hands both observer
rights of `A` in at phase 0 of `B` and takes them back at phase 1, then frees `A`; the siblings take
one each at phase 0 and hand it back at phase 1 (`cin`, `cout`, `split`). -/
def tspec : BarSpec tprog Nat where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE _ _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  carryIn := cin
  carryOut := cout
  carry_split := split
  triple i x P V c := by
    simp only [withS_S0]
    cases c with
    | t0 b =>
      -- thread 0 creates `A`, and goes on only at `a₀`
      refine triple_pure i x P V (.t0 b) _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, fun a ha => ⟨protoA, rfl, rfl, ?_⟩⟩
      by_cases e : a = a₀
      · subst e
        have hb : a₀ ≠ b := sv_fresh (by rw [← hV]; exact ha)
        show IvR x _ (if a₀ = a₀ then .a0 b else .spin) r
        rw [ite_eq_left rfl, hV, add_A]
        exact ⟨⟨hb, rfl⟩, hr⟩
      · show IvR x _ (if a = a₀ then .a0 b else .spin) r
        rw [ite_eq_right e]
        exact hr
    | spin => exact triple_pure i x P V .spin _ rfl fun _ _ _ _ hr => ⟨trivial, hr⟩
    | a0 b =>
      -- thread 0's arrival at `A`, holding its slot of `B` idle at a higher level
      exact triple_pure i x P V (.a0 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [tv], Nat.one_pos, Nat.one_pos,
          fun _ => rfl, by rw [hV]; exact tv_level_A, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by simp [cin, gIn, protoA], Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hb, by
            rw [hV, BarView.without_empty, BarView.arriveSet_eq_set rfl]
            exact tv_setA 0 1 0 true⟩, hr⟩⟩
    | a1 b =>
      -- thread 0's arrival at phase 0 of `B`, handing in both observer rights of `A`
      exact triple_pure i x P V (.a1 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 0, by rw [hV]; simp [tv, Ne.symm hb], by decide, by decide,
          fun _ => rfl, by rw [hV]; exact tv_level_B hb 0 true _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          ob2, by rw [hV]; exact (ob2_in hb).1, (ob2_in hb).2, by simp [cin, gIn, protoB],
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hb, by
            rw [hV, BarView.arriveSet_eq_set rfl, tv_without]
            exact tv_setB hb 1 0 1 false⟩, hr⟩⟩
    | a2 b =>
      -- thread 0's arrival at phase 1 of `B`, handing in nothing
      exact triple_pure i x P V (.a2 b) _ rfl fun _ _ _ r ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, 0, protoB, 1, by rw [hV]; simp [tv, Ne.symm hb], by decide, by decide,
          fun _ => rfl, by rw [hV]; exact tv_level_B hb 1 false _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, rfl, hb, by
            rw [hV, BarView.without_empty, BarView.arriveSet_eq_set rfl]
            exact tv_setB hb 1 1 2 false⟩, hr⟩⟩
    | a3 b =>
      -- thread 0 frees `A`, holding every entry of it, and resumes without them
      exact triple_pure i x P V (.a3 b) _ rfl fun _ _ _ _ ⟨⟨hb, hV⟩, hr⟩ =>
        ⟨trivial, ⟨protoA, by rw [hV]; exact tv_holdsAll 2⟩, by rw [hV, tv_clear hb], hr⟩
    | a4 b =>
      exact triple_pure i x P V (.a4 b) _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨by rw [hV]; exact sv_idle 0 false, hr⟩
    | s0 b =>
      -- a sibling's arrival at phase 0 of `B`, handing in nothing
      exact triple_pure i x P V (.s0 b) _ rfl fun _ _ _ r ⟨⟨hx, hV⟩, hr⟩ =>
        ⟨trivial, rfl, x, protoB, 0, by rw [hV]; simp [sv], show x < 3 by omega, by decide,
          fun _ => rfl, by rw [hV]; exact sv_level x 0 false _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _,
          by rcases hx with rfl | rfl <;> simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm,
          rfl, ⟨⟨rfl, rfl, hx, by
            rw [hV, BarView.without_empty, BarView.arriveSet_eq_set rfl]
            exact sv_set x 0 1 false⟩, hr⟩⟩
    | s1 b =>
      -- a sibling's test of `A` with the observer right `B` carried to it
      exact triple_pure i x P V (.s1 b) _ rfl fun _ _ _ r ⟨⟨hx, hb, hV⟩, hr⟩ =>
        ⟨trivial, .inr (.inl ⟨x - 1, protoA, by rw [hV]; exact sv_obs hb hx 1,
          show x - 1 < 2 by omega, ⟨⟨hx, hb, hV⟩, hr⟩, ⟨⟨hx, hb, hV⟩, hr⟩⟩)⟩
    | s2 b =>
      -- a sibling's arrival at phase 1 of `B`, handing its observer right back
      exact triple_pure i x P V (.s2 b) _ rfl fun _ _ _ r ⟨⟨hx, hb, hV⟩, hr⟩ =>
        ⟨trivial, rfl, x, protoB, 1, by rw [hV]; simp [sv], show x < 3 by omega, by decide,
          fun _ => rfl, by rw [hV]; exact sv_level x 1 true _, rfl, rfl,
          BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
          ob x, by rw [hV]; exact (ob_in hb x).1, (ob_in hb x).2,
          by rcases hx with rfl | rfl <;> simp [cin, gIn, protoB], Res.emp, r, (join_emp r).comm,
          rfl, ⟨⟨rfl, rfl, hx, hb, by
            rw [hV, BarView.arriveSet_eq_set rfl, sv_without hb]
            exact sv_set x 1 2 false⟩, hr⟩⟩
    | s3 b =>
      exact triple_pure i x P V (.s3 b) _ rfl fun _ _ _ _ ⟨⟨_, _, hV⟩, hr⟩ =>
        ⟨by rw [hV]; exact sv_idle x false, hr⟩
    | f0 b => exact triple_pure i x P V (.f0 b) _ rfl fun _ _ _ _ h => False.elim h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    obtain ⟨_, _, _, hf, _⟩ := ha; exact hf.1.elim
  wake _ _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave _ x _ V b n c sl π _ _ _ a hv Ws G hG hC ha := by
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases c with
    | a1 b' =>
      -- thread 0 leaves `A`: nothing carried
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      rcases tv_at_a hv with ⟨rfl, e⟩ | e <;> cases e
      obtain rfl : G = BarView.empty := by simpa [cout, gOut, protoA] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | a2 b' =>
      -- thread 0 leaves phase 0 of `B`: nothing carried to slot 0
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := tv_at_b hb hv; cases e
      obtain rfl : G = BarView.empty := by simpa [cout, gOut, protoB] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | a3 b' =>
      -- thread 0 leaves phase 1 of `B`: both observer rights carried back to slot 0
      obtain ⟨rfl, rfl, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := tv_at_b hb hv; cases e
      obtain rfl : G = ob2 := by simpa [cout, gOut, protoB] using hG
      rw [tv_union hb]
      exact ⟨⟨hb, rfl⟩, hd⟩
    | s1 b' =>
      -- a sibling leaves phase 0 of `B`: its observer right carried to it, of another barrier
      -- than `B` (`hC`), so `B` is not `a₀`
      obtain ⟨rfl, rfl, hx, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := sv_at_b_off hv; cases e
      obtain rfl : G = ob sl := by
        rcases hx with rfl | rfl <;> simpa [cout, gOut, protoB] using hG
      have hb : a₀ ≠ b := fun e => by
        have := hC.1 sl; rw [← e] at this; simp [ob] at this
      rw [sv_union hb]
      exact ⟨⟨hx, hb, rfl⟩, hd⟩
    | s3 b' =>
      -- a sibling leaves phase 1 of `B`: nothing carried to it
      obtain ⟨rfl, rfl, hx, hb, rfl⟩ := hw
      obtain ⟨rfl, e⟩ := sv_at_b hb hv; cases e
      obtain rfl : G = BarView.empty := by
        rcases hx with rfl | rfl <;> simpa [cout, gOut, protoB] using hG
      rw [BarView.union_empty]
      exact ⟨⟨hx, hb, rfl⟩, hd⟩
    | _ => exact hw.elim

/-! ## The launch's specification -/

/-- Thread `i`'s slot of the plan's barrier `k`: slot `i` of `B`. -/
def tslot (i k : Nat) : Option Nat := if k = 0 then some i else none

/-- **Thread `i`'s view at its start**: slot `i` of `B` alone, at phase 0. -/
theorem start_view (i : Nat) (b : Tid) :
    slotView (fun _ => protoB) (fun k s => tslot i k = some s) [b] = sv b i 0 false := by
  funext b' s
  by_cases h : b' = b
  · subst h
    have e := slotView_getElem (fun _ => protoB) (sel := fun k s => tslot i k = some s)
      (bars := [b']) (by simp) (k := 0) (by simp) s
    simp only [List.getElem_singleton] at e
    rw [e]
    by_cases hs : s = i
    · subst hs; simp [tslot, sv]
    · simp [tslot, sv, hs, Ne.symm hs]
  · rw [slotView_not_mem _ (by simpa using h)]
    simp [sv, h]

/-- **The launch's specification by the language**: thread `i` of index `i`, holding slot `i` of
`B`, no resource. -/
def tl : LaunchSpec toy Nat where
  ts := tspec
  y i := i
  proto _ := protoB
  slot := tslot
  pre _ := emp
  proto_ok k b hb := by
    match k with
    | 0 => simp [toy] at hb; subst hb; exact ⟨rfl, rfl, by decide⟩
    | k + 1 => simp [toy] at hb
  slot_lt i k s hi h := by
    unfold tslot at h
    split at h
    · rename_i hk; cases h; subst hk; exact ⟨by decide, hi⟩
    · cases h
  slot_inj i i' k s _ _ h h' := by
    unfold tslot at h h'
    split at h
    · cases h; simp_all
    · cases h
  slot_all k s hk hs := by
    change k < 1 at hk
    exact ⟨s, hs, by simp [tslot, show k = 0 by omega]⟩
  start i bars t o m a hi hlen hnd ha := by
    rcases bars with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp [toy] at hlen
    · change i < 3 at hi
      change IvR i (slotView (fun _ => protoB) (fun k s => tslot i k = some s) [b])
        (toy.init i [b]) a
      rw [start_view]
      simp only [toy, List.getD_cons_zero]
      by_cases h0 : i = 0
      · subst h0; exact ⟨rfl, ha⟩
      · rw [ite_eq_right h0]; exact ⟨⟨by omega, rfl⟩, ha⟩
    · simp [toy] at hlen
  S₀ _ s _ := tspec.S (L.get s) ∗ sepAll (List.range toy.threads) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

/-- The host owns the threads' resources after the set-up: none. -/
theorem own_start : own (tspec.S mem₀ ∗ sepAll (List.range toy.threads) tl.pre) mem₀ := by
  change own (emp ∗ sepAll [0, 1, 2] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- The host owns `S₀` at the start, whatever its oracle: the toy has no set-up. -/
theorem own_setup (o : Orc) : own (tl.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (tspec.S (L.get (L.set mem₀ mem₀)) ∗ _) mem₀
  rw [L.get_set]
  exact own_start

/-! ## Every interleaving -/

/-- **No barrier fault, `stuck` included, under every interleaving of the launch**: the siblings'
tests of `A` are made with the observer rights `B` carried to them from thread 0. -/
theorem toy_no_bar_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i b : Tid} {why : BarFail}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg toy) po k i l' (.bar b why) k') : False :=
  launch_no_bar_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (po : POrc) {k k' : Cfg TM TM Nat (LaunchCtl TC) Nat}
    {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg toy) po k i l' (.join t why) k') : False :=
  launch_no_join_fault tl po mem₀ mem₀_wf (own_setup _) hr he

/-- **The host's end**: once the host has finished, under every interleaving, its status is `0`
and the shared resource is back beside nothing per thread. -/
theorem toy_done_of (po : POrc) {k : Cfg TM TM Nat (LaunchCtl TC) Nat} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg toy) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) Nat} {r : Nat} (hth : k.get Tid.root = some th)
    (hd : th.status = .done r) :
    r = 0 ∧ own (tspec.S k.mem ∗ sepAll (List.range 3) fun _ => emp) k.mem :=
  launch_done_of tl (fun _ _ _ _ _ _ _ _ ha => ha) po rfl mem₀ mem₀_wf (own_setup _) hr hth hd

/-! ## Runs of the launch -/

/-- **The results of the threads `ts`** when the scheduler-driven run of the launch from the
host's first configuration, under schedule `sch`, stops: `some r` for a thread finished with `r`,
`none` for one not finished; `[]` if the run stops in a fault. -/
def outs (ts : List Tid) (sch : List Nat) : List (Option Nat) :=
  match run (launchProg toy) ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩
      (Cfg.init mem₀ mem₀ .setup) with
  | .ret _ (.ok (), k) => ts.map fun t => (k.get t).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => []

-- the host and the three threads finish with `0` under three schedules: the first ready thread
-- always, the second, and the third (thread 0 created `A` at `a₀`, or it would spin, and freed it
-- after the siblings' last tests)
#guard outs [.root, toy.tid 0, toy.tid 1, toy.tid 2] [] == [some 0, some 0, some 0, some 0]
#guard outs [.root, toy.tid 0, toy.tid 1, toy.tid 2] (.replicate 40 1) ==
  [some 0, some 0, some 0, some 0]
#guard outs [.root, toy.tid 0, toy.tid 1, toy.tid 2] (.replicate 40 2) ==
  [some 0, some 0, some 0, some 0]

/-! ## A program that breaks the rule -/

/-- **The variant's step**: as `tstep`, but thread 0 frees `A` as soon as it has left `A`'s phase
(`f0`), before it arrives at `B` and hands in there the observer rights of `A`. -/
def tstepF : Tid → TC → SemM TErr TM Nat (Next TM TM TC Nat)
  | _, .a0 b => pure (.block (.bar (.arrive a₀ [0] (.f0 b))))
  | i, c => tstep i c

/-- **The variant's launch**: the launch `toy` with the variant's step. -/
def toyF : Launch TM TM TErr Nat TC Nat Unit :=
  { toy with tp := { tprog with step := tstepF } }

/-- **The thread and the fault the variant's run stops in**, from the host's first configuration
under schedule `sch`; `none` if the run does not stop in a fault. -/
def faultF (sch : List Nat) : Option (Tid × Fault TErr) :=
  match run (launchProg toyF) ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩
      (Cfg.init mem₀ mem₀ .setup) with
  | .ret _ (.error e, _) => some e
  | _ => none

-- under each of the three schedules, a sibling's test of `A`, after its leave of phase 0 of `B`
-- and so after thread 0's free, faults `absent` at `a₀`
#guard ([[], .replicate 40 1, .replicate 40 2] : List (List Nat)).all fun sch =>
  match faultF sch with
  | some (t, f) => (t == toy.tid 1 || t == toy.tid 2) && f == .bar a₀ .absent
  | none => false

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.LogicCarry.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicCarry.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicCarry.toy_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done_of

/--
info: 'FVM.Tests.GpuKit.LogicCarry.split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split

end FVM.Tests.GpuKit.LogicCarry
