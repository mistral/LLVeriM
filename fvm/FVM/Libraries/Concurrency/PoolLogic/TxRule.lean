import FVM.Libraries.Concurrency.PoolLogic.PhaseRule

/-!
# The pool logic at barriers: a phase's pending count

The accounting of a phase's pending count (`Bar.tx`; docs: pool logic, "Pending counts"), for a
split-phase protocol whose phases wait for transactions as well as for their members: each member
raises the count when it arrives (an expectation, an arrival with a positive `tx`), and named
completions lower it (operations on the count alone, `BarArr.arrives` false), made by any thread,
a member or not, such as an agent that completes a transaction on the members' behalf. Provisional:
no language uses it yet, so a release may change it without an alias (CONTRIBUTING, "Stability
tiers").

* **A transaction protocol** (`TxProtocol`), fixed at the barrier's creation: its members (slots)
  and phases; for each phase `n`, the amount slot `s` raises with its arrival (`up n s`), the
  completions of the phase (`down n`, each a positive amount), what each slot hands in and takes
  out (`pre n s`, `post n s`) and what each completion hands in (`give n c`). It is **balanced**:
  what the slots raise at a phase is what its completions lower. **The phase rule** extends the
  barrier's (`BarProtocol.phase_rule`): what the slots and the completions of a phase hand in gives
  what the slots take out (`TxProtocol.tx_rule`).
* **The accounting** (`TxAcct`) of phase `n` at a barrier: which slots have arrived (`arr`, one
  flag per slot) and which completions have come (`done`, one per completion), against the
  barrier: it expects the slots, no member has gone, no arrival names a count, its arrivals are
  the slots arrived, and its pending count is what they raised less what the completions that came
  lowered (`flagSum`). An arrival of a slot that raises its amount keeps it (`TxAcct.arrive`), and
  so does a completion (`TxAcct.complete`); a barrier with no arrival and no count starts it
  (`TxAcct.start`).
* **Judging the phase** (`TxAcct.full_all`): a complete phase (`Bar.full`) has every slot arrived
  and every completion in: its arrivals reach the slots, so every slot raised its amount, which
  adds up to all the completions lower (balance); the count is `0`, so the completions that came
  lowered as much, and since each lowers a positive amount, none is missing. The phase then closes
  into the next one's accounting, with nothing arrived and nothing completed
  (`TxAcct.settle_cases`), and the members that leave it take out what the slots and the
  completions handed in, by the phase rule (`TxAcct.leave`).

The accounting reads the barrier only: what a completion means for memory (the transaction's
writes, which its resource `give n c` stands for) is the language's, which hands that resource in
with the completion. Its discipline is the client's: each slot raises its amount with its arrival
(`up n s`), or before it by an operation on the count alone (`early n s`, `TxAcct.expect`), so a
phase cannot complete before an expectation is in; each completion of phase `n`
comes while the barrier is at phase `n` (a completion counts in the phase open when it comes); a
completion comes once. Completions may come before the expectations they match, the count then
below `0`.

Not covered here: members that drop and a count named by an arrival. The barriers' ghost component
of the pool logic covers the same phases for programs (completion rights, `PoolLogic.PhaseRule`,
`BarProtocol.spent_all`), its expectations those made with the arrivals only; this module judges
a phase on the barrier object alone, also for an expectation made apart from an arrival.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-! ## Sums over flags -/

/-- **The sum of the entries of `xs` whose flag in `bs` is set**, entry by entry. -/
def flagSum : List Bool → List Nat → Nat
  | b :: bs, x :: xs => (if b then x else 0) + flagSum bs xs
  | _, _ => 0

/-- A sum over flags is at most the whole sum. -/
theorem flagSum_le : ∀ (bs : List Bool) (xs : List Nat), flagSum bs xs ≤ xs.sum
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | b :: bs, x :: xs => by
    have := flagSum_le bs xs
    simp only [flagSum, List.sum_cons]
    split <;> omega

/-- With no flag set, the sum is `0`. -/
@[simp] theorem flagSum_none (n : Nat) (xs : List Nat) : flagSum (List.replicate n false) xs = 0 := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [List.replicate_succ, flagSum, ih]

/-- **Setting a flag that was clear adds its entry.** -/
theorem flagSum_set : ∀ {bs : List Bool} {xs : List Nat} {c : Nat} {x : Nat},
    bs[c]? = some false → xs[c]? = some x → flagSum (bs.set c true) xs = flagSum bs xs + x
  | [], _, _, _, hb, _ => by simp at hb
  | _ :: _, [], _, _, _, hx => by simp at hx
  | b :: bs, y :: xs, 0, x, hb, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hx
    subst hb hx
    simp [flagSum]; omega
  | b :: bs, y :: xs, c + 1, x, hb, hx => by
    simp only [List.getElem?_cons_succ] at hb hx
    simp only [List.set_cons_succ, flagSum]
    rw [flagSum_set hb hx]; omega

/-- **With every flag set, the sum over flags is the whole sum.** -/
theorem flagSum_of_all : ∀ {bs : List Bool} {xs : List Nat}, (∀ b ∈ bs, b = true) →
    bs.length = xs.length → flagSum bs xs = xs.sum
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | b :: bs, x :: xs, h, hl => by
    have hb : b = true := h b List.mem_cons_self
    subst hb
    simp only [flagSum, ↓reduceIte, List.sum_cons]
    rw [flagSum_of_all (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by simpa using hl)]

/-- **A sum over flags that reaches the whole sum of positive entries has every flag set.** -/
theorem all_of_flagSum_eq : ∀ {bs : List Bool} {xs : List Nat}, bs.length = xs.length →
    (∀ x ∈ xs, 0 < x) → xs.sum ≤ flagSum bs xs → ∀ b ∈ bs, b = true
  | [], _, _, _, _, b, hb => by cases hb
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | b :: bs, x :: xs, hl, hp, he, c, hc => by
    have h1 := flagSum_le bs xs
    have hx := hp x List.mem_cons_self
    simp only [flagSum, List.sum_cons] at he
    have hb : b = true := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at he; omega
      · rfl
    subst hb
    simp only [↓reduceIte] at he
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact all_of_flagSum_eq (by simpa using hl) (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (by omega) c hc

/-- **A sum over flags whose clear flags all stand at `0` is the whole sum.** -/
theorem flagSum_eq_sum_of : ∀ {bs : List Bool} {xs : List Nat}, bs.length = xs.length →
    (∀ (i : Nat) b x, bs[i]? = some b → xs[i]? = some x → b = true ∨ x = 0) →
    flagSum bs xs = xs.sum
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: bs, x :: xs, hl, h => by
    have ih := flagSum_eq_sum_of (bs := bs) (xs := xs) (by simpa using hl)
      (fun i c y hc hy => h (i + 1) c y (by simpa using hc) (by simpa using hy))
    simp only [flagSum, List.sum_cons, ih]
    rcases h 0 b x rfl rfl with rfl | rfl <;> simp

/-- The indices of the flags set in `bs`. -/
def setIdx (bs : List Bool) : List Nat :=
  (List.range bs.length).filter fun i => bs[i]?.getD false

/-- **With every flag set, the indices set are all of them.** -/
theorem setIdx_of_all {bs : List Bool} (h : ∀ b ∈ bs, b = true) :
    setIdx bs = List.range bs.length := by
  unfold setIdx
  refine List.filter_eq_self.2 fun i hi => ?_
  have hi' : i < bs.length := List.mem_range.1 hi
  rw [List.getElem?_eq_getElem hi']
  exact h _ (List.getElem_mem hi')

/-! ## Transaction protocols -/

/-- **A transaction protocol**, fixed at the barrier's creation: its members (`slots`) and phases,
the amount each slot raises with its arrival at each phase (`up`), the completions of each phase
(`down`, positive amounts), what each slot hands in (`pre`) and takes out (`post`) at each phase,
and what each completion hands in (`give`). Balanced: at each phase, the slots raise what the
completions lower. The phase rule (`tx_rule`): what the slots and the completions of a phase hand
in gives what the slots take out. -/
structure TxProtocol (Blk Loc Cell Info : Type) where
  /-- the number of members, the barrier's expected count -/
  slots : Nat
  /-- the number of phases every member arrives at -/
  phases : Nat
  /-- the amount slot `s` raises the pending count by with its arrival at phase `n` -/
  up : Nat → Nat → Nat
  /-- the amount slot `s` raises the pending count by at phase `n` before its arrival, by an
  operation on the count alone (an expectation apart from the arrival); none by default -/
  early : Nat → Nat → Nat := fun _ _ => 0
  /-- the completions of phase `n`, each the amount it lowers the pending count by -/
  down : Nat → List Nat
  /-- what slot `s` hands in when it arrives at phase `n` -/
  pre : Nat → Nat → MProp Blk Loc Cell Info
  /-- what slot `s` takes out when it leaves phase `n` -/
  post : Nat → Nat → MProp Blk Loc Cell Info
  /-- what completion `c` of phase `n` hands in -/
  give : Nat → Nat → MProp Blk Loc Cell Info
  /-- every completion lowers the count by a positive amount -/
  down_pos : ∀ n, ∀ x ∈ down n, 0 < x
  /-- **balance**: what the slots raise at a phase, apart from and with their arrivals, is what its
  completions lower -/
  balanced : ∀ n, ((List.range slots).map (early n)).sum + ((List.range slots).map (up n)).sum =
    (down n).sum
  /-- **the phase rule**: what the slots and the completions of a phase hand in gives what the
  slots take out -/
  tx_rule : ∀ n, n < phases → ∀ r, (sepAll (List.range slots) (pre n) ∗
    sepAll (List.range (down n).length) (give n)) r → sepAll (List.range slots) (post n) r

variable {Blk Loc Cell Info : Type}

namespace TxProtocol

/-- The amounts the slots raise at phase `n` with their arrivals, slot by slot. -/
def ups (π : TxProtocol Blk Loc Cell Info) (n : Nat) : List Nat := (List.range π.slots).map (π.up n)

/-- The amounts the slots raise at phase `n` apart from their arrivals, slot by slot. -/
def earlies (π : TxProtocol Blk Loc Cell Info) (n : Nat) : List Nat :=
  (List.range π.slots).map (π.early n)

/-- **What the barrier holds at phase `n`**, with the slots `arr` arrived and the completions
`done` in: what each of them handed in. -/
def held (π : TxProtocol Blk Loc Cell Info) (n : Nat) (arr done : List Bool) :
    MProp Blk Loc Cell Info :=
  sepAll (setIdx arr) (π.pre n) ∗ sepAll (setIdx done) (π.give n)

end TxProtocol

/-! ## The accounting -/

/-- **The accounting of phase `n`'s pending count at barrier `o`**, under the protocol `π`, with
the slots `ex` that made their expectation apart from their arrival, the slots `arr` arrived (a
flag per slot each) and the completions `done` in (a flag per completion): the barrier expects the
slots, no member has gone, no arrival has named a count, it has as many arrivals as slots arrived, a
slot arrived made its expectation apart first (unless it has none), and the pending count is what
the slots raised less what the completions in lowered. -/
structure TxAcct (π : TxProtocol Blk Loc Cell Info) (n : Nat) (ex arr done : List Bool) (o : Bar) :
    Prop where
  /-- a flag per slot, for the expectations apart -/
  ex_len : ex.length = π.slots
  /-- a slot arrived made its expectation apart, unless it has none -/
  ex_arr : ∀ s, arr[s]? = some true → ex[s]? = some true ∨ π.early n s = 0
  /-- a flag per slot -/
  arr_len : arr.length = π.slots
  /-- a flag per completion of the phase -/
  done_len : done.length = (π.down n).length
  /-- the barrier expects the slots -/
  expected : o.expected = π.slots
  /-- no member has gone -/
  exited : o.exited = []
  /-- none has gone late -/
  late : o.late = 0
  /-- no arrival of the phase has named a count -/
  need : o.need = none
  /-- the arrivals of the phase are the slots arrived -/
  arrived : o.arrived.length = flagSum arr (List.replicate π.slots 1)
  /-- the pending count is what the slots raised, apart from and with their arrivals, less what
  the completions in lowered -/
  count : o.tx = (flagSum ex (π.earlies n) : Int) + flagSum arr (π.ups n) - flagSum done (π.down n)

namespace TxAcct

variable {π : TxProtocol Blk Loc Cell Info} {n : Nat} {ex arr done : List Bool} {o : Bar}

/-- **The accounting starts** at a barrier that expects the slots, has no member gone, no arrival,
no count named and no transaction pending, with nothing arrived and nothing completed. -/
theorem start (π : TxProtocol Blk Loc Cell Info) (n : Nat) (he : o.expected = π.slots)
    (hx : o.exited = []) (hl : o.late = 0) (hn : o.need = none) (ha : o.arrived = [])
    (ht : o.tx = 0) :
    TxAcct π n (List.replicate π.slots false) (List.replicate π.slots false)
      (List.replicate (π.down n).length false) o :=
  ⟨by simp, fun s hs => by simp [List.getElem?_replicate] at hs, by simp, by simp, he, hx, hl, hn,
    by simp [ha], by simp [ht]⟩

/-- **A new barrier for the protocol's slots starts the accounting** of phase `0`. -/
theorem mk' (π : TxProtocol Blk Loc Cell Info) (b : Tid) (s eo : Bool) :
    TxAcct π 0 (List.replicate π.slots false) (List.replicate π.slots false)
      (List.replicate (π.down 0).length false) (Bar.mk' b π.slots s eo) :=
  start π 0 rfl rfl rfl rfl rfl rfl

/-- **An expectation apart from slot `s`'s arrival**, made before it, an operation on the pending
count alone that raises it by the slot's early amount (`early n s`): the accounting holds with the
expectation made, before the phase may close. -/
theorem expect (h : TxAcct π n ex arr done o) {s : Nat} {i : Tid} {a : BarArr}
    (hs : ex[s]? = some false) (har : a.arrives = false) (ht : a.tx = π.early n s) :
    TxAcct π n (ex.set s true) arr done (o.record i a) := by
  have hsl : s < π.slots := by
    have := (List.getElem?_eq_some_iff.1 hs).1; rw [h.ex_len] at this; exact this
  rw [Bar.record_of_not o i har]
  refine ⟨by simp [h.ex_len], fun s' hs' => ?_, h.arr_len, h.done_len, h.expected, h.exited, h.late,
    h.need, h.arrived, ?_⟩
  · rcases h.ex_arr s' hs' with he | he
    · left; rw [List.getElem?_set]; split <;> simp_all
    · exact .inr he
  · show o.tx + a.tx = _
    rw [h.count, ht, flagSum_set (x := π.early n s) hs (by simp [TxProtocol.earlies, hsl])]
    push_cast; omega

/-- **An arrival of slot `s`**, which has not arrived at the phase and made its expectation apart
if it has one, names no count and raises the count by the slot's amount (`up n s`): the accounting
holds with the slot arrived, before the phase may close. -/
theorem arrive (h : TxAcct π n ex arr done o) {s : Nat} {i : Tid} {a : BarArr}
    (hs : arr[s]? = some false) (hex : ex[s]? = some true ∨ π.early n s = 0)
    (hnd : a.need = none) (har : a.arrives = true)
    (ht : a.tx = π.up n s) : TxAcct π n ex (arr.set s true) done (o.record i a) := by
  have hsl : s < π.slots := by
    have := (List.getElem?_eq_some_iff.1 hs).1; rw [h.arr_len] at this; exact this
  refine ⟨h.ex_len, fun s' hs' => ?_, by simp [h.arr_len], h.done_len, by simp [h.expected],
    by simp [h.exited], by simp [h.late], ?_, ?_, ?_⟩
  · rw [List.getElem?_set] at hs'
    split at hs'
    · rename_i he; subst he; exact hex
    · exact h.ex_arr s' hs'
  · simp [Bar.record, har, hnd, h.need]
  · rw [Bar.record_arrived _ _ har, List.length_append, List.length_singleton, h.arrived,
      flagSum_set (x := 1) hs (by simp [hsl])]
  · rw [Bar.record_tx, h.count, ht,
      flagSum_set (x := π.up n s) hs (by simp [TxProtocol.ups, hsl])]
    push_cast; omega

/-- **A completion `c`** that has not come, an operation on the pending count alone that lowers it
by the completion's amount `x`: the accounting holds with the completion in, before the phase may
close. Any thread may make it, a member or not. -/
theorem complete (h : TxAcct π n ex arr done o) {c x : Nat} {i : Tid} {a : BarArr}
    (hc : done[c]? = some false) (hx : (π.down n)[c]? = some x) (har : a.arrives = false)
    (ht : a.tx = -(x : Int)) : TxAcct π n ex arr (done.set c true) (o.record i a) := by
  rw [Bar.record_of_not o i har]
  refine ⟨h.ex_len, h.ex_arr, h.arr_len, by simp [h.done_len], h.expected, h.exited, h.late, h.need,
    h.arrived, ?_⟩
  show o.tx + a.tx = _
  rw [h.count, ht, flagSum_set hc hx]
  push_cast; omega

/-- **Judging the phase**: a complete phase has every slot arrived and every completion in. Its
arrivals reach the slots, so every slot raised its amount, which balance makes all the completions
lower; its count is `0`, so the completions in lowered as much, and each lowers a positive amount,
so none is missing. -/
theorem full_all (h : TxAcct π n ex arr done o) (hf : o.full = true) :
    (∀ b ∈ arr, b = true) ∧ ∀ b ∈ done, b = true := by
  obtain ⟨ht, hc⟩ := (Bar.full_iff o).1 hf
  rw [Bar.counted_of_need h.need, h.late, h.exited, h.expected] at hc
  simp only [Nat.add_zero, List.length_nil, decide_eq_true_eq] at hc
  have hs1 : (List.replicate π.slots 1).sum = π.slots := by
    generalize π.slots = k
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega
  have harr : ∀ b ∈ arr, b = true :=
    all_of_flagSum_eq (xs := List.replicate π.slots 1) (by simp [h.arr_len])
      (fun x hx => by simp [List.eq_of_mem_replicate hx]) (by rw [hs1, ← h.arrived]; exact hc)
  refine ⟨harr, ?_⟩
  have hup : flagSum ex (π.earlies n) + flagSum arr (π.ups n) = (π.down n).sum := by
    rw [flagSum_of_all harr (by simp [TxProtocol.ups, h.arr_len])]
    rw [flagSum_eq_sum_of (by simp [TxProtocol.earlies, h.ex_len]) fun i b x hb hx => ?_]
    · exact π.balanced n
    · have hi : i < π.slots := by
        have := (List.getElem?_eq_some_iff.1 hb).1; rw [h.ex_len] at this; exact this
      have ha : arr[i]? = some true := by
        rw [List.getElem?_eq_getElem (by rw [h.arr_len]; exact hi)]
        exact congrArg some (harr _ (List.getElem_mem _))
      rcases h.ex_arr i ha with he | he
      · rw [he] at hb; exact .inl (Option.some.inj hb).symm
      · right; simp [TxProtocol.earlies, hi] at hx; omega
  have hcount := h.count
  rw [ht] at hcount
  have hcount' : (flagSum ex (π.earlies n) : Int) + flagSum arr (π.ups n) = (π.down n).sum := by
    exact_mod_cast hup
  exact all_of_flagSum_eq (by simp [h.done_len]) (π.down_pos n) (by omega)

/-- **A phase with a completion missing is not complete**, whatever its arrivals. -/
theorem not_full_of_missing (h : TxAcct π n ex arr done o) (hm : false ∈ done) : o.full = false := by
  cases hf : o.full
  · rfl
  · exact absurd ((h.full_all hf).2 false hm) Bool.false_ne_true

/-- **Closing the phase**: a phase that is not complete stays as it is; a complete one has every
slot arrived and every completion in, closes, and the next phase's accounting starts, with nothing
arrived and nothing completed. -/
theorem settle_cases (h : TxAcct π n ex arr done o) :
    (o.full = false ∧ o.settle = o) ∨
    (o.full = true ∧ (∀ b ∈ arr, b = true) ∧ (∀ b ∈ done, b = true) ∧
      o.settle.phase = o.phase + 1 ∧
      TxAcct π (n + 1) (List.replicate π.slots false) (List.replicate π.slots false)
        (List.replicate (π.down (n + 1)).length false) o.settle) := by
  cases hf : o.full
  · exact .inl ⟨rfl, by simp [Bar.settle, hf]⟩
  · obtain ⟨ha, hd⟩ := h.full_all hf
    have ht : o.tx = 0 := ((Bar.full_iff o).1 hf).1
    refine .inr ⟨rfl, ha, hd, by simp [Bar.settle, hf], ?_⟩
    simp only [Bar.settle, hf, ↓reduceIte]
    exact start π (n + 1) h.expected h.exited rfl rfl rfl ht

/-- **The leave rule**: the members that leave a complete phase take out what the protocol's
`post` gives them, from what the slots arrived and the completions in handed in (`held`), which
the judgement makes all of them (`full_all`), by the phase rule (`TxProtocol.tx_rule`). -/
theorem leave (h : TxAcct π n ex arr done o) (hf : o.full = true) (hn : n < π.phases)
    {r : Res Blk Loc Cell Info} (hr : π.held n arr done r) :
    sepAll (List.range π.slots) (π.post n) r := by
  obtain ⟨ha, hd⟩ := h.full_all hf
  refine π.tx_rule n hn r ?_
  unfold TxProtocol.held at hr
  rwa [setIdx_of_all ha, setIdx_of_all hd, h.arr_len, h.done_len] at hr

end TxAcct

end FVM.Concurrency
