import FVM.Libraries.Concurrency.Model.Extension.Extend

/-!
# One thread under SC: every read sees the latest write

On graphs whose events are all in thread `0`, consistency under SC with initial values
(`SC.splitInit init`) is "every read returns the latest earlier write of its location, or the
initial value" (`SeesLatest`, read off the registers `regs` the labels leave):

* `seesLatest_of_graph`: a well-formed consistent graph whose only thread is the list `ls` makes
  every read of `ls` see the latest earlier write. A read that does not closes a two-event cycle
  of program order and communication: its source is later in the thread (`po ; rf`), or a write
  between them is coherence-after its source (`po ; fr`) or before it (`po ; co`), or it is
  sourceless with an earlier write (`po ; frNone`). Any model that forbids such cycles
  (`NoPoCom`) makes every read see the latest write (`seesLatest_of_noPoCom`), when values follow
  reads-from and sourceless reads return the initial value; SC does, by `acyclic (po ∪ com)`
  (`SC.noPoCom`);
* `cons_oneThreadRf`: conversely, when the reads of a list of reads and writes see the latest
  writes, the list's own graph (`oneThreadRf`: reads-from the latest earlier write, coherence the
  list order) is well formed and consistent, every `po ∪ com` edge going forward in the list;
* `readSrc_last`: the latest write of a location is a coherence-maximal write, so a read appended
  to thread `0` that returns it extends a consistent graph (`snoc_pre`);
* **for every model with no `po ; com` two-cycle** (`NoPoCom`; SC has none, `SC.noPoCom`), with no
  event reading from itself: every reading event, a read or an update, sees the latest earlier write
  (`seesLatestR_of_noPoCom`), the latest write of a location is a source for a new read
  (`readSrc_last_of_noPoCom`), and a location of a well-formed graph has one source value
  (`readSrc_value_unique`).

This is what the one-thread obligation of a language bound to SC asks of a sequential memory of
registers (docs: graphs and models, "One thread sees the latest write").
-/

namespace FVM.Concurrency

open Graph RE

variable {Md X V O : Type} [DecidableEq X]

/-! ## The registers a list of labels leaves -/

/-- The registers after one label: a write sets its location. -/
def stepR (s : X → V) (l : Lab Md X V O) : X → V :=
  fun y => if l.loc? = some y then l.wval?.getD (s y) else s y

/-- The registers after a list of labels, from `s`. -/
def regs (s : X → V) (ls : List (Lab Md X V O)) : X → V := ls.foldl stepR s

/-- **Every read sees the latest earlier write**, from the registers `init`. -/
def SeesLatest (init : X → V) (ls : List (Lab Md X V O)) : Prop :=
  ∀ i (hi : i < ls.length) m x v, ls[i] = .rd m x v → v = regs init (ls.take i) x

/-- Position `k` of `ls` is a write to `x`. -/
def WritesAt (ls : List (Lab Md X V O)) (x : X) (k : Nat) : Prop :=
  ∃ l, ls[k]? = some l ∧ l.isW = true ∧ l.loc? = some x

theorem stepR_of_not {s : X → V} {l : Lab Md X V O} {x : X}
    (h : ¬ (l.isW = true ∧ l.loc? = some x)) : stepR s l x = s x := by
  unfold stepR
  split
  · rename_i hx
    cases l <;> simp_all [Lab.isW, Lab.wval?]
  · rfl

theorem stepR_of_isW {s : X → V} {l : Lab Md X V O} {x : X} {v : V} (hx : l.loc? = some x)
    (hv : l.wval? = some v) : stepR s l x = v := by
  simp [stepR, hx, hv]

theorem regs_take_succ (s : X → V) (ls : List (Lab Md X V O)) (i : Nat) (h : i < ls.length) :
    regs s (ls.take (i + 1)) = stepR (regs s (ls.take i)) ls[i] := by
  have h1 : ls.take (i + 1) = ls.take i ++ [ls[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [h1]; simp only [regs, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- No write to `x` before position `i`: `x` holds its starting value. -/
theorem regs_none (s : X → V) (ls : List (Lab Md X V O)) (x : X) :
    ∀ i, (∀ k, k < i → ¬ WritesAt ls x k) → regs s (ls.take i) x = s x
  | 0, _ => by simp [regs]
  | i + 1, h => by
    by_cases hi : i < ls.length
    · rw [regs_take_succ s ls i hi, stepR_of_not]
      · exact regs_none s ls x i fun k hk => h k (by omega)
      · rintro ⟨hW, hx⟩
        exact h i (by omega) ⟨_, List.getElem?_eq_getElem hi, hW, hx⟩
    · rw [List.take_of_length_le (by omega)]
      rw [← List.take_of_length_le (l := ls) (i := i) (by omega)]
      exact regs_none s ls x i fun k hk => h k (by omega)

/-- The latest write to `x` before position `i` is at `j`, writing `v`. -/
theorem regs_some (s : X → V) (ls : List (Lab Md X V O)) (x : X) (j : Nat) (hj : j < ls.length)
    (v : V) (hx : ls[j].loc? = some x) (hv : ls[j].wval? = some v) :
    ∀ i, j < i → i ≤ ls.length → (∀ k, j < k → k < i → ¬ WritesAt ls x k) →
      regs s (ls.take i) x = v
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, hji, hil, h => by
    rw [regs_take_succ s ls i (by omega)]
    by_cases hij : j = i
    · subst hij; exact stepR_of_isW hx hv
    · rw [stepR_of_not]
      · exact regs_some s ls x j hj v hx hv i (by omega) (by omega)
          fun k hjk hki => h k hjk (by omega)
      · rintro ⟨hW, hx'⟩
        exact h i (by omega) (by omega) ⟨_, List.getElem?_eq_getElem (by omega), hW, hx'⟩

/-! ## Graphs whose only thread is a list -/

/-- **No two-event cycle of program order and communication**: no event is before another in
program order and after it in communication. -/
def Graph.NoPoCom (G : Graph Md X V O) : Prop :=
  ∀ a b, G.po a b → ¬ (com : RE Md X V O).den G b a

section Graphs

variable {init : X → V} {ls : List (Lab Md X V O)} {G : Graph Md X V O}

omit [DecidableEq X] in
theorem wval_isSome {l : Lab Md X V O} (h : l.isW = true) : ∃ v, l.wval? = some v := by
  cases l <;> simp_all [Lab.isW, Lab.wval?]

/-- **A one-thread graph with no `po ; com` two-cycle makes every read see the latest earlier
write**, when values follow reads-from and sourceless reads return the initial value. -/
theorem seesLatest_of_noPoCom (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none)
    (hW : G.Wf) (hv : G.ValOk) (hi : G.InitVal init) (hpc : G.NoPoCom) : SeesLatest init ls := by
  have labAt : ∀ i (hi : i < ls.length), G.lab ⟨0, i⟩ = some ls[i] := fun i hi => by
    rw [hlab]; simp [hi]
  have memAt : ∀ e, G.mem e → e.tid = 0 ∧ e.idx < ls.length := fun e he => by
    unfold Graph.mem at he; rw [hlab] at he
    split at he
    · rename_i h; exact ⟨h, by simpa using he⟩
    · simp at he
  have poE : ∀ j k (hk : k < ls.length), j < k → G.po ⟨0, j⟩ ⟨0, k⟩ :=
    fun j k hk hjk => .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, hjk, (mem_iff _).mpr (by
        have := (Graph.lab_isSome_iff (G := G) ⟨0, k⟩).mp (by rw [labAt k hk]; rfl)
        exact this)⟩))
  -- a write to `x` at position `k`
  have wAt : ∀ x k, WritesAt ls x k → G.isW ⟨0, k⟩ ∧ G.loc? ⟨0, k⟩ = some x ∧ k < ls.length :=
    fun x k ⟨l, hl, hWl, hxl⟩ => by
      have hk : k < ls.length := by simpa using (by rw [hl]; rfl : (ls[k]?).isSome = true)
      rw [List.getElem?_eq_getElem hk] at hl; cases hl
      exact ⟨⟨_, labAt k hk, hWl⟩, by simp [Graph.loc?, labAt k hk, hxl], hk⟩
  intro i hil m x a hra
  have hle : G.lab ⟨0, i⟩ = some (.rd m x a) := by rw [labAt i hil, hra]
  have hR : G.isR ⟨0, i⟩ := ⟨_, hle, rfl⟩
  have hloc : G.loc? ⟨0, i⟩ = some x := by simp [Graph.loc?, hle, Lab.loc?]
  cases hrf : G.rf ⟨0, i⟩ with
  | none =>
    have hval := hi ⟨0, i⟩ x a hrf hloc (by rw [hle]; rfl)
    rw [hval, regs_none init ls x i fun k hki hk => ?_]
    obtain ⟨hWk, hxk, hk⟩ := wAt x k hk
    exact hpc _ _ (poE k i hil hki)
      (.inr (.inr (.inr ⟨by simp; omega, hrf, hR, hWk, ⟨x, hloc, hxk⟩⟩)))
  | some w =>
    obtain ⟨_, hWw, y, hy1, hy2⟩ := hW.rf_dom _ _ hrf
    rw [hloc] at hy1; cases hy1
    obtain ⟨hwt, hwi⟩ := memAt w (Graph.mem_of_has hWw)
    obtain ⟨wt, j⟩ := w
    simp only at hwt hwi; subst hwt
    obtain ⟨lw, hlw, hWl⟩ := hWw
    rw [labAt j hwi] at hlw; cases hlw
    obtain ⟨v, hwv⟩ := wval_isSome hWl
    have hxj : ls[j].loc? = some x := by simpa [Graph.loc?, labAt j hwi] using hy2
    have hval := hv _ _ hrf
    rw [hle, labAt j hwi] at hval
    simp only [Option.bind_some, Lab.rval?, hwv, Option.some.injEq] at hval
    rw [hval]
    have hji : j < i := by
      rcases Nat.lt_trichotomy j i with h | h | h
      · exact h
      · subst h; rw [hra] at hWl; cases hWl
      · exact absurd (.inl hrf) (hpc _ _ (poE i j hwi h))
    refine (regs_some init ls x j hwi v hxj hwv i hji (by omega) fun k hjk hki hk => ?_).symm
    obtain ⟨hWk, hxk, hk'⟩ := wAt x k hk
    have hne : (⟨0, j⟩ : Eid) ≠ ⟨0, k⟩ := by simp; omega
    rcases hW.co_total _ _ ⟨_, labAt j hwi, hWl⟩ hWk ⟨x, hy2, hxk⟩ hne with hco | hco
    · exact hpc _ _ (poE k i hil hki) (.inr (.inr (.inl ⟨by simp; omega, ⟨0, j⟩, hrf, hco⟩)))
    · exact hpc _ _ (poE j k hk' hjk) (.inr (.inl hco))

omit [DecidableEq X] in
/-- **SC forbids `po ; com` two-cycles**: both are inside its order `po ∪ com`, which is
acyclic. -/
theorem SC.noPoCom (hac : Acyclic ((SC.ord : RE Md X V O).den G)) : G.NoPoCom :=
  fun a _ hab hba => hac a (.tail (.single (SC.ord_den.mpr (.inl hab))) (.inr hba))

/-- **A one-thread consistent graph makes every read see the latest earlier write.** -/
theorem seesLatest_of_graph (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none)
    (hW : G.Wf) (hc : (SC.splitInit init : SplitModel Md X V O).pre G) : SeesLatest init ls :=
  let ⟨hv, hac, _, _, hi⟩ := SC.cons_split_iff.mp hc
  seesLatest_of_noPoCom hlab hW hv hi (SC.noPoCom hac)

/-- **The latest write of a location is a source for a new read** of a one-thread consistent
graph: a coherence-maximal write with the latest value, or none when the location has no write. -/
theorem readSrc_last (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none)
    (hW : G.Wf) (hc : (SC.splitInit init : SplitModel Md X V O).pre G) (x : X) :
    ∃ src, ReadSrc init G x (regs init ls x) src := by
  classical
  obtain ⟨-, hac, -, -, -⟩ := SC.cons_split_iff.mp hc
  have labAt : ∀ i (hi : i < ls.length), G.lab ⟨0, i⟩ = some ls[i] := fun i hi => by
    rw [hlab]; simp [hi]
  have memAt : ∀ e, G.mem e → e.tid = 0 ∧ e.idx < ls.length := fun e he => by
    unfold Graph.mem at he; rw [hlab] at he
    split at he
    · rename_i h; exact ⟨h, by simpa using he⟩
    · simp at he
  -- the writes of `G` to `x` are the positions of `ls` writing `x`
  have wPos : ∀ w, G.isW w → G.loc? w = some x → w = ⟨0, w.idx⟩ ∧ WritesAt ls x w.idx := by
    intro w hWw hx
    obtain ⟨ht, hi⟩ := memAt w (mem_of_has hWw)
    obtain ⟨wt, k⟩ := w
    simp only at ht hi; subst ht
    obtain ⟨l, hl, hWl⟩ := hWw
    rw [labAt k hi] at hl; cases hl
    exact ⟨rfl, _, List.getElem?_eq_getElem hi, hWl, by simpa [Graph.loc?, labAt k hi] using hx⟩
  by_cases hex : ∃ k, k < ls.length ∧ WritesAt ls x k
  · -- the last write to `x`
    let p : Nat → Bool := fun k => decide (WritesAt ls x k)
    have hlast : ∃ j, j < ls.length ∧ WritesAt ls x j ∧
        ∀ k, j < k → k < ls.length → ¬ WritesAt ls x k := by
      obtain ⟨k₀, hk₀, hw₀⟩ := hex
      have key : ∀ n, n ≤ ls.length → (∃ k, k < n ∧ WritesAt ls x k) →
          ∃ j, j < n ∧ WritesAt ls x j ∧ ∀ k, j < k → k < n → ¬ WritesAt ls x k := by
        intro n
        induction n with
        | zero => rintro _ ⟨k, hk, _⟩; omega
        | succ n ih =>
          intro hn hk
          by_cases hn' : WritesAt ls x n
          · exact ⟨n, by omega, hn', fun k h1 h2 => by omega⟩
          · obtain ⟨k, hk1, hk2⟩ := hk
            have hkn : k < n := by
              rcases Nat.lt_or_ge k n with h | h
              · exact h
              · have : k = n := by omega
                subst this; exact absurd hk2 hn'
            obtain ⟨j, hj1, hj2, hj3⟩ := ih (by omega) ⟨k, hkn, hk2⟩
            refine ⟨j, by omega, hj2, fun k' h1 h2 => ?_⟩
            by_cases hk' : k' = n
            · subst hk'; exact hn'
            · exact hj3 k' h1 (by omega)
      exact key ls.length (Nat.le_refl _) ⟨k₀, hk₀, hw₀⟩
    obtain ⟨j, hj, hwj, hjmax⟩ := hlast
    obtain ⟨lw, hlw, hWl, hxl⟩ := hwj
    rw [List.getElem?_eq_getElem hj] at hlw; cases hlw
    obtain ⟨v, hv⟩ := wval_isSome hWl
    have hreg : regs init ls x = v := by
      have := regs_some init ls x j hj v hxl hv ls.length hj (Nat.le_refl _)
        fun k h1 h2 => hjmax k h1 h2
      rwa [List.take_length] at this
    refine ⟨some ⟨0, j⟩, .inl ⟨⟨0, j⟩, rfl, ⟨_, labAt j hj, hWl⟩,
      by simp [Graph.loc?, labAt j hj, hxl], fun b hb => ?_, by simp [labAt j hj, hv, hreg]⟩⟩
    obtain ⟨_, hWb, y, hy1, hy2⟩ := hW.co_dom _ _ hb
    simp only [Graph.loc?, labAt j hj, hxl, Option.bind_some, Option.some.injEq] at hy1
    subst hy1
    obtain ⟨hb0, hbw⟩ := wPos b hWb hy2
    have hbj : b.idx ≠ j := fun h => hW.co_irrefl _ (by rw [hb0, h] at hb; exact hb)
    have hbl := (memAt b (mem_of_has hWb)).2
    rcases Nat.lt_or_gt_of_ne hbj with h | h
    · -- `b` before `j` in the thread: a `po ∪ co` cycle
      have hpo : (SC.ord : RE Md X V O).den G b ⟨0, j⟩ := SC.ord_den.mpr
        (.inl (.single (Graph.poStep_iff_union.mpr (.inl ⟨by rw [hb0], h, (mem_iff _).mpr (by
          have := (Graph.lab_isSome_iff (G := G) ⟨0, j⟩).mp (by rw [labAt j hj]; rfl)
          exact this)⟩))))
      exact hac _ (.tail (.single hpo) (SC.ord_den.mpr (.inr (.inr (.inl hb)))))
    · exact hjmax b.idx h hbl hbw
  · refine ⟨none, .inr ⟨rfl, fun w hWw hx => ?_, ?_⟩⟩
    · obtain ⟨_, hk⟩ := wPos w hWw hx
      exact hex ⟨w.idx, (memAt w (mem_of_has hWw)).2, hk⟩
    · have := regs_none init ls x ls.length fun k hk h => hex ⟨k, hk, h⟩
      rwa [List.take_length] at this

/-! ### The list's own graph -/

/-- the last position below `i` satisfying `p` -/
def lastIdx (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | k + 1 => if p k then some k else lastIdx p k

theorem lastIdx_some {p : Nat → Bool} : ∀ {i j : Nat}, lastIdx p i = some j →
    j < i ∧ p j = true ∧ ∀ k, j < k → k < i → p k = false
  | 0, _, h => by simp [lastIdx] at h
  | i + 1, j, h => by
    unfold lastIdx at h
    split at h
    · cases h; exact ⟨by omega, by assumption, fun k h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨h1, h2, h3⟩ := lastIdx_some h
      refine ⟨by omega, h2, fun k hk1 hk2 => ?_⟩
      by_cases hk : k = i
      · subst hk; simpa using hp
      · exact h3 k hk1 (by omega)

theorem lastIdx_none {p : Nat → Bool} : ∀ {i : Nat}, lastIdx p i = none → ∀ k, k < i → p k = false
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | i + 1, h, k, hk => by
    unfold lastIdx at h
    split at h
    · cases h
    · rename_i hp
      by_cases hki : k = i
      · subst hki; simpa using hp
      · exact lastIdx_none h k (by omega)

/-- position `j` of `ls` is a write to `x`, as a test -/
def writesAtB (ls : List (Lab Md X V O)) (x : X) (j : Nat) : Bool :=
  match ls[j]? with
  | some l => l.isW && l.loc? == some x
  | none => false

theorem writesAtB_iff {ls : List (Lab Md X V O)} {x : X} {j : Nat} :
    writesAtB ls x j = true ↔ WritesAt ls x j := by
  unfold writesAtB WritesAt
  cases h : ls[j]? with
  | none => simp
  | some l => simp

theorem writesAtB_det {ls : List (Lab Md X V O)} {x y : X} {j : Nat} (hx : writesAtB ls x j = true)
    (hy : writesAtB ls y j = true) : x = y := by
  obtain ⟨l, h1, _, h2⟩ := writesAtB_iff.mp hx
  obtain ⟨l', h1', _, h2'⟩ := writesAtB_iff.mp hy
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rfl

/-- the source of the read at position `i`: the latest earlier write to its location -/
def srcIdx (ls : List (Lab Md X V O)) (i : Nat) : Option Nat :=
  match ls[i]? with
  | some (.rd _ x _) => lastIdx (writesAtB ls x) i
  | _ => none

/-- **The list's own graph**: one thread, reads-from the latest earlier write to the location,
coherence the list order on writes to a location. -/
def oneThreadRf (ls : List (Lab Md X V O)) : Graph Md X V O where
  thr := [ls]
  rf e := if e.tid = 0 then (srcIdx ls e.idx).map fun j => ⟨0, j⟩ else none
  co a b := a.tid = 0 ∧ b.tid = 0 ∧ a.idx < b.idx ∧
    ∃ x, writesAtB ls x a.idx = true ∧ writesAtB ls x b.idx = true

theorem thr_oneThreadRf (u : Nat) :
    (oneThreadRf ls).thr[u]?.getD [] = if u = 0 then ls else [] := by
  cases u <;> simp [oneThreadRf]

theorem lab_oneThreadRf (e : Eid) :
    (oneThreadRf ls).lab e = if e.tid = 0 then ls[e.idx]? else none := by
  rw [lab_getD, thr_oneThreadRf]; split <;> simp

theorem rf_oneThreadRf {r w : Eid} (h : (oneThreadRf ls).rf r = some w) :
    r.tid = 0 ∧ w = ⟨0, w.idx⟩ ∧ ∃ m x a, ls[r.idx]? = some (.rd m x a) ∧
      lastIdx (writesAtB ls x) r.idx = some w.idx := by
  have h' : (if r.tid = 0 then (srcIdx ls r.idx).map (fun j => (⟨0, j⟩ : Eid)) else none) =
      some w := h
  split at h'
  · rename_i ht
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h'
    unfold srcIdx at hj
    split at hj
    · rename_i m x a hl
      exact ⟨ht, rfl, m, x, a, hl, hj⟩
    · cases hj
  · cases h'

theorem rf_oneThreadRf_none {i : Nat} {x : X} {a : V} {mo : Md} (hl : ls[i]? = some (.rd mo x a))
    (h : (oneThreadRf ls).rf ⟨0, i⟩ = none) : lastIdx (writesAtB ls x) i = none := by
  have h' : (if (0 : Nat) = 0 then (srcIdx ls i).map (fun j => (⟨0, j⟩ : Eid)) else none) =
      none := h
  simp only [↓reduceIte, Option.map_eq_none_iff] at h'
  unfold srcIdx at h'; rw [hl] at h'; exact h'

/-- Labels that are reads or writes. -/
def IsRW (l : Lab Md X V O) : Prop := (∃ m x v, l = .rd m x v) ∨ ∃ m x v, l = .wr m x v

/-- In the list's own graph of reads and writes, program order goes forward in the list. -/
theorem po_oneThreadRf (hrw : ∀ l ∈ ls, IsRW l) {a b : Eid} (h : (oneThreadRf ls).po a b) :
    a.idx < b.idx := by
  have hstep : ∀ a b, (oneThreadRf ls).poStep a b → a.idx < b.idx := by
    have notSync : ∀ e u,
        (oneThreadRf ls).lab e ≠ some (.spawn u) ∧ (oneThreadRf ls).lab e ≠ some (.join u) := by
      intro e u
      rw [lab_oneThreadRf]
      split
      · constructor
        · intro he
          rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        · intro he
          rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · simp
    have notBad : ∀ e u,
        (oneThreadRf ls).lab e ≠ some (.early u) ∧ (oneThreadRf ls).lab e ≠ some (.join u) := by
      intro e u
      rw [lab_oneThreadRf]
      split
      · constructor
        · intro he
          rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
        · intro he
          rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · simp
    have notArr : ∀ e β n, (oneThreadRf ls).lab e ≠ some (.arrive β n) := by
      intro e β n
      rw [lab_oneThreadRf]
      split
      · intro he
        rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · simp
    have notDrop : ∀ e β n, (oneThreadRf ls).lab e ≠ some (.drop β n .sync) := by
      intro e β n
      rw [lab_oneThreadRf]
      split
      · intro he
        rcases hrw _ (List.mem_of_getElem? he) with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
      · simp
    intro a b h
    rcases Graph.poStep_iff_union.mp h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨u, h, _⟩ |
      (⟨u, h, _⟩ | ⟨u, h, _⟩) | ⟨β, n, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact h
    · exact absurd h (notSync a _).1
    · exact absurd h (notSync b _).2
    · exact absurd h (notSync a _).1
    · exact absurd h (notBad a _).1
    · exact absurd h (notBad a _).2
    · exact absurd h (notArr a β n)
    · exact absurd h (notDrop a β n)
  induction h with
  | single h1 => exact hstep _ _ h1
  | tail _ h2 ih => exact Nat.lt_trans ih (hstep _ _ h2)

/-- **The list's own graph of a list of reads and writes whose reads see the latest writes is
well formed and consistent.** -/
theorem cons_oneThreadRf {init : X → V} (hrw : ∀ l ∈ ls, IsRW l) (hs : SeesLatest init ls) :
    (oneThreadRf ls).Wf ∧ (SC.splitInit init : SplitModel Md X V O).cons (oneThreadRf ls) := by
  have memAt : ∀ e, (oneThreadRf ls).mem e → e.tid = 0 ∧ e.idx < ls.length := fun e he => by
    unfold Graph.mem at he; rw [lab_oneThreadRf] at he
    split at he
    · rename_i h; exact ⟨h, by simpa using he⟩
    · simp at he
  have labOf : ∀ e (ht : e.tid = 0), (oneThreadRf ls).lab e = ls[e.idx]? := fun e ht => by
    rw [lab_oneThreadRf]; simp [ht]
  have notW : ∀ i mo x a, ls[i]? = some (.rd mo x a) → ∀ y, writesAtB ls y i = false := by
    intro i mo x a h y
    unfold writesAtB; rw [h]; rfl
  have hWf : (oneThreadRf ls).Wf := by
    refine ⟨fun r w h => ?_, fun a b h => ?_, fun a h => ?_, fun a b c h1 h2 => ?_,
      fun a b ha hb hab hne => ?_⟩
    · obtain ⟨ht, hw, mo, x, a, hl, hj⟩ := rf_oneThreadRf h
      obtain ⟨_, hwx, _⟩ := lastIdx_some hj
      obtain ⟨l, hl', hW, hx⟩ := writesAtB_iff.mp hwx
      have hr : (oneThreadRf ls).lab r = some (.rd mo x a) := by rw [labOf r ht]; exact hl
      have hwl : (oneThreadRf ls).lab w = some l := by rw [hw, labOf _ rfl]; exact hl'
      exact ⟨⟨_, hr, rfl⟩, ⟨_, hwl, hW⟩, ⟨x, by simp [Graph.loc?, hr, Lab.loc?],
        by simp [Graph.loc?, hwl, hx]⟩⟩
    · obtain ⟨ha, hb, _, x, hxa, hxb⟩ := h
      obtain ⟨la, hla, hWa, hlxa⟩ := writesAtB_iff.mp hxa
      obtain ⟨lb, hlb, hWb, hlxb⟩ := writesAtB_iff.mp hxb
      have h1 : (oneThreadRf ls).lab a = some la := by rw [labOf a ha]; exact hla
      have h2 : (oneThreadRf ls).lab b = some lb := by rw [labOf b hb]; exact hlb
      exact ⟨⟨_, h1, hWa⟩, ⟨_, h2, hWb⟩, ⟨x, by simp [Graph.loc?, h1, hlxa],
        by simp [Graph.loc?, h2, hlxb]⟩⟩
    · exact Nat.lt_irrefl _ h.2.2.1
    · obtain ⟨ha, _, hab, x, hxa, hxb⟩ := h1
      obtain ⟨_, hc, hbc, y, hyb, hyc⟩ := h2
      have := writesAtB_det hxb hyb; subst this
      exact ⟨ha, hc, Nat.lt_trans hab hbc, x, hxa, hyc⟩
    · obtain ⟨la, hla, hWa⟩ := ha
      obtain ⟨lb, hlb, hWb⟩ := hb
      obtain ⟨x, hxa, hxb⟩ := hab
      obtain ⟨hat, _⟩ := memAt a (Graph.mem_of_has ⟨_, hla, hWa⟩)
      obtain ⟨hbt, _⟩ := memAt b (Graph.mem_of_has ⟨_, hlb, hWb⟩)
      rw [labOf a hat] at hla
      rw [labOf b hbt] at hlb
      simp only [Graph.loc?, labOf a hat, labOf b hbt, hla, hlb, Option.bind_some] at hxa hxb
      have hwa : writesAtB ls x a.idx = true := writesAtB_iff.mpr ⟨_, hla, hWa, hxa⟩
      have hwb : writesAtB ls x b.idx = true := writesAtB_iff.mpr ⟨_, hlb, hWb, hxb⟩
      have hidx : a.idx ≠ b.idx := fun h => hne (by
        obtain ⟨at', ai⟩ := a; obtain ⟨bt, bi⟩ := b; simp only at hat hbt h; subst hat hbt h; rfl)
      rcases Nat.lt_or_gt_of_ne hidx with h | h
      · exact .inl ⟨hat, hbt, h, x, hwa, hwb⟩
      · exact .inr ⟨hbt, hat, h, x, hwb, hwa⟩
  refine ⟨hWf, SC.cons_split_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · -- values of reads with a source
    intro r w h
    obtain ⟨ht, hw, mo, x, a, hl, hj⟩ := rf_oneThreadRf h
    obtain ⟨hji, hwx, hlater⟩ := lastIdx_some hj
    have hi : r.idx < ls.length := by simpa using (by rw [hl]; rfl : (ls[r.idx]?).isSome = true)
    obtain ⟨lw, hlw, hWl, hxl⟩ := writesAtB_iff.mp hwx
    have hjl : w.idx < ls.length := by simpa using (by rw [hlw]; rfl : (ls[w.idx]?).isSome = true)
    rw [List.getElem?_eq_getElem hjl] at hlw; cases hlw
    obtain ⟨v, hv⟩ := wval_isSome hWl
    have hsee := hs r.idx hi mo x a
      (Option.some.inj (by rw [List.getElem?_eq_getElem hi] at hl; exact hl))
    have hlast := regs_some init ls x w.idx hjl v hxl hv r.idx hji (by omega)
      fun k hjk hki hk => by
        have := writesAtB_iff.mpr hk; rw [hlater k hjk hki] at this; cases this
    rw [labOf r ht, hl, hw, labOf _ rfl, List.getElem?_eq_getElem hjl]
    simp only [Option.bind_some, Lab.rval?, hv]
    rw [hsee, hlast]
  · -- every `po ∪ com` edge goes forward in the list
    apply acyclic_of_rank fun e => e.idx
    intro a b hab
    rcases SC.ord_den.mp hab with h | h | h | ⟨hne, w0, h0, hco⟩ |
        ⟨hne, hn, ⟨la, hla, hR⟩, ⟨lb, hlb, hW⟩, ⟨x, hx1, hx2⟩⟩
    · exact po_oneThreadRf hrw h
    · obtain ⟨_, hw, _, _, _, _, hj⟩ := rf_oneThreadRf h
      rw [hw]; exact (lastIdx_some hj).1
    · exact h.2.2.1
    · obtain ⟨_, hw, mo, x, _, hl, hj⟩ := rf_oneThreadRf h0
      obtain ⟨hji, hwx, hlater⟩ := lastIdx_some hj
      obtain ⟨_, hbt, hjb, y, hy0, hyb⟩ := hco
      rw [hw] at hy0
      have := writesAtB_det hwx hy0; subst this
      rw [hw] at hjb
      apply Classical.byContradiction
      intro hab'
      rcases Nat.lt_or_ge b.idx a.idx with h | h
      · rw [hlater b.idx hjb h] at hyb; cases hyb
      · have hba : b.idx = a.idx := by omega
        rw [hba, notW _ _ _ _ hl] at hyb; cases hyb
    · obtain ⟨hat, hai⟩ := memAt a (Graph.mem_of_has ⟨_, hla, hR⟩)
      obtain ⟨hbt, hbi⟩ := memAt b (Graph.mem_of_has ⟨_, hlb, hW⟩)
      rw [labOf a hat, List.getElem?_eq_getElem hai] at hla; cases hla
      rw [labOf b hbt, List.getElem?_eq_getElem hbi] at hlb; cases hlb
      rcases hrw _ (List.getElem_mem hai) with ⟨mo, y, a', hy⟩ | ⟨_, _, _, hy⟩
      · simp only [Graph.loc?, labOf a hat, labOf b hbt, List.getElem?_eq_getElem hai,
          List.getElem?_eq_getElem hbi, Option.bind_some, hy, Lab.loc?,
          Option.some.injEq] at hx1 hx2
        subst hx1
        have hls : ls[a.idx]? = some (.rd mo y a') := by rw [List.getElem?_eq_getElem hai, hy]
        have hwb : writesAtB ls y b.idx = true :=
          writesAtB_iff.mpr ⟨_, List.getElem?_eq_getElem hbi, hW, hx2⟩
        obtain ⟨at', ai⟩ := a
        simp only at hat hai hls hy hn ⊢; subst hat
        have hnone := rf_oneThreadRf_none hls hn
        apply Classical.byContradiction
        intro hab'
        rcases Nat.lt_or_ge b.idx ai with h | h
        · rw [lastIdx_none hnone _ h] at hwb; cases hwb
        · have hba : b.idx = ai := by omega
          rw [hba, notW _ _ _ _ hls] at hwb; cases hwb
      · rw [hy] at hR; cases hR
  · -- no update
    intro a ha
    obtain ⟨la, hla, hU, -⟩ := SC.atomicity_den.mp ha
    obtain ⟨ht, hi⟩ := memAt a (mem_of_lab hla)
    rw [labOf a ht, List.getElem?_eq_getElem hi] at hla; cases hla
    rcases hrw _ (List.getElem_mem hi) with ⟨_, _, _, hy⟩ | ⟨_, _, _, hy⟩ <;> rw [hy] at hU <;>
      cases hU
  · -- no causal edge: every event is a read or a write
    refine Cat.causalAx_holds_of fun a b ⟨la, _, hla, _, hab⟩ => ?_
    obtain ⟨ht, hi⟩ := memAt a (mem_of_lab hla)
    rw [labOf a ht, List.getElem?_eq_getElem hi] at hla; cases hla
    have hsrc := Lab.cauEdge_cauSrc hab
    rcases hrw _ (List.getElem_mem hi) with ⟨_, _, _, hy⟩ | ⟨_, _, _, hy⟩ <;> rw [hy] at hsrc <;>
      cases hsrc
  · -- values of reads without a source
    intro r x v hn hloc hval
    have hr := mem_of_loc? hloc
    obtain ⟨ht, hi⟩ := memAt r hr
    rw [Graph.loc?, labOf r ht, List.getElem?_eq_getElem hi] at hloc
    rw [labOf r ht, List.getElem?_eq_getElem hi] at hval
    rcases hrw _ (List.getElem_mem hi) with ⟨mo, y, a, hy⟩ | ⟨_, _, _, hy⟩
    · simp only [hy, Option.bind_some, Lab.loc?, Lab.rval?, Option.some.injEq] at hloc hval
      subst hloc hval
      have hls : ls[r.idx]? = some (.rd mo y a) := by rw [List.getElem?_eq_getElem hi, hy]
      obtain ⟨rt, ri⟩ := r
      simp only at ht hi hls hy; subst ht
      have hnone := rf_oneThreadRf_none hls hn
      rw [hs ri hi mo y a hy, regs_none init ls y ri fun k hki hk => by
        have := lastIdx_none hnone k hki; rw [writesAtB_iff.mpr hk] at this; cases this]
    · simp [hy, Lab.rval?] at hval

end Graphs


/-! ## One-thread graphs: reads and updates see the latest write -/

section Generic

variable {init : X → V} {ls : List (Lab Md X V O)} {G : Graph Md X V O}

omit [DecidableEq X] in
theorem isR_of_rval {l : Lab Md X V O} {a : V} (h : l.rval? = some a) : l.isR = true := by
  cases l <;> simp_all [Lab.rval?, Lab.isR]

/-- **A one-thread graph with no `po ; com` two-cycle and no event reading from itself makes every
reading event, a read or an update, see the latest earlier write**, when values follow reads-from
and sourceless reads return the initial value (`seesLatest_of_noPoCom`, for reads, does without
the last condition). -/
theorem seesLatestR_of_noPoCom (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none)
    (hW : G.Wf) (hv : G.ValOk) (hi : G.InitVal init) (hpc : G.NoPoCom)
    (hself : ∀ e, G.rf e ≠ some e) :
    ∀ i (hil : i < ls.length) x a, ls[i].loc? = some x → ls[i].rval? = some a →
      a = regs init (ls.take i) x := by
  have labAt : ∀ i (hi : i < ls.length), G.lab ⟨0, i⟩ = some ls[i] := fun i hi => by
    rw [hlab]; simp [hi]
  have memAt : ∀ e, G.mem e → e.tid = 0 ∧ e.idx < ls.length := fun e he => by
    unfold Graph.mem at he; rw [hlab] at he
    split at he
    · rename_i h; exact ⟨h, by simpa using he⟩
    · simp at he
  have poE : ∀ j k (hk : k < ls.length), j < k → G.po ⟨0, j⟩ ⟨0, k⟩ :=
    fun j k hk hjk => .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, hjk, (mem_iff _).mpr (by
        have := (Graph.lab_isSome_iff (G := G) ⟨0, k⟩).mp (by rw [labAt k hk]; rfl)
        exact this)⟩))
  have wAt : ∀ x k, WritesAt ls x k → G.isW ⟨0, k⟩ ∧ G.loc? ⟨0, k⟩ = some x ∧ k < ls.length :=
    fun x k ⟨l, hl, hWl, hxl⟩ => by
      have hk : k < ls.length := by simpa using (by rw [hl]; rfl : (ls[k]?).isSome = true)
      rw [List.getElem?_eq_getElem hk] at hl; cases hl
      exact ⟨⟨_, labAt k hk, hWl⟩, by simp [Graph.loc?, labAt k hk, hxl], hk⟩
  intro i hil x a hx hra
  have hle : G.lab ⟨0, i⟩ = some ls[i] := labAt i hil
  have hR : G.isR ⟨0, i⟩ := ⟨_, hle, isR_of_rval hra⟩
  have hloc : G.loc? ⟨0, i⟩ = some x := by simp [Graph.loc?, hle, hx]
  cases hrf : G.rf ⟨0, i⟩ with
  | none =>
    have hval := hi ⟨0, i⟩ x a hrf hloc (by rw [hle]; exact hra)
    rw [hval, regs_none init ls x i fun k hki hk => ?_]
    obtain ⟨hWk, hxk, hk⟩ := wAt x k hk
    exact hpc _ _ (poE k i hil hki)
      (.inr (.inr (.inr ⟨by simp; omega, hrf, hR, hWk, ⟨x, hloc, hxk⟩⟩)))
  | some w =>
    obtain ⟨_, hWw, y, hy1, hy2⟩ := hW.rf_dom _ _ hrf
    rw [hloc] at hy1; cases hy1
    obtain ⟨hwt, hwi⟩ := memAt w (Graph.mem_of_has hWw)
    obtain ⟨wt, j⟩ := w
    simp only at hwt hwi; subst hwt
    obtain ⟨lw, hlw, hWl⟩ := hWw
    rw [labAt j hwi] at hlw; cases hlw
    obtain ⟨v, hwv⟩ := wval_isSome hWl
    have hxj : ls[j].loc? = some x := by simpa [Graph.loc?, labAt j hwi] using hy2
    have hval := hv _ _ hrf
    rw [hle, labAt j hwi] at hval
    simp only [Option.bind_some, hra, hwv, Option.some.injEq] at hval
    rw [hval]
    have hji : j < i := by
      rcases Nat.lt_trichotomy j i with h | h | h
      · exact h
      · subst h; exact absurd hrf (hself _)
      · exact absurd (.inl hrf) (hpc _ _ (poE i j hwi h))
    refine (regs_some init ls x j hwi v hxj hwv i hji (by omega) fun k hjk hki hk => ?_).symm
    obtain ⟨hWk, hxk, hk'⟩ := wAt x k hk
    have hne : (⟨0, j⟩ : Eid) ≠ ⟨0, k⟩ := by simp; omega
    rcases hW.co_total _ _ ⟨_, labAt j hwi, hWl⟩ hWk ⟨x, hy2, hxk⟩ hne with hco | hco
    · exact hpc _ _ (poE k i hil hki) (.inr (.inr (.inl ⟨by simp; omega, ⟨0, j⟩, hrf, hco⟩)))
    · exact hpc _ _ (poE j k hk' hjk) (.inr (.inl hco))

/-- **The latest write of a location is a source for a new read** of a one-thread graph with no
`po ; com` two-cycle (`readSrc_last`, for SC). -/
theorem readSrc_last_of_noPoCom (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none)
    (hW : G.Wf) (hpc : G.NoPoCom) (x : X) : ∃ src, ReadSrc init G x (regs init ls x) src := by
  classical
  have labAt : ∀ i (hi : i < ls.length), G.lab ⟨0, i⟩ = some ls[i] := fun i hi => by
    rw [hlab]; simp [hi]
  have memAt : ∀ e, G.mem e → e.tid = 0 ∧ e.idx < ls.length := fun e he => by
    unfold Graph.mem at he; rw [hlab] at he
    split at he
    · rename_i h; exact ⟨h, by simpa using he⟩
    · simp at he
  have poE : ∀ j k (hk : k < ls.length), j < k → G.po ⟨0, j⟩ ⟨0, k⟩ :=
    fun j k hk hjk => .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, hjk, (mem_iff _).mpr (by
        have := (Graph.lab_isSome_iff (G := G) ⟨0, k⟩).mp (by rw [labAt k hk]; rfl)
        exact this)⟩))
  have wPos : ∀ w, G.isW w → G.loc? w = some x → w = ⟨0, w.idx⟩ ∧ WritesAt ls x w.idx := by
    intro w hWw hx
    obtain ⟨ht, hi⟩ := memAt w (mem_of_has hWw)
    obtain ⟨wt, k⟩ := w
    simp only at ht hi; subst ht
    obtain ⟨l, hl, hWl⟩ := hWw
    rw [labAt k hi] at hl; cases hl
    exact ⟨rfl, _, List.getElem?_eq_getElem hi, hWl, by simpa [Graph.loc?, labAt k hi] using hx⟩
  by_cases hex : ∃ k, k < ls.length ∧ WritesAt ls x k
  · have hlast : ∃ j, j < ls.length ∧ WritesAt ls x j ∧
        ∀ k, j < k → k < ls.length → ¬ WritesAt ls x k := by
      obtain ⟨k₀, hk₀, hw₀⟩ := hex
      have key : ∀ n, n ≤ ls.length → (∃ k, k < n ∧ WritesAt ls x k) →
          ∃ j, j < n ∧ WritesAt ls x j ∧ ∀ k, j < k → k < n → ¬ WritesAt ls x k := by
        intro n
        induction n with
        | zero => rintro _ ⟨k, hk, _⟩; omega
        | succ n ih =>
          intro hn hk
          by_cases hn' : WritesAt ls x n
          · exact ⟨n, by omega, hn', fun k h1 h2 => by omega⟩
          · obtain ⟨k, hk1, hk2⟩ := hk
            have hkn : k < n := by
              rcases Nat.lt_or_ge k n with h | h
              · exact h
              · have : k = n := by omega
                subst this; exact absurd hk2 hn'
            obtain ⟨j, hj1, hj2, hj3⟩ := ih (by omega) ⟨k, hkn, hk2⟩
            refine ⟨j, by omega, hj2, fun k' h1 h2 => ?_⟩
            by_cases hk' : k' = n
            · subst hk'; exact hn'
            · exact hj3 k' h1 (by omega)
      exact key ls.length (Nat.le_refl _) ⟨k₀, hk₀, hw₀⟩
    obtain ⟨j, hj, hwj, hjmax⟩ := hlast
    obtain ⟨lw, hlw, hWl, hxl⟩ := hwj
    rw [List.getElem?_eq_getElem hj] at hlw; cases hlw
    obtain ⟨v, hv⟩ := wval_isSome hWl
    have hreg : regs init ls x = v := by
      have := regs_some init ls x j hj v hxl hv ls.length hj (Nat.le_refl _)
        fun k h1 h2 => hjmax k h1 h2
      rwa [List.take_length] at this
    refine ⟨some ⟨0, j⟩, .inl ⟨⟨0, j⟩, rfl, ⟨_, labAt j hj, hWl⟩,
      by simp [Graph.loc?, labAt j hj, hxl], fun b hb => ?_, by simp [labAt j hj, hv, hreg]⟩⟩
    obtain ⟨_, hWb, y, hy1, hy2⟩ := hW.co_dom _ _ hb
    simp only [Graph.loc?, labAt j hj, hxl, Option.bind_some, Option.some.injEq] at hy1
    subst hy1
    obtain ⟨hb0, hbw⟩ := wPos b hWb hy2
    have hbj : b.idx ≠ j := fun h => hW.co_irrefl _ (by rw [hb0, h] at hb; exact hb)
    have hbl := (memAt b (mem_of_has hWb)).2
    rcases Nat.lt_or_gt_of_ne hbj with h | h
    · have hpo : G.po b ⟨0, j⟩ := by rw [hb0]; exact poE b.idx j hj h
      exact hpc _ _ hpo (.inr (.inl hb))
    · exact hjmax b.idx h hbl hbw
  · refine ⟨none, .inr ⟨rfl, fun w hWw hx => ?_, ?_⟩⟩
    · obtain ⟨_, hk⟩ := wPos w hWw hx
      exact hex ⟨w.idx, (memAt w (mem_of_has hWw)).2, hk⟩
    · have := regs_none init ls x ls.length fun k hk h => hex ⟨k, hk, h⟩
      rwa [List.take_length] at this

omit [DecidableEq X] in
/-- **A location of a well-formed graph has one source value**: its coherence-maximal write is
unique, and with none it reads the initial value. -/
theorem readSrc_value_unique (hW : G.Wf) {x : X} {v v' : V} {s s' : Option Eid}
    (h : ReadSrc init G x v s) (h' : ReadSrc init G x v' s') : v = v' := by
  rcases h with ⟨w, rfl, hw, hx, hmax, hv⟩ | ⟨rfl, hno, rfl⟩ <;>
    rcases h' with ⟨w', rfl, hw', hx', hmax', hv'⟩ | ⟨rfl, hno', rfl⟩
  · by_cases hww : w = w'
    · subst hww; rw [hv] at hv'; exact Option.some.inj hv'
    · rcases hW.co_total w w' hw hw' ⟨x, hx, hx'⟩ hww with hco | hco
      · exact absurd hco (hmax w')
      · exact absurd hco (hmax' w)
  · exact absurd hx (hno' w hw)
  · exact absurd hx' (hno w' hw')
  · rfl

end Generic

end FVM.Concurrency
