import FVM.Libraries.Concurrency.PoolLogic.RdvRule.Defs

/-!
# The meeting rule at one rendezvous: the object's moves against the protocol

How one rendezvous object's moves keep its agreement with the protocol (`MeetOk`) and move the
resources it holds (`RdvProtocol.heldAll`): a creation, an arrival at the protocol's next meeting
of a slot (the meeting rule, when the arrival completes the meeting), a leave of a completed
meeting (the member takes out `post j t g`, `g` the meeting's gather and result), a quit of a
member that attends no meeting ahead (the meeting rule at each meeting it was the last missing
member of, which the quit completes), and a spawn passing slots (holders change, shapes do
not).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {Blk Loc Cell Info : Type}

/-- **What a rendezvous of protocol `π` holds**, over its slots, at gathers `gat` and slot
states `sl`. -/
def RdvProtocol.heldAll (π : RdvProtocol Blk Loc Cell Info) (gat : Nat → Option Gather)
    (sl : Tid → Option RSlot) : MProp Blk Loc Cell Info :=
  sepAll π.slots fun t => π.held gat t (sl t)

/-- The slot states of a new rendezvous: every member's slot held by the creator `i`, at
position `0`. -/
def RdvProtocol.startSlots (π : RdvProtocol Blk Loc Cell Info) (i : Tid) : Tid → Option RSlot :=
  fun t => if t ∈ π.slots then some (.idle i 0) else none

/-! ## Helpers -/

/-- `sepAll` over a permutation of a list is `sepAll` over the list. -/
private theorem sepAll_perm {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (A : α → MProp Blk Loc Cell Info) : sepAll l₁ A = sepAll l₂ A := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sepAll, ih]
  | swap x y l => simp only [sepAll]; rw [← sep_assoc, sep_comm (A y) (A x), sep_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A protocol's slots split into meeting `j`'s attending members and the others. -/
private theorem sepAll_split (π : RdvProtocol Blk Loc Cell Info) {j : Nat} (hj : j < π.meetings)
    (A : Tid → MProp Blk Loc Cell Info) :
    sepAll π.slots A =
      (sepAll (π.live j) A ∗ sepAll (π.slots.filter fun x => !decide (x ∈ π.live j)) A) := by
  have h1 : (π.slots.filter fun x => decide (x ∈ π.live j)).Perm (π.live j) := by
    rw [List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist π.slots_nodup)
      (π.live_nodup hj)]
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨π.mem_slots j hj x (π.mem_of_live hj h), h⟩⟩
  rw [← sepAll_append, ← sepAll_perm (h1.append (List.Perm.refl _))]
  exact sepAll_perm (List.filter_append_perm _ _).symm A

private theorem shape_none {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape) :
    a = none ↔ b = none := by
  cases a <;> cases b <;> simp_all

private theorem shape_wait {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape)
    (j : Nat) (v : List Nat) : a = some (.wait j v) ↔ b = some (.wait j v) := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [RSlot.shape]

private theorem shape_reached {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape)
    (j : Nat) : RSlot.reached j a ↔ RSlot.reached j b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [RSlot.shape, RSlot.reached]

private theorem shape_past {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape)
    (j : Nat) : RSlot.past j a ↔ RSlot.past j b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [RSlot.shape, RSlot.past]

/-- Slot states of one shape hold slots at one position. -/
private theorem shape_pos {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape)
    {sg : RSlot} (h : a = some sg) : ∃ sg', b = some sg' ∧ sg'.pos = sg.pos := by
  subst h
  rcases sg with _ | _ <;> rcases b with _ | (_ | _) <;> simp_all [RSlot.shape, RSlot.pos]

private theorem shape_held (π : RdvProtocol Blk Loc Cell Info) (gat : Nat → Option Gather)
    (t : Tid) {a b : Option RSlot} (e : a.map RSlot.shape = b.map RSlot.shape) :
    π.held gat t a = π.held gat t b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp_all [RSlot.shape, RdvProtocol.held]

/-- What a rendezvous holds, with slot `t` set to `v`: `t`'s share next to the others'. -/
private theorem heldAll_pick {π : RdvProtocol Blk Loc Cell Info} {t : Tid} (ht : t ∈ π.slots)
    (gat : Nat → Option Gather) (sl : Tid → Option RSlot) (v : Option RSlot) :
    π.heldAll gat (RSlot.upd sl t v) = (π.held gat t v ∗
      sepAll π.slots (upd (fun t' => π.held gat t' (sl t')) t emp)) := by
  unfold RdvProtocol.heldAll
  rw [sepAll_pick _ ht π.slots_nodup, RSlot.upd_same]
  congr 2
  funext t'
  by_cases e : t' = t
  · simp [upd, e]
  · simp [upd, e, RSlot.upd_ne _ _ e]

private theorem close_exitOrd (o : Rdv) (n : Nat) (ms : List Tid) :
    (o.close n ms).exitOrd = o.exitOrd := by
  unfold Rdv.close; split <;> rfl

private theorem close_next (o : Rdv) (n : Nat) (ms : List Tid) :
    (o.close n ms).next = o.next := by
  unfold Rdv.close; split <;> rfl

private theorem close_pending_true {o : Rdv} {n : Nat} {ms : List Tid}
    (h : o.complete n ms = true) : (o.close n ms).pending = o.pending.filter (·.1 != n) := by
  unfold Rdv.close; rw [ite_eq_left h]

private theorem close_false {o : Rdv} {n : Nat} {ms : List Tid} (h : o.complete n ms = false) :
    o.close n ms = o := by
  unfold Rdv.close; rw [ite_eq_right (by rw [h]; decide)]

private theorem result_close_ne {o : Rdv} {n n' : Nat} {ms : List Tid} (hne : n' ≠ n) :
    (o.close n ms).result n' = o.result n' := by
  unfold Rdv.close
  split
  · simp only [Rdv.result, List.lookup_append]
    have hb : (n' == n) = false := by simp [hne]
    cases o.done.lookup n' <;> simp [List.lookup, hb]
  · rfl

/-- An arrival that passes the object's checks is recorded at the meeting `seat` gives. -/
private theorem meet_eq {o : Rdv} {t : Tid} {key : BKey} {ms : List Tid} {v : List Nat}
    (hg : t ∉ o.gone) (hm : t ∈ ms) (he : (o.exitOrd && ms.any (· ∈ o.gone)) = false)
    (hc : (o.strict && o.clash key ms) = false) :
    o.meet t key ms v = .ok (({ (o.seat key ms).2 with pending := (o.seat key ms).2.pending ++
      [((o.seat key ms).1, RArr.mk t key ms v)] }).close (o.seat key ms).1 ms,
      (o.seat key ms).1) := by
  unfold Rdv.meet
  rw [ite_eq_right hg, ite_eq_right (fun h => h hm), ite_eq_right (by rw [he]; decide),
    ite_eq_right (by rw [hc]; decide)]

/-- Closing a meeting keeps the arrivals at every other one. -/
private theorem close_arrivals_ne {o : Rdv} {n n' : Nat} {ms : List Tid} (hne : n' ≠ n) :
    (o.close n ms).arrivals n' = o.arrivals n' := by
  unfold Rdv.close
  split
  · simp only [Rdv.arrivals, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro q _
    by_cases e : q.1 = n'
    · subst e; simp [hne]
    · simp [e]
  · rfl

/-- Closing a complete meeting removes its arrivals. -/
private theorem close_arrivals_self {o : Rdv} {n : Nat} {ms : List Tid}
    (hc : o.complete n ms = true) : (o.close n ms).arrivals n = [] := by
  rw [Rdv.arrivals, close_pending_true hc, List.filter_filter]
  simp

/-- Whether a meeting is complete reads its arrivals and the threads gone. -/
private theorem complete_congr {o o' : Rdv} {n : Nat} (ms : List Tid)
    (ha : o'.arrivals n = o.arrivals n) (hg : o'.gone = o.gone) :
    o'.complete n ms = o.complete n ms := by
  unfold Rdv.complete; rw [ha, hg]

/-- What a meeting gathers reads its arrivals. -/
private theorem gather_congr {o o' : Rdv} {n : Nat} (ms : List Tid)
    (ha : o'.arrivals n = o.arrivals n) : o'.gather n ms = o.gather n ms := by
  unfold Rdv.gather; rw [ha]

/-- A meeting without arrivals is not complete. -/
private theorem complete_of_nil {o : Rdv} {n : Nat} (ms : List Tid) (h : o.arrivals n = []) :
    o.complete n ms = false := by
  unfold Rdv.complete; rw [h]; rfl

/-- Closing meetings keeps the threads gone, the next number, strictness and exit order. -/
private theorem foldl_close_keeps :
    ∀ (L : List (Nat × List Tid)) (o : Rdv),
      (L.foldl (fun o' m => o'.close m.1 m.2) o).gone = o.gone ∧
      (L.foldl (fun o' m => o'.close m.1 m.2) o).next = o.next ∧
      (L.foldl (fun o' m => o'.close m.1 m.2) o).strict = o.strict ∧
      (L.foldl (fun o' m => o'.close m.1 m.2) o).exitOrd = o.exitOrd
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | m :: L, o => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := foldl_close_keeps L (o.close m.1 m.2)
    exact ⟨by rw [h1, Rdv.close_gone], by rw [h2, close_next], by rw [h3, Rdv.close_strict],
      by rw [h4, close_exitOrd]⟩

/-- **Closing the meetings of a list, one after the other**, each named once with its member
list: the arrivals left are those at a meeting of the list that was not complete, or at none; a
meeting of the list that was complete gets what it gathered as its result, if it had none; every
other result stays. -/
private theorem foldl_close :
    ∀ (L : List (Nat × List Tid)), (∀ m ∈ L, ∀ m' ∈ L, m.1 = m'.1 → m.2 = m'.2) → ∀ o : Rdv,
      (∀ q, q ∈ (L.foldl (fun o' m => o'.close m.1 m.2) o).pending ↔
        q ∈ o.pending ∧ ∀ m ∈ L, m.1 = q.1 → o.complete m.1 m.2 = false) ∧
      (∀ n, (∀ m ∈ L, m.1 = n → o.complete m.1 m.2 = false) →
        (L.foldl (fun o' m => o'.close m.1 m.2) o).result n = o.result n) ∧
      (∀ m ∈ L, o.complete m.1 m.2 = true → o.result m.1 = none →
        (L.foldl (fun o' m => o'.close m.1 m.2) o).result m.1 = some (o.gather m.1 m.2))
  | [], _, o => ⟨fun q => by simp, fun _ _ => rfl, fun _ h => by cases h⟩
  | m :: L, hfun, o => by
    simp only [List.foldl_cons]
    have hfun' : ∀ m₁ ∈ L, ∀ m₂ ∈ L, m₁.1 = m₂.1 → m₁.2 = m₂.2 := fun m₁ h₁ m₂ h₂ =>
      hfun m₁ (List.mem_cons_of_mem _ h₁) m₂ (List.mem_cons_of_mem _ h₂)
    obtain ⟨ha, hb, hc⟩ := foldl_close L hfun' (o.close m.1 m.2)
    -- the meetings other than `m`'s are as in `o`
    have hne : ∀ n ms, n ≠ m.1 → (o.close m.1 m.2).complete n ms = o.complete n ms := fun n ms e =>
      complete_congr ms (close_arrivals_ne e) (Rdv.close_gone _ _ _)
    cases hcm : o.complete m.1 m.2 with
    | false =>
      rw [close_false hcm] at ha hb hc ⊢
      refine ⟨fun q => ?_, fun n hn => hb n fun m' hm' e => hn m' (List.mem_cons_of_mem _ hm') e,
        fun m' hm' hc' hr' => ?_⟩
      · rw [ha q]
        constructor
        · rintro ⟨hq, hL⟩
          refine ⟨hq, fun m' hm' e => ?_⟩
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact hcm
          · exact hL m' hm' e
        · rintro ⟨hq, hL⟩
          exact ⟨hq, fun m' hm' e => hL m' (List.mem_cons_of_mem _ hm') e⟩
      · rcases List.mem_cons.1 hm' with rfl | hm'
        · rw [hcm] at hc'; cases hc'
        · exact hc m' hm' hc' hr'
    | true =>
      have hself : ∀ ms, (o.close m.1 m.2).complete m.1 ms = false := fun ms =>
        complete_of_nil ms (close_arrivals_self hcm)
      -- after `m`'s close, no meeting of the list with `m`'s number is complete
      have hm1 : ∀ m' ∈ L, m'.1 = m.1 → (o.close m.1 m.2).complete m'.1 m'.2 = false :=
        fun m' _ e => by rw [e]; exact hself _
      refine ⟨fun q => ?_, fun n hn => ?_, fun m' hm' hc' hr' => ?_⟩
      · rw [ha q, close_pending_true hcm, List.mem_filter, bne_iff_ne, ne_eq]
        by_cases e : q.1 = m.1
        · constructor
          · rintro ⟨⟨-, hne'⟩, -⟩; exact absurd e hne'
          · rintro ⟨-, hL⟩
            have := hL m List.mem_cons_self e.symm
            rw [hcm] at this; cases this
        · have he : ∀ m' : Nat × List Tid, m'.1 = q.1 → m'.1 ≠ m.1 := fun m' e' h' =>
            e (e'.symm.trans h')
          constructor
          · rintro ⟨⟨hq, -⟩, hL⟩
            refine ⟨hq, fun m' hm' e' => ?_⟩
            rcases List.mem_cons.1 hm' with rfl | hm'
            · exact absurd e'.symm e
            · rw [← hne _ _ (he m' e')]; exact hL m' hm' e'
          · rintro ⟨hq, hL⟩
            refine ⟨⟨hq, e⟩, fun m' hm' e' => ?_⟩
            rw [hne _ _ (he m' e')]; exact hL m' (List.mem_cons_of_mem _ hm') e'
      · have e : n ≠ m.1 := fun e => by
          have := hn m List.mem_cons_self e.symm; rw [hcm] at this; cases this
        rw [hb n fun m' hm' e' => by
          rw [hne _ _ (e' ▸ e)]; exact hn m' (List.mem_cons_of_mem _ hm') e']
        exact result_close_ne e
      · have hfm : ∀ m'' ∈ m :: L, m''.1 = m.1 → m''.2 = m.2 := fun m'' h e =>
          hfun m'' h m List.mem_cons_self e
        by_cases e : m'.1 = m.1
        · have e2 := hfm m' hm' e
          rw [e] at hr'
          rw [e, e2]
          rw [hb m.1 fun m'' hm'' e'' => hm1 m'' hm'' e'']
          exact Rdv.result_close hcm hr'
        · rcases List.mem_cons.1 hm' with rfl | hm'
          · exact absurd rfl e
          · rw [hc m' hm' (by rw [hne _ _ e]; exact hc') (by rw [result_close_ne e]; exact hr'),
              gather_congr _ (close_arrivals_ne e)]

/-- **What a list of members gathers when exactly a sublist of it arrived**: if `l` is a
sublist of the distinct list `ms`, and `f t` is `g t` for the members of `l` and nothing for the
others, then `ms.filterMap f` is `l.map g`. -/
private theorem filterMap_sublist {α β : Type} [DecidableEq α] {f : α → Option β} {g : α → β} :
    ∀ {l ms : List α}, l.Sublist ms → ms.Nodup →
      (∀ t ∈ ms, f t = if t ∈ l then some (g t) else none) → ms.filterMap f = l.map g
  | _, [], hs, _, _ => by rw [List.sublist_nil.1 hs]; rfl
  | l, t :: ms, hs, hnd, h => by
    have hnd' := (List.nodup_cons.1 hnd)
    have ht : ∀ t' ∈ ms, t' ≠ t := fun t' h' e => hnd'.1 (e ▸ h')
    rcases List.sublist_cons_iff.1 hs with hs' | ⟨l', rfl, hs'⟩
    · have htl : t ∉ l := fun h' => hnd'.1 (hs'.subset h')
      rw [List.filterMap_cons_none (by rw [h t List.mem_cons_self, ite_eq_right htl])]
      exact filterMap_sublist hs' hnd'.2 fun t' h' => h t' (List.mem_cons_of_mem _ h')
    · rw [List.filterMap_cons_some (by rw [h t List.mem_cons_self, ite_eq_left List.mem_cons_self]),
        List.map_cons]
      congr 1
      refine filterMap_sublist hs' hnd'.2 fun t' h' => ?_
      rw [h t' (List.mem_cons_of_mem _ h')]
      have : (t' ∈ t :: l') ↔ t' ∈ l' :=
        ⟨fun hm => (List.mem_cons.1 hm).resolve_left (ht t' h'), List.mem_cons_of_mem _⟩
      simp only [this]

/-- The payload a waiting slot recorded; `[]` for any other. -/
private def payload : Option RSlot → List Nat
  | some (.wait _ v) => v
  | _ => []

/-- **What a meeting of the protocol gathers**: when every arrival at pool meeting `n` is a slot
waiting at protocol meeting `j` with the arrival's payload, every slot waiting there attends `j`,
and every attending member arrived, the meeting gathers each attending member with the payload its
slot recorded, in member order. -/
private theorem gather_live (π : RdvProtocol Blk Loc Cell Info) {o : Rdv} {n j : Nat}
    {sl : Tid → Option RSlot} (hj : j < π.meetings)
    (hwait : ∀ a ∈ o.arrivals n, sl a.tid = some (.wait j a.val))
    (hlive : ∀ t v, sl t = some (.wait j v) → t ∈ π.live j)
    (harr : ∀ t ∈ π.live j, ∃ a ∈ o.arrivals n, a.tid = t) :
    o.gather n (π.mem j) = π.gatherOf j fun t => payload (sl t) := by
  unfold Rdv.gather RdvProtocol.gatherOf
  refine filterMap_sublist (π.live_sub j hj) (π.mem_nodup j hj) fun t _ => ?_
  cases hf : (o.arrivals n).find? (·.tid == t) with
  | none =>
    have hnl : t ∉ π.live j := fun hl => by
      obtain ⟨a, ha, hat⟩ := harr t hl
      exact absurd (by simp [hat]) (List.find?_eq_none.1 hf a ha)
    rw [ite_eq_right hnl]; rfl
  | some b =>
    have hb := List.mem_of_find?_eq_some hf
    have hbt : b.tid = t := by simpa using List.find?_some hf
    have hw := hwait b hb
    rw [hbt] at hw
    rw [ite_eq_left (hlive t _ hw)]
    simp [hw, payload]

variable {π : RdvProtocol Blk Loc Cell Info} {o : Rdv} {sl : Tid → Option RSlot}
  {nm : Nat → Option Nat} {fin : Nat → Bool} {gat : Nat → Option Gather}

/-- **The meeting rule at one meeting**: when every attending member of meeting `j` waits at it
with payload `vals t`, every slot waiting there attends it, and no gather is recorded for it,
recording `gatherOf j vals` turns their `pre j t (vals t)` into `post j t` of it, the rest held as
before. -/
private theorem heldAll_close {gat' : Nat → Option Gather} {j : Nat} (hj : j < π.meetings)
    (vals : Tid → List Nat) (hgj : gat j = none)
    (hw : ∀ t ∈ π.live j, sl t = some (.wait j (vals t)))
    (hlive : ∀ t v, sl t = some (.wait j v) → t ∈ π.live j)
    (hgat'j : gat' j = some (π.gatherOf j vals)) (hne : ∀ j', j' ≠ j → gat' j' = gat j') :
    ∀ a, π.heldAll gat sl a → π.heldAll gat' sl a := by
  intro a hmid
  unfold RdvProtocol.heldAll at hmid ⊢
  rw [sepAll_split π hj] at hmid ⊢
  obtain ⟨a₁, a₂, hjn, h₁, h₂⟩ := hmid
  refine ⟨a₁, a₂, hjn, ?_, ?_⟩
  · have e₁ : sepAll (π.live j) (fun t' => π.held gat t' (sl t')) =
        sepAll (π.live j) (fun t' => π.pre j t' (vals t')) := sepAll_congr fun t' ht' => by
      rw [hw t' ht']; simp [RdvProtocol.held, hgj]
    have e₂ : sepAll (π.live j) (fun t' => π.held gat' t' (sl t')) =
        sepAll (π.live j) (fun t' => π.post j t' (π.gatherOf j vals)) :=
      sepAll_congr fun t' ht' => by
        rw [hw t' ht']; simp [RdvProtocol.held, hgat'j]
    rw [e₁] at h₁; rw [e₂]; exact π.rule j hj vals a₁ h₁
  · have e₃ : sepAll (π.slots.filter fun x => !decide (x ∈ π.live j))
        (fun t' => π.held gat' t' (sl t')) =
        sepAll (π.slots.filter fun x => !decide (x ∈ π.live j))
        (fun t' => π.held gat t' (sl t')) :=
      sepAll_congr fun t' ht' => by
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ht'
        cases hs : sl t' with
        | none => rfl
        | some sg =>
          cases sg with
          | idle _ _ => rfl
          | wait j' w =>
            have hjj : j' ≠ j := fun hjj => ht'.2 (hlive t' w (hjj ▸ hs))
            simp only [RdvProtocol.held, hne j' hjj]
    rw [e₃]; exact h₂

/-- **The meeting rule at the meetings closing at once**: when each meeting `j` with `cl j` meets
`heldAll_close`'s conditions, recording all their gathers turns every attending member's `pre`
into its `post`. By induction on the meetings below `m`, one meeting at a time. -/
private theorem heldAll_closeAll (cl : Nat → Bool) (vals : Tid → List Nat)
    (hcl : ∀ j, cl j = true → j < π.meetings ∧ gat j = none ∧
      (∀ t ∈ π.live j, sl t = some (.wait j (vals t))) ∧
      (∀ t v, sl t = some (.wait j v) → t ∈ π.live j)) :
    ∀ a, π.heldAll gat sl a →
      π.heldAll (fun j => if cl j then some (π.gatherOf j vals) else gat j) sl a := by
  have key : ∀ m a, π.heldAll gat sl a → π.heldAll
      (fun j => if j < m ∧ cl j = true then some (π.gatherOf j vals) else gat j) sl a := by
    intro m
    induction m with
    | zero =>
      intro a ha
      have : (fun j => if j < 0 ∧ cl j = true then some (π.gatherOf j vals) else gat j) = gat :=
        funext fun j => ite_eq_right fun h => Nat.not_lt_zero _ h.1
      rw [this]; exact ha
    | succ m ih =>
      intro a ha
      have ha' := ih a ha
      cases hm : cl m with
      | false =>
        have e : (fun j => if j < m + 1 ∧ cl j = true then some (π.gatherOf j vals) else gat j) =
            (fun j => if j < m ∧ cl j = true then some (π.gatherOf j vals) else gat j) :=
          funext fun j => by
            by_cases hj : j = m
            · subst hj; simp [hm]
            · have : j < m + 1 ↔ j < m := ⟨fun h => by omega, fun h => by omega⟩
              simp only [this]
        rw [e]; exact ha'
      | true =>
        obtain ⟨hmm, hgm, hw, hlive⟩ := hcl m hm
        refine heldAll_close hmm vals (by simp [hgm]) hw hlive (by simp [hm]) (fun j hj => ?_) a ha'
        have : j < m + 1 ↔ j < m := ⟨fun h => by omega, fun h => by omega⟩
        simp only [this]
  intro a ha
  have := key π.meetings a ha
  have e : (fun j => if j < π.meetings ∧ cl j = true then some (π.gatherOf j vals) else gat j) =
      (fun j => if cl j then some (π.gatherOf j vals) else gat j) := funext fun j => by
    by_cases hj : cl j = true
    · rw [ite_eq_left ⟨(hcl j hj).1, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right fun h => hj h.2, ite_eq_right hj]
  rwa [e] at this

/-- **A new rendezvous agrees with its protocol**. -/
theorem MeetOk.create (π : RdvProtocol Blk Loc Cell Info) (r i : Tid) :
    MeetOk π (Rdv.mk' r π.strict π.exitOrd) (π.startSlots i) (fun _ => none) (fun _ => false)
      (fun _ => none) := by
  have hss : ∀ t, t ∈ π.slots → π.startSlots i t = some (.idle i 0) := fun t ht => by
    simp [RdvProtocol.startSlots, ht]
  have hsn : ∀ t, t ∉ π.slots → π.startSlots i t = none := fun t ht => by
    simp [RdvProtocol.startSlots, ht]
  have hw : ∀ t j v, π.startSlots i t ≠ some (.wait j v) := fun t j v => by
    unfold RdvProtocol.startSlots; split <;> simp
  exact
    { strict := rfl
      exitOrd := rfl
      numbering := Rdv.ok_mk' _ _ _
      out := hsn
      gone := fun t ht => by simp [Rdv.mk'] at ht
      noSlot := fun t ht hn => absurd hn (by rw [hss t ht]; simp)
      over := fun t hn j hj htj => absurd hn (by rw [hss t (π.mem_slots j hj t htj)]; simp)
      waitMem := fun t j v e => absurd e (hw t j v)
      waitLive := fun t j v e => absurd e (hw t j v)
      waitAt := fun t j v e => absurd e (hw t j v)
      pend := fun q hq => by simp [Rdv.mk'] at hq
      gatFin := fun _ => rfl
      finRes := fun _ _ _ _ h => by cases h
      gatOf := fun _ _ h => by cases h
      finNum := fun _ h => by cases h
      openRes := fun _ _ h => by cases h
      nmInj := fun _ _ _ h => by cases h
      nmLt := fun _ _ h => by cases h
      nmMeet := fun _ _ h => by cases h
      unopened := fun j hj _ t ht _ => by
        rw [hss t (π.mem_slots j hj t ht)]; simp [RSlot.reached]
      passed := fun t j hj ht hp => by
        rw [hss t (π.mem_slots j hj t ht)] at hp; simp [RSlot.past] at hp
      finAll := fun _ h => by cases h
      notAll := fun _ _ h _ => by cases h
      openWait := fun _ _ h _ => by cases h
      absent := fun t j sg hj ht _ e => by
        rw [hss t (π.mem_slots j hj t ht)] at e
        cases e
        exact Nat.zero_le _ }

/-- A new rendezvous holds nothing. -/
theorem RdvProtocol.heldAll_start (π : RdvProtocol Blk Loc Cell Info) (i : Tid) :
    π.heldAll (fun _ => none) (π.startSlots i) = emp := by
  unfold RdvProtocol.heldAll
  rw [sepAll_congr (B := fun _ => emp) fun t ht => by
    simp [RdvProtocol.startSlots, ht, RdvProtocol.held]]
  exact sepAll_emp _

/-- **The agreement reads the slots' shapes only**: a spawn that passes slots keeps it. -/
theorem MeetOk.congr (h : MeetOk π o sl nm fin gat) {sl' : Tid → Option RSlot}
    (e : ∀ t, (sl' t).map RSlot.shape = (sl t).map RSlot.shape) : MeetOk π o sl' nm fin gat := by
  have hn : ∀ t, sl' t = none ↔ sl t = none := fun t => shape_none (e t)
  have hw : ∀ t j v, sl' t = some (.wait j v) ↔ sl t = some (.wait j v) := fun t j v =>
    shape_wait (e t) j v
  have hr : ∀ t j, RSlot.reached j (sl' t) ↔ RSlot.reached j (sl t) := fun t j =>
    shape_reached (e t) j
  have hp : ∀ t j, RSlot.past j (sl' t) ↔ RSlot.past j (sl t) := fun t j => shape_past (e t) j
  exact
    { strict := h.strict
      exitOrd := h.exitOrd
      numbering := h.numbering
      out := fun t ht => (hn t).2 (h.out t ht)
      gone := fun t ht => (hn t).2 (h.gone t ht)
      noSlot := fun t ht hs => h.noSlot t ht ((hn t).1 hs)
      over := fun t ht => h.over t ((hn t).1 ht)
      waitMem := fun t j v hs => h.waitMem t j v ((hw t j v).1 hs)
      waitLive := fun t j v hs => h.waitLive t j v ((hw t j v).1 hs)
      waitAt := fun t j v hs => h.waitAt t j v ((hw t j v).1 hs)
      pend := fun q hq => by
        obtain ⟨j, hj, h1, h2, h3, h4⟩ := h.pend q hq
        exact ⟨j, hj, h1, h2, (hw _ _ _).2 h3, h4⟩
      gatFin := h.gatFin
      finRes := h.finRes
      gatOf := fun j g hg => by
        obtain ⟨vals, e, hv⟩ := h.gatOf j g hg
        exact ⟨vals, e, fun t v hs => hv t v ((hw t j v).1 hs)⟩
      finNum := h.finNum
      openRes := h.openRes
      nmInj := h.nmInj
      nmLt := h.nmLt
      nmMeet := h.nmMeet
      unopened := fun j hj hn' t ht hs hre =>
        h.unopened j hj hn' t ht (fun e => hs ((hn t).2 e)) ((hr t j).1 hre)
      passed := fun t j hj ht hpj => h.passed t j hj ht ((hp t j).1 hpj)
      finAll := fun j hf t ht => (hr t j).2 (h.finAll j hf t ht)
      notAll := fun j n hn' hf => by
        obtain ⟨t, ht, hs, hne⟩ := h.notAll j n hn' hf
        exact ⟨t, ht, fun e => hs ((hn t).1 e), fun v e' => hne v ((hw t j v).1 e')⟩
      openWait := fun j n hn' hf => by
        obtain ⟨t, v, ht⟩ := h.openWait j n hn' hf
        exact ⟨t, v, (hw t j v).2 ht⟩
      absent := fun t j sg hj hm hl hs => by
        obtain ⟨sg', hs', e'⟩ := shape_pos (e t) hs
        rw [← e']
        exact h.absent t j sg' hj hm hl hs' }

/-- What a rendezvous holds reads the slots' shapes only. -/
theorem RdvProtocol.heldAll_congr {sl' : Tid → Option RSlot}
    (e : ∀ t, (sl' t).map RSlot.shape = (sl t).map RSlot.shape) :
    π.heldAll gat sl' = π.heldAll gat sl := by
  unfold RdvProtocol.heldAll
  exact sepAll_congr fun t _ => shape_held π gat t (e t)

/-- A completed meeting is one of the protocol's. -/
theorem MeetOk.lt_of_fin (h : MeetOk π o sl nm fin gat) {j : Nat} (hf : fin j = true) :
    j < π.meetings := by
  have := h.finNum j hf
  cases e : nm j with
  | none => rw [e] at this; cases this
  | some n => exact h.nmMeet j n e

/-- **A completed meeting's absent member has quit**: a member listed at a completed meeting that
it does not attend has quit, since its slot never passes a meeting it does not attend
(`MeetOk.absent`) and a completed meeting's members have all reached it or quit. -/
theorem MeetOk.gone_of_absent (h : MeetOk π o sl nm fin gat) {u : Tid} {j : Nat}
    (hm : u ∈ π.mem j) (hl : u ∉ π.live j) (hf : fin j = true) : u ∈ o.gone := by
  have hj := h.lt_of_fin hf
  have hr := h.finAll j hf u hm
  cases e : sl u with
  | none => exact h.noSlot u (π.mem_slots j hj u hm) e
  | some sg =>
    have hpos := h.absent u j sg hj hm hl e
    rw [e] at hr
    cases sg with
    | idle w p => simp only [RSlot.reached] at hr; simp only [RSlot.pos] at hpos; omega
    | wait j' v =>
      simp only [RSlot.reached] at hr; simp only [RSlot.pos] at hpos
      have : j' = j := by omega
      subst this
      exact absurd (h.waitLive u j' v e) hl

/-- **An arrival** of member `t`, whose slot is at position `p`, at the first meeting `j ≥ p` that
lists it, one it attends, with the protocol's key and list and any payload `v`: the object answers
with the pool number `n` of the meeting (opened now, or earlier), the agreement holds with the slot
waiting at `j` with `v`, and what `t` hands in joins what the rendezvous holds; if the arrival
completes the meeting, its gather `g` is recorded and every attending member's `pre j t' v'`
becomes `post j t' g` (the meeting rule). Numbers opened are kept, completions and gathers other
than `j`'s too. -/
theorem MeetOk.meet (h : MeetOk π o sl nm fin gat) {t u : Tid} {p j : Nat} (v : List Nat)
    (hs : sl t = some (.idle u p)) (hpj : p ≤ j) (hj : j < π.meetings) (ht : t ∈ π.live j)
    (hskip : ∀ j', p ≤ j' → j' < j → t ∉ π.mem j') :
    ∃ o' n nm' fin' gat', o.meet t (π.key j) (π.mem j) v = .ok (o', n) ∧
      nm' j = some n ∧ (∀ j' n', nm j' = some n' → nm' j' = some n') ∧
      (∀ j', j' ≠ j → nm' j' = nm j') ∧ (∀ j', j' ≠ j → fin' j' = fin j') ∧
      (∀ j', j' ≠ j → gat' j' = gat j') ∧
      MeetOk π o' (RSlot.upd sl t (some (.wait j v))) nm' fin' gat' ∧
      ∀ a, (π.pre j t v ∗ π.heldAll gat sl) a →
        π.heldAll gat' (RSlot.upd sl t (some (.wait j v))) a := by
  have htm : t ∈ π.mem j := π.mem_of_live hj ht
  have hts : t ∈ π.slots := π.mem_slots j hj t htm
  have hg : t ∉ o.gone := fun hg => by have := h.gone t hg; rw [hs] at this; cases this
  have hfj : fin j = false := by
    cases e : fin j
    · rfl
    · have := h.finAll j e t htm
      rw [hs] at this; simp only [RSlot.reached] at this; omega
  have hgj : gat j = none := by
    have := h.gatFin j
    rw [hfj] at this
    cases e : gat j
    · rfl
    · rw [e] at this; cases this
  -- every meeting before `j` that lists `t` has completed
  have hbefore : ∀ j', j' < j → t ∈ π.mem j' → fin j' = true := by
    intro j' hj' htj'
    by_cases hp' : p ≤ j'
    · exact absurd htj' (hskip j' hp' hj')
    · exact h.passed t j' (by omega) htj' (by rw [hs]; simp only [RSlot.past]; omega)
  -- a pending arrival with meeting `j`'s list is at meeting `j`
  have hsame : ∀ q ∈ o.pending, q.2.members = π.mem j → nm j = some q.1 := by
    intro q hq hm
    obtain ⟨j', hj', hn', hf', hs', hq'⟩ := h.pend q hq
    have hmj : π.mem j' = π.mem j := (congrArg RArr.members hq').symm.trans hm
    rcases Nat.lt_trichotomy j' j with hlt | rfl | hgt
    · have := hbefore j' hlt (by rw [hmj]; exact htm)
      rw [hf'] at this; cases this
    · exact hn'
    · have hmem := (h.waitMem _ _ _ hs').2
      rw [hmj] at hmem
      have := h.passed _ j hj hmem (by rw [hs']; simp only [RSlot.past]; exact hgt)
      rw [hfj] at this; cases this
  -- the object's checks pass
  have hexit : (o.exitOrd && (π.mem j).any (· ∈ o.gone)) = false := by
    simp only [Bool.and_eq_false_iff, List.any_eq_false, decide_eq_true_eq]
    cases heo : o.exitOrd
    · exact .inl rfl
    · right
      intro t' ht' hgo
      rcases h.over t' (h.gone t' hgo) j hj ht' with hf | ⟨-, he⟩
      · rw [hfj] at hf; cases hf
      · rw [← h.exitOrd, heo] at he; cases he
  have hclash : (o.strict && o.clash (π.key j) (π.mem j)) = false := by
    cases hst : o.strict
    · rfl
    · rw [Bool.true_and, Rdv.clash, List.any_eq_false]
      intro q hq hc
      obtain ⟨j', hj', -, hf', hs', hq'⟩ := h.pend q hq
      have hk : q.2.key = π.key j' := congrArg RArr.key hq'
      have hm : q.2.members = π.mem j' := congrArg RArr.members hq'
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
      rw [hk, hm] at hc
      have hst' : π.strict = true := by rw [← h.strict]; exact hst
      obtain ⟨hov, hdiff⟩ := hc
      simp only [Rdv.overlapsLive, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hov
      obtain ⟨w, hw', hw, hwg⟩ := hov
      -- the shared member `w` has not quit, so it is known gone at neither meeting: each one's
      -- attending member got past every earlier meeting that lists it, which has completed, and
      -- a member absent from a completed meeting has quit
      have hng : ¬ RdvProtocol.GoneAt π.mem π.live w j := fun hg => by
        obtain ⟨j₀, hlt, hm₀, hw₀, hl₀⟩ := hg t ht
        exact hwg (h.gone_of_absent hw₀ hl₀ (hbefore j₀ hlt hm₀))
      have hng' : ¬ RdvProtocol.GoneAt π.mem π.live w j' := fun hg => by
        obtain ⟨j₀, hlt, hm₀, hw₀, hl₀⟩ := hg q.2.tid (h.waitLive _ _ _ hs')
        exact hwg (h.gone_of_absent hw₀ hl₀
          (h.passed _ j₀ (by omega) hm₀ (by rw [hs']; simp only [RSlot.past]; exact hlt)))
      -- an overlapping pending arrival is at meeting `j`: at two meetings, the later one's
      -- attending members are members of the earlier, so the arrival or the pending member has
      -- passed the earlier, which completed
      rcases Nat.lt_trichotomy j' j with hlt | rfl | hgt
      · have := hbefore j' hlt (π.uniform hst' j' j hlt hj ⟨w, hw', hw, hng', hng⟩ t ht)
        rw [hf'] at this; cases this
      · exact hdiff.elim (· rfl) (· rfl)
      · have := h.passed _ j hj
          (π.uniform hst' j j' hgt hj' ⟨w, hw, hw', hng, hng'⟩ _ (h.waitLive _ _ _ hs'))
          (by rw [hs']; simp only [RSlot.past]; exact hgt)
        rw [hfj] at this; cases this
  -- the meeting's number: the open one, or a new one
  obtain ⟨n, nx, hseat, hnx, hnlt, hF2, hF5, hres⟩ : ∃ n nx,
      o.seat (π.key j) (π.mem j) = (n, { o with next := nx }) ∧ o.next ≤ nx ∧ n < nx ∧
      (∀ j', nm j' = some n → j' = j) ∧ (nm j = none ∨ nm j = some n) ∧ o.result n = none := by
    cases hnj : nm j with
    | some n =>
      obtain ⟨t', v', ht'⟩ := h.openWait j n hnj hfj
      obtain ⟨n', hn', hp'⟩ := h.waitAt t' j v' ht'
      rw [hnj] at hn'
      cases hn'
      have hfind : o.find (π.key j) (π.mem j) = some n := by
        unfold Rdv.find
        cases hf : o.pending.find? (fun p => p.2.key == π.key j && p.2.members == π.mem j) with
        | none =>
          exact absurd (by simp) (List.find?_eq_none.1 hf _ (hp' hfj))
        | some q =>
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          have := hsame q (List.mem_of_find?_eq_some hf) hp.2
          rw [hnj] at this
          cases this
          rfl
      refine ⟨n, o.next, ?_, Nat.le_refl _, h.nmLt j n hnj, fun j' e => h.nmInj j' j n e hnj,
        .inr rfl, h.openRes j n hnj hfj⟩
      unfold Rdv.seat
      rw [hfind]
    | none =>
      have hfind : o.find (π.key j) (π.mem j) = none := by
        unfold Rdv.find
        cases hf : o.pending.find? (fun p => p.2.key == π.key j && p.2.members == π.mem j) with
        | none => rfl
        | some q =>
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          have := hsame q (List.mem_of_find?_eq_some hf) hp.2
          rw [hnj] at this
          cases this
      refine ⟨o.next, o.next + 1, ?_, Nat.le_succ _, Nat.lt_succ_self _,
        fun j' e => absurd (h.nmLt j' _ e) (Nat.lt_irrefl _), .inl rfl, ?_⟩
      · unfold Rdv.seat; rw [hfind]
      · cases hr : o.result o.next with
        | none => rfl
        | some g =>
          obtain ⟨d, hd, e⟩ := Rdv.mem_of_result hr
          exact absurd (e ▸ h.numbering.done_lt d hd) (Nat.lt_irrefl _)
  -- the object once the arrival is recorded, before the meeting closes
  obtain ⟨o₂, hp₂, hg₂, hd₂, hn₂, hst₂, heo₂, hmeet⟩ : ∃ o₂ : Rdv,
      o₂.pending = o.pending ++ [(n, ⟨t, π.key j, π.mem j, v⟩)] ∧ o₂.gone = o.gone ∧
      o₂.done = o.done ∧ o₂.next = nx ∧ o₂.strict = o.strict ∧ o₂.exitOrd = o.exitOrd ∧
      o.meet t (π.key j) (π.mem j) v = .ok (o₂.close n (π.mem j), n) := by
    refine ⟨{ o with next := nx, pending := o.pending ++ [(n, ⟨t, π.key j, π.mem j, v⟩)] },
      rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [meet_eq hg htm hexit hclash, hseat]
  obtain ⟨c, hc⟩ : ∃ c, o₂.complete n (π.mem j) = c := ⟨_, rfl⟩
  -- the arrivals at the meeting
  have harr : ∀ a, a ∈ o₂.arrivals n ↔
      a = ⟨t, π.key j, π.mem j, v⟩ ∨ (n, a) ∈ o.pending := by
    intro a
    simp only [Rdv.arrivals, hp₂, List.mem_map, List.mem_filter, List.mem_append,
      List.mem_singleton, beq_iff_eq]
    constructor
    · rintro ⟨⟨m, b⟩, ⟨hq | hq, hm⟩, rfl⟩
      · have hm' : m = n := hm
        subst hm'; exact .inr hq
      · cases hq; exact .inl rfl
    · rintro (rfl | ha)
      · exact ⟨_, ⟨.inr rfl, rfl⟩, rfl⟩
      · exact ⟨_, ⟨.inl ha, rfl⟩, rfl⟩
  have hK1 : ∀ a, (n, a) ∈ o.pending →
      sl a.tid = some (.wait j a.val) ∧ a = ⟨a.tid, π.key j, π.mem j, a.val⟩ := by
    intro a ha
    obtain ⟨j', -, hn', -, hs', ha'⟩ := h.pend _ ha
    obtain rfl := hF2 j' hn'
    exact ⟨hs', ha'⟩
  have hK2 : ∀ t' w, sl t' = some (.wait j w) →
      (n, (⟨t', π.key j, π.mem j, w⟩ : RArr)) ∈ o.pending := by
    intro t' w hw
    obtain ⟨n', hn', hp'⟩ := h.waitAt t' j w hw
    have : n' = n := by
      rcases hF5 with e | e <;> rw [e] at hn'
      · cases hn'
      · cases hn'; rfl
    subst this
    exact hp' hfj
  -- every arrival at the meeting is a slot waiting at it with the arrival's payload
  have harr_wait : ∀ b ∈ o₂.arrivals n,
      RSlot.upd sl t (some (.wait j v)) b.tid = some (.wait j b.val) := by
    intro b hb
    rcases (harr b).1 hb with rfl | hb'
    · exact RSlot.upd_same _ _ _
    · have e : b.tid ≠ t := fun e => by
        have := (hK1 b hb').1; rw [e, hs] at this; cases this
      rw [RSlot.upd_ne _ _ e]; exact (hK1 b hb').1
  -- the payloads the members brought
  let vals : Tid → List Nat := fun t' => payload (RSlot.upd sl t (some (.wait j v)) t')
  have hvals : ∀ t' w, RSlot.upd sl t (some (.wait j v)) t' = some (.wait j w) → vals t' = w :=
    fun t' w e => by simp only [vals, e, payload]
  -- a slot waiting at the meeting attends it
  have hlive : ∀ t' w, RSlot.upd sl t (some (.wait j v)) t' = some (.wait j w) → t' ∈ π.live j := by
    intro t' w hw
    by_cases e : t' = t
    · rw [e]; exact ht
    · rw [RSlot.upd_ne _ _ e] at hw; exact h.waitLive t' j w hw
  -- once the meeting completes, each member has quit or waits at it
  have hcase : c = true → ∀ t' ∈ π.mem j, RSlot.upd sl t (some (.wait j v)) t' = none ∨
      RSlot.upd sl t (some (.wait j v)) t' = some (.wait j (vals t')) := by
    intro hct t' ht'
    have hcc := hc.trans hct
    simp only [Rdv.complete, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hcc
    rcases hcc.2 t' ht' with hgo | ⟨a, ha, hat⟩
    · rw [hg₂] at hgo
      have e : t' ≠ t := fun e => hg (e ▸ hgo)
      exact .inl (by rw [RSlot.upd_ne _ _ e]; exact h.gone t' hgo)
    · have hw := hat ▸ harr_wait a ha
      exact .inr (by rw [hw, hvals t' a.val hw])
  -- once the meeting completes, every attending member waits at it
  have hall : c = true → ∀ t' ∈ π.live j,
      RSlot.upd sl t (some (.wait j v)) t' = some (.wait j (vals t')) := by
    intro hct t' ht'
    rcases hcase hct t' (π.mem_of_live hj ht') with hn | hw
    · have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn; cases hn
      rw [RSlot.upd_ne _ _ e] at hn
      rcases h.over t' hn j hj (π.mem_of_live hj ht') with hf | ⟨hl, -⟩
      · rw [hfj] at hf; cases hf
      · exact absurd ht' hl
    · exact hw
  have harr_of : ∀ t' w, RSlot.upd sl t (some (.wait j v)) t' = some (.wait j w) →
      ∃ a ∈ o₂.arrivals n, a.tid = t' := by
    intro t' w hw
    by_cases e : t' = t
    · exact ⟨_, (harr _).2 (.inl rfl), e.symm⟩
    · rw [RSlot.upd_ne _ _ e] at hw
      exact ⟨_, (harr _).2 (.inr (hK2 t' w hw)), rfl⟩
  have hcomp : (∀ t' ∈ π.mem j, RSlot.upd sl t (some (.wait j v)) t' = none ∨
      ∃ w, RSlot.upd sl t (some (.wait j v)) t' = some (.wait j w)) → c = true := by
    intro hw
    rw [← hc]
    unfold Rdv.complete
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases e : o₂.arrivals n with
      | nil =>
        have := (harr ⟨t, π.key j, π.mem j, v⟩).2 (.inl rfl)
        rw [e] at this; cases this
      | cons _ _ => rfl
    · rw [List.all_eq_true]
      intro t' ht'
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases hw t' ht' with hn | ⟨w, hw'⟩
      · have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn; cases hn
        rw [RSlot.upd_ne _ _ e] at hn
        exact .inl (by rw [hg₂]; exact h.noSlot t' (π.mem_slots j hj t' ht') hn)
      · obtain ⟨a, ha, hat⟩ := harr_of t' w hw'
        exact .inr ⟨a, ha, hat⟩
  -- what the meeting gathers
  have hgather : c = true → o₂.gather n (π.mem j) = π.gatherOf j vals := fun hct =>
    gather_live π hj harr_wait hlive fun t' ht' => harr_of t' _ (hall hct t' ht')
  -- the object after the arrival
  have hres₂ : o₂.result n = none := by unfold Rdv.result; rw [hd₂]; exact hres
  have hresT : c = true → (o₂.close n (π.mem j)).result n = some (π.gatherOf j vals) :=
      fun hct => by
    rw [Rdv.result_close (hc.trans hct) hres₂, hgather hct]
  have hresF : c = false → (o₂.close n (π.mem j)).result n = none := fun hcf => by
    rw [close_false (hc.trans hcf)]; exact hres₂
  have hresNe : ∀ n', n' ≠ n → (o₂.close n (π.mem j)).result n' = o.result n' := fun n' hne => by
    rw [result_close_ne hne]; unfold Rdv.result; rw [hd₂]
  have hpend' : ∀ q, q ∈ (o₂.close n (π.mem j)).pending ↔
      (q ∈ o.pending ∨ q = (n, ⟨t, π.key j, π.mem j, v⟩)) ∧ (c = true → q.1 ≠ n) := by
    intro q
    cases c
    · rw [close_false hc, hp₂]; simp
    · rw [close_pending_true hc, hp₂]
      simp only [List.mem_filter, List.mem_append, List.mem_singleton, bne_iff_ne]
      exact ⟨fun ⟨a, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a, b trivial⟩⟩
  have hgone' : (o₂.close n (π.mem j)).gone = o.gone := by rw [Rdv.close_gone, hg₂]
  have hnext' : (o₂.close n (π.mem j)).next = nx := by rw [close_next, hn₂]
  -- the ghost numbers and completions after the arrival
  obtain ⟨nm', hnm'j, hnm'ne⟩ : ∃ nm' : Nat → Option Nat,
      nm' j = some n ∧ ∀ j', j' ≠ j → nm' j' = nm j' :=
    ⟨fun j' => if j' = j then some n else nm j', by simp, fun j' hne => by simp [hne]⟩
  obtain ⟨fin', hfin'j, hfin'ne⟩ : ∃ fin' : Nat → Bool,
      fin' j = c ∧ ∀ j', j' ≠ j → fin' j' = fin j' :=
    ⟨fun j' => if j' = j then c else fin j', by simp, fun j' hne => by simp [hne]⟩
  have hnm'of : ∀ j' n', nm j' = some n' → nm' j' = some n' := by
    intro j' n' e
    by_cases hjj : j' = j
    · rw [hjj] at e ⊢
      rcases hF5 with e' | e' <;> rw [e'] at e
      · cases e
      · rw [hnm'j, e]
    · rw [hnm'ne j' hjj]; exact e
  have hnm'n : ∀ j', nm' j' = some n → j' = j := by
    intro j' e
    by_cases hjj : j' = j
    · exact hjj
    · rw [hnm'ne j' hjj] at e; exact hF2 j' e
  have hnm'inj : ∀ j₁ j₂ x, nm' j₁ = some x → nm' j₂ = some x → j₁ = j₂ := by
    intro j₁ j₂ x e₁ e₂
    by_cases h₁ : j₁ = j
    · rw [h₁, hnm'j] at e₁
      rw [← e₁] at e₂
      rw [h₁, hnm'n j₂ e₂]
    · by_cases h₂ : j₂ = j
      · rw [h₂, hnm'j] at e₂
        rw [← e₂] at e₁
        rw [h₂, hnm'n j₁ e₁]
      · rw [hnm'ne j₁ h₁] at e₁; rw [hnm'ne j₂ h₂] at e₂; exact h.nmInj j₁ j₂ x e₁ e₂
  obtain ⟨gat', hgat'j, hgat'ne⟩ : ∃ gat' : Nat → Option Gather,
      gat' j = (if c then some (π.gatherOf j vals) else none) ∧ ∀ j', j' ≠ j → gat' j' = gat j' :=
    ⟨fun j' => if j' = j then (if c then some (π.gatherOf j vals) else none) else gat j',
      by simp, fun j' hne => by simp [hne]⟩
  have hfin'of : ∀ j', fin j' = true → fin' j' = true := by
    intro j' e
    have hjj : j' ≠ j := fun hjj => by rw [hjj, hfj] at e; cases e
    rw [hfin'ne j' hjj]; exact e
  refine ⟨o₂.close n (π.mem j), n, nm', fin', gat', hmeet, hnm'j, hnm'of, hnm'ne, hfin'ne,
    hgat'ne, ?_, ?_⟩
  · exact
    { strict := by rw [Rdv.close_strict, hst₂, h.strict]
      exitOrd := by rw [close_exitOrd, heo₂, h.exitOrd]
      numbering := Rdv.Ok.meet h.numbering hmeet
      out := fun t' ht' => by
        have e : t' ≠ t := fun e => ht' (e ▸ hts)
        rw [RSlot.upd_ne _ _ e]; exact h.out t' ht'
      gone := fun t' ht' => by
        rw [hgone'] at ht'
        have e : t' ≠ t := fun e => hg (e ▸ ht')
        rw [RSlot.upd_ne _ _ e]; exact h.gone t' ht'
      noSlot := fun t' ht' hn => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn; cases hn
        rw [RSlot.upd_ne _ _ e] at hn
        rw [hgone']; exact h.noSlot t' ht' hn
      over := fun t' hn j' hj' ht' => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn; cases hn
        rw [RSlot.upd_ne _ _ e] at hn
        exact (h.over t' hn j' hj' ht').imp (hfin'of j') id
      waitMem := fun t' j' w hw => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hw; cases hw; rw [e]; exact ⟨hj, htm⟩
        · rw [RSlot.upd_ne _ _ e] at hw; exact h.waitMem t' j' w hw
      waitLive := fun t' j' w hw => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hw; cases hw; rw [e]; exact ht
        · rw [RSlot.upd_ne _ _ e] at hw; exact h.waitLive t' j' w hw
      waitAt := fun t' j' w hw => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hw
          cases hw
          refine ⟨n, hnm'j, fun hf => (hpend' _).2 ⟨.inr (by rw [e]), fun hct => ?_⟩⟩
          rw [hfin'j] at hf; rw [hf] at hct; cases hct
        · rw [RSlot.upd_ne _ _ e] at hw
          obtain ⟨n', hn', hp'⟩ := h.waitAt t' j' w hw
          refine ⟨n', hnm'of j' n' hn', fun hf => (hpend' _).2 ⟨.inl (hp' ?_), fun hct hnn => ?_⟩⟩
          · cases e' : fin j'
            · rfl
            · rw [hfin'of j' e'] at hf; cases hf
          · have hnn' : n' = n := hnn
            rw [hnn'] at hn'
            have := hnm'n j' (hnm'of j' n hn')
            rw [this, hfin'j, hct] at hf; cases hf
      pend := fun q hq => by
        obtain ⟨hq | hq, hqn⟩ := (hpend' q).1 hq
        · obtain ⟨j', hj', hn', hf', hs', hq'⟩ := h.pend q hq
          have e : q.2.tid ≠ t := fun e => by rw [e, hs] at hs'; cases hs'
          refine ⟨j', hj', hnm'of j' _ hn', ?_, by rw [RSlot.upd_ne _ _ e]; exact hs', hq'⟩
          by_cases hjj : j' = j
          · rw [hjj, hfin'j]
            cases hcc : c
            · rfl
            · exfalso
              apply hqn hcc
              rw [hjj] at hn'
              rcases hF5 with e' | e' <;> rw [e'] at hn'
              · cases hn'
              · exact (Option.some.inj hn').symm
          · rw [hfin'ne j' hjj]; exact hf'
        · subst hq
          refine ⟨j, hj, hnm'j, ?_, RSlot.upd_same _ _ _, rfl⟩
          rw [hfin'j]
          cases hcc : c
          · rfl
          · exact absurd rfl (hqn hcc)
      gatFin := fun j' => by
        by_cases hjj : j' = j
        · rw [hjj, hgat'j, hfin'j]; cases c <;> rfl
        · rw [hgat'ne j' hjj, hfin'ne j' hjj]; exact h.gatFin j'
      finRes := fun j' n' g hn' hg' => by
        by_cases hjj : j' = j
        · rw [hjj, hnm'j] at hn'
          cases hn'
          rw [hjj, hgat'j] at hg'
          cases hcc : c
          · rw [hcc] at hg'; cases hg'
          · rw [hcc] at hg'; cases hg'; exact hresT hcc
        · rw [hnm'ne j' hjj] at hn'; rw [hgat'ne j' hjj] at hg'
          obtain ⟨l, hl⟩ := Rdv.meet_done hmeet
          exact Rdv.result_of_append l hl (h.finRes j' n' g hn' hg')
      gatOf := fun j' g hg' => by
        by_cases hjj : j' = j
        · rw [hjj, hgat'j] at hg'
          cases hcc : c
          · rw [hcc] at hg'; cases hg'
          · rw [hcc] at hg'; cases hg'
            exact ⟨vals, by rw [hjj], fun t' w hw => hvals t' w (by rw [hjj] at hw; exact hw)⟩
        · rw [hgat'ne j' hjj] at hg'
          obtain ⟨vals', e', hv'⟩ := h.gatOf j' g hg'
          refine ⟨vals', e', fun t' w hw => ?_⟩
          by_cases e : t' = t
          · rw [e, RSlot.upd_same] at hw; cases hw; exact absurd rfl hjj
          · rw [RSlot.upd_ne _ _ e] at hw; exact hv' t' w hw
      finNum := fun j' hf' => by
        by_cases hjj : j' = j
        · rw [hjj, hnm'j]; rfl
        · rw [hnm'ne j' hjj]; rw [hfin'ne j' hjj] at hf'; exact h.finNum j' hf'
      openRes := fun j' n' hn' hf' => by
        by_cases hjj : j' = j
        · rw [hjj, hnm'j] at hn'
          cases hn'
          rw [hjj, hfin'j] at hf'
          exact hresF hf'
        · have hne : n' ≠ n := fun e => hjj (hnm'n j' (e ▸ hn'))
          rw [hresNe n' hne]
          rw [hnm'ne j' hjj] at hn'; rw [hfin'ne j' hjj] at hf'
          exact h.openRes j' n' hn' hf'
      nmInj := hnm'inj
      nmLt := fun j' n' hn' => by
        rw [hnext']
        by_cases hjj : j' = j
        · rw [hjj, hnm'j] at hn'; cases hn'; exact hnlt
        · rw [hnm'ne j' hjj] at hn'; exact Nat.lt_of_lt_of_le (h.nmLt j' n' hn') hnx
      nmMeet := fun j' n' hn' => by
        by_cases hjj : j' = j
        · rw [hjj]; exact hj
        · rw [hnm'ne j' hjj] at hn'; exact h.nmMeet j' n' hn'
      unopened := fun j' hj' hn' t' ht' hsn => by
        have hjj : j' ≠ j := fun e => by rw [e, hnm'j] at hn'; cases hn'
        rw [hnm'ne j' hjj] at hn'
        by_cases e : t' = t
        · have hold := h.unopened j' hj' hn' t' ht' (by rw [e, hs]; simp)
          rw [e, RSlot.upd_same]; rw [e, hs] at hold
          rw [e] at ht'
          simp only [RSlot.reached] at hold ⊢
          have : ¬ j' < j := fun hlt => hskip j' (by omega) hlt ht'
          omega
        · rw [RSlot.upd_ne _ _ e] at hsn ⊢; exact h.unopened j' hj' hn' t' ht' hsn
      passed := fun t' j' hj' ht' hp' => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hp'
          rw [e] at ht'
          simp only [RSlot.past] at hp'
          exact hfin'of j' (hbefore j' hp' ht')
        · rw [RSlot.upd_ne _ _ e] at hp'
          exact hfin'of j' (h.passed t' j' hj' ht' hp')
      finAll := fun j' hf' t' ht' => by
        by_cases hjj : j' = j
        · rw [hjj] at ht' ⊢
          rw [hjj, hfin'j] at hf'
          rcases hcase hf' t' ht' with hn | hw
          · rw [hn]; trivial
          · rw [hw]; simp [RSlot.reached]
        · rw [hfin'ne j' hjj] at hf'
          have hold := h.finAll j' hf' t' ht'
          by_cases e : t' = t
          · rw [e, RSlot.upd_same]; rw [e, hs] at hold
            simp only [RSlot.reached] at hold ⊢; omega
          · rw [RSlot.upd_ne _ _ e]; exact hold
      notAll := fun j' n' hn' hf' => by
        by_cases hjj : j' = j
        · rw [hjj] at hf' ⊢
          rw [hfin'j] at hf'
          refine Classical.byContradiction fun hno => ?_
          have hct := hcomp fun t' ht' => Classical.byContradiction fun hne =>
            hno ⟨t', ht', fun e => hne (.inl e), fun w e => hne (.inr ⟨w, e⟩)⟩
          rw [hf'] at hct; cases hct
        · rw [hnm'ne j' hjj] at hn'; rw [hfin'ne j' hjj] at hf'
          obtain ⟨t', ht', hsn, hne⟩ := h.notAll j' n' hn' hf'
          refine ⟨t', ht', ?_, ?_⟩
          · by_cases e : t' = t
            · rw [e, RSlot.upd_same]; simp
            · rw [RSlot.upd_ne _ _ e]; exact hsn
          · by_cases e : t' = t
            · rw [e, RSlot.upd_same]; intro w hw; cases hw; exact hjj rfl
            · rw [RSlot.upd_ne _ _ e]; exact hne
      openWait := fun j' n' hn' hf' => by
        by_cases hjj : j' = j
        · exact ⟨t, v, by rw [hjj, RSlot.upd_same]⟩
        · rw [hnm'ne j' hjj] at hn'; rw [hfin'ne j' hjj] at hf'
          obtain ⟨t', w, ht'⟩ := h.openWait j' n' hn' hf'
          have e : t' ≠ t := fun e => by rw [e, hs] at ht'; cases ht'
          exact ⟨t', w, by rw [RSlot.upd_ne _ _ e]; exact ht'⟩
      -- the slot moves from `p` to `j + 1`: no meeting from `p` to `j` lists `t` without its
      -- attending, since `j` is the first that lists it, and it attends `j`
      absent := fun t' j₁ sg hj₁ hm hl e => by
        by_cases et : t' = t
        · rw [et, RSlot.upd_same] at e
          cases e
          rw [et] at hm hl
          have hp := h.absent t j₁ _ hj₁ hm hl hs
          simp only [RSlot.pos] at hp ⊢
          have hlt : ¬ j₁ < j := fun hlt => hskip j₁ hp hlt hm
          have hne : j₁ ≠ j := fun e => hl (e ▸ ht)
          omega
        · rw [RSlot.upd_ne _ _ et] at e
          exact h.absent t' j₁ sg hj₁ hm hl e }
  · intro a ha
    -- the arriving slot's `pre` joins what the rendezvous holds
    have hp := heldAll_pick hts gat sl (sl t)
    have hupd : RSlot.upd sl t (sl t) = sl := by
      funext t'; by_cases e : t' = t <;> simp [RSlot.upd, e]
    rw [hupd] at hp
    rw [hp, hs] at ha
    have hmid : π.heldAll gat (RSlot.upd sl t (some (.wait j v))) a := by
      rw [heldAll_pick hts gat sl]
      simp only [RdvProtocol.held, hgj]
      simp only [RdvProtocol.held] at ha
      rw [emp_sep] at ha; exact ha
    cases hcc : c
    · -- the meeting stays open: nothing else moves
      have : gat' = gat := funext fun j' => by
        by_cases hjj : j' = j
        · rw [hjj, hgat'j, hcc, hgj]; rfl
        · exact hgat'ne j' hjj
      rw [this]; exact hmid
    · -- the meeting completes: the meeting rule
      exact heldAll_close hj vals hgj (hall hcc) hlive (by rw [hgat'j, hcc]; rfl) hgat'ne a hmid

/-- **A leave** of member `t` waiting at a completed meeting `j`: the meeting's result is its
recorded gather `g`, the agreement holds with the slot at position `j + 1`, and `t` takes out
`post j t g`. -/
theorem MeetOk.leave (h : MeetOk π o sl nm fin gat) {t : Tid} {j : Nat} {v : List Nat}
    (hs : sl t = some (.wait j v)) (hf : fin j = true) :
    ∃ n g, nm j = some n ∧ gat j = some g ∧ o.result n = some g ∧
      MeetOk π o (RSlot.upd sl t (some (.idle t (j + 1)))) nm fin gat ∧
      ∀ a, π.heldAll gat sl a →
        (π.post j t g ∗ π.heldAll gat (RSlot.upd sl t (some (.idle t (j + 1))))) a := by
  obtain ⟨hj, htj⟩ := h.waitMem t j v hs
  have hts : t ∈ π.slots := π.mem_slots j hj t htj
  obtain ⟨n, hn, -⟩ := h.waitAt t j v hs
  obtain ⟨g, hg⟩ : ∃ g, gat j = some g := by
    have := h.gatFin j
    rw [hf] at this
    cases e : gat j
    · rw [e] at this; cases this
    · exact ⟨_, rfl⟩
  refine ⟨n, g, hn, hg, h.finRes j n g hn hg, ?_, ?_⟩
  · exact
    { strict := h.strict
      exitOrd := h.exitOrd
      numbering := h.numbering
      out := fun t' ht' => by
        have e : t' ≠ t := fun e => ht' (e ▸ hts)
        rw [RSlot.upd_ne _ _ e]; exact h.out t' ht'
      gone := fun t' ht' => by
        have e : t' ≠ t := fun e => by have := h.gone t' ht'; rw [e, hs] at this; cases this
        rw [RSlot.upd_ne _ _ e]; exact h.gone t' ht'
      noSlot := fun t' ht' hn' => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn'; cases hn'
        rw [RSlot.upd_ne _ _ e] at hn'; exact h.noSlot t' ht' hn'
      over := fun t' hn' j' hj' ht' => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hn'; cases hn'
        rw [RSlot.upd_ne _ _ e] at hn'; exact h.over t' hn' j' hj' ht'
      waitMem := fun t' j' w hw => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw; exact h.waitMem t' j' w hw
      waitLive := fun t' j' w hw => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw; exact h.waitLive t' j' w hw
      waitAt := fun t' j' w hw => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw; exact h.waitAt t' j' w hw
      pend := fun q hq => by
        obtain ⟨j', hj', h1, h2, h3, h4⟩ := h.pend q hq
        have e : q.2.tid ≠ t := fun e => by
          rw [e, hs] at h3; cases h3; rw [hf] at h2; cases h2
        exact ⟨j', hj', h1, h2, by rw [RSlot.upd_ne _ _ e]; exact h3, h4⟩
      gatFin := h.gatFin
      finRes := h.finRes
      gatOf := fun j' g' hg' => by
        obtain ⟨vals, e', hv⟩ := h.gatOf j' g' hg'
        refine ⟨vals, e', fun t' w hw => ?_⟩
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw; exact hv t' w hw
      finNum := h.finNum
      openRes := h.openRes
      nmInj := h.nmInj
      nmLt := h.nmLt
      nmMeet := h.nmMeet
      unopened := fun j' hj' hn' t' ht' hsn => by
        by_cases e : t' = t
        · have hold := h.unopened j' hj' hn' t' ht' (by rw [e, hs]; simp)
          rw [e, RSlot.upd_same]; rw [e, hs] at hold
          simp only [RSlot.reached] at hold ⊢; omega
        · rw [RSlot.upd_ne _ _ e] at hsn ⊢; exact h.unopened j' hj' hn' t' ht' hsn
      passed := fun t' j' hj' ht' hp => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hp
          simp only [RSlot.past] at hp
          by_cases hjj : j' = j
          · rw [hjj]; exact hf
          · exact h.passed t' j' hj' ht' (by rw [e, hs]; simp only [RSlot.past]; omega)
        · rw [RSlot.upd_ne _ _ e] at hp; exact h.passed t' j' hj' ht' hp
      finAll := fun j' hf' t' ht' => by
        have hold := h.finAll j' hf' t' ht'
        by_cases e : t' = t
        · rw [e, RSlot.upd_same]; rw [e, hs] at hold
          simp only [RSlot.reached] at hold ⊢; omega
        · rw [RSlot.upd_ne _ _ e]; exact hold
      notAll := fun j' n' hn' hf' => by
        obtain ⟨t', ht', hsn, hne⟩ := h.notAll j' n' hn' hf'
        refine ⟨t', ht', ?_⟩
        by_cases e : t' = t
        · rw [e, RSlot.upd_same]; simp
        · rw [RSlot.upd_ne _ _ e]; exact ⟨hsn, hne⟩
      openWait := fun j' n' hn' hf' => by
        obtain ⟨t', w, ht'⟩ := h.openWait j' n' hn' hf'
        have e : t' ≠ t := fun e => by
          rw [e, hs] at ht'; cases ht'; rw [hf] at hf'; cases hf'
        exact ⟨t', w, by rw [RSlot.upd_ne _ _ e]; exact ht'⟩
      -- the slot waiting at `j`, at position `j + 1`, becomes idle there
      absent := fun t' j₁ sg hj₁ hm hl e => by
        by_cases et : t' = t
        · rw [et, RSlot.upd_same] at e
          cases e
          rw [et] at hm hl
          have := h.absent t j₁ _ hj₁ hm hl hs
          simpa only [RSlot.pos] using this
        · rw [RSlot.upd_ne _ _ et] at e
          exact h.absent t' j₁ sg hj₁ hm hl e }
  · intro a ha
    have hp := heldAll_pick hts gat sl (sl t)
    have hupd : RSlot.upd sl t (sl t) = sl := by
      funext t'; by_cases e : t' = t <;> simp [RSlot.upd, e]
    rw [hupd] at hp
    rw [hp, hs] at ha
    rw [heldAll_pick hts gat sl]
    simp only [RdvProtocol.held, hg] at ha
    simp only [RdvProtocol.held]
    rw [emp_sep]; exact ha

/-- **A waiting member's meeting** has a pool number, and a result exactly when it completed: its
recorded gather. -/
theorem MeetOk.wait_result (h : MeetOk π o sl nm fin gat) {t : Tid} {j : Nat} {v : List Nat}
    (hs : sl t = some (.wait j v)) :
    ∃ n, nm j = some n ∧ (∀ g, gat j = some g → o.result n = some g) ∧
      (fin j = false → o.result n = none) := by
  obtain ⟨n, hn, -⟩ := h.waitAt t j v hs
  exact ⟨n, hn, fun g => h.finRes j n g hn, h.openRes j n hn⟩

/-- **A quit** of member `t`, whose slot is at position `p`, that may quit (`RdvProtocol.Quits`:
every meeting ahead that lists it is one it does not attend, at a rendezvous without exit order):
the object lets it go and closes every open meeting it was the last missing member of. The
agreement holds without the slot, with those meetings completed and their gathers recorded, each
attending member's `pre` at them having become its `post` (the meeting rule, as at an arrival
that completes a meeting); the other completions and gathers are kept. -/
theorem MeetOk.quit (h : MeetOk π o sl nm fin gat) {t u : Tid} {p : Nat}
    (hs : sl t = some (.idle u p)) (hq : π.Quits t p) :
    ∃ o' fin' gat', o.quit t = .ok o' ∧ o'.id = o.id ∧
      MeetOk π o' (RSlot.upd sl t none) nm fin' gat' ∧
      (∀ a, π.heldAll gat sl a → π.heldAll gat' (RSlot.upd sl t none) a) ∧
      ∀ j, fin j = true → fin' j = true ∧ gat' j = gat j := by
  have hg : t ∉ o.gone := fun hg => by have := h.gone t hg; rw [hs] at this; cases this
  have hts : t ∈ π.slots := Classical.byContradiction fun hn => by
    rw [h.out t hn] at hs; cases hs
  -- a meeting listing `t` that has not completed is ahead of its slot: one it does not attend
  have hqj : ∀ j, j < π.meetings → t ∈ π.mem j → fin j = false →
      t ∉ π.live j ∧ π.exitOrd = false := by
    intro j hj htj hf
    refine hq j (Nat.le_of_not_lt fun hlt => ?_) hj htj
    have := h.passed t j hj htj (by rw [hs]; exact hlt)
    rw [hf] at this; cases this
  have hnp : (o.exitOrd && o.pending.any (fun q => t ∈ q.2.members)) = false := by
    simp only [Bool.and_eq_false_iff, List.any_eq_false, decide_eq_true_eq]
    cases heo : o.exitOrd
    · exact .inl rfl
    · right
      intro q hq htq
      obtain ⟨j, hj, -, hfj, -, hq2⟩ := h.pend q hq
      rw [congrArg RArr.members hq2] at htq
      have := (hqj j hj htq hfj).2
      rw [← h.exitOrd, heo] at this; cases this
  -- the object with `t` gone, before the meetings this completes close
  obtain ⟨o₁, ho₁⟩ : ∃ o₁ : Rdv, o₁ = { o with gone := o.gone ++ [t] } := ⟨_, rfl⟩
  have ha₁ : ∀ n, o₁.arrivals n = o.arrivals n := fun n => by subst ho₁; rfl
  have hr₁ : ∀ n, o₁.result n = o.result n := fun n => by subst ho₁; rfl
  have hg₁ : o₁.gone = o.gone ++ [t] := by subst ho₁; rfl
  have hp₁ : o₁.pending = o.pending := by subst ho₁; rfl
  have hquit : o.quit t = .ok o₁.closeAll := by
    unfold Rdv.quit
    rw [ite_eq_right hg, ite_eq_right (by rw [hnp]; decide), ho₁]
  have hca : o₁.closeAll = o.opens.foldl (fun o' m => o'.close m.1 m.2) o₁ := by
    subst ho₁; rfl
  -- the open meetings, by pool number and member list
  have hopen : ∀ m ∈ o.opens, ∃ j, nm j = some m.1 ∧ fin j = false ∧ m.2 = π.mem j := by
    intro m hm
    rw [Rdv.opens, List.mem_eraseDups, List.mem_map] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    obtain ⟨j, -, hnj, hfj, -, hq2⟩ := h.pend q hq
    exact ⟨j, hnj, hfj, congrArg RArr.members hq2⟩
  have hpend_of : ∀ j n t' w, nm j = some n → fin j = false → sl t' = some (.wait j w) →
      (n, (⟨t', π.key j, π.mem j, w⟩ : RArr)) ∈ o.pending := by
    intro j n t' w hn hf hw
    obtain ⟨n', hn', hp'⟩ := h.waitAt t' j w hw
    rw [hn] at hn'; cases hn'
    exact hp' hf
  have hopen_of : ∀ j n, nm j = some n → fin j = false → (n, π.mem j) ∈ o.opens := by
    intro j n hn hf
    obtain ⟨t', w, ht'⟩ := h.openWait j n hn hf
    rw [Rdv.opens, List.mem_eraseDups, List.mem_map]
    exact ⟨_, hpend_of j n t' w hn hf ht', rfl⟩
  have hfun : ∀ m ∈ o.opens, ∀ m' ∈ o.opens, m.1 = m'.1 → m.2 = m'.2 := by
    intro m hm m' hm' e
    obtain ⟨j, hn, -, e1⟩ := hopen m hm
    obtain ⟨j', hn', -, e2⟩ := hopen m' hm'
    rw [e] at hn
    rw [e1, e2, h.nmInj j j' m'.1 hn hn']
  -- every arrival at an open meeting is a slot waiting there, not `t`'s
  have harr_j : ∀ j n, nm j = some n → ∀ a ∈ o.arrivals n,
      RSlot.upd sl t none a.tid = some (.wait j a.val) := by
    intro j n hn a ha
    simp only [Rdv.arrivals, List.mem_map, List.mem_filter, beq_iff_eq] at ha
    obtain ⟨q, ⟨hq, hq1⟩, rfl⟩ := ha
    obtain ⟨j', -, hn', -, hs', -⟩ := h.pend q hq
    rw [hq1] at hn'
    obtain rfl := h.nmInj j' j n hn' hn
    have e : q.2.tid ≠ t := fun e => by rw [e, hs] at hs'; cases hs'
    rw [RSlot.upd_ne _ _ e]; exact hs'
  have hwl : ∀ t' j v, RSlot.upd sl t none t' = some (.wait j v) → t' ∈ π.live j := by
    intro t' j v hw
    have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
    rw [RSlot.upd_ne _ _ e] at hw; exact h.waitLive t' j v hw
  -- the meetings the quit completes: open, every member gone or arrived
  obtain ⟨cl, hcl⟩ : ∃ cl : Nat → Bool, ∀ j, cl j = match nm j with
      | some n => !fin j && o₁.complete n (π.mem j)
      | none => false := ⟨_, fun _ => rfl⟩
  have hcl_of : ∀ j, cl j = true →
      ∃ n, nm j = some n ∧ fin j = false ∧ o₁.complete n (π.mem j) = true := by
    intro j hc
    rw [hcl j] at hc
    cases hn : nm j with
    | none => rw [hn] at hc; cases hc
    | some n =>
      rw [hn] at hc
      cases hf : fin j
      · rw [hf] at hc; exact ⟨n, rfl, rfl, by simpa using hc⟩
      · rw [hf] at hc; cases hc
  have hcl_eq : ∀ j n, nm j = some n → fin j = false →
      cl j = o₁.complete n (π.mem j) := fun j n hn hf => by
    rw [hcl j, hn]; simp [hf]
  -- the fold over the open meetings closes those the quit completes
  have hC : ∀ j n, nm j = some n → fin j = false →
      ((∀ m ∈ o.opens, m.1 = n → o₁.complete m.1 m.2 = false) ↔ cl j = false) := by
    intro j n hn hf
    rw [hcl_eq j n hn hf]
    constructor
    · intro hall; exact hall _ (hopen_of j n hn hf) rfl
    · intro hc m hm e
      obtain ⟨j', hn', -, e2⟩ := hopen m hm
      rw [e] at hn'
      rw [e2, h.nmInj j' j n hn' hn, e]; exact hc
  have hC0 : ∀ j n, nm j = some n → fin j = true →
      ∀ m ∈ o.opens, m.1 = n → o₁.complete m.1 m.2 = false := by
    intro j n hn hf m hm e
    obtain ⟨j', hn', hf', -⟩ := hopen m hm
    rw [e] at hn'
    rw [h.nmInj j' j n hn' hn, hf] at hf'; cases hf'
  obtain ⟨hfa, hfb, hfc⟩ := foldl_close o.opens hfun o₁
  obtain ⟨hkg, hkn, hks, hke⟩ := foldl_close_keeps o.opens o₁
  rw [← hca] at hfa hfb hfc hkg hkn hks hke
  -- at a meeting the quit completes, each member is gone or arrived
  have hcase : ∀ j n, nm j = some n → o₁.complete n (π.mem j) = true → ∀ t' ∈ π.mem j,
      RSlot.upd sl t none t' = none ∨ ∃ a ∈ o.arrivals n, a.tid = t' := by
    intro j n _ hc t' ht'
    simp only [Rdv.complete, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, beq_iff_eq, hg₁, ha₁, List.mem_append,
      List.mem_singleton] at hc
    rcases hc.2 t' ht' with (hgo | rfl) | ⟨a, ha, hat⟩
    · have e : t' ≠ t := fun e => hg (e ▸ hgo)
      exact .inl (by rw [RSlot.upd_ne _ _ e]; exact h.gone t' hgo)
    · exact .inl (RSlot.upd_same _ _ _)
    · exact .inr ⟨a, ha, hat⟩
  -- ... and every attending member arrived
  have hlive_arr : ∀ j n, nm j = some n → fin j = false → o₁.complete n (π.mem j) = true →
      ∀ t' ∈ π.live j, ∃ a ∈ o.arrivals n, a.tid = t' := by
    intro j n hn hf hc t' ht'
    have hj : j < π.meetings := h.nmMeet j n hn
    rcases hcase j n hn hc t' (π.mem_of_live hj ht') with hnone | harr
    · by_cases e : t' = t
      · rw [e] at ht'; exact absurd ht' (hqj j hj (π.mem_of_live hj ht') hf).1
      · rw [RSlot.upd_ne _ _ e] at hnone
        rcases h.over t' hnone j hj (π.mem_of_live hj ht') with hf' | ⟨hl, -⟩
        · rw [hf] at hf'; cases hf'
        · exact absurd ht' hl
    · exact harr
  -- the payloads the members brought
  obtain ⟨vals, hvals⟩ : ∃ vals : Tid → List Nat,
      vals = fun t' => payload (RSlot.upd sl t none t') := ⟨_, rfl⟩
  have hlive_wait : ∀ j n, nm j = some n → fin j = false → o₁.complete n (π.mem j) = true →
      ∀ t' ∈ π.live j, RSlot.upd sl t none t' = some (.wait j (vals t')) := by
    intro j n hn hf hc t' ht'
    obtain ⟨a, ha, hat⟩ := hlive_arr j n hn hf hc t' ht'
    have hw := harr_j j n hn a ha
    rw [hat] at hw
    rw [hw, hvals]; simp [hw, payload]
  -- the object's agreement after the quit
  obtain ⟨fin', hfin'⟩ : ∃ fin' : Nat → Bool, ∀ j, fin' j = (fin j || cl j) := ⟨_, fun _ => rfl⟩
  obtain ⟨gat', hgat'⟩ : ∃ gat' : Nat → Option Gather,
      gat' = fun j => if cl j then some (π.gatherOf j vals) else gat j := ⟨_, rfl⟩
  have hgat'j : ∀ j, gat' j = if cl j then some (π.gatherOf j vals) else gat j := fun j => by
    rw [hgat']
  have hfin'of : ∀ j, fin j = true → fin' j = true := fun j hf => by rw [hfin', hf]; rfl
  have hfin'f : ∀ j, fin' j = false → fin j = false ∧ cl j = false := fun j hf => by
    rw [hfin', Bool.or_eq_false_iff] at hf; exact hf
  have hgone' : o₁.closeAll.gone = o.gone ++ [t] := by rw [hkg, hg₁]
  have hcomp : ∀ j n, nm j = some n → fin j = false → (∀ t' ∈ π.mem j,
      RSlot.upd sl t none t' = none ∨ ∃ w, RSlot.upd sl t none t' = some (.wait j w)) →
      o₁.complete n (π.mem j) = true := by
    intro j n hn hf hall
    unfold Rdv.complete
    rw [Bool.and_eq_true, ha₁, hg₁]
    refine ⟨?_, ?_⟩
    · obtain ⟨t', w, ht'⟩ := h.openWait j n hn hf
      have hm : (⟨t', π.key j, π.mem j, w⟩ : RArr) ∈ o.arrivals n := by
        simp only [Rdv.arrivals, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨_, ⟨hpend_of j n t' w hn hf ht', rfl⟩, rfl⟩
      cases e : o.arrivals n with
      | nil => rw [e] at hm; cases hm
      | cons _ _ => rfl
    · rw [List.all_eq_true]
      intro t' ht'
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.mem_append, List.mem_singleton]
      rcases hall t' ht' with hnone | ⟨w, hw⟩
      · by_cases e : t' = t
        · exact .inl (.inr e)
        · rw [RSlot.upd_ne _ _ e] at hnone
          exact .inl (.inl (h.noSlot t' (π.mem_slots j (h.nmMeet j n hn) t' ht') hnone))
      · have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw
        refine .inr ⟨⟨t', π.key j, π.mem j, w⟩, ?_, rfl⟩
        simp only [Rdv.arrivals, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨_, ⟨hpend_of j n t' w hn hf hw, rfl⟩, rfl⟩
  refine ⟨o₁.closeAll, fin', gat', hquit, Rdv.quit_id hquit, ?_, ?_, fun j hf => ?_⟩
  · exact
    { strict := by rw [hks, ho₁, h.strict]
      exitOrd := by rw [hke, ho₁, h.exitOrd]
      numbering := Rdv.Ok.quit h.numbering hquit
      out := fun t' ht' => by
        have e : t' ≠ t := fun e => ht' (e ▸ hts)
        rw [RSlot.upd_ne _ _ e]; exact h.out t' ht'
      gone := fun t' ht' => by
        rw [hgone'] at ht'
        by_cases e : t' = t
        · rw [e]; exact RSlot.upd_same ..
        · rw [RSlot.upd_ne _ _ e]
          simp only [List.mem_append, List.mem_singleton] at ht'
          exact h.gone t' (ht'.resolve_right e)
      noSlot := fun t' ht' hn => by
        rw [hgone', List.mem_append, List.mem_singleton]
        by_cases e : t' = t
        · exact .inr e
        · rw [RSlot.upd_ne _ _ e] at hn; exact .inl (h.noSlot t' ht' hn)
      over := fun t' hn j hj ht' => by
        by_cases e : t' = t
        · rw [e] at ht' ⊢
          cases hf : fin j
          · exact .inr (hqj j hj ht' hf)
          · exact .inl (hfin'of j hf)
        · rw [RSlot.upd_ne _ _ e] at hn
          exact (h.over t' hn j hj ht').imp (hfin'of j) id
      waitMem := fun t' j w hw => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw; exact h.waitMem t' j w hw
      waitLive := hwl
      waitAt := fun t' j w hw => by
        have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
        rw [RSlot.upd_ne _ _ e] at hw
        obtain ⟨n, hn, hp'⟩ := h.waitAt t' j w hw
        refine ⟨n, hn, fun hf => ?_⟩
        obtain ⟨hf1, hc1⟩ := hfin'f j hf
        exact (hfa _).2 ⟨by rw [hp₁]; exact hp' hf1, (hC j n hn hf1).2 hc1⟩
      pend := fun q hq => by
        obtain ⟨hq, hnc⟩ := (hfa q).1 hq
        rw [hp₁] at hq
        obtain ⟨j, hj, h1, h2, h3, h4⟩ := h.pend q hq
        have e : q.2.tid ≠ t := fun e => by rw [e, hs] at h3; cases h3
        refine ⟨j, hj, h1, ?_, by rw [RSlot.upd_ne _ _ e]; exact h3, h4⟩
        rw [hfin', h2, (hC j q.1 h1 h2).1 hnc]; rfl
      gatFin := fun j => by
        rw [hgat'j, hfin']
        cases hc : cl j
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]; exact h.gatFin j
        · simp
      finRes := fun j n g hn hg' => by
        rw [hgat'j] at hg'
        cases hc : cl j
        · rw [hc] at hg'
          simp only [Bool.false_eq_true, ↓reduceIte] at hg'
          have hf : fin j = true := by rw [← h.gatFin j, hg']; rfl
          rw [hfb n (hC0 j n hn hf), hr₁]; exact h.finRes j n g hn hg'
        · rw [hc] at hg'
          simp only [↓reduceIte, Option.some.injEq] at hg'
          subst hg'
          obtain ⟨n', hn', hf, hcomp'⟩ := hcl_of j hc
          rw [hn] at hn'; cases hn'
          have hj : j < π.meetings := h.nmMeet j n hn
          rw [hfc (n, π.mem j) (hopen_of j n hn hf) hcomp' (by rw [hr₁]; exact h.openRes j n hn hf)]
          refine congrArg some ?_
          rw [hvals]
          exact gather_live π hj (fun a ha => harr_j j n hn a (by rw [← ha₁]; exact ha))
            (fun t' v hw => hwl t' j v hw) fun t' ht' => by
              obtain ⟨a, ha, hat⟩ := hlive_arr j n hn hf hcomp' t' ht'
              exact ⟨a, by rw [ha₁]; exact ha, hat⟩
      gatOf := fun j g hg' => by
        rw [hgat'j] at hg'
        cases hc : cl j
        · rw [hc] at hg'
          simp only [Bool.false_eq_true, ↓reduceIte] at hg'
          obtain ⟨vals', e', hv'⟩ := h.gatOf j g hg'
          refine ⟨vals', e', fun t' w hw => ?_⟩
          have e : t' ≠ t := fun e => by rw [e, RSlot.upd_same] at hw; cases hw
          rw [RSlot.upd_ne _ _ e] at hw; exact hv' t' w hw
        · rw [hc] at hg'
          simp only [↓reduceIte, Option.some.injEq] at hg'
          exact ⟨vals, hg'.symm, fun t' w hw => by rw [hvals]; simp [hw, payload]⟩
      finNum := fun j hf => by
        rw [hfin', Bool.or_eq_true] at hf
        rcases hf with hf | hc
        · exact h.finNum j hf
        · obtain ⟨n, hn, -⟩ := hcl_of j hc; rw [hn]; rfl
      openRes := fun j n hn hf => by
        obtain ⟨hf1, hc1⟩ := hfin'f j hf
        rw [hfb n ((hC j n hn hf1).2 hc1), hr₁]; exact h.openRes j n hn hf1
      nmInj := h.nmInj
      nmLt := fun j n hn => by rw [hkn, ho₁]; exact h.nmLt j n hn
      nmMeet := h.nmMeet
      unopened := fun j hj hn t' ht' hsn => by
        have e : t' ≠ t := fun e => hsn (by rw [e, RSlot.upd_same])
        rw [RSlot.upd_ne _ _ e] at hsn ⊢; exact h.unopened j hj hn t' ht' hsn
      passed := fun t' j hj ht' hp => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same] at hp; exact hp.elim
        · rw [RSlot.upd_ne _ _ e] at hp; exact hfin'of j (h.passed t' j hj ht' hp)
      finAll := fun j hf t' ht' => by
        rw [hfin', Bool.or_eq_true] at hf
        rcases hf with hf | hc
        · by_cases e : t' = t
          · rw [e, RSlot.upd_same]; trivial
          · rw [RSlot.upd_ne _ _ e]; exact h.finAll j hf t' ht'
        · obtain ⟨n, hn, -, hcomp'⟩ := hcl_of j hc
          rcases hcase j n hn hcomp' t' ht' with hnone | ⟨a, ha, hat⟩
          · rw [hnone]; trivial
          · have hw := harr_j j n hn a ha
            rw [hat] at hw
            rw [hw]; exact Nat.le_refl _
      notAll := fun j n hn hf => by
        obtain ⟨hf1, hc1⟩ := hfin'f j hf
        refine Classical.byContradiction fun hno => ?_
        have hct := hcomp j n hn hf1 fun t' ht' => Classical.byContradiction fun hne =>
          hno ⟨t', ht', fun e => hne (.inl e), fun w e => hne (.inr ⟨w, e⟩)⟩
        rw [← hcl_eq j n hn hf1, hc1] at hct; cases hct
      openWait := fun j n hn hf => by
        obtain ⟨t', w, ht'⟩ := h.openWait j n hn (hfin'f j hf).1
        have e : t' ≠ t := fun e => by rw [e, hs] at ht'; cases ht'
        exact ⟨t', w, by rw [RSlot.upd_ne _ _ e]; exact ht'⟩
      absent := fun t' j₁ sg hj₁ hm hl e => by
        by_cases et : t' = t
        · rw [et, RSlot.upd_same] at e; cases e
        · rw [RSlot.upd_ne _ _ et] at e
          exact h.absent t' j₁ sg hj₁ hm hl e }
  · intro a ha
    have e : π.heldAll gat (RSlot.upd sl t none) = π.heldAll gat sl := by
      unfold RdvProtocol.heldAll
      exact sepAll_congr fun t' _ => by
        by_cases e : t' = t
        · rw [e, RSlot.upd_same, hs]; rfl
        · rw [RSlot.upd_ne _ _ e]
    rw [← e] at ha
    rw [hgat']
    refine heldAll_closeAll cl vals (fun j hc => ?_) a ha
    obtain ⟨n, hn, hf, hcomp'⟩ := hcl_of j hc
    refine ⟨h.nmMeet j n hn, ?_, hlive_wait j n hn hf hcomp', fun t' v hw => hwl t' j v hw⟩
    have := h.gatFin j
    rw [hf] at this
    cases e : gat j
    · rfl
    · rw [e] at this; cases this
  · have hc : cl j = false := by
      rw [hcl j]
      cases nm j with
      | none => rfl
      | some n => simp [hf]
    exact ⟨hfin'of j hf, by rw [hgat'j, hc]; rfl⟩

end FVM.Concurrency
