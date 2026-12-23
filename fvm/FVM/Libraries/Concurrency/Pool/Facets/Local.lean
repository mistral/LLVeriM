import FVM.Libraries.Concurrency.Pool.Local
import FVM.Libraries.Concurrency.Pool.Facets

/-!
# A move reads and changes only the facets it touches

`Pool.Local` with facets for threads (`Pool.Facets`): two configurations agree on a thread's own
facet when its entries are equal but for their language states' memory and their `joined` and `detached`
flags (`Thr.BEqv`), and its barrier and rendezvous objects are equal; on its claim when it exists in
both or in neither, with the same flags (`Thr.flags`) (`Cfg.AgreesF`). Agreeing on both facets of a
thread is agreeing on it (`Cfg.agrees_iff_agreesF`).

A move of thread `i` that emits `l` touches `i`'s own facet and the facets its events are about
(`TouchesF`, `aboutF`). It leaves the others as they were (`move_frameF`): a move of `i` that claims
no thread copies `i`'s flags, and a detach of `t` by another thread copies every other field of
`t`'s entry. From two configurations that agree on the facets it touches, a thread whose steps agree
there makes the same move, to configurations that agree there again (`move_local_ofF`; the answer to
a step, `Cfg.answer_localF`; a barrier move, `Cfg.barMove_localF`): a step reads its own entry but
the flags, a join reads both facets of the joined thread (and every thread's own facet when it
faults because another join of that thread is pending), a detach of `t` the claim of `t` only.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## Agreeing on a facet -/

/-- **Two entries of a thread equal but for memory and for the right to join or detach it**: the
fields of its own facet. -/
structure Thr.BEqv (p : Prog σ μ ε E C R M) (th th' : Thr σ μ E C R) : Prop where
  /-- the same id -/
  id : th.id = th'.id
  /-- language states equal but for their memory -/
  st : p.SEq th.st th'.st
  /-- the same status -/
  status : th.status = th'.status
  /-- the same history -/
  hist : th.hist = th'.hist
  /-- the same number of children -/
  kids : th.kids = th'.kids

/-- **The right to join or detach a thread, as its entry records it**: whether it was joined, and
whether it was detached. -/
def Thr.flags (th : Thr σ μ E C R) : Bool × Bool := (th.joined, th.detached)

theorem Thr.BEqv.refl (p : Prog σ μ ε E C R M) (th : Thr σ μ E C R) : Thr.BEqv p th th :=
  ⟨rfl, Prog.SEq.refl p _, rfl, rfl, rfl⟩

theorem Thr.BEqv.symm {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.BEqv p th th') :
    Thr.BEqv p th' th :=
  ⟨h.id.symm, h.st.symm, h.status.symm, h.hist.symm, h.kids.symm⟩

theorem Thr.BEqv.trans {p : Prog σ μ ε E C R M} {th₁ th₂ th₃ : Thr σ μ E C R}
    (h₁ : Thr.BEqv p th₁ th₂) (h₂ : Thr.BEqv p th₂ th₃) : Thr.BEqv p th₁ th₃ :=
  ⟨h₁.id.trans h₂.id, h₁.st.trans h₂.st, h₁.status.trans h₂.status, h₁.hist.trans h₂.hist,
    h₁.kids.trans h₂.kids⟩

theorem Thr.BEqv.next {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.BEqv p th th') :
    th.next = th'.next := by
  simp [Thr.next, h.id, h.kids]

theorem Thr.Eqv.bEqv {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th') :
    Thr.BEqv p th th' :=
  ⟨h.id, h.st, h.status, h.hist, h.kids⟩

theorem Thr.Eqv.flags {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.Eqv p th th') :
    th.flags = th'.flags := by
  simp [Thr.flags, h.joined, h.detached]

/-- **Equal but for memory on both parts is equal but for memory.** -/
theorem Thr.BEqv.eqv {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R} (h : Thr.BEqv p th th')
    (hf : th.flags = th'.flags) : Thr.Eqv p th th' := by
  simp only [Thr.flags, Prod.mk.injEq] at hf
  exact ⟨h.id, h.st, h.status, h.hist, hf.1, hf.2, h.kids⟩

/-- Changing the right to join or detach a thread keeps its own facet. -/
theorem Thr.BEqv.of_flags {p : Prog σ μ ε E C R M} (th : Thr σ μ E C R) (j d : Bool) :
    Thr.BEqv p { th with joined := j, detached := d } th :=
  ⟨rfl, Prog.SEq.refl p _, rfl, rfl, rfl⟩

/-- Two optional entries, both absent or equal but for memory and flags. -/
abbrev Thr.OBEqv (p : Prog σ μ ε E C R M) :
    Option (Thr σ μ E C R) → Option (Thr σ μ E C R) → Prop :=
  Option.Rel (Thr.BEqv p)

theorem Thr.OBEqv.refl (p : Prog σ μ ε E C R M) : ∀ o : Option (Thr σ μ E C R), Thr.OBEqv p o o
  | none => .none
  | some th => .some (Thr.BEqv.refl p th)

theorem Thr.OBEqv.symm {p : Prog σ μ ε E C R M} {o o' : Option (Thr σ μ E C R)}
    (h : Thr.OBEqv p o o') : Thr.OBEqv p o' o := by
  cases h with
  | none => exact .none
  | some h => exact .some h.symm

theorem Thr.OBEqv.trans {p : Prog σ μ ε E C R M} {o₁ o₂ o₃ : Option (Thr σ μ E C R)}
    (h₁ : Thr.OBEqv p o₁ o₂) (h₂ : Thr.OBEqv p o₂ o₃) : Thr.OBEqv p o₁ o₃ := by
  cases h₁ with
  | none => exact h₂
  | some h₁ => cases h₂ with
    | some h₂ => exact .some (h₁.trans h₂)

theorem Thr.OBEqv.or {p : Prog σ μ ε E C R M} {a a' b b' : Option (Thr σ μ E C R)}
    (ha : Thr.OBEqv p a a') (hb : Thr.OBEqv p b b') : Thr.OBEqv p (a.or b) (a'.or b') := by
  cases ha with
  | none => exact hb
  | some h => exact .some h

theorem Thr.OBEqv.some_left {p : Prog σ μ ε E C R M} {th : Thr σ μ E C R}
    {o : Option (Thr σ μ E C R)} (h : Thr.OBEqv p (some th) o) :
    ∃ th', o = some th' ∧ Thr.BEqv p th th' := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem Thr.OBEqv.none_left {p : Prog σ μ ε E C R M} {o : Option (Thr σ μ E C R)}
    (h : Thr.OBEqv p none o) : o = none := by
  cases h; rfl

theorem Thr.OEqv.oBEqv {p : Prog σ μ ε E C R M} {o o' : Option (Thr σ μ E C R)}
    (h : Thr.OEqv p o o') : Thr.OBEqv p o o' := by
  cases h with
  | none => exact .none
  | some h => exact .some h.bEqv

theorem Thr.OEqv.flags {p : Prog σ μ ε E C R M} {o o' : Option (Thr σ μ E C R)}
    (h : Thr.OEqv p o o') : o.map Thr.flags = o'.map Thr.flags := by
  cases h with
  | none => rfl
  | some h => simp [h.flags]

/-- **Two configurations agree on a facet** (`Pool.Facets`): on `own t`, `t`'s entries are equal but
for memory and flags (`Thr.BEqv`) and so are `t`'s barrier and rendezvous objects; on `claim t`,
`t` exists in both or in neither, with the same flags (`Thr.flags`). -/
def Cfg.AgreesF (p : Prog σ μ ε E C R M) (k k' : Cfg σ μ E C R) : Facet → Prop
  | .own t => Thr.OBEqv p (k.get t) (k'.get t) ∧ k.bar? t = k'.bar? t ∧ k.rdv? t = k'.rdv? t
  | .claim t => (k.get t).map Thr.flags = (k'.get t).map Thr.flags

theorem Cfg.AgreesF.refl (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) :
    ∀ s, Cfg.AgreesF p k k s
  | .own _ => ⟨Thr.OBEqv.refl p _, rfl, rfl⟩
  | .claim _ => rfl

theorem Cfg.AgreesF.symm {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} :
    ∀ {s}, Cfg.AgreesF p k k' s → Cfg.AgreesF p k' k s
  | .own _, h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | .claim _, h => Eq.symm h

theorem Cfg.AgreesF.trans {p : Prog σ μ ε E C R M} {k₁ k₂ k₃ : Cfg σ μ E C R} :
    ∀ {s}, Cfg.AgreesF p k₁ k₂ s → Cfg.AgreesF p k₂ k₃ s → Cfg.AgreesF p k₁ k₃ s
  | .own _, h₁, h₂ => ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  | .claim _, h₁, h₂ => Eq.trans h₁ h₂

/-- Agreeing on a thread is agreeing on both its facets. -/
theorem Cfg.Agrees.agreesF {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {t : Tid}
    (h : Cfg.Agrees p k k' t) : ∀ s, s.tid = t → Cfg.AgreesF p k k' s
  | .own _, rfl => ⟨h.1.oBEqv, h.2⟩
  | .claim _, rfl => h.1.flags

/-- **Agreeing on both facets of a thread is agreeing on it.** -/
theorem Cfg.agrees_of_agreesF {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {t : Tid}
    (ho : Cfg.AgreesF p k k' (.own t)) (hc : Cfg.AgreesF p k k' (.claim t)) :
    Cfg.Agrees p k k' t := by
  refine ⟨?_, ho.2⟩
  have hb : Thr.OBEqv p (k.get t) (k'.get t) := ho.1
  have hf : (k.get t).map Thr.flags = (k'.get t).map Thr.flags := hc
  revert hb hf
  generalize k.get t = a
  generalize k'.get t = a'
  intro hb hf
  cases hb with
  | none => exact .none
  | some h => exact .some (h.eqv (by simpa using hf))

/-- Configurations with the same entry, barrier and rendezvous at a facet's thread agree on it. -/
theorem Cfg.agreesF_of_eq {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {s : Facet}
    (hg : k.get s.tid = k'.get s.tid) (hb : k.bar? s.tid = k'.bar? s.tid)
    (hr : k.rdv? s.tid = k'.rdv? s.tid) : Cfg.AgreesF p k k' s := by
  cases s with
  | own t =>
    simp only [Facet.tid] at hg hb hr
    exact ⟨by rw [hg]; exact Thr.OBEqv.refl p _, hb, hr⟩
  | claim t =>
    simp only [Facet.tid] at hg
    show (k.get t).map Thr.flags = (k'.get t).map Thr.flags
    rw [hg]

/-- **Whether two joins of a thread are pending depends only on the threads' own facets**:
configurations that agree on every own facet agree on it (`Cfg.joinPending_congr`). -/
theorem Cfg.joinPending_agreesF {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R}
    (hag : ∀ t, Cfg.AgreesF p k k' (.own t)) (t : Tid) : k.joinPending t = k'.joinPending t := by
  refine Cfg.joinPending_congr (fun a => ?_) t
  have h : Thr.OBEqv p (k.get a) (k'.get a) := (hag a).1
  revert h
  generalize k.get a = o
  generalize k'.get a = o'
  intro h
  cases h with
  | none => rfl
  | some he => exact congrArg some he.status

/-! ## The facets a move touches -/

/-- **The facets a move touches**: the moving thread's own facet, and every facet an event of the
move is about (`aboutF`). -/
abbrev TouchesF (i : Tid) (l : List (Ev E M)) (s : Facet) : Prop := TouchesBy aboutF Facet.own i l s

/-- A move touches its thread's own facet. -/
theorem touchesF_self (i : Tid) (l : List (Ev E M)) : TouchesF i l (.own i) := .inl rfl

/-- A move touches the facets its events are about. -/
theorem touchesF_of_mem {i : Tid} {l : List (Ev E M)} {e : Ev E M} (he : e ∈ l) {s : Facet}
    (h : aboutF s e = true) : TouchesF i l s := .inr ⟨e, he, h⟩

/-- A move that emits a global event touches every facet. -/
theorem touchesF_global {i : Tid} {l : List (Ev E M)} {e : Ev E M} (he : e ∈ l)
    (hg : e.2.global = true) (s : Facet) : TouchesF i l s :=
  touchesF_of_mem he (aboutF_global hg)

/-- A move that touches a facet touches its thread. -/
theorem TouchesF.touches {i : Tid} {l : List (Ev E M)} {s : Facet} (h : TouchesF i l s) :
    Touches i l s.tid := by
  rcases h with rfl | ⟨e, he, hs⟩
  · exact touches_self i l
  · exact .inr ⟨e, he, about_of_aboutF hs⟩

/-- **A failed join or a join of `u` is about both facets of `u`**, a failed join of another
thread than the joining one. -/
theorem aboutF_join {i u : Tid} {pe : PoolEv E M}
    (h : pe = .join u ∨ ∃ why, why ≠ .self ∧ pe = .badJoin u why) (s : Facet) (hs : s.tid = u) :
    aboutF s (i, pe) = true := by
  rcases h with rfl | ⟨why, hw, rfl⟩ <;> cases s <;> simp only [Facet.tid] at hs <;> subst hs <;>
    simp_all [aboutF, about, PoolEv.names, PoolEv.detaches, PoolEv.claims]

/-- A move that emits a spawn of `n` is about both facets of `n`. -/
theorem aboutF_spawn {i n : Tid} {kd : DropKind} (s : Facet) (hs : s.tid = n) :
    aboutF s ((i, .spawn n kd) : Ev E M) = true := by
  cases s <;> simp only [Facet.tid] at hs <;> subst hs <;>
    simp [aboutF, about, PoolEv.names, PoolEv.detaches, PoolEv.claims]

/-! ## A move leaves the facets it does not touch as they were -/

/-- A step's end faults only on a join of the thread itself. -/
theorem Next.fault_self {i : Tid} {nx : Next σ μ C R} {f : Fault ε} (h : nx.fault i = some f) :
    f = .join i .self := by
  cases nx with
  | block w =>
    cases w with
    | join t g =>
      simp only [Next.fault] at h
      split at h
      · rename_i ht; subst ht; simp only [Option.some.injEq] at h; exact h.symm
      · cases h
    | _ => simp [Next.fault] at h
  | _ => simp [Next.fault] at h

/-- **The answer to a step's events**: the thread's own and memory events, then its spawn or its
failed join of itself, each about both facets of the threads it names but its own. -/
theorem Cfg.answer_aboutF {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l₀ : List E} {x : Except ε (Next σ μ C R) × σ}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : k.answer p i th l₀ x = .ret l (res, k₁))
    {e : Ev E M} (he : e ∈ l) {s : Facet} (hs : s.tid ≠ i) (ha : about s.tid e = true) :
    aboutF s e = true := by
  have own : ∀ e ∈ (tagEv i l₀ ++ tagMem p i k.mem (p.L.get x.2) : List (Ev E M)),
      about s.tid e = false := by
    intro e he
    simp only [tagEv, tagMem, tagAccs, List.mem_append, List.mem_map] at he
    rcases he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;>
      simp [about, PoolEv.names, Ne.symm hs]
  obtain ⟨r, s₁⟩ := x
  cases r with
  | error e' =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rw [own e (by simpa using he)] at ha; cases ha
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h
    · rename_i f hf
      obtain rfl := Next.fault_self hf
      simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      rcases List.mem_append.mp he with he | he
      · rw [own e he] at ha; cases ha
      · simp only [Fault.evs, List.mem_singleton] at he
        subst he
        simp [about, PoolEv.names, JoinFail.global, Ne.symm hs] at ha
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      rcases List.mem_append.mp he with he | he
      · rw [own e he] at ha; cases ha
      · cases nx <;> simp only [Next.evs, List.not_mem_nil, List.mem_singleton] at he
        subst he
        have : th.next = s.tid := by simpa [about, PoolEv.names, Ne.symm hs] using ha
        exact aboutF_spawn s this.symm

/-- **The answer to a step keeps the stepping thread's flags.** -/
theorem Cfg.answer_flags {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) {l₀ : List E}
    {x : Except ε (Next σ μ C R) × σ} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ x = .ret l (res, k₁)) :
    (k₁.get i).map Thr.flags = (k.get i).map Thr.flags := by
  obtain ⟨r, s₁⟩ := x
  have saved : ((k.save p i th l₀ s₁ th.status).get i).map Thr.flags = (k.get i).map Thr.flags := by
    rw [Cfg.get_save p k hth, hth]; simp [Thr.flags]
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact saved
  | ok nx =>
    simp only [Cfg.answer] at h
    split at h
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h; exact saved
    · simp only [T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      rw [Cfg.get_after p k hth, hth]; simp [Thr.flags]

/-- **The answer to a step leaves the facets it does not touch as they were.** -/
theorem Cfg.answer_frameF {p : Prog σ μ ε E C R M} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) {l₀ : List E}
    {x : Except ε (Next σ μ C R) × σ} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ x = .ret l (res, k₁)) (s : Facet) (hs : ¬ TouchesF i l s) :
    Cfg.AgreesF p k₁ k s := by
  by_cases hsi : s.tid = i
  · cases s with
    | own t => exact absurd (by simp only [Facet.tid] at hsi; subst hsi; exact touchesF_self t l) hs
    | claim t =>
      simp only [Facet.tid] at hsi; subst hsi
      exact Cfg.answer_flags hth h
  · have ht : ¬ Touches i l s.tid := by
      rintro (h' | ⟨e, he, ha⟩)
      · exact hsi h'
      · exact hs (touchesF_of_mem he (Cfg.answer_aboutF h he hsi ha))
    exact Cfg.agreesF_of_eq (Cfg.answer_frame hth h _ ht) (by simp [Cfg.bar?, Cfg.answer_bars h])
      (by simp [Cfg.rdv?, Cfg.answer_rdvs h])

/-- **A move leaves the facets it does not touch as they were**: the threads it does not touch as
they were (`move_frame`), the moving thread's flags unless it claims itself, a detached thread's
own facet, and the threads a barrier move names. -/
theorem move_frameF {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} (h : move p po k i = some (.ret l (res, k₁)))
    (s : Facet) (hs : ¬ TouchesF i l s) : Cfg.AgreesF p k₁ k s := by
  refine Classical.byCases (p := Touches i l s.tid) (fun ht => ?_)
    (fun ht =>
      Cfg.agreesF_of_eq (move_frame h _ ht) (move_frame_bar h _ ht) (move_frame_rdv h _ ht))
  have hsi : s ≠ .own i := fun e => hs (e ▸ touchesF_self i l)
  -- a single event of `i`: the facets touched are those it is about
  have single : ∀ pe : PoolEv E M, l = [(i, pe)] → (s.tid = i ∨ about s.tid (i, pe) = true) ∧
      aboutF s (i, pe) = false := by
    intro pe hl
    subst hl
    refine ⟨?_, ?_⟩
    · rcases ht with h' | ⟨e, he, ha⟩
      · exact .inl h'
      · rw [List.mem_singleton] at he; subst he; exact .inr ha
    · cases ha : aboutF s (i, pe)
      · rfl
      · exact absurd (touchesF_of_mem (List.mem_singleton_self _) ha) hs
  unfold move at h
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    have hid : th.id = i := Cfg.get_id hth
    -- the moving thread's entry with a new status, or kids, keeps its flags
    have keep : ∀ (k₂ : Cfg σ μ E C R) (th' : Thr σ μ E C R), th'.id = i →
        th'.flags = th.flags → k₂.get = k.get → s = .claim i →
        Cfg.AgreesF p (k₂.upd i th') k s := by
      intro k₂ th' hid' hf hk hsc
      subst hsc
      show ((k₂.upd i th').get i).map Thr.flags = (k.get i).map Thr.flags
      rw [Cfg.get_upd _ hid', hk, hth]; simp [hf]
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s' => rw [hr] at h; cases h
      | ret l₀ x => rw [hr] at h; exact Cfg.answer_frameF hth h s hs
    | blocked w =>
      rw [hst] at h
      cases w with
      | join u g =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
        | some v =>
          simp only [hku] at h
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                have hiu : i ≠ u := by
                  rintro rfl; rw [hth] at hku; cases hku; rw [hst] at hvs; cases hvs
                obtain ⟨ht', hn⟩ := single _ rfl
                have hsu : s.tid ≠ u := fun e => by
                  rw [aboutF_join (.inl rfl) s e] at hn; cases hn
                have hsi' : s.tid = i := by
                  rcases ht' with h' | h'
                  · exact h'
                  · simp [about, PoolEv.names] at h'
                    rcases h' with h' | h'
                    · exact h'.symm
                    · exact absurd h'.symm hsu
                cases s with
                | own t => simp only [Facet.tid] at hsi'; subst hsi'; exact absurd rfl hsi
                | claim t =>
                  simp only [Facet.tid] at hsi'; subst hsi'
                  show ((k.wake t u th v (g r)).get t).map Thr.flags = (k.get t).map Thr.flags
                  rw [Cfg.get_wake k _ hth hku hiu, hth]; simp [Thr.flags]
          | run _ | blocked _ =>
            simp only [hvs] at h
            split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
            · split at h
              · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
              · cases h
      | detach u c =>
        simp only [Cfg.resume] at h
        cases hku : k.get u with
        | none =>
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
        | some v =>
          simp only [hku] at h
          split at h
          · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
          · split at h
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl⟩ := h; exact Cfg.AgreesF.refl p _ s
            · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, rfl⟩ := h
              obtain ⟨ht', hn⟩ := single _ rfl
              have hsiu : s.tid = i ∨ s.tid = u := by
                rcases ht' with h' | h'
                · exact .inl h'
                · simp [about, PoolEv.names] at h'
                  rcases h' with h' | h'
                  · exact .inl h'.symm
                  · exact .inr h'.symm
              cases s with
              | own t =>
                simp only [Facet.tid] at hsiu
                rcases hsiu with rfl | rfl
                · exact absurd rfl hsi
                · -- a detach of `t` by another thread keeps `t`'s own facet
                  have hti : t ≠ i := fun e => hsi (by rw [e])
                  refine ⟨?_, by simp [Cfg.bar?, Cfg.detachT_bars], by simp [Cfg.rdv?]⟩
                  rw [Cfg.get_detachT k _ hth hku, ite_eq_right hti, ite_eq_left rfl, hku]
                  exact .some (Thr.BEqv.of_flags (p := p) v v.joined true)
              | claim t =>
                simp only [Facet.tid] at hsiu
                have htu : t ≠ u := by
                  rintro rfl; simp [aboutF, PoolEv.claims] at hn
                rcases hsiu with rfl | h'
                · show ((k.detachT t u th v c).get t).map Thr.flags = (k.get t).map Thr.flags
                  rw [Cfg.get_detachT k _ hth hku, hth]
                  simp [Thr.flags, Ne.symm htu]
                · exact absurd h' htu
      | cond q c =>
        simp only [Cfg.resume] at h
        split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          have hsi' : s.tid = i := by
            rcases ht with h' | ⟨_, h', _⟩
            · exact h'
            · cases h'
          cases s with
          | own t => simp only [Facet.tid] at hsi'; subst hsi'; exact absurd rfl hsi
          | claim t =>
            simp only [Facet.tid] at hsi'; subst hsi'
            exact keep k _ (by simp [hid]) (by simp [Thr.flags]) rfl rfl
        · cases h
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k₁)) := h
        cases res with
        | error f =>
          obtain ⟨b, why, -, -, rfl⟩ := Cfg.barMove_err h'; exact Cfg.AgreesF.refl p _ s
        | ok u =>
          cases u
          obtain ⟨pe, st, rfl, hpe, -, h2⟩ := Cfg.barMove_ok h'
          obtain ⟨ht', hn⟩ := single _ rfl
          have hnd : ∀ t, pe.detaches t = false := fun t => by
            cases pe <;> simp_all [PoolEv.isBarOrRdv, PoolEv.detaches]
          by_cases hsi' : s.tid = i
          · cases s with
            | own t => simp only [Facet.tid] at hsi'; subst hsi'; exact absurd rfl hsi
            | claim t =>
              simp only [Facet.tid] at hsi'; subst hsi'
              show ((k₁.get t).map Thr.flags) = (k.get t).map Thr.flags
              rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
                (rw [Cfg.get_of_thr h2, Cfg.get_upd _ (by simp [hid]), hth]; simp [Thr.flags])
          · -- another thread or barrier: its entry is as it was, and its own facet is touched
            have hg : k₁.get s.tid = k.get s.tid := by
              rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
                rw [Cfg.get_of_thr h2, Cfg.get_upd_ne _ (by simp [hid]) hsi']
            cases s with
            | own t =>
              exfalso
              have ha : about t (i, pe) = true := by
                rcases ht' with h' | h'
                · exact absurd h' hsi'
                · exact h'
              simp [aboutF, ha, hnd] at hn
            | claim t =>
              show (k₁.get t).map Thr.flags = (k.get t).map Thr.flags
              simp only [Facet.tid] at hg
              rw [hg]

/-! ## A move depends only on the facets it touches -/

theorem Thr.BEqv.with_status {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R}
    (h : Thr.BEqv p th th') (st : Status μ C R) :
    Thr.BEqv p { th with status := st } { th' with status := st } :=
  ⟨h.id, h.st, rfl, h.hist, h.kids⟩

theorem Thr.OBEqv.some_some {p : Prog σ μ ε E C R M} {th th' : Thr σ μ E C R}
    (h : Thr.OBEqv p (some th) (some th')) : Thr.BEqv p th th' := by
  cases h with
  | some h => exact h

/-- The flags of two configurations' entries of `t`, when they agree on its claim. -/
theorem Cfg.AgreesF.flags {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {t : Tid}
    {th th' : Thr σ μ E C R} (h : Cfg.AgreesF p k k' (.claim t)) (hth : k.get t = some th)
    (hth' : k'.get t = some th') : th.flags = th'.flags := by
  have h1 : (k.get t).map Thr.flags = (k'.get t).map Thr.flags := h
  rw [hth, hth'] at h1
  simpa using h1

/-- **Updating thread `i`'s entry in two configurations** keeps their agreement on every facet,
when the new entries agree on `i`'s own facet, and on its claim when the old ones did. -/
theorem Cfg.AgreesF.upd {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} {i : Tid}
    {th th' u u' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (hu : u.id = i) (hu' : u'.id = i) (hb : Thr.BEqv p u u')
    (hf : th.flags = th'.flags → u.flags = u'.flags) {s : Facet} (hs : Cfg.AgreesF p k k' s) :
    Cfg.AgreesF p (k.upd i u) (k'.upd i u') s := by
  cases s with
  | own t =>
    refine ⟨?_, hs.2⟩
    rw [Cfg.get_upd _ hu, Cfg.get_upd _ hu']
    split
    · rename_i hti; subst hti; rw [hth, hth']; exact .some hb
    · exact hs.1
  | claim t =>
    change Option.map Thr.flags ((k.upd i u).get t) = Option.map Thr.flags ((k'.upd i u').get t)
    rw [Cfg.get_upd _ hu, Cfg.get_upd _ hu']
    split
    · rename_i hti; subst hti
      rw [hth, hth']
      simpa using hf (hs.flags hth hth')
    · exact hs

/-- Replacing a barrier object in two configurations keeps their agreement on every facet. -/
theorem Cfg.AgreesF.setBar {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} (o : Bar) {s : Facet}
    (hs : Cfg.AgreesF p k k' s) : Cfg.AgreesF p (k.setBar o) (k'.setBar o) s := by
  cases s with
  | own t => exact ⟨hs.1, by rw [Cfg.bar?_setBar, Cfg.bar?_setBar, hs.2.1], hs.2.2⟩
  | claim t => exact hs

/-- Replacing a rendezvous object in two configurations keeps their agreement on every facet. -/
theorem Cfg.AgreesF.setRdv {p : Prog σ μ ε E C R M} {k k' : Cfg σ μ E C R} (o : Rdv) {s : Facet}
    (hs : Cfg.AgreesF p k k' s) : Cfg.AgreesF p (k.setRdv o) (k'.setRdv o) s := by
  cases s with
  | own t => exact ⟨hs.1, hs.2.1, by rw [Cfg.rdv?_setRdv, Cfg.rdv?_setRdv, hs.2.2]⟩
  | claim t => exact hs

/-- **The answer to a step depends only on the facets it touches**: from a configuration whose
entries there are equal but for memory and the flags it does not claim, a step that ends alike,
in a state equal but for memory, with the same memory events, is answered with the same events and
fault, in a configuration that agrees there. -/
theorem Cfg.answer_localF {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (he : Thr.BEqv p th th') {l₀ : List E} {r r' : Except ε (Next σ μ C R)} {s₁ s₁' : σ}
    (hr : p.REqv r r') (hs : p.SEq s₁ s₁')
    (hx : p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁'))
    {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.answer p i th l₀ (r, s₁) = .ret l (res, k₁))
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x) :
    ∃ k₁', k'.answer p i th' l₀ (r', s₁') = .ret l (res, k₁') ∧
      ∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x := by
  have htm : (tagMem p i k'.mem (p.L.get s₁') : List (Ev E M)) =
      tagMem p i k.mem (p.L.get s₁) := by
    simp [tagMem, hx]
  -- the configuration a fault keeps: the thread's entry saved
  have saved : ∀ x, TouchesF i l x →
      Cfg.AgreesF p (k.save p i th l₀ s₁ th.status) (k'.save p i th' l₀ s₁' th'.status) x := by
    intro x hx'
    cases x with
    | own t =>
      refine ⟨?_, (hag _ hx').2⟩
      rw [Cfg.get_save p k hth, Cfg.get_save p k' hth']
      split
      · exact .some ⟨he.id, hs, he.status, by rw [he.hist], he.kids⟩
      · exact (hag _ hx').1
    | claim t =>
      change Option.map Thr.flags (Cfg.get _ t) = Option.map Thr.flags (Cfg.get _ t)
      rw [Cfg.get_save p k hth, Cfg.get_save p k' hth']
      split
      · rename_i hti; subst hti
        simpa [Thr.flags] using (hag _ hx').flags hth hth'
      · exact hag _ hx'
  cases hr with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, ⟨by rw [htm], rfl, rfl⟩, saved⟩
  | @ok nx nx' hn =>
    simp only [Cfg.answer, hn.fault i] at h ⊢
    split at h
    · simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, ⟨by rw [htm], rfl, rfl⟩, saved⟩
    · simp only [T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨_, ⟨by rw [htm, hn.evs, he.next], rfl, rfl⟩, fun x hx' => ?_⟩
      cases x with
      | own t =>
        refine ⟨?_, (hag _ hx').2⟩
        rw [Cfg.get_after p k hth, Cfg.get_after p k' hth']
        split
        · exact .some ⟨he.id, hs, by rw [hn.status, he.next], by rw [he.hist],
            by rw [hn.kids, he.kids]⟩
        · rw [← he.next]; exact (hag _ hx').1.or (hn.child _ t).oBEqv
      | claim t =>
        change Option.map Thr.flags (Cfg.get _ t) = Option.map Thr.flags (Cfg.get _ t)
        rw [Cfg.get_after p k hth, Cfg.get_after p k' hth']
        split
        · rename_i hti; subst hti
          simpa [Thr.flags] using (hag _ hx').flags hth hth'
        · have h1 : (k.get t).map Thr.flags = (k'.get t).map Thr.flags := hag _ hx'
          rw [← he.next, Option.map_or, Option.map_or, (hn.child _ t).flags, h1]

/-- A barrier event naming `b` is about `b`'s own facet. -/
theorem aboutF_own_named {i b : Tid} {pe : PoolEv E M} (hn : pe.named? = some b)
    (hd : pe.detaches b = false) : aboutF (.own b) (i, pe) = true := by
  simp only [aboutF, hd, Bool.false_and, Bool.not_false, Bool.and_true]
  exact about_of_mem (by simp [threadsOf, hn])

/-- **A barrier or rendezvous move depends only on the facets it touches**: the moving thread's
own, the object's own, and every one for the fault of a stuck pool. -/
theorem Cfg.barMove_localF {p : Prog σ μ ε E C R M} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {th th' : Thr σ μ E C R} (hth : k.get i = some th) (hth' : k'.get i = some th')
    (he : Thr.BEqv p th th') {q : BarReq C} {l : List (Ev E M)} {res : Except (Fault ε) Unit}
    (h : k.barMove i th q = some (.ret l (res, k₁)))
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x) :
    ∃ k₁', k'.barMove i th' q = some (.ret l (res, k₁')) ∧
      ∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x := by
  have hid := Cfg.get_id hth
  have hid' := Cfg.get_id hth'
  -- the moving thread's entry with a new status, the others as they were
  have updSt : ∀ (k₂ k₂' : Cfg σ μ E C R) (st : Status μ C R), k₂.get i = some th →
      k₂'.get i = some th' → ∀ x, Cfg.AgreesF p k₂ k₂' x →
      Cfg.AgreesF p (k₂.upd i { th with status := st }) (k₂'.upd i { th' with status := st }) x :=
    fun k₂ k₂' st h₂ h₂' x hx => Cfg.AgreesF.upd h₂ h₂' (by simp [hid]) (by simp [hid'])
      (he.with_status st) (fun h => by simpa [Thr.flags] using h) hx
  have hb : ∀ (b : Tid) (pe : PoolEv E M), l = [(i, pe)] → pe.named? = some b →
      pe.detaches b = false → k'.bar? b = k.bar? b := fun b pe hl hn hd =>
    ((hag (.own b) (hl ▸ touchesF_of_mem (List.mem_singleton_self _)
      (aboutF_own_named hn hd))).2.1).symm
  have hr : ∀ (r : Tid) (pe : PoolEv E M), l = [(i, pe)] → pe.named? = some r →
      pe.detaches r = false → k'.rdv? r = k.rdv? r := fun r pe hl hn hd =>
    ((hag (.own r) (hl ▸ touchesF_of_mem (List.mem_singleton_self _)
      (aboutF_own_named hn hd))).2.2).symm
  cases q with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, ⟨by rw [he.next], rfl, rfl⟩, fun x hx => ?_⟩
    have hu := Cfg.AgreesF.upd hth hth'
      (u := { th with kids := th.kids + 1, status := .run (f th.next) })
      (u' := { th' with kids := th'.kids + 1, status := .run (f th'.next) })
      (by simp [hid]) (by simp [hid'])
      ⟨he.id, he.st, by rw [he.next], he.hist, by rw [he.kids]⟩
      (fun h => by simpa [Thr.flags] using h) (hag x hx)
    cases x with
    | own t =>
      exact ⟨hu.1, by rw [Cfg.bar?_create, Cfg.bar?_create, (hag _ hx).2.1, he.next],
        (hag _ hx).2.2⟩
    | claim t => exact hu
  | arrive b key c opt =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      cases ha : o.arrive i (opt.arr key) with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [ha]
        exact ⟨k', rfl, hag⟩
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [ha]
        exact ⟨_, rfl, fun x hx => updSt (k.setBar o') (k'.setBar o') _ hth hth' x
          ((hag x hx).setBar o')⟩
  | phase b n c =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none => simp [hkb] at h
    | some o =>
      simp only [hkb] at h
      by_cases hn : n < o.phase
      · simp only [hn, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [hn, ↓reduceIte]
        exact ⟨_, rfl, fun x hx => updSt k k' _ hth hth' x (hag x hx)⟩
      · simp only [hn, ↓reduceIte] at h
        split at h
        · rename_i hs
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hall : ∀ x, TouchesF i [(i, (PoolEv.badBar b .stuck : PoolEv E M))] x :=
            touchesF_global (List.mem_singleton_self _) rfl
          have hagr : ∀ t, Cfg.Agrees p k k' t := fun t =>
            Cfg.agrees_of_agreesF (hag _ (hall _)) (hag _ (hall _))
          have hb' : k'.bar? b = some o := (hagr b).2.1.symm.trans hkb
          rw [hb']
          simp only [hn, ↓reduceIte, ← Cfg.stuck_congr hagr, hs]
          exact ⟨k', rfl, hag⟩
        · cases h
  | drop b kd c =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      cases ha : o.drop i with
      | error why =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [ha]
        exact ⟨k', rfl, hag⟩
      | ok o' =>
        simp only [ha, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [ha]
        exact ⟨_, rfl, fun x hx => updSt (k.setBar o') (k'.setBar o') _ hth hth' x
          ((hag x hx).setBar o')⟩
  | test b sel f =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      split at h
      · rename_i hfr
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [hfr, ↓reduceIte]
        exact ⟨k', rfl, hag⟩
      rename_i hfr
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, fun x hx => updSt (k.setBar (o.observe sel)) (k'.setBar (o.observe sel)) _ hth
        hth' x ((hag x hx).setBar (o.observe sel))⟩
  | free b c =>
    simp only [Cfg.barMove] at h ⊢
    cases hkb : k.bar? b with
    | none =>
      simp only [hkb, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      exact ⟨k', rfl, hag⟩
    | some o =>
      simp only [hkb] at h
      split at h
      · rename_i hfr
        simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hb b _ rfl rfl rfl, hkb]
        simp only [hfr, ↓reduceIte]
        exact ⟨k', rfl, hag⟩
      rename_i hfr
      simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hb b _ rfl rfl rfl, hkb]
      simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, fun x hx => updSt (k.setBar { o with freed := true })
        (k'.setBar { o with freed := true }) _ hth hth' x ((hag x hx).setBar { o with freed := true })⟩
  | rdv q =>
    cases q with
    | new s f eo =>
      simp only [Cfg.barMove, Cfg.rdvMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨_, ⟨by rw [he.next], rfl, rfl⟩, fun x hx => ?_⟩
      have hu := Cfg.AgreesF.upd hth hth'
        (u := { th with kids := th.kids + 1, status := .run (f th.next) })
        (u' := { th' with kids := th'.kids + 1, status := .run (f th'.next) })
        (by simp [hid]) (by simp [hid'])
        ⟨he.id, he.st, by rw [he.next], he.hist, by rw [he.kids]⟩
        (fun h => by simpa [Thr.flags] using h) (hag x hx)
      cases x with
      | own t =>
        exact ⟨hu.1, (hag _ hx).2.1,
          by rw [Cfg.rdv?_createRdv, Cfg.rdv?_createRdv, (hag _ hx).2.2, he.next]⟩
      | claim t => exact hu
    | meet r key ms v kd f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none =>
        simp only [hkr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hr r _ rfl rfl rfl, hkr]
        exact ⟨k', rfl, hag⟩
      | some o =>
        simp only [hkr] at h
        cases hm : o.meet i key ms v with
        | error why =>
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl rfl, hkr]
          simp only [hm]
          exact ⟨k', rfl, hag⟩
        | ok x =>
          obtain ⟨o', n⟩ := x
          simp only [hm, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl rfl, hkr]
          simp only [hm]
          exact ⟨_, rfl, fun x hx => updSt (k.setRdv o') (k'.setRdv o') _ hth hth' x
            ((hag x hx).setRdv o')⟩
    | gathered r n _ f =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none => simp [hkr] at h
      | some o =>
        simp only [hkr] at h
        cases hg : o.result n with
        | some g =>
          simp only [hg, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl rfl, hkr]
          simp only [hg]
          exact ⟨_, rfl, fun x hx => updSt k k' _ hth hth' x (hag x hx)⟩
        | none =>
          simp only [hg] at h
          split at h
          · rename_i hs
            simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hall : ∀ x, TouchesF i [(i, (PoolEv.badBar r .stuck : PoolEv E M))] x :=
              touchesF_global (List.mem_singleton_self _) rfl
            have hagr : ∀ t, Cfg.Agrees p k k' t := fun t =>
              Cfg.agrees_of_agreesF (hag _ (hall _)) (hag _ (hall _))
            have hr' : k'.rdv? r = some o := (hagr r).2.2.symm.trans hkr
            rw [hr']
            simp only [hg, ← Cfg.stuck_congr hagr, hs, ↓reduceIte]
            exact ⟨k', rfl, hag⟩
          · cases h
    | quit r kd c =>
      simp only [Cfg.barMove, Cfg.rdvMove] at h ⊢
      cases hkr : k.rdv? r with
      | none =>
        simp only [hkr, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hr r _ rfl rfl rfl, hkr]
        exact ⟨k', rfl, hag⟩
      | some o =>
        simp only [hkr] at h
        cases hq : o.quit i with
        | error why =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl rfl, hkr]
          simp only [hq]
          exact ⟨k', rfl, hag⟩
        | ok o' =>
          simp only [hq, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [hr r _ rfl rfl rfl, hkr]
          simp only [hq]
          exact ⟨_, rfl, fun x hx => updSt (k.setRdv o') (k'.setRdv o') _ hth hth' x
            ((hag x hx).setRdv o')⟩

/-- A wake-up from a join emits one event, a join or a failed join of the joined thread for
another reason than a join of itself. -/
theorem Cfg.resume_join_evsF {k : Cfg σ μ E C R} {i u : Tid} {th : Thr σ μ E C R} {g : R → C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} {k₁ : Cfg σ μ E C R}
    (h : k.resume i th (.join u g) = some (.ret l (res, k₁))) :
    ∃ pe : PoolEv E M, l = [(i, pe)] ∧
      (pe = .join u ∨ ∃ why, why ≠ .self ∧ pe = .badJoin u why) := by
  simp only [Cfg.resume] at h
  cases hku : k.get u with
  | none =>
    simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm, .inr ⟨_, by decide, rfl⟩⟩
  | some v =>
    simp only [hku] at h
    cases hvs : v.status with
    | done r =>
      simp only [hvs] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm, .inr ⟨_, by decide, rfl⟩⟩
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.1.symm, .inr ⟨_, by decide, rfl⟩⟩
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.1.symm, .inl rfl⟩
    | run _ | blocked _ =>
      simp only [hvs] at h
      split at h
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm, .inr ⟨_, by decide, rfl⟩⟩
      · split at h
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          exact ⟨_, h.1.symm, .inr ⟨_, by decide, rfl⟩⟩
        · cases h

/-- A detach emits one event, which claims the detached thread: the detach, or the failed
detach. -/
theorem Cfg.resume_detach_evsF {k : Cfg σ μ E C R} {i u : Tid} {th : Thr σ μ E C R} {c : C}
    {l : List (Ev E M)} {res : Except (Fault ε) Unit} {k₁ : Cfg σ μ E C R}
    (h : k.resume i th (.detach u c) = some (.ret l (res, k₁))) :
    ∃ pe : PoolEv E M, l = [(i, pe)] ∧ pe.claims u = true := by
  simp only [Cfg.resume] at h
  cases hku : k.get u with
  | none =>
    simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm, by simp [PoolEv.claims]⟩
  | some v =>
    simp only [hku] at h
    split at h
    · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm, by simp [PoolEv.claims]⟩
    · split at h <;>
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm, by simp [PoolEv.claims]⟩

/-- **A move depends only on the facets it touches, given how its step depends on the memory**
(`move_local_of` with facets): from a configuration that agrees with its start on the facets the
move touches, the thread makes the same move, with the same events and fault, to a configuration
that agrees with its end there, whose memory is the one it had or is related by `P`. A step reads
its thread's own facet; a join reads both facets of the joined thread, and every thread's own
facet when it faults because another join of that thread is pending; a detach of `t` reads `t`'s
claim only. -/
theorem move_local_ofF {p : Prog σ μ ε E C R M} {po po' : POrc} {k k' k₁ : Cfg σ μ E C R}
    {i : Tid} {l : List (Ev E M)} {res : Except (Fault ε) Unit} (P : μ → μ → Prop)
    (hstep : ∀ th th' c l₀ r s₁, k.get i = some th → k'.get i = some th' → Thr.BEqv p th th' →
      th.status = .run c → (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) →
      k.answer p i th l₀ (r, s₁) = .ret l (res, k₁) →
      ∃ r' s₁', (p.step i c).run (po'.thr i) (k'.stateOf p th') = .ret l₀ (r', s₁') ∧
        p.REqv r r' ∧ p.SEq s₁ s₁' ∧ p.ext k.mem (p.L.get s₁) = p.ext k'.mem (p.L.get s₁') ∧
        P (p.L.get s₁) (p.L.get s₁'))
    (h : move p po k i = some (.ret l (res, k₁)))
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', move p po' k' i = some (.ret l (res, k₁')) ∧
      (∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x) ∧
      ((k₁.mem = k.mem ∧ k₁'.mem = k'.mem) ∨ P k₁.mem k₁'.mem) := by
  have hi : Thr.OBEqv p (k.get i) (k'.get i) := (hag _ (touchesF_self i l)).1
  unfold move at h ⊢
  cases hth : k.get i with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    have hid := Cfg.get_id hth
    have hid' := Cfg.get_id hth'
    rw [hth']
    dsimp only at h ⊢
    rw [← he.status]
    cases hst : th.status with
    | done r => rw [hst] at h; cases h
    | run c =>
      rw [hst] at h
      simp only [Option.some.injEq] at h ⊢
      cases hr : (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rw [hr] at h; cases h
      | ret l₀ x =>
        rw [hr] at h
        obtain ⟨r, s₁⟩ := x
        obtain ⟨r', s₁', hr', hrr, hss, hxx, hP⟩ := hstep th th' c l₀ r s₁ hth hth' he hst hr h
        rw [hr']
        obtain ⟨k₁', ha', hag'⟩ := Cfg.answer_localF hth hth' he hrr hss hxx h hag
        exact ⟨k₁', ha', hag', .inr (by rw [Cfg.answer_mem h, Cfg.answer_mem ha']; exact hP)⟩
    | blocked w =>
      rw [hst] at h
      cases w with
      | join u g =>
        dsimp only at h ⊢
        obtain ⟨pe, hl, hpe⟩ := Cfg.resume_join_evsF h
        have hown : Cfg.AgreesF p k k' (.own u) :=
          hag _ (hl ▸ touchesF_of_mem (List.mem_singleton_self _) (aboutF_join hpe _ rfl))
        have hcl : Cfg.AgreesF p k k' (.claim u) :=
          hag _ (hl ▸ touchesF_of_mem (List.mem_singleton_self _) (aboutF_join hpe _ rfl))
        have hku' : Thr.OBEqv p (k.get u) (k'.get u) := hown.1
        simp only [Cfg.resume] at h ⊢
        cases hku : k.get u with
        | none =>
          rw [hku] at hku'
          rw [hku'.none_left]
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨k', rfl, hag, .inl ⟨rfl, rfl⟩⟩
        | some v =>
          rw [hku] at hku'
          obtain ⟨v', hkv', hv⟩ := hku'.some_left
          have hvf := hcl.flags hku hkv'
          have hvj : v.joined = v'.joined := congrArg Prod.fst hvf
          have hvd : v.detached = v'.detached := congrArg Prod.snd hvf
          simp only [hku] at h
          rw [hkv']
          dsimp only
          rw [← hv.status]
          cases hvs : v.status with
          | done r =>
            simp only [hvs] at h ⊢
            rw [← hvj, ← hvd]
            split at h
            · rename_i hj
              simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            · rename_i hj
              split at h
              · rename_i hd
                simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  T.ret.injEq, Prod.mk.injEq] at h ⊢
                obtain ⟨rfl, rfl, rfl⟩ := h
                exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
              rename_i hd
              simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
                Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hiu : i ≠ u := by
                rintro rfl; rw [hth] at hku; cases hku; rw [hst] at hvs; cases hvs
              refine ⟨_, ⟨rfl, rfl, rfl⟩, fun x hx => ?_, .inl ⟨rfl, rfl⟩⟩
              have hin := Cfg.AgreesF.upd hku hkv' (u := { v with joined := true })
                (u' := { v' with joined := true }) (by simp [Cfg.get_id hku])
                (by simp [Cfg.get_id hkv']) ⟨hv.id, hv.st, hv.status, hv.hist, hv.kids⟩
                (fun _ => by simp [Thr.flags, hvd]) (hag x hx)
              exact Cfg.AgreesF.upd
                (by rw [Cfg.get_upd_ne _ (by simp [Cfg.get_id hku]) hiu]; exact hth)
                (by rw [Cfg.get_upd_ne _ (by simp [Cfg.get_id hkv']) hiu]; exact hth')
                (by simp [hid]) (by simp [hid']) (he.with_status _)
                (fun h => by simpa [Thr.flags] using h) hin
          | run _ | blocked _ =>
            simp only [hvs] at h ⊢
            rw [← hvd]
            split at h
            · rename_i hd
              simp only [hd, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            · rename_i hd
              split at h
              · -- the pending fault's event is global: it touches every facet, so `k` and `k'`
                -- agree on every wait the fault reads
                rename_i hp
                simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hall : ∀ t, Cfg.AgreesF p k k' (.own t) := fun t =>
                  hag _ (touchesF_global (List.mem_singleton_self _) rfl _)
                rw [← Cfg.joinPending_agreesF hall u]
                refine ⟨k', ?_, hag, .inl ⟨rfl, rfl⟩⟩
                simp only [hd, hp, Bool.false_eq_true, ↓reduceIte]
              · cases h
      | detach u c =>
        dsimp only at h ⊢
        obtain ⟨pe, hl, hpe⟩ := Cfg.resume_detach_evsF h
        have hcl : Cfg.AgreesF p k k' (.claim u) :=
          hag _ (hl ▸ touchesF_of_mem (List.mem_singleton_self _) (by simp [aboutF, hpe]))
        have hkf : (k.get u).map Thr.flags = (k'.get u).map Thr.flags := hcl
        simp only [Cfg.resume] at h ⊢
        cases hku : k.get u with
        | none =>
          have hkv' : k'.get u = none := by
            rw [hku] at hkf
            cases h' : k'.get u
            · rfl
            · rw [h'] at hkf; cases hkf
          rw [hkv']
          simp only [hku, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨k', rfl, hag, .inl ⟨rfl, rfl⟩⟩
        | some v =>
          obtain ⟨v', hkv'⟩ : ∃ v', k'.get u = some v' := by
            rw [hku] at hkf
            cases h' : k'.get u
            · rw [h'] at hkf; cases hkf
            · exact ⟨_, rfl⟩
          have hvf := hcl.flags hku hkv'
          have hvj : v.joined = v'.joined := congrArg Prod.fst hvf
          have hvd : v.detached = v'.detached := congrArg Prod.snd hvf
          simp only [hku] at h
          rw [hkv']
          dsimp only
          rw [← hvj, ← hvd]
          split at h
          · rename_i hj
            simp only [hj, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
          · rename_i hj
            split at h
            · rename_i hd
              simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
                Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨k', ⟨rfl, rfl, rfl⟩, hag, .inl ⟨rfl, rfl⟩⟩
            rename_i hd
            simp only [hj, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, T.ret.injEq,
              Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨_, ⟨rfl, rfl, rfl⟩, fun x hx => ?_,
              .inl ⟨Cfg.detachT_mem .., Cfg.detachT_mem ..⟩⟩
            cases x with
            | own t =>
              refine ⟨?_, by simp only [Cfg.bar?, Cfg.detachT_bars]; exact (hag _ hx).2.1,
                by simp only [Cfg.rdv?, Cfg.detachT_rdvs]; exact (hag _ hx).2.2⟩
              rw [Cfg.get_detachT k _ hth hku, Cfg.get_detachT k' _ hth' hkv']
              split
              · exact .some ⟨he.id, he.st, rfl, he.hist, he.kids⟩
              · split
                · rename_i htu
                  subst htu
                  have hvv := (hag _ hx).1
                  rw [hku, hkv'] at hvv
                  have hb := hvv.some_some
                  exact .some ⟨hb.id, hb.st, hb.status, hb.hist, hb.kids⟩
                · exact (hag _ hx).1
            | claim t =>
              change Option.map Thr.flags (Cfg.get _ t) = Option.map Thr.flags (Cfg.get _ t)
              rw [Cfg.get_detachT k _ hth hku, Cfg.get_detachT k' _ hth' hkv']
              split
              · rename_i hti; subst hti
                have hf := (hag _ hx).flags hth hth'
                simp only [Thr.flags, Prod.mk.injEq] at hf
                simp [Thr.flags, hf.1, hf.2]
              · split
                · simp [Thr.flags, hvj]
                · exact hag _ hx
      | cond q c =>
        simp only [Cfg.resume] at h ⊢
        rw [hc th q c hth hst k'.mem k.mem]
        split at h
        · rename_i hq
          simp only [hq, ↓reduceIte, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨_, ⟨rfl, rfl, rfl⟩, fun x hx => Cfg.AgreesF.upd hth hth' (by simp [hid])
            (by simp [hid']) (he.with_status _) (fun h => by simpa [Thr.flags] using h) (hag x hx),
            .inl ⟨rfl, rfl⟩⟩
        · cases h
      | bar q =>
        obtain ⟨k₁', h1, h2⟩ := Cfg.barMove_localF hth hth' he h hag
        exact ⟨k₁', h1, h2, .inl ⟨Cfg.barMove_mem h, Cfg.barMove_mem h1⟩⟩

end FVM.Concurrency
