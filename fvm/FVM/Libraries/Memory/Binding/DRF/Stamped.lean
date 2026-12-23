/-!
# Time-stamped executions: the latest write, and DRF-SC with exempt locations

Some models judge an execution through time stamps rather than a coherence order (docs: bindings,
"Time-stamped executions"). An execution's events carry time stamps, whose order (`tot`) is total;
a happens-before order lies inside it, given with the execution rather than built from it; and a
read takes each location from one write it may see, under two conditions, `HbCons` and
`ScLastVisible`. There is no coherence: a read that races may take a write later in `tot`. Such a
model has DRF-SC in a local form, per read and per location, which this module proves for any such
execution.

* **The latest write** (`StampedExec.read_tot_latest`): a read that is not racing at a location
  (`StampedExec.Racy`: no two among it and the writes it may see are in a data race there) reads
  that location from the last write to it before the read in `tot`, as the interleaving in `tot`
  order would give it. Only happens-before's transitivity, `hb ⊆ tot`, the two conditions and the
  laws of `sync` are used.
* **DRF-SC with exempt locations** (`StampedExec.drf_sc_except`): if every data race of the
  execution is at a location `ex` exempts, every read at any other location reads its latest write
  in `tot` (`StampedExec.ScAt`). A language with a location every access may race on (the length
  of a memory, which bounds checks read without synchronising while another thread grows it)
  exempts it.
* **A growing location** (`StampedExec.read_ge_of_chain`): when the writes of a location are
  ordered by happens-before and their values grow along it, a read of it takes at least the value
  of every write that happens before it: what a racy read of an exempt location still guarantees.
* **Fewer happens-before edges, more racing reads** (`StampedExec.racy_anti`).

The racing-read set is the race rule's (`Graph.RacyReadR`).

**Credits.** The executions, their two conditions and the per-execution DRF-SC theorem with no
exempt location follow Watt, Rossberg and Pichon-Pharabod (2019); here over any events and
locations, with locations a language exempts (docs: credits, "Bindings").
-/

namespace FVM.Memory.Binding

/-- **A time-stamped execution** with events `E` and locations `X` (docs: bindings,
"Time-stamped executions"): time stamps whose order `tot` is total, a happens-before order inside
it, the locations each event writes and reads, which pairs of events synchronise, and the write
each read takes each location from. -/
structure StampedExec (E X : Type) where
  /-- the time stamp: `a` is before `b` in `tot` when `t a < t b` -/
  t : E → Nat
  /-- two events have two time stamps -/
  t_inj : ∀ a b, t a = t b → a = b
  /-- happens-before, given with the execution -/
  hb : E → E → Prop
  /-- happens-before is transitive -/
  hb_trans : ∀ a b c, hb a b → hb b c → hb a c
  /-- happens-before lies inside `tot` -/
  hb_tot : ∀ a b, hb a b → t a < t b
  /-- `wr e x`: the event `e` writes the location `x` -/
  wr : E → X → Prop
  /-- `rd e x`: the event `e` reads the location `x` -/
  rd : E → X → Prop
  /-- the pairs of events that synchronise with each other (atomic accesses of one extent, say) -/
  sync : E → E → Prop
  /-- synchronising is symmetric -/
  sync_symm : ∀ a b, sync a b → sync b a
  /-- and transitive -/
  sync_trans : ∀ a b c, sync a b → sync b c → sync a c
  /-- `rf r x w`: the read `r` takes the location `x` from the write `w` -/
  rf : E → X → E → Prop

namespace StampedExec

variable {E X : Type} (T : StampedExec E X)

/-- **Happens-before consistency** at `x` of the read `r` taking `x` from `w`: `r` does not happen
before `w`, `w` happens before `r` if they synchronise, and no write to `x` comes between them in
happens-before. -/
def HbCons (x : X) (r w : E) : Prop :=
  ¬ T.hb r w ∧ (T.sync w r → T.hb w r) ∧ ∀ w', T.wr w' x → T.hb w w' → T.hb w' r → False

/-- **The last visible write is the synchronised one** at `x`, when `w` happens before the read `r`
that takes `x` from it: no write to `x` between `w` and `r` in `tot` synchronises with `r` when
`w` does; none after `w` in happens-before and before `r` in `tot` synchronises with `r`; none after
`w` in `tot` that happens before `r` synchronises with `w`. -/
def ScLastVisible (x : X) (r w : E) : Prop :=
  T.hb w r → ∀ w', T.wr w' x →
    (T.t w < T.t w' → T.t w' < T.t r → T.sync w r → ¬ T.sync w' r) ∧
    (T.hb w w' → T.t w' < T.t r → ¬ T.sync w' r) ∧
    (T.t w < T.t w' → T.hb w' r → ¬ T.sync w w')

/-- **The execution is valid**: every read takes each location from a write to it, another event,
under both conditions. -/
def Valid : Prop :=
  ∀ r x w, T.rf r x w → T.rd r x ∧ T.wr w x ∧ w ≠ r ∧ T.HbCons x r w ∧ T.ScLastVisible x r w

/-- the event reads or writes `x` -/
def Acc (e : E) (x : X) : Prop := T.rd e x ∨ T.wr e x

/-- **A data race at `x`**: two events that access `x`, one writes it, that happens-before
orders neither way and that do not synchronise. -/
def DataRace (x : X) (a b : E) : Prop :=
  a ≠ b ∧ T.Acc a x ∧ T.Acc b x ∧ (T.wr a x ∨ T.wr b x) ∧ ¬ T.hb a b ∧ ¬ T.hb b a ∧ ¬ T.sync a b

/-- **The writes to `x` a read may see**: not after it, hidden by no write to `x` before it. -/
def MaySee (x : X) (r w : E) : Prop :=
  T.wr w x ∧ ¬ T.hb r w ∧ ¬ ∃ w', T.wr w' x ∧ T.hb w w' ∧ T.hb w' r

/-- **A racing read at `x`**: two among the read and the writes to `x` it may see are in a data
race at `x` (the race rule's racing reads, `Graph.RacyReadR`). -/
def Racy (x : X) (r : E) : Prop :=
  ∃ a b, (a = r ∨ T.MaySee x r a) ∧ (b = r ∨ T.MaySee x r b) ∧ T.DataRace x a b

/-- **`w` is the latest write to `x` before `r` in `tot`.** -/
def Latest (x : X) (r w : E) : Prop :=
  T.t w < T.t r ∧ ∀ w', T.wr w' x → T.t w < T.t w' → T.t w' < T.t r → False

/-- **Sequentially consistent at `x`**: every read of `x` takes it from the latest write to `x`
before it in `tot`, as the interleaving in `tot` order would. -/
def ScAt (x : X) : Prop := ∀ r w, T.rf r x w → T.Latest x r w

/-- Above any write to `x` that happens before `r` lies one that no write to `x` before `r` hides
(by induction on the distance in time stamps to `r`). -/
theorem exists_top_aux (x : X) (r : E) (n : Nat) : ∀ w, T.t r - T.t w ≤ n → T.wr w x →
    T.hb w r → ∃ m, T.wr m x ∧ T.hb m r ∧ (m = w ∨ T.hb w m) ∧
      ¬ ∃ w', T.wr w' x ∧ T.hb m w' ∧ T.hb w' r := by
  induction n with
  | zero =>
    intro w hn _ hwr
    have := T.hb_tot _ _ hwr
    omega
  | succ n ih =>
    intro w hn hw hwr
    rcases Classical.em (∃ w', T.wr w' x ∧ T.hb w w' ∧ T.hb w' r) with h | h
    · obtain ⟨w', h1, h2, h3⟩ := h
      have hd : T.t r - T.t w' ≤ n := by
        have := T.hb_tot _ _ h2
        have := T.hb_tot _ _ h3
        omega
      obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih w' hd h1 h3
      refine ⟨m, hm1, hm2, ?_, hm4⟩
      rcases hm3 with rfl | hm3
      · exact .inr h2
      · exact .inr (T.hb_trans _ _ _ h2 hm3)
    · exact ⟨w, hw, hwr, .inl rfl, h⟩

/-- Above any write to `x` that happens before `r` lies one that no write to `x` before `r`
hides. -/
theorem exists_top (x : X) (r w : E) (hw : T.wr w x) (hwr : T.hb w r) :
    ∃ m, T.wr m x ∧ T.hb m r ∧ (m = w ∨ T.hb w m) ∧ ¬ ∃ w', T.wr w' x ∧ T.hb m w' ∧ T.hb w' r :=
  T.exists_top_aux x r _ w (Nat.le_refl _) hw hwr

/-- A read that is happens-before consistent with its source may see it. -/
theorem maySee_of_hbCons {x : X} {r w : E} (hw : T.wr w x) (hc : T.HbCons x r w) :
    T.MaySee x r w :=
  ⟨hw, hc.1, fun ⟨w', h1, h2, h3⟩ => hc.2.2 w' h1 h2 h3⟩

/-- **A read that is not racing reads the latest write** (docs: bindings, "Time-stamped
executions"): if `r` takes `x` from `w` under both conditions and is not racing at `x`, `w` is the
last write to `x` before `r` in `tot`. -/
theorem read_tot_latest {x : X} {r w : E} (hr : T.rd r x) (hw : T.wr w x) (hne : w ≠ r)
    (hc : T.HbCons x r w) (hs : T.ScLastVisible x r w) (hnr : ¬ T.Racy x r) : T.Latest x r w := by
  have hwsee : T.MaySee x r w := T.maySee_of_hbCons hw hc
  obtain ⟨hrw, hsync, hhid⟩ := hc
  have hwr : T.hb w r := by
    rcases Classical.em (T.hb w r) with h | h
    · exact h
    · rcases Classical.em (T.sync w r) with hs' | hs'
      · exact hsync hs'
      · exact absurd ⟨w, r, .inr hwsee, .inl rfl, hne, .inr hw, .inl hr, .inl hw, h, hrw, hs'⟩ hnr
  refine ⟨T.hb_tot _ _ hwr, ?_⟩
  intro w' hw' h1 h2
  have hsl := hs hwr
  rcases Classical.em (T.hb w' r) with hw'r | hw'r
  · -- `w'` happens before `r`: the top write `m` above it is seen, unordered with `w`, so they
    -- synchronise, against the last condition
    obtain ⟨m, hm, hmr, hm', hmtop⟩ := T.exists_top x r w' hw' hw'r
    have hmsee : T.MaySee x r m := ⟨hm, fun h => by
      have := T.hb_tot _ _ h
      have := T.hb_tot _ _ hmr
      omega, hmtop⟩
    have htwm : T.t w < T.t m := by
      rcases hm' with rfl | hm'
      · exact h1
      · have := T.hb_tot _ _ hm'
        omega
    have hnwm : ¬ T.hb w m := fun h => hhid m hm h hmr
    have hnmw : ¬ T.hb m w := fun h => by
      have := T.hb_tot _ _ h
      omega
    have hwm_ne : w ≠ m := fun h => by
      subst h
      omega
    have hsyncwm : T.sync w m := by
      rcases Classical.em (T.sync w m) with h | h
      · exact h
      · exact absurd ⟨w, m, .inr hwsee, .inr hmsee, hwm_ne, .inr hw, .inr hm, .inl hw, hnwm, hnmw,
          h⟩ hnr
    exact (hsl m hm).2.2 htwm hmr hsyncwm
  · -- `w'` does not happen before `r`: it is seen and unordered with `r`, so they synchronise
    have hnrw' : ¬ T.hb r w' := fun h => by
      have := T.hb_tot _ _ h
      omega
    have hw'see : T.MaySee x r w' :=
      ⟨hw', hnrw', fun ⟨_, _, h3, h4⟩ => hw'r (T.hb_trans _ _ _ h3 h4)⟩
    have hw'r_ne : w' ≠ r := fun h => by
      subst h
      omega
    have hsyncw'r : T.sync w' r := by
      rcases Classical.em (T.sync w' r) with h | h
      · exact h
      · exact absurd ⟨w', r, .inr hw'see, .inl rfl, hw'r_ne, .inr hw', .inl hr, .inl hw', hw'r,
          hnrw', h⟩ hnr
    rcases Classical.em (T.hb w w') with hww' | hww'
    · exact (hsl w' hw').2.1 hww' h2 hsyncw'r
    · -- unordered with `w` too: `w`, `w'` and `r` synchronise, against the first condition
      have hnw'w : ¬ T.hb w' w := fun h => by
        have := T.hb_tot _ _ h
        omega
      have hne' : w ≠ w' := fun h => by
        subst h
        omega
      have hsyncww' : T.sync w w' := by
        rcases Classical.em (T.sync w w') with h | h
        · exact h
        · exact absurd ⟨w, w', .inr hwsee, .inr hw'see, hne', .inr hw, .inr hw', .inl hw, hww',
            hnw'w, h⟩ hnr
      exact (hsl w' hw').1 h1 h2 (T.sync_trans _ _ _ hsyncww' hsyncw'r) hsyncw'r

/-- **No data race at `x`, no racing read at `x`.** -/
theorem not_racy_of_raceFree {x : X} (h : ∀ a b, ¬ T.DataRace x a b) (r : E) : ¬ T.Racy x r :=
  fun ⟨a, b, _, _, hab⟩ => h a b hab

/-- **DRF-SC with exempt locations** (docs: bindings, "Time-stamped executions"): in a valid
execution whose every data race is at a location `ex` exempts, every other location is
sequentially consistent: each read of it takes the latest write to it before the read in `tot`. -/
theorem drf_sc_except (ex : X → Prop) (hv : T.Valid)
    (hrace : ∀ x a b, T.DataRace x a b → ex x) (x : X) (hx : ¬ ex x) : T.ScAt x := by
  intro r w hrf
  obtain ⟨hr, hw, hne, hc, hs⟩ := hv r x w hrf
  exact T.read_tot_latest hr hw hne hc hs
    (T.not_racy_of_raceFree (fun a b h => hx (hrace x a b h)) r)

/-- **DRF-SC**: a valid execution with no data race is sequentially consistent at every location
(`drf_sc_except` with nothing exempt). -/
theorem drf_sc (hv : T.Valid) (hrace : ∀ x a b, ¬ T.DataRace x a b) (x : X) : T.ScAt x :=
  T.drf_sc_except (fun _ => False) hv (fun x a b h => hrace x a b h) x id

/-- **A read of a growing location takes at least what happens before it**: when the writes to `x`
are ordered by happens-before and `val` grows along it (for `le`), a read that may see `w` takes
from it at least the value of any write `g` to `x` that happens before the read. -/
theorem read_ge_of_chain {V : Type} (le : V → V → Prop) (hrefl : ∀ v, le v v) (val : E → V)
    {x : X} (chain : ∀ a b, T.wr a x → T.wr b x → a = b ∨ T.hb a b ∨ T.hb b a)
    (mono : ∀ a b, T.wr a x → T.wr b x → T.hb a b → le (val a) (val b)) {r w g : E}
    (hsee : T.MaySee x r w) (hg : T.wr g x) (hgr : T.hb g r) : le (val g) (val w) := by
  obtain ⟨hw, _, hhid⟩ := hsee
  rcases chain g w hg hw with rfl | h | h
  · exact hrefl _
  · exact mono _ _ hg hw h
  · exact absurd ⟨g, hg, h, hgr⟩ hhid

/-- **A valid read of a growing location takes at least what happens before it**
(`read_ge_of_chain` at the write the read takes the location from). -/
theorem rf_ge_of_chain {V : Type} (le : V → V → Prop) (hrefl : ∀ v, le v v) (val : E → V)
    (hv : T.Valid) {x : X} (chain : ∀ a b, T.wr a x → T.wr b x → a = b ∨ T.hb a b ∨ T.hb b a)
    (mono : ∀ a b, T.wr a x → T.wr b x → T.hb a b → le (val a) (val b)) {r w g : E}
    (hrf : T.rf r x w) (hg : T.wr g x) (hgr : T.hb g r) : le (val g) (val w) :=
  let ⟨_, hw, _, hc, _⟩ := hv r x w hrf
  T.read_ge_of_chain le hrefl val chain mono (T.maySee_of_hbCons hw hc) hg hgr

/-- **Fewer happens-before edges, more racing reads**: `T'` has the accesses and synchronisation
of `T` and a smaller happens-before; a read racing at `x` in `T` races there in `T'`. -/
theorem racy_anti (T' : StampedExec E X) (hw : ∀ a x, T'.wr a x ↔ T.wr a x)
    (hr : ∀ a x, T'.rd a x ↔ T.rd a x) (hs : ∀ a b, T'.sync a b ↔ T.sync a b)
    (hsub : ∀ a b, T'.hb a b → T.hb a b) {x : X} {r : E} (h : T.Racy x r) : T'.Racy x r := by
  have acc : ∀ e, T.Acc e x → T'.Acc e x := fun e he =>
    he.imp (hr e x).2 (hw e x).2
  have see : ∀ w, T.MaySee x r w → T'.MaySee x r w := fun w ⟨h1, h2, h3⟩ =>
    ⟨(hw w x).2 h1, fun h => h2 (hsub _ _ h),
      fun ⟨w', g1, g2, g3⟩ => h3 ⟨w', (hw w' x).1 g1, hsub _ _ g2, hsub _ _ g3⟩⟩
  obtain ⟨a, b, ha, hb, hne, haa, hba, hwr, hab, hba', hsy⟩ := h
  exact ⟨a, b, ha.imp_right (see a), hb.imp_right (see b), hne, acc a haa, acc b hba,
    hwr.imp (hw a x).2 (hw b x).2, fun h => hab (hsub _ _ h), fun h => hba' (hsub _ _ h),
    fun h => hsy ((hs a b).1 h)⟩

end StampedExec

end FVM.Memory.Binding
