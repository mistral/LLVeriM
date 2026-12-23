import FVM.Libraries.Memory.Binding.SyncHold
import FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs

/-!
# Race freedom by program order from the pool logic

A program proved in the pool's logic that makes no atomic access orders its conflicting accesses
by program order alone, so its graphs are race-free by program order (`Graph.PoOrdered`): the
hypothesis of DRF-SC by program order (`FVM.Libraries.Memory.Binding.DRF.PoOrdered`; docs:
bindings, "Race freedom by program order"). Provisional: no released language uses it yet, so a
release may change or remove it without an alias (docs: building a language on FVM, "Keeping in
step with FVM").

* **On a graph** (`Graph.poOrdered_iff_not_racy`): race freedom by program order is no data race
  under program order (`Graph.Racy` with `G.po`), with the conflicting pairs of two atomic accesses
  ordered too, which a data race leaves out; a graph with no atomic access to a location needs only
  the first (`Graph.PoOrdered.of_not_racy`).
* **On a run** (`po_of_runStepS`, `po_of_runHBS`): the run-level order with barriers and
  rendezvous (`RunHBS`, `FVM.Libraries.Memory.Binding.LogicRaceSync`) is program order in a graph of
  the log when the run makes no atomic access to a location: its only edges that are not program
  order synchronise at atomic updates (`RunStep.sw`).
* **From the logic** (`PSpec.poOrdered_graphK`, `PSpec.scPoOrderedK`): a program proved with the
  guard discipline at a component that holds resources (`PSpec.race_orderK`,
  `FVM.Libraries.Memory.Binding.LogicRaceAt`), whose steps make no atomic access to a cell
  (`PSpec.AtomInK` with no class), has graphs race-free by program order, those of its runs and
  the SC graphs its runs realize. At the barriers' and rendezvous' component
  (`FVM.Libraries.Memory.Binding.SyncHold`): `SyncPSpec.poOrdered_graph`, `SyncPSpec.scPoOrdered`.
* **To the bridge** (`SyncPSpec.drfSc_of_shape`): with the SC graphs of a binding's logs realized
  by the program's runs, the proof discharges the race-freedom hypothesis of
  `Binding.drfSc_of_shape` (`FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs`), so every log
  consistent as a whole is race-free by program order, SC, and reads each location's latest write
  before the read in program order (`Graph.CommPo.rf_latest`).

A program with atomic accesses is outside: its conflicting atomic pairs are ordered by nothing the
logic shows, and its updates synchronise through reads-from, not program order; its race freedom is
`PSpec.race_free_graph_modesK`'s, under a happens-before.
-/

namespace FVM.Concurrency.Graph

open FVM.Memory.Binding

variable {Md X V O : Type} [ModeClass Md]

/-- **Race freedom by program order is no data race under program order, with the atomic pairs
ordered**: a data race (`Graph.Race`) leaves out pairs of two atomic accesses, which race freedom by
program order orders too. -/
theorem poOrdered_iff_not_racy {G : Graph Md X V O} :
    G.PoOrdered ↔ ¬ G.Racy G.po ∧ ∀ a b, a ≠ b → G.sameLoc a b → (G.isW a ∨ G.isW b) →
      G.IsAtomic a → G.IsAtomic b → G.po a b ∨ G.po b a := by
  constructor
  · intro h
    exact ⟨fun ⟨a, b, hne, hl, hw, _, hab, hba⟩ => (h a b hne hl hw).elim hab hba,
      fun a b hne hl hw _ _ => h a b hne hl hw⟩
  · rintro ⟨hr, hat⟩ a b hne hl hw
    by_cases hab : G.IsAtomic a ∧ G.IsAtomic b
    · exact hat a b hne hl hw hab.1 hab.2
    · refine Classical.byContradiction fun hn => hr ⟨a, b, hne, hl, hw, hab, ?_, ?_⟩
      · exact fun h => hn (.inl h)
      · exact fun h => hn (.inr h)

/-- **A graph with no atomic access to a location and no data race under program order is
race-free by program order.** -/
theorem PoOrdered.of_not_racy {G : Graph Md X V O}
    (hna : ∀ e x, G.loc? e = some x → ¬ G.IsAtomic e) (h : ¬ G.Racy G.po) : G.PoOrdered :=
  poOrdered_iff_not_racy.mpr ⟨h, fun a _ _ ⟨x, hx, _⟩ _ ha _ => absurd ha (hna a x hx)⟩

end FVM.Concurrency.Graph

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

/-! ## The run-level order is program order with no atomic access -/

section RunPo

variable {E Loc V Md O : Type} [ModeClass Md] {obs : E → Option O}
  {Lf : List (Ev E (Access Loc V Md))} {G : Graph Md Loc V O} {n : Nat}

variable (Lf) in
/-- **The run makes no atomic access to a cell**: every access of the log with a cell is not
atomic; a fence, which has no cell, may be. -/
def NoAtomicAccess : Prop :=
  ∀ (q : Nat) (x : Tid) (w : Access Loc V Md) (y : Loc), Lf[q]? = some (x, PoolEv.mem w) →
    w.cell? = some y → w.isAtomic = false

/-- **One edge of the run-level order with barriers and rendezvous is program order** in a graph of
the log when the run makes no atomic access to a cell: an edge of program order, a spawn, a join or
a barrier or rendezvous edge is one of the graph's immediate program-order edges, and the remaining
kind, synchronisation at an update, needs atomic updates (`RunStep.sw`). -/
theorem po_of_runStepS (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n)
    (hna : NoAtomicAccess Lf)
    {a b : Nat} (h : RunStepS Lf a b) : G.po (eidAt obs Lf a) (eidAt obs Lf b) := by
  refine .single ?_
  cases h with
  | base h =>
    cases h with
    | @sb x ea eb hab ha hb hea heb =>
      obtain ⟨la, hla⟩ := PoolEv.lab_of_core obs hea
      obtain ⟨lb, hlb⟩ := PoolEv.lab_of_core obs heb
      refine Graph.poStep_iff_union.mpr (.inl ⟨?_, ?_, mem_of_lab (lab_eidAt hthr hn hb hlb)⟩)
      · rw [eidAt_eq ha, eidAt_eq hb]
      · rw [eidAt_eq ha, eidAt_eq hb]; exact labsOf_take_lt hab ha hla
    | @spawn x t eb hab ha hb heb =>
      obtain ⟨lb, hlb⟩ := PoolEv.lab_of_core obs heb
      refine Graph.poStep_iff_union.mpr (.inr (.inl ⟨?_, mem_of_lab (lab_eidAt hthr hn hb hlb)⟩))
      rw [lab_eidAt hthr hn ha rfl, eidAt_eq hb]
    | @sj x y t hab ha hb =>
      exact Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inl ⟨t.enc, lab_eidAt hthr hn ha rfl,
        lab_eidAt hthr hn hb rfl⟩))))
    | @join y t ea hab ha hea hb =>
      obtain ⟨la, hla⟩ := PoolEv.lab_of_core obs hea
      refine Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨?_, mem_of_lab (lab_eidAt hthr hn ha hla)⟩)))
      rw [lab_eidAt hthr hn hb rfl, eidAt_eq ha]
    | @sw x y l vr vw vr' vw' m m' hab ha hrel hat =>
      have h := hna _ _ _ l ha rfl
      simp only [Access.isAtomic, Access.mode, hat] at h
      exact Bool.noConfusion h
  | @sb x ea eb hab ha hb hea heb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_ord obs hea
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_ord obs heb
    refine ⟨_, _, lab_eidAt hthr hn ha hla, lab_eidAt hthr hn hb hlb, .inl ⟨?_, ?_⟩⟩
    · rw [eidAt_eq ha, eidAt_eq hb]
    · rw [eidAt_eq ha, eidAt_eq hb]; exact labsOf_take_lt hab ha hla
  | @spawn x t eb hab ha hb heb =>
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_ord obs heb
    refine ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb hlb, .inr (.inl ?_)⟩
    rw [eidAt_eq hb]
  | @join y t ea hab ha hea hb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_ord obs hea
    refine ⟨_, _, lab_eidAt hthr hn ha hla, lab_eidAt hthr hn hb rfl, .inr (.inr (.inl ?_))⟩
    rw [eidAt_eq ha]
  | @bar x y β m nd d _ ha hb =>
    exact ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, m, .inl ⟨rfl, d, rfl⟩⟩)))))⟩
  | @drop x y β n m k _ ha hb hk hm =>
    exact ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, n, .inr ⟨rfl, m, k, rfl, hk, hm⟩⟩)))))⟩
  | @barTest x y β m m' nd d _ ha hb =>
    exact ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, m, .inl ⟨rfl, d, rfl⟩⟩)))))⟩
  | @dropTest x y β n m' m k _ ha hb hk hm =>
    exact ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, n, .inr ⟨rfl, m, k, rfl, hk, hm⟩⟩)))))⟩
  | @rdv x y r m _ ha hb =>
    exact ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨r.enc, m, .inl ⟨rfl, some m, rfl⟩⟩)))))⟩

/-- **The run-level order with barriers and rendezvous is program order** in a graph of the log
when the run makes no atomic access to a cell (`po_of_runStepS`). -/
theorem po_of_runHBS (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n)
    (hna : NoAtomicAccess Lf)
    {a b : Nat} (h : RunHBS Lf a b) : G.po (eidAt obs Lf a) (eidAt obs Lf b) := by
  induction h with
  | single h => exact po_of_runStepS hthr hn hna h
  | tail _ h ih => exact Relation.TransGen.trans ih (po_of_runStepS hthr hn hna h)

omit [ModeClass Md] in
/-- **An event of the graph at a location is an access of the log** to that cell, labelled by it.
-/
theorem exists_access_of_loc (hthr : G.thr = (List.range n).map (labsOf obs Lf)) {e : Eid}
    {z : Loc} (hz : G.loc? e = some z) :
    ∃ (q : Nat) (x : Tid) (acc : Access Loc V Md), Lf[q]? = some (x, PoolEv.mem acc) ∧
      eidAt obs Lf q = e ∧ G.lab e = some acc.lab ∧ acc.cell? = some z := by
  obtain ⟨la, hla, hlz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨q, x, ev, h1, h2, h3⟩ := exists_pos_of_lab hthr hla
  obtain ⟨acc, rfl, rfl⟩ := PoolEv.lab_loc h2 hlz
  exact ⟨q, x, acc, h1, h3, hla, by rw [← Access.lab_loc (O := O)]; exact hlz⟩

/-- **A run whose conflicting accesses are ordered by the run-level order with barriers and
rendezvous, and that makes no atomic access to a cell, has graphs race-free by program order**
(`po_of_runHBS`, `Graph.PoOrdered.of_not_racy`). -/
theorem poOrdered_of_runHBS (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n)
    (hna : NoAtomicAccess Lf)
    (hord : ∀ (a b : Nat) (x y : Tid) (w w' : Access Loc V Md), a < b →
      Lf[a]? = some (x, PoolEv.mem w) → Lf[b]? = some (y, PoolEv.mem w') → w.Conflict w' →
        RunHBS Lf a b) :
    G.PoOrdered := by
  apply Graph.PoOrdered.of_not_racy
  · rintro e z hz ⟨l, hl, hm⟩
    obtain ⟨q, x, acc, h1, -, h3, h4⟩ := exists_access_of_loc hthr hz
    rw [h3] at hl
    cases hl
    rw [Access.lab_md] at hm
    have h := hna q x acc z h1 h4
    simp only [Access.isAtomic] at h
    rw [h] at hm
    exact Bool.false_ne_true hm
  · rintro ⟨a', b', hne, ⟨z, hza, hzb⟩, hw, -, hab, hba⟩
    obtain ⟨qa, xa, wa, ha1, ha2, ha3, ha4⟩ := exists_access_of_loc hthr hza
    obtain ⟨qb, xb, wb, hb1, hb2, hb3, hb4⟩ := exists_access_of_loc hthr hzb
    have hconf : wa.Conflict wb := by
      refine ⟨z, ha4, hb4, ?_, fun ⟨h1, _⟩ => ?_⟩
      · rcases hw with ⟨l, hl, hlw⟩ | ⟨l, hl, hlw⟩
        · rw [ha3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inl hlw
        · rw [hb3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inr hlw
      · rw [hna qa xa wa z ha1 ha4] at h1; exact Bool.false_ne_true h1
    rcases Nat.lt_trichotomy qa qb with hlt | heq | hgt
    · apply hab
      rw [← ha2, ← hb2]
      exact po_of_runHBS hthr hn hna (hord qa qb xa xb wa wb hlt ha1 hb1 hconf)
    · subst heq; exact hne (ha2.symm.trans hb2)
    · apply hba
      rw [← ha2, ← hb2]
      exact po_of_runHBS hthr hn hna (hord qb qa xb xa wb wa hgt hb1 ha1 hconf.symm)

end RunPo

/-! ## From the pool logic -/

section GraphPoK

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **A program at a component whose steps make no atomic access to a cell has runs with none**
(`PSpec.AtomInK` with no class, `Reach.mem_accessK`). -/
theorem _root_.FVM.Concurrency.PSpec.AtomInK.no_atomic {sp : PSpec p X K}
    (hA : sp.AtomInK fun _ _ => False) {po : POrc} {g₀ : K.St} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ Lf kf) :
    NoAtomicAccess Lf := by
  have hall := Reach.mem_accessK sp (Φ := fun w => ∀ y, w.cell? = some y → w.isAtomic = false)
    (fun i x v c o s h as a hpre l res s' hrun w hw y hy =>
      Bool.eq_false_iff.mpr fun hat => hA i x v c o s h as a hpre l res s' hrun w hw y hy hat)
    h₀ hr
  exact fun q x w y hq hy => hall x w (mem_of_getElem? hq) y hy

/-- **A program proved with the guard discipline at a component that holds resources, whose steps
make no atomic access to a cell, has graphs race-free by program order**: in every run from a
configuration satisfying the pool invariant whose component moves are all of requests the holders
account for (`hAdm`), the conflicting accesses are ordered by the run-level order with barriers and
rendezvous (`PSpec.race_orderK`), which is program order in every graph whose events are the run's
labelled events (`poOrdered_of_runHBS`). No hypothesis on reads-from: no update synchronises.
-/
theorem _root_.FVM.Concurrency.PSpec.poOrdered_graphK (HS : HoldSplit (ε := ε)
    (M := Access Loc V Md) K) (sp : PSpec p X K) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) (hA : sp.AtomInK fun _ _ => False) {po : POrc} {g₀ : K.St}
    {k₀ kf : Cfg σ μ E C R}
    (hAdm : ∀ L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf)) :
    G.PoOrdered :=
  poOrdered_of_runHBS hthr hn (hA.no_atomic h₀ hr)
    (sp.race_orderK HS hG (hA.guardModes hG fun _ _ _ h => h.elim) hAdm h₀ hNR hr)

/-- **The SC graphs of a program proved with the guard discipline at a component that holds
resources, whose steps make no atomic access to a cell, are race-free by program order**, for the
label functions `P` whose SC graphs the program's runs realize (`hreal`), at every oracle: the
race-freedom hypothesis of DRF-SC by program order (`Binding.drfSc_of_shape`). -/
theorem _root_.FVM.Concurrency.PSpec.scPoOrderedK (HS : HoldSplit (ε := ε)
    (M := Access Loc V Md) K) (sp : PSpec p X K) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.GuardedK Sh gd) (hA : sp.AtomInK fun _ _ => False) {k₀ : Cfg σ μ E C R}
    (hAdm : ∀ po L k i th r, Reach p po k₀ L k → k.get i = some th →
      th.status = .blocked (.bar r) → HS.Adm r)
    (h₀ : ∀ po, ∃ g₀ : K.St, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.PoOrdered := by
  intro H hP hW hc
  obtain ⟨po, -, -, Lf, kf, n, hr, hn, hthr, -⟩ := hreal H hP hW hc
  obtain ⟨g₀, hg⟩ := h₀ po
  exact sp.poOrdered_graphK HS hG hA (hAdm po) hg (hNR po) hr obs hn hthr

end GraphPoK

/-! ## At the barriers' and rendezvous' component, and to the bridge -/

section GraphPoSync

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **A program proved with the guard discipline at the barriers' and rendezvous' component, whose
steps make no atomic access to a cell, has graphs race-free by program order**
(`PSpec.poOrdered_graphK` at `syncHoldSplitAll`): every graph whose events are a run's labelled
events. -/
theorem _root_.FVM.Concurrency.SyncPSpec.poOrdered_graph
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : PSpec.GuardedK sp Sh gd)
    (hA : PSpec.AtomInK sp fun _ _ => False) {po : POrc} {g₀ : SyncG X Blk Loc Cell Info}
    {k₀ kf : Cfg σ μ E C R} {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀)
    (hNR : NoReuse p po k₀) (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Md Loc V O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) : G.PoOrdered :=
  FVM.Concurrency.PSpec.poOrdered_graphK syncHoldSplitAll sp hG hA
    (fun _ _ _ _ _ _ _ _ => trivial) h₀ hNR hr obs hn hthr

/-- **The SC graphs of a program proved with the guard discipline at the barriers' and rendezvous'
component, whose steps make no atomic access to a cell, are race-free by program order**
(`PSpec.scPoOrderedK` at `syncHoldSplitAll`), for the label functions `P` whose SC graphs the
program's runs realize (`hreal`). -/
theorem _root_.FVM.Concurrency.SyncPSpec.scPoOrdered
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : PSpec.GuardedK sp Sh gd)
    (hA : PSpec.AtomInK sp fun _ _ => False) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : SyncG X Blk Loc Cell Info, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.PoOrdered :=
  FVM.Concurrency.PSpec.scPoOrderedK syncHoldSplitAll sp hG hA
    (fun _ _ _ _ _ _ _ _ _ => trivial) h₀ hNR obs hreal

/-- **DRF-SC by program order from the pool logic**: a program proved with the guard discipline at
the barriers' and rendezvous' component, whose steps make no atomic access to a cell, and whose runs
realize the SC graphs of a binding's logs (`hreal`), discharges the race-freedom hypothesis of
`Binding.drfSc_of_shape` (`SyncPSpec.scPoOrdered`): every log of `Logs` consistent as a whole whose
graph a model `c` accepts with communication along program order once race-free by it (`hgr`), and
that has the shape of an SC graph of the logs (`hshape`), is race-free by program order, has
communication along it, so one source per read (`Graph.CommPo.rf_latest`), and is SC.
-/
theorem _root_.FVM.Concurrency.SyncPSpec.drfSc_of_shape [DecidableEq Loc]
    (sp : SyncPSpec (Blk := Blk) (Loc := Loc) (Cell := Cell) (Info := Info) p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : PSpec.GuardedK sp Sh gd)
    (hA : PSpec.AtomInK sp fun _ _ => False) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : SyncG X Blk Loc Cell Info, PInv sp po g₀ k₀)
    (hNR : ∀ po, NoReuse p po k₀) (obs : E → Option O) {Q : Type → Type} {Err' E' : Type}
    {b : Binding Q Err' E' Md Loc V O} {Logs : List (Ev E' (Access Loc V b.AMd)) → Prop}
    {src : Sourceless} {c : Cat Md Loc V O}
    (hreal : ∀ H : Graph Md Loc V O, b.LogLabs Logs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → Realizes p k₀ obs H)
    (hgr : ∀ L, Logs L → b.WCons L → c.cons src (b.graph L) ∧
      Acyclic (Rel.union (b.graph L).po (b.graph L).cau) ∧
      ((b.graph L).PoOrdered → (b.graph L).CommPo))
    (hshape : ∀ L, Logs L → b.WCons L → ∃ H : Graph Md Loc V O, b.LogLabs Logs H.lab ∧
      H.Wf ∧ (SC.cat : Cat Md Loc V O).cons src H ∧ H.SameShape (b.graph L)) :
    ∀ L, Logs L → b.WCons L → (b.graph L).PoOrdered ∧ (b.graph L).CommPo ∧
      (SC.cat : Cat Md Loc V O).cons src (b.graph L) :=
  Binding.drfSc_of_shape hgr hshape (sp.scPoOrdered hG hA h₀ hNR obs hreal)

end GraphPoSync

end FVM.Memory.Binding
