import FVM.Libraries.Concurrency.PoolGraph.Basic
import FVM.Libraries.Concurrency.Graph.Construct

/-!
# Logs that a consistent graph fits are prefix-reachable

The post-UB rules coincide on models prefix-reachable by a relation the runs with undefined
behaviour are closed under (`Pool.PostUB`, `rules_coincide'`); prefix-reachability by
re-interleaving (`PrefixReachable`) asks that every accepted log have a re-interleaving all of whose
prefixes are accepted (docs: pool, "Truncation and arbitrary continuation"). This module shows
that the log image of a graph model whose consistent graphs are built one event at a time (`Built`,
`built_iff`: prefix-closed and porf-acyclic) is prefix-reachable, though it need not be
prefix-closed: a log may list a read before the write it reads from. A pool's runs with undefined
behaviour are not closed under re-interleaving as soon as one of them has an event of a spawned
thread, so a language bound to a model is judged in order instead. Common-thread re-orderings keep
the common-thread order (a spawned thread's events after its spawn), and the library
`Concurrency.Pool` proves the runs with undefined behaviour closed under them for blind programs
that meet its conditions (`reinterleaveClosed_sameCommon`); that a graph model is prefix-reachable
by them is open.

* A log `L` of events with a thread map `tid` and a labelling `lab` **fits** a graph `G` when each
  thread's labels in `L`, in log order, are the thread's events in `G` (`Fits`, `sigThr`); `LogCons m`
  accepts a log when some well-formed graph consistent under `m` fits it. A pool run with
  `PoolEv.lab` and the thread tag is such a log.
* `built_reach`: by induction on the construction, a log that fits a built graph has a
  re-interleaving all of whose prefixes some consistent graph fits. The last event of the thread
  whose event the construction added last goes after the re-interleaving of the rest, which fits
  the graph without it, and the thread's unlabelled events after it follow.
* `logCons_prefixReachable`: hence `LogCons m` is prefix-reachable for a prefix-closed
  porf-acyclic model, such as a truncation-exact split model (docs: graphs and models, "Split
  models and truncation-exactness").

A re-interleaving keeps the events whole; with dependencies relative to a thread it keeps them
well formed (`DepsWf.of_sameThreads`) (docs: graph of a pool run, "Logs that a consistent graph
fits").
-/

namespace FVM.Concurrency

open Graph

variable {Md X V O : Type} {E : Type}

/-! ## Logs that fit a graph -/

section Fits

variable (lab : E → Option (Lab Md X V O)) (tid : E → Nat)

/-- The labels of thread `t` in a log, in log order. -/
def sigThr (L : List E) (t : Nat) : List (Lab Md X V O) := (projThr tid L t).filterMap lab

/-- `G` has, as thread `t`, the labels of `L`'s events of thread `t`. -/
def Fits (L : List E) (G : Graph Md X V O) : Prop := ∀ t, G.thr[t]?.getD [] = sigThr lab tid L t

/-- **The log image of a graph model**: some well-formed consistent graph fits the log. -/
def LogCons (m : GraphModel Md X V O) (L : List E) : Prop :=
  ∃ G, Fits lab tid L G ∧ G.Wf ∧ m.cons G

theorem sig_append (L₁ L₂ : List E) (t : Nat) :
    sigThr lab tid (L₁ ++ L₂) t = sigThr lab tid L₁ t ++ sigThr lab tid L₂ t := by
  simp [sigThr, projThr, List.filter_append, List.filterMap_append]

theorem sig_cons (e : E) (L : List E) (t : Nat) :
    sigThr lab tid (e :: L) t = sigThr lab tid [e] t ++ sigThr lab tid L t :=
  sig_append lab tid [e] L t

theorem sig_nil_iff (L : List E) (t : Nat) :
    sigThr lab tid L t = [] ↔ ∀ x ∈ L, tid x = t → lab x = none := by
  simp [sigThr, projThr, List.filterMap_eq_nil_iff, List.mem_filter]

theorem sig_of_sameThreads {L L' : List E} (h : SameThreads tid L L') (t : Nat) :
    sigThr lab tid L t = sigThr lab tid L' t := by
  simp only [sigThr, h t]

end Fits

/-! ## A list fact -/

/-- The last element satisfying `p` splits a list. -/
theorem split_last {α : Type} (p : α → Bool) : ∀ (L : List α), (∃ x ∈ L, p x = true) →
    ∃ A e B, L = A ++ e :: B ∧ p e = true ∧ ∀ x ∈ B, p x = false
  | [], h => by simp at h
  | x :: L, h => by
    by_cases hL : ∃ y ∈ L, p y = true
    · obtain ⟨A, e, B, rfl, he, hB⟩ := split_last p L hL
      exact ⟨x :: A, e, B, rfl, he, hB⟩
    · have hx : p x = true := by
        obtain ⟨y, hy, hpy⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hpy
        · exact absurd ⟨y, hy, hpy⟩ hL
      refine ⟨[], x, L, rfl, hx, fun y hy => ?_⟩
      cases hpy : p y
      · rfl
      · exact absurd ⟨y, hy, hpy⟩ hL

theorem filter_keep {α : Type} (k : α → Nat) (t u : Nat) (l : List α) :
    (l.filter fun x => k x == t).filter (fun x => k x == u) =
      if u = t then l.filter (fun x => k x == t) else [] := by
  rw [List.filter_filter]
  split
  · next hu => subst hu; congr 1; funext x; simp
  · next hu =>
    rw [List.filter_eq_nil_iff]
    intro x _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    omega

theorem filter_drop {α : Type} (k : α → Nat) (t u : Nat) (l : List α) :
    (l.filter fun x => !(k x == t)).filter (fun x => k x == u) =
      if u = t then [] else l.filter (fun x => k x == u) := by
  rw [List.filter_filter]
  split
  · next hu =>
    subst hu
    rw [List.filter_eq_nil_iff]
    intro x _ h
    simp at h
  · next hu =>
    congr 1; funext x
    by_cases hx : k x = u <;> simp [hx, hu]

/-! ## Threads of restrictions -/

theorem thr_restrict (G : Graph Md X V O) (n : Nat → Nat) (t : Nat) :
    (G.restrict n).thr[t]?.getD [] = (G.thr[t]?.getD []).take (n t) := by
  simp only [Graph.restrict, List.getElem?_mapIdx]
  cases G.thr[t]? <;> simp

theorem thr_dropLast_self (G : Graph Md X V O) (t : Nat) :
    (G.dropLast t).thr[t]?.getD [] = (G.thr[t]?.getD []).dropLast := by
  simp [Graph.dropLast, thr_restrict, Graph.lensDrop, Graph.len_eq, List.dropLast_eq_take]

theorem thr_dropLast_other (G : Graph Md X V O) {t u : Nat} (h : u ≠ t) :
    (G.dropLast t).thr[u]?.getD [] = G.thr[u]?.getD [] := by
  simp [Graph.dropLast, thr_restrict, Graph.lensDrop, h, Graph.len_eq]

theorem thr_empty {G : Graph Md X V O} (h : G.size = 0) (t : Nat) : G.thr[t]?.getD [] = [] := by
  cases ht : G.thr[t]? with
  | none => rfl
  | some l =>
    cases l with
    | nil => rfl
    | cons a l =>
      exfalso
      apply Graph.size_eq_zero h ⟨t, 0⟩
      simp [Graph.mem, Graph.lab, ht]

/-! ## The construction makes the log image prefix-reachable -/

/-- **Induction on the construction**: every log that fits a built graph has a re-interleaving
all of whose prefixes some consistent graph fits. -/
theorem built_reach (m : GraphModel Md X V O) (lab : E → Option (Lab Md X V O)) (tid : E → Nat)
    {G : Graph Md X V O} (hb : Built m G) :
    ∀ L, Fits lab tid L G → ∃ L', SameThreads tid L L' ∧ ∀ n, LogCons lab tid m (L'.take n) := by
  induction hb with
  | empty hs hw hc =>
    intro L hf
    refine ⟨L, fun _ => rfl, fun n => ⟨_, fun t => ?_, hw, hc⟩⟩
    have h1 : sigThr lab tid L t = [] := by rw [← hf t, thr_empty hs]
    have h2 := sig_append lab tid (L.take n) (L.drop n) t
    rw [List.take_append_drop, h1] at h2
    rw [thr_empty hs]
    exact (List.append_eq_nil_iff.1 h2.symm).1.symm
  | @add G t ht _ _ hw hc ih =>
    intro L hf
    -- the last labelled event of thread `t`
    let p : E → Bool := fun x => tid x == t && (lab x).isSome
    have hex : ∃ x ∈ L, p x = true := by
      refine Classical.byContradiction fun hn => ?_
      have hnil : sigThr lab tid L t = [] := (sig_nil_iff lab tid L t).2 fun x hx hxt => by
        cases hl : lab x with
        | none => rfl
        | some l => exact absurd ⟨x, hx, by simp [p, hxt, hl]⟩ hn
      have hlen := Graph.len_eq (G := G) t
      rw [hf t, hnil] at hlen
      simp at hlen; omega
    obtain ⟨Al, e, B, rfl, he, hB⟩ := split_last p L hex
    simp only [p, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at he
    obtain ⟨het, ℓ, hℓ⟩ := he
    have hBnone : ∀ x ∈ B, tid x = t → lab x = none := fun x hx hxt => by
      have := hB x hx
      simp only [p, hxt, beq_self_eq_true, Bool.true_and] at this
      cases hl : lab x with
      | none => rfl
      | some l => rw [hl] at this; cases this
    let Bo := B.filter fun x => !(tid x == t)
    let Bt := B.filter fun x => tid x == t
    have sigB_t : sigThr lab tid B t = [] := (sig_nil_iff lab tid B t).2 hBnone
    have sige : ∀ u, sigThr lab tid [e] u = if u = t then [ℓ] else [] := by
      intro u
      simp only [sigThr, projThr, List.filter_cons, List.filter_nil, het]
      by_cases hu : u = t
      · subst hu; simp [hℓ]
      · have : (t == u) = false := by simp [Ne.symm hu]
        simp [this, hu]
    have sigBo : ∀ u, sigThr lab tid Bo u = sigThr lab tid B u := by
      intro u
      by_cases hu : u = t
      · subst hu
        rw [sigB_t]
        simp only [sigThr, projThr, Bo]
        rw [filter_drop tid u u B, ite_eq_left rfl]; rfl
      · simp only [sigThr, projThr, Bo]
        rw [filter_drop tid t u B, ite_eq_right hu]
    have sigBt : ∀ (D : List E), (∀ x ∈ D, x ∈ Bt) → ∀ u, sigThr lab tid D u = [] := by
      intro D hD u
      refine (sig_nil_iff lab tid D u).2 fun x hx hxu => ?_
      have hxB := hD x hx
      simp only [Bt, List.mem_filter, beq_iff_eq] at hxB
      exact hBnone x hxB.1 hxB.2
    -- the rest fits `G.dropLast t`
    have hf₀ : Fits lab tid (Al ++ Bo) (G.dropLast t) := by
      intro u
      have hL := hf u
      rw [sig_append, sig_cons, sige] at hL
      rw [sig_append, sigBo]
      by_cases hu : u = t
      · subst hu
        rw [thr_dropLast_self, hL, ite_eq_left rfl, sigB_t]; simp
      · rw [thr_dropLast_other G hu, hL, ite_eq_right hu]; simp
    obtain ⟨L₀', hs₀, hp₀⟩ := ih (Al ++ Bo) hf₀
    refine ⟨L₀' ++ e :: Bt, fun u => ?_, fun n => ?_⟩
    · -- the same events on every thread, in the same order
      have h0 := hs₀ u
      simp only [projThr, List.filter_append, List.filter_cons] at h0 ⊢
      rw [← h0]
      by_cases hu : u = t
      · subst hu
        simp only [het, beq_self_eq_true, ↓reduceIte, List.append_assoc]
        rw [filter_drop tid u u B, ite_eq_left rfl]
        simp only [Bt, List.nil_append]
        rw [filter_keep tid u u B, ite_eq_left rfl]
      · have hne : ¬ (tid e == u) = true := by simp [het, Ne.symm hu]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
        rw [filter_drop tid t u B, ite_eq_right hu]
        simp only [Bt]
        rw [filter_keep tid t u B, ite_eq_right hu, List.append_nil]
    · -- each prefix: a prefix of `L₀'`, or the labels of `G`
      by_cases hn : n ≤ L₀'.length
      · rw [List.take_append_of_le_length hn]; exact hp₀ n
      · obtain ⟨j, rfl⟩ : ∃ j, n = L₀'.length + (j + 1) := ⟨n - L₀'.length - 1, by omega⟩
        rw [List.take_append, List.take_of_length_le (by omega),
          show L₀'.length + (j + 1) - L₀'.length = j + 1 by omega, List.take_succ_cons]
        refine ⟨G, fun u => ?_, hw, hc⟩
        have h1 : sigThr lab tid (L₀' ++ e :: Bt.take j) u =
            sigThr lab tid (Al ++ Bo) u ++ sigThr lab tid [e] u := by
          rw [sig_append, sig_cons, ← sig_of_sameThreads lab tid hs₀ u,
            sigBt (Bt.take j) (fun x hx => List.mem_of_mem_take hx) u, List.append_nil]
        have h2 : G.thr[u]?.getD [] =
            sigThr lab tid Al u ++ sigThr lab tid [e] u ++ sigThr lab tid B u := by
          rw [hf u, sig_append, sig_cons, List.append_assoc]
        rw [h1, h2, sig_append, sigBo, sige]
        by_cases hu : u = t
        · subst hu; rw [ite_eq_left rfl, sigB_t]; simp
        · rw [ite_eq_right hu]; simp

/-- **The log image of a prefix-closed porf-acyclic graph model is prefix-reachable**. -/
theorem logCons_prefixReachable (m : GraphModel Md X V O) [m.PrefixClosed] [m.PorfAcyclic]
    (lab : E → Option (Lab Md X V O)) (tid : E → Nat) : PrefixReachable tid (LogCons lab tid m) :=
  fun L ⟨G, hf, hw, hc⟩ => built_reach m lab tid ((built_iff G).2 ⟨hw, hc⟩) L hf

end FVM.Concurrency
