import FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs
import FVM.Tests.Memory.Binding.DRF.LockToy
import FVM.Tests.Memory.Binding.DRF.PoOrdered

/-!
# DRF-SC by program order for a program's runs: a write, then a spawn

`Binding.drfSc_of_shape` (`FVM.Libraries.Memory.Binding.DRF.PoOrderedLogs`) applied to the logs of
a program's runs (`Binding.RunLog`), not to a hand-written set of logs.

* **The program** (`pubProg`, in the toy language of `FVM.Tests.Memory.Binding.DRF.LockToy`): the
  main thread writes `x := 1` plainly, then spawns thread `1`, which reads `x`. Its one conflicting
  pair, the write and the read, is ordered by program order through the spawn edge.
* **The binding** (`bP m`): the toy's guessing memory over a model `m`, with no race rule. The runs
  do not read the model, so one run invariant (`Inv`, `inv_reach`) serves every model: a run's log
  labels the main thread with a prefix of `x := 1`, spawn `1`, and thread `1` with nothing or, after
  the spawn, one read of `x` of any value (`Inv.labs`); no run faults (`no_perr`).
* **The shape** (`run_shape`, `scShape_of_lab`): a log that is well formed, takes its sources'
  values and sources every read has the label function of one of four well-formed SC graphs
  (`scShapes`, decided by `scShapes_ok`); its read, if any, reads `1`, since the write is the only
  one (`read_one`). Its labels have no causal edge, so acyclic `po ∪ cau` follows from the SC
  graph's acyclic program order.
* **DRF-SC for the program's runs**, under coherence-only in its SC-per-location formulation
  (`pub_drfSc_coh`, through `Graph.CommPo.of_locCat`) and under RC11 (`pub_drfSc_rc11`, through
  `Graph.CommPo.of_rc11`): when the SC executions of the runs' label functions are race-free by
  program order, every log consistent as a whole is race-free by program order, has communication
  along it, and is SC. They are (`pub_scFree`: an SC graph with a run's labels has an SC shape's,
  each race-free by program order), so every consistent run is (`pub_sc_coh`, `pub_sc_rc11`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.PoOrderedProg

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check (mkG wfB wfB_iff checkB coOf cons_of_check)
open FVM.Tests.Memory.Binding.DRF.PoOrdered (poOrderedChk poOrdered_of_check)
open FVM.Tests.Memory.Binding.DRF.LockToy (MReq MOp MAM macc bM bR Lg labsAt labsAt_append graph_lab
  labsAt_evs labsAt_own sk step_act no_perr runLog_reach)

/-! ## The program and its bindings -/

/-- **The toy bound to a model `m`**: the guessing memory of `LockToy.bM`, with no race rule. -/
abbrev bP (m : SplitModel Mo Nat Nat Empty) : Binding MReq Empty Empty Mo Nat Nat Empty :=
  { bM with model := m, rule := RaceRule.none }

/-- The controls: the main thread before its `n`-th step; thread `1` before its read; done. -/
inductive PCtl where
  /-- the main thread before its `n`-th step -/
  | root (n : Nat)
  /-- thread `1` before its read -/
  | kid
  /-- done -/
  | fin

/-- **The program's steps**: the main thread writes `x := 1` plainly, spawns thread `1` and
finishes; thread `1` reads `x` and finishes. -/
def pstep : PCtl → Act MReq PCtl Nat
  | .root 0 => .req (.write .na 0 1) fun _ => .root 1
  | .root 1 => .spawn .kid fun _ => .root 2
  | .root _ => .done 0
  | .kid => .req (.read .na 0) fun _ => .fin
  | .fin => .done 0

/-- **The program**: every thread steps by its control. -/
def pubProg : RProg MReq PCtl Nat := ⟨fun _ => pstep⟩

theorem pub_noJoin : ∀ i c t kk, pubProg.step i c ≠ .join t kk := by
  intro i c t kk h
  simp only [pubProg] at h
  rcases c with (_ | _ | n) | _ | _ <;> simp [pstep] at h

/-- the main thread's labels: `x := 1`, spawn `1` -/
def rootL : List L := [.wr .na 0 1, .spawn 1]

theorem enc_root : Tid.enc [] = 0 := rfl
theorem enc_kid : Tid.enc [0] = 1 := rfl

/-! ## The run invariant -/

section Runs
variable {m : SplitModel Mo Nat Nat Empty}

/-- a configuration of the program over `bP m` -/
abbrev Cf (m : SplitModel Mo Nat Nat Empty) := Cfg (bP m).TSt (bP m).LMem Empty PCtl Nat

/-- a thread's status and count of spawns -/
abbrev SN (m : SplitModel Mo Nat Nat Empty) := Option (Status (bP m).LMem PCtl Nat × Nat)

/-- thread `t`'s status and count of spawns in `k` -/
abbrev S (k : Cf m) (t : Tid) : SN m := sk (k.get t)

theorem labsAt_evsP {β : Type} (i : Tid) (o : MOp β) (u : Unit) (v : β) (u' : Unit) (n : Nat) :
    labsAt ((bP m).evs i o u v u') n = if Tid.enc i = n then (macc o u v u').map bR.alab else [] :=
  labsAt_evs i o u v u' n

theorem mem_evsP {β : Type} {i : Tid} {o : MOp β} {u : Unit} {v : β} {u' : Unit}
    {x : Ev Empty (Access Nat Nat MAM)} (hx : x ∈ (bP m).evs i o u v u') : x.1 = i := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; rfl

/-- **The main thread**: before its `n`-th step (`n ≤ 2`), or finished after its two; it spawned
`n - 1` threads; its labels are the first `n` of `rootL`. -/
def RootOk (s : SN m) (ls : List L) : Prop :=
  ∃ n, n ≤ 2 ∧ (s = some (.run (.root n), n - 1) ∨ n = 2 ∧ ∃ r, s = some (.done r, 1)) ∧
    ls = rootL.take n

/-- **Thread `1`**: before its read with no label, or after it with one read of `x`. -/
def KidOk (s : SN m) (ls : List L) : Prop :=
  s = some (.run .kid, 0) ∧ ls = [] ∨
    ∃ v, (s = some (.run .fin, 0) ∨ ∃ r, s = some (.done r, 0)) ∧ ls = [.rd .na 0 v]

/-- **The run invariant**: the log's events are of the main thread and its child; no other thread
exists; the main thread's labels are what its control says; the child does not exist yet and has
no label, or the main thread spawned it and its labels are what its control says. -/
structure Inv (k : Cf m) (H : Lg) : Prop where
  tids : ∀ x ∈ H, x.1 = [] ∨ x.1 = [0]
  other : ∀ t, t ≠ [] → t ≠ [0] → S k t = none
  root : RootOk (S k []) (labsAt H 0)
  kid : S k [0] = none ∧ labsAt H 1 = [] ∨ labsAt H 0 = rootL ∧ KidOk (S k [0]) (labsAt H 1)

theorem inv_init : Inv ((bP m).initCfg (.root 0) : Cf m) [] := by
  have hget : ∀ t, ((bP m).initCfg (.root 0) : Cf m).get t =
      if t = [] then some { id := [], st := ⟨⟨(), []⟩, 0⟩, status := .run (.root 0) }
      else none := by
    intro t
    by_cases h : t = []
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      simp only [Binding.initCfg, Cfg.init, Cfg.get, List.find?_cons, List.find?_nil]
      have : ¬ ((Tid.root == t) = true) := fun h' => h (beq_iff_eq.mp h').symm
      simp only [this]
  refine ⟨by simp, fun t h0 _ => by simp [S, sk, hget, h0], ⟨0, by omega, .inl ?_, rfl⟩,
    .inl ⟨by simp [S, sk, hget], rfl⟩⟩
  simp [S, sk, hget]

/-- No status a thread's description admits is blocked. -/
def Live (s : SN m) : Prop := ∀ st n, s = some (st, n) → ∀ w, st ≠ .blocked w

theorem RootOk.live {s : SN m} {ls : List L} (h : RootOk s ls) : Live s := by
  rintro st n hs w rfl
  obtain ⟨n', -, h | ⟨-, r, h⟩, -⟩ := h <;> rw [hs] at h <;> simp at h

theorem KidOk.live {s : SN m} {ls : List L} (h : KidOk s ls) : Live s := by
  rintro st n hs w rfl
  obtain ⟨h, -⟩ | ⟨v, h | ⟨r, h⟩, -⟩ := h <;> rw [hs] at h <;> simp at h

/-- **No thread of a configuration with the invariant is blocked.** -/
theorem Inv.live {k : Cf m} {H : Lg} (hI : Inv k H) :
    ∀ t u, k.get t = some u → ∀ w, u.status ≠ .blocked w := by
  intro t u hu w hw
  have hs : S k t = some (u.status, u.kids) := by simp [S, sk, hu]
  by_cases h0 : t = []
  · subst h0; exact hI.root.live _ _ hs w hw
  by_cases h1 : t = [0]
  · subst h1
    rcases hI.kid with ⟨h, -⟩ | ⟨-, h⟩
    · rw [hs] at h; cases h
    · exact h.live _ _ hs w hw
  rw [hI.other t h0 h1] at hs; cases hs

/-- **A move of thread `i` that changes its status only** keeps the invariant if the thread's new
description holds, and the main thread logs nothing once it spawned. -/
theorem inv_move {k k' : Cf m} {H l : Lg} {i : Tid} {s₀ s' : Status (bP m).LMem PCtl Nat}
    {n : Nat} (hI : Inv k H) (hi : i = [] ∨ i = [0]) (hS : S k i = some (s₀, n))
    (hl : ∀ x ∈ l, x.1 = i) (hk : ∀ t, S k' t = if t = i then some (s', n) else S k t)
    (hroot : i = [] → RootOk (some (s', n)) (labsAt H 0 ++ labsAt l 0) ∧
      (labsAt H 0 = rootL → labsAt l 0 = []))
    (hkid : i = [0] → KidOk (some (s', n)) (labsAt H 1 ++ labsAt l 1)) :
    Inv k' (H ++ l) := by
  have hlab : ∀ t, t ≠ i → labsAt l (Tid.enc t) = [] := fun t ht =>
    labsAt_own hl fun h => ht (Tid.enc_inj h).symm
  have hS' : ∀ t, t ≠ i → S k' t = S k t := fun t ht => by rw [hk t, ite_eq_right ht]
  refine ⟨fun x hx => ?_, fun t h0 h1 => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hI.tids x hx
    · rw [hl x hx]; exact hi
  · rw [hS' t (by rintro rfl; rcases hi with rfl | rfl <;> contradiction)]
    exact hI.other t h0 h1
  · simp only [labsAt_append]
    rcases hi with rfl | rfl
    · rw [hk [], ite_eq_left rfl]; exact (hroot rfl).1
    · rw [hS' [] (by simp), show labsAt l 0 = [] from hlab [] (by simp), List.append_nil]
      exact hI.root
  · simp only [labsAt_append]
    rcases hi with rfl | rfl
    · rw [hS' [0] (by simp), show labsAt l 1 = [] from hlab [0] (by simp), List.append_nil]
      rcases hI.kid with h | ⟨h0, hk0⟩
      · exact .inl h
      · exact .inr ⟨by rw [h0, (hroot rfl).2 h0, List.append_nil], hk0⟩
    · rw [show labsAt l 0 = [] from hlab [] (by simp), List.append_nil, hk [0], ite_eq_left rfl]
      rcases hI.kid with ⟨h, -⟩ | ⟨h0, -⟩
      · rw [hS] at h; cases h
      · exact .inr ⟨h0, hkid rfl⟩

/-- **The main thread's spawn** keeps the invariant. -/
theorem inv_spawn {k k' : Cf m} {H : Lg} (hI : Inv k H)
    (hS : S k [] = some (.run (.root 1), 0))
    (hk : ∀ t, S k' t = if t = [] then some (.run (.root 2), 1)
      else (S k t).or (if t = [0] then some (.run .kid, 0) else none)) :
    Inv k' (H ++ [([], .spawn [0])]) := by
  obtain ⟨n, -, hrs, hls⟩ := hI.root
  rw [hS] at hrs
  replace hrs := hrs.resolve_right fun ⟨_, r, h⟩ => by cases h
  simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq, PCtl.root.injEq] at hrs
  obtain ⟨rfl, -⟩ := hrs
  obtain ⟨hnone, hl1⟩ : S k [0] = none ∧ labsAt H 1 = [] :=
    hI.kid.resolve_right fun ⟨h, _⟩ => by rw [hls] at h; simp [rootL] at h
  have hl0 : labsAt (H ++ [([], .spawn [0])]) 0 = rootL := by
    rw [labsAt_append, hls]; rfl
  refine ⟨fun x hx => ?_, fun t h0 h1 => ?_, ⟨2, Nat.le_refl 2, .inl ?_, ?_⟩,
    .inr ⟨hl0, .inl ⟨?_, ?_⟩⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hI.tids x hx
    · simp at hx; subst hx; exact .inl rfl
  · rw [hk t, ite_eq_right h0, ite_eq_right h1, hI.other t h0 h1]; rfl
  · rw [hk [], ite_eq_left rfl]
  · rw [hl0]; rfl
  · rw [hk [0], ite_eq_right (by simp), hnone, ite_eq_left rfl]; rfl
  · rw [labsAt_append, hl1]; rfl

/-- **A move keeps the invariant**: the main thread's write, spawn and finish; the child's read and
finish. -/
theorem inv_step {k k' : Cf m} {H l : Lg} {i : Tid} {po : POrc}
    {pick : {β : Type} → (q : MReq β) → Nat → (bP m).D.Ch q}
    (hI : Inv k H) (h : MoveOk ((bP m).prog pubProg pick) po k i l k') : Inv k' (H ++ l) := by
  obtain ⟨th, hth, hc⟩ := step_act h
  obtain ⟨c, hst, hm⟩ := hc.resolve_right fun ⟨w, hw⟩ => hI.live i th hth w hw
  have hS : S k i = some (.run c, th.kids) := by simp [S, sk, hth, hst]
  have hid : th.id = i := Cfg.get_id hth
  by_cases h0 : i = []
  · subst h0
    have hnext : th.next = [th.kids] := by simp [Thr.next, hid, Tid.child]
    obtain ⟨n, hn2, hrs, hls⟩ := hI.root
    rw [hS] at hrs
    replace hrs := hrs.resolve_right fun ⟨_, r, h⟩ => by cases h
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hrs
    obtain ⟨rfl, hkids⟩ := hrs
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · obtain ⟨ch, v, m', -, rfl, hk⟩ := hm
      refine inv_move hI (.inl rfl) hS (fun x hx => mem_evsP hx) hk
        (fun _ => ⟨⟨1, by omega, .inl (by simp [hkids]), ?_⟩, fun h => ?_⟩) (fun h => by cases h)
      · rw [hls, labsAt_evsP, ite_eq_left enc_root]; rfl
      · rw [hls] at h; simp [rootL] at h
    · obtain ⟨rfl, hk⟩ := hm
      have hk0 : th.kids = 0 := by omega
      simp only [hnext, hk0] at hk
      rw [hnext, hk0]
      exact inv_spawn hI (by rw [hS, hk0]) hk
    · obtain ⟨rfl, hk⟩ := hm
      exact inv_move hI (.inl rfl) hS (by simp) hk
        (fun _ => ⟨⟨2, Nat.le_refl 2, .inr ⟨rfl, 0, by simp [hkids]⟩, by rw [hls]; rfl⟩,
          fun _ => rfl⟩) (fun h => by cases h)
  obtain rfl : i = [0] := by
    by_cases h1 : i = [0]
    · exact h1
    · have := hI.other i h0 h1
      rw [hS] at this; cases this
  rcases hI.kid with ⟨hn, -⟩ | ⟨-, hc⟩
  · rw [hS] at hn; cases hn
  rcases hc with ⟨hs, hls⟩ | ⟨v, hs | ⟨r, hs⟩, hls⟩ <;> rw [hS] at hs
  · -- the read
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    obtain ⟨⟨a, s⟩, v, m', hr, rfl, hk⟩ := hm
    cases hr
    refine inv_move hI (.inr rfl) hS (fun x hx => mem_evsP hx) hk (fun h => by cases h)
      (fun _ => .inr ⟨a, .inl (by simp [hkids]), ?_⟩)
    rw [hls, labsAt_evsP, ite_eq_left enc_kid]; rfl
  · -- the finish
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    obtain ⟨rfl, hk⟩ := hm
    exact inv_move hI (.inr rfl) hS (by simp) hk (fun h => by cases h)
      (fun _ => .inr ⟨v, .inr ⟨0, by simp [hkids]⟩, by rw [hls]; rfl⟩)
  · simp at hs

theorem inv_reach {po : POrc} {pick : {β : Type} → (q : MReq β) → Nat → (bP m).D.Ch q} {H : Lg}
    {k : Cf m} (h : Reach ((bP m).prog pubProg pick) po ((bP m).initCfg (.root 0)) H k) :
    Inv k H := by
  induction h with
  | refl => exact inv_init
  | tail _ hs ih => exact inv_step ih hs

/-- **The logs of the program's runs keep the invariant**: no run faults, so a log is a pool
run's. -/
theorem inv_of_runLog {pick : {β : Type} → (q : MReq β) → Nat → (bP m).D.Ch q} {L : Lg}
    (h : (bP m).RunLog pubProg pick (.root 0) L) : ∃ k : Cf m, Inv k L := by
  obtain ⟨po, k, hr⟩ := runLog_reach (fun _ _ _ hr _ _ _ _ =>
    no_perr pub_noJoin (inv_reach hr).live) h
  exact ⟨k, inv_reach hr⟩

end Runs

/-! ## The labels of a run -/

section Labels
variable {m : SplitModel Mo Nat Nat Empty}

/-- **A run's graph is labelled by its two threads' labels**, read as a graph from lists. -/
theorem lab_eq_mkG {k : Cf m} {H : Lg} (hI : Inv k H) (rfL coL : List (Eid × Eid)) :
    ((bP m).graph H).lab = (mkG [labsAt H 0, labsAt H 1] rfL coL).lab := by
  funext e
  rw [show ((bP m).graph H).lab e = (bR.graph H).lab e from rfl, graph_lab]
  obtain ⟨t, x⟩ := e
  show (labsAt H t)[x]? = [labsAt H 0, labsAt H 1][t]?.bind (·[x]?)
  rcases t with _ | _ | t
  · rfl
  · rfl
  · have : labsAt H (t + 2) = [] := by
      rw [labsAt, List.filterMap_eq_nil_iff]
      intro y hy
      rcases hI.tids y hy with h | h <;> rw [ite_eq_right] <;> rw [h]
      · show 0 ≠ t + 2; omega
      · show 1 ≠ t + 2; omega
    simp [this]

theorem mem_of_lab {l₀ l₁ : List L} {rfL coL : List (Eid × Eid)} {e : Eid} {l : L}
    (h : (mkG [l₀, l₁] rfL coL).lab e = some l) : l ∈ l₀ ∨ l ∈ l₁ := by
  obtain ⟨t, x⟩ := e
  rcases t with _ | _ | t
  · exact .inl (List.mem_of_getElem? (show l₀[x]? = some l from h))
  · exact .inr (List.mem_of_getElem? (show l₁[x]? = some l from h))
  · simp [mkG, Graph.lab] at h

/-- **The labels of a log with the invariant**: the main thread's are a prefix of `rootL`, and
thread `1` has no label, or one read of `x` after the main thread's two. -/
theorem Inv.labs {k : Cf m} {H : Lg} (hI : Inv k H) :
    (labsAt H 0 = [] ∨ labsAt H 0 = [.wr .na 0 1] ∨ labsAt H 0 = rootL) ∧ labsAt H 1 = [] ∨
      labsAt H 0 = rootL ∧ ∃ v, labsAt H 1 = [.rd .na 0 v] := by
  rcases hI.kid with ⟨-, h1⟩ | ⟨h0, ⟨-, h1⟩ | ⟨v, -, h1⟩⟩
  · obtain ⟨n, hn, -, hls⟩ := hI.root
    refine .inl ⟨?_, h1⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> rw [hls]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · exact .inl ⟨.inr (.inr h0), h1⟩
  · exact .inr ⟨h0, v, h1⟩

/-- **The labels of a run's graph** are the write, the spawn and reads of `x`. -/
theorem Inv.lab_cases {k : Cf m} {H : Lg} (hI : Inv k H) {e : Eid} {l : L}
    (h : ((bP m).graph H).lab e = some l) :
    l = .wr .na 0 1 ∨ l = .spawn 1 ∨ ∃ v, l = .rd .na 0 v := by
  rw [lab_eq_mkG hI [] []] at h
  rcases mem_of_lab h with h | h
  · obtain ⟨n, -, -, hls⟩ := hI.root
    rw [hls] at h
    have := List.mem_of_mem_take h
    simp only [rootL, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rcases hI.kid with ⟨-, h1⟩ | ⟨-, ⟨-, h1⟩ | ⟨v, -, h1⟩⟩ <;> rw [h1] at h
    · cases h
    · cases h
    · exact .inr (.inr ⟨v, List.mem_singleton.mp h⟩)

/-- **A run's graph has no causal edge**: its spawn synchronises. -/
theorem Inv.cau_none {k : Cf m} {H : Lg} (hI : Inv k H) (a b : Eid) :
    ¬ ((bP m).graph H).cau a b := by
  rintro ⟨la, lb, ha, hb, he⟩
  rcases hI.lab_cases ha with rfl | rfl | ⟨v, rfl⟩ <;>
    rcases hI.lab_cases hb with rfl | rfl | ⟨v', rfl⟩ <;> simp [Lab.cauEdge] at he

end Labels

/-! ## The shape of a consistent log -/

/-- **The read reads `1`**: in a well-formed graph with the program's labels that takes its sources'
values and sources every read, the read's source is a write, and the only one is `x := 1`. -/
theorem read_one {G : Gr} {v : Nat} (hlab : G.lab = (mkG [rootL, [.rd .na 0 v]] [] []).lab)
    (hW : G.Wf) (hval : G.ValOk) (hsrc : Sourceless.forbidden.ok G) : v = 1 := by
  have hr : G.isR ⟨1, 0⟩ := ⟨.rd .na 0 v, by rw [hlab]; rfl, rfl⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsrc _ hr)
  obtain ⟨-, ⟨l, hl, hlw⟩, -⟩ := hW.rf_dom _ _ hw
  have hv := hval _ _ hw
  rw [hlab] at hl hv
  obtain ⟨t, x⟩ := w
  obtain ⟨rfl, rfl⟩ : t = 0 ∧ x = 0 := by
    rcases t with _ | _ | t <;> rcases x with _ | _ | x <;>
      simp [mkG, Graph.lab, rootL] at hl <;> subst hl <;> simp_all [Lab.isW]
  exact Option.some.inj hv

/-- Graphs with one label function have one shape: program order, writes and locations are read
off the labels. -/
theorem sameShape_of_lab {H G : Gr} (h : H.lab = G.lab) : H.SameShape G := by
  refine ⟨fun a b => ?_, fun e => ?_, fun e => ?_⟩
  · unfold Graph.po Graph.poStep; rw [h]
  · unfold Graph.isW Graph.has; rw [h]
  · unfold Graph.loc?; rw [h]

/-- **Acyclic `po ∪ cau` from an SC graph of one shape**, with no causal edge. -/
theorem acyclic_of_shape {G H : Gr} (hsh : H.SameShape G)
    (hsc : (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden H) (hcau : ∀ a b, ¬ G.cau a b) :
    Acyclic (Rel.union G.po G.cau) := by
  have hpo : Acyclic H.po := Acyclic.mono SC.po_sub_ord (SC.acyclic_of_cons hsc)
  refine Acyclic.mono (s := H.po) (fun a b h => ?_) hpo
  rcases h with h | h
  · exact (hsh.1 a b).mpr h
  · exact (hcau a b h).elim

/-- **The SC shapes**: thread `0`'s labels, thread `1`'s, and reads-from: no label, the write,
the write and the spawn, and with the read of `1` from the write. -/
def scShapes : List (List L × List L × List (Eid × Eid)) :=
  [([], [], []), ([.wr .na 0 1], [], []), (rootL, [], []),
    (rootL, [.rd .na 0 1], [(⟨1, 0⟩, ⟨0, 0⟩)])]

/-- the graph of a shape -/
abbrev shapeG (s : List L × List L × List (Eid × Eid)) : Gr := mkG [s.1, s.2.1] s.2.2 []

/-- **Each SC shape is a well-formed SC graph**, every read with a source, race-free by program
order. -/
theorem scShapes_ok : ∀ s ∈ scShapes, wfB [s.1, s.2.1] s.2.2 [] = true ∧
    checkB (shapeG s) (shapeG s) (coOf []) (shapeG s).events .forbidden SC.cat = true ∧
    poOrderedChk [s.1, s.2.1] s.2.2 [] = (true, true) := by
  decide +kernel

section Shape
variable {m : SplitModel Mo Nat Nat Empty}

/-- **The SC shape of a graph with a run's labels**: a well-formed graph with the label function
of a log with the invariant, which takes its sources' values and sources every read, has the labels
of an SC shape. -/
theorem scShape_of_lab {k : Cf m} {L : Lg} (hI : Inv k L) {G : Gr}
    (hG : G.lab = ((bP m).graph L).lab) (hW : G.Wf) (hval : G.ValOk)
    (hsrc : Sourceless.forbidden.ok G) : ∃ s ∈ scShapes, G.lab = (shapeG s).lab := by
  obtain ⟨s, hs, h0, h1⟩ : ∃ s ∈ scShapes, labsAt L 0 = s.1 ∧ labsAt L 1 = s.2.1 := by
    rcases hI.labs with ⟨h0 | h0 | h0, h1⟩ | ⟨h0, v, h1⟩
    · exact ⟨_, .head _, h0, h1⟩
    · exact ⟨_, .tail _ (.head _), h0, h1⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), h0, h1⟩
    · have hl := lab_eq_mkG hI [] []
      rw [h0, h1] at hl
      obtain rfl := read_one (hG.trans hl) hW hval hsrc
      exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h0, h1⟩
  have hl := lab_eq_mkG hI s.2.2 []
  rw [h0, h1] at hl
  exact ⟨s, hs, hG.trans hl⟩

/-- **The shape of a consistent log of the program's runs** (the `hshape` of
`Binding.drfSc_of_shape`), with acyclic `po ∪ cau`: a log of `RunLog` that is well formed, takes
its sources' values and sources every read has the shape of a well-formed SC graph whose labels are
its own. -/
theorem run_shape {pick : {β : Type} → (q : MReq β) → Nat → (bP m).D.Ch q} {L : Lg}
    (hL : (bP m).RunLog pubProg pick (.root 0) L) (hW : ((bP m).graph L).Wf)
    (hval : ((bP m).graph L).ValOk) (hsrc : Sourceless.forbidden.ok ((bP m).graph L)) :
    (∃ H : Gr, (bP m).LogLabs ((bP m).RunLog pubProg pick (.root 0)) H.lab ∧ H.Wf ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden H ∧ H.SameShape ((bP m).graph L)) ∧
    Acyclic (Rel.union ((bP m).graph L).po ((bP m).graph L).cau) := by
  obtain ⟨k, hI⟩ := inv_of_runLog hL
  obtain ⟨s, hs, hlab⟩ := scShape_of_lab hI rfl hW hval hsrc
  obtain ⟨hw, hc, -⟩ := scShapes_ok s hs
  have hHsc := cons_of_check hw hc
  have hsh := sameShape_of_lab hlab.symm
  exact ⟨⟨_, ⟨L, hL, hlab⟩, wfB_iff.mp hw, hHsc, hsh⟩, acyclic_of_shape hsh hHsc hI.cau_none⟩

/-- **The SC executions of the program's runs are race-free by program order** (`ScFree`, the
hypothesis of DRF-SC): a well-formed SC graph with a run's labels has the labels of an SC shape,
each race-free by program order, and race freedom by program order reads the labels only. -/
theorem pub_scFree {pick : {β : Type} → (q : MReq β) → Nat → (bP m).D.Ch q} :
    ScFree ((bP m).LogLabs ((bP m).RunLog pubProg pick (.root 0))) .forbidden Graph.PoOrdered := by
  rintro H ⟨L, hL, hlab⟩ hW hsc
  obtain ⟨k, hI⟩ := inv_of_runLog hL
  obtain ⟨s, hs, hl⟩ := scShape_of_lab hI hlab.symm hW hsc.1 hsc.2.1
  obtain ⟨hw, -, hpo⟩ := scShapes_ok s hs
  exact PoOrdered.of_shape (sameShape_of_lab hl.symm) (poOrdered_of_check hw hpo)

end Shape

/-! ## DRF-SC for the program's runs -/

/-- the toy bound to coherence-only in its SC-per-location formulation, every read with a source -/
abbrev bC : Binding MReq Empty Empty Mo Nat Nat Empty :=
  bP (.ofCat .forbidden Coh.locCat fun _ => True)

/-- **DRF-SC by program order for the program's runs under coherence-only**
(`Binding.drfSc_of_shape`, `Graph.CommPo.of_locCat`): when the SC executions of the runs' label
functions are race-free by program order, every log of a run consistent as a whole is race-free by
program order, has communication along it, and is SC. -/
theorem pub_drfSc_coh {pick : {β : Type} → (q : MReq β) → Nat → bC.D.Ch q} :
    bC.DrfSc (bC.RunLog pubProg pick (.root 0)) .forbidden Graph.PoOrdered fun L =>
      (bC.graph L).PoOrdered ∧ (bC.graph L).CommPo ∧
        (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (bC.graph L) :=
  Binding.drfSc_of_shape (c := Coh.locCat)
    (fun _ hL hw => ⟨hw.2.1, (run_shape hL hw.1 hw.2.1.1 hw.2.1.2.1).2,
      CommPo.of_locCat hw.1 hw.2.1⟩)
    fun _ hL hw => (run_shape hL hw.1 hw.2.1.1 hw.2.1.2.1).1

/-- the toy bound to RC11 (C++11 release sequence), every read with a source -/
abbrev bRC : Binding MReq Empty Empty Mo Nat Nat Empty := bP (RC11.split .forbidden RC11.rs11)

/-- **DRF-SC by program order for the program's runs under RC11** (`Binding.drfSc_of_shape`,
`Graph.CommPo.of_rc11`), from the same run invariant, since the runs do not read the model: when
the SC executions of the runs' label functions are race-free by program order, every log of a run
consistent as a whole is race-free by program order, has communication along it, and is SC. -/
theorem pub_drfSc_rc11 {pick : {β : Type} → (q : MReq β) → Nat → bRC.D.Ch q} :
    bRC.DrfSc (bRC.RunLog pubProg pick (.root 0)) .forbidden Graph.PoOrdered fun L =>
      (bRC.graph L).PoOrdered ∧ (bRC.graph L).CommPo ∧
        (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (bRC.graph L) :=
  Binding.drfSc_of_shape (c := RC11.cat RC11.rs11)
    (fun _ hL hw => ⟨hw.2.1, (run_shape hL hw.1 hw.2.1.1 hw.2.1.2.1).2,
      CommPo.of_rc11 hw.1 hw.2.1⟩)
    fun _ hL hw => (run_shape hL hw.1 hw.2.1.1 hw.2.1.2.1).1

/-- **Every consistent run of the program is race-free by program order, with communication along
it, and SC**, under coherence-only: `pub_drfSc_coh` with its hypothesis discharged
(`pub_scFree`). -/
theorem pub_sc_coh {pick : {β : Type} → (q : MReq β) → Nat → bC.D.Ch q} {L : Lg}
    (hL : bC.RunLog pubProg pick (.root 0) L) (hw : bC.WCons L) :
    (bC.graph L).PoOrdered ∧ (bC.graph L).CommPo ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (bC.graph L) :=
  pub_drfSc_coh pub_scFree L hL hw

/-- **Every consistent run of the program is race-free by program order, with communication along
it, and SC**, under RC11 (`pub_drfSc_rc11`, `pub_scFree`). -/
theorem pub_sc_rc11 {pick : {β : Type} → (q : MReq β) → Nat → bRC.D.Ch q} {L : Lg}
    (hL : bRC.RunLog pubProg pick (.root 0) L) (hw : bRC.WCons L) :
    (bRC.graph L).PoOrdered ∧ (bRC.graph L).CommPo ∧
      (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden (bRC.graph L) :=
  pub_drfSc_rc11 pub_scFree L hL hw

end FVM.Tests.Memory.Binding.DRF.PoOrderedProg
