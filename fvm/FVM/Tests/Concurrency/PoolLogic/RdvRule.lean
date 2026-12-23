import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.RdvRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.RdvRule`: values passed at rendezvous

Toy programs of pure steps whose threads pass values through a rendezvous's payloads, proved
with the meeting rule (`RdvPSpec`, the pool logic at `rdvGhost`) for every input and under every
schedule. Nothing is handed in or taken out but pure facts: `pre j t w` says that the payload `w`
is the one the protocol expects and `post j t g` that the gather `g` is the one those payloads
make (`fixedGather`, `fixed_rule`); the values travel in the payloads, and each thread resumes at
its control applied to the meeting's gather (`rdvObligation`).

The main thread is `root`; the rendezvous it creates is its child `0`, and the threads it spawns
after are its children `1`, `2`, …: a specification knows these ids through the count of
creations in the view (`rdvGhost`'s `Fresh`), so the protocol, fixed at the creation, names the
members by thread id.

* **Exchange** (`Exchange`): main creates a strict rendezvous, spawns `A` (child `1`) and `B`
  (child `2`) with inputs `v 0` and `v 1`, and finishes; each meets with member list `[A, B]`,
  bringing its input, and finishes with the other's (`Exchange.a_result`, `Exchange.b_result`);
  no rendezvous fault, `stuck` included (`Exchange.no_bar_fault`).
* **Butterfly** (`Butterfly`), the shape of a butterfly sum reduction: main creates a
  strict rendezvous and spawns four peers (children `1 … 4`) with inputs `v 0 … v 3`; in round
  `k = 0, 1`, every peer meets with all four (the full mask: one member list for both meetings,
  which `RdvProtocol.uniform` allows at a strict rendezvous) and peer `l` adds the payload of
  peer `l xor 2^k`, read off the gather. Every peer ends with `v 0 + v 1 + v 2 + v 3`
  (`Butterfly.peer_result`); no rendezvous fault (`Butterfly.no_bar_fault`).
* **Draw** (`Draw`), payloads that depend on the run: as the exchange, but each worker draws its
  value from its own oracle (below `10`), meets with it, and finishes with the sum of the gather;
  the protocol fixes no payload, only that each is small. Every finished thread ends below `19`
  (`Draw.result_lt`); no rendezvous fault (`Draw.no_bar_fault`).
* **Quit** (`Quit`), a member that ends before a meeting that lists it: main creates a strict
  rendezvous without exit order and spawns `A`, `B`, `C` with inputs `v 0 … v 2`; all three meet
  with member list `[A, B, C]` and keep the gather's sum; then `C` quits and finishes with it,
  while `A` and `B` meet again with the same member list, which `C` does not attend
  (`RdvProtocol.live`), and add that meeting's sum, of their two inputs only. Each thread ends with
  its result whichever of the quit and the two arrivals comes first (`Quit.a_result`,
  `Quit.b_result`, `Quit.c_result`); no rendezvous fault (`Quit.no_bar_fault`).

The programs are also run under a few schedules (`outs`), with the results the theorems give.
-/

namespace FVM.Tests.Concurrency.PoolLogic.RdvRule

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk triple_of_false mem₀_wf)

/-! ## Shared definitions -/

/-- A pure fact, owning nothing. -/
abbrev pf (φ : Prop) : MP := fun r => φ ∧ emp r

/-- The main thread's child `n`: its creation of index `n`. -/
abbrev ch (n : Nat) : Tid := Tid.root.child n

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- Without a shared resource, an assertion with it is the assertion. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- The empty resource is a unit on the right. -/
theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- A rendezvous view over the toy's resources. -/
abbrev RW := RdvView Nat (Nat × Nat) Nat Nat

/-- A thread's view at the rendezvous component, with unit indices: permissions, slots, count of
creations. -/
abbrev RV := RdvV Unit Nat (Nat × Nat) Nat Nat

/-- The rendezvous component over the toy, with unit indices, for controls `K'`. -/
abbrev KG (K' : Type) := rdvGhost (σ := TM) (μ := TM) (E := Nat) (C := K') (R := Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit

/-- A view with no slot. -/
def NoSlot (W : RW) : Prop := ∀ r t, W r t = none

/-- A view with no slot has no meeting ahead. -/
theorem idle_of_noSlot {W : RW} (h : NoSlot W) : W.Idle := fun r t _ _ h' => by
  rw [h r t] at h'; cases h'

/-- **The payload of the first member of `g` other than `i`**, its first number: what a member
of a meeting of two reads of its partner. -/
def other (i : Tid) (g : Gather) : Nat :=
  ((g.find? fun p => p.1 != i).bind fun p => p.2.head?).getD 0

/-- A run of pure facts, owning nothing: every fact, on the empty resource. -/
theorem sepAll_pf {α : Type} (l : List α) (P : α → Prop) (a : Res Nat (Nat × Nat) Nat Nat) :
    sepAll l (fun t => pf (P t)) a ↔ (∀ t ∈ l, P t) ∧ emp a := by
  induction l generalizing a with
  | nil => exact ⟨fun h => ⟨fun _ h' => (List.not_mem_nil h').elim, h⟩, fun h => h.2⟩
  | cons t l ih =>
    constructor
    · rintro ⟨a₁, a₂, hj, ⟨hp, he⟩, h₂⟩
      obtain ⟨hl, he₂⟩ := (ih a₂).1 h₂
      have e₁ : a₁ = Res.emp := he
      subst e₁
      refine ⟨fun u hu => ?_, (Res.Join.emp_left_iff.1 hj).trans he₂⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hp
      · exact hl u hu
    · rintro ⟨hl, he⟩
      have e : a = Res.emp := he
      subst e
      exact ⟨Res.emp, Res.emp, Res.Join.emp_left_iff.2 rfl, ⟨hl t (by simp), rfl⟩,
        (ih Res.emp).2 ⟨fun u hu => hl u (by simp [hu]), rfl⟩⟩

/-- The gather of member list `ms` when each member `t` brings `val t`, in member order. -/
def fixedGather (ms : List Tid) (val : Tid → List Nat) : Gather := ms.map fun u => (u, val u)

/-- **The meeting rule of fixed payloads**: when each member `t` hands in the fact that its payload
is `val t`, owning nothing, each takes out the fact that the meeting gathered `fixedGather ms val`.
A protocol whose payloads are fixed at the rendezvous's creation is this case. -/
theorem fixed_rule {ms : List Tid} {val vals : Tid → List Nat} {a : Res Nat (Nat × Nat) Nat Nat}
    (h : sepAll ms (fun t => pf (vals t = val t)) a) :
    sepAll ms (fun _ => pf (ms.map (fun u => (u, vals u)) = fixedGather ms val)) a := by
  obtain ⟨hv, he⟩ := (sepAll_pf ms _ a).1 h
  exact (sepAll_pf ms _ a).2 ⟨fun _ _ => List.map_congr_left fun u hu => by rw [hv u hu], he⟩

/-- **The results of threads `ts`** when the scheduler-driven run of `p` from `k` under schedule
`sch` stops (`none` for a thread not finished); `[]` if it stops in a fault. -/
def outs {K' : Type} (p : Prog TM TM TErr Nat K' Nat Unit) (k : Cfg TM TM Nat K' Nat)
    (ts : List Tid) (sch : List Nat) : List (Option Nat) :=
  match run p ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k with
  | .ret _ (.ok (), k') => ts.map fun t => (k'.get t).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => []

/-! ### Slots held, under a protocol -/

section Views

variable (π : RdvProtocol Nat (Nat × Nat) Nat Nat)

/-- `W` holds slot `t` of `r` alone, under protocol `π`, at position `p`. -/
def Solo (W : RW) (r t : Tid) (p : Nat) : Prop :=
  W r t = some (π, p) ∧ ∀ r' t', ¬ (r' = r ∧ t' = t) → W r' t' = none

/-- `W` holds the slots `ts` of `r`, under protocol `π`, at position `0`, and nothing else. -/
def Holds (W : RW) (r : Tid) (ts : List Tid) : Prop :=
  ∀ r' t, W r' t = if r' = r ∧ t ∈ ts then some (π, 0) else none

/-- A creator's slots: every slot of the new rendezvous, at position `0`. -/
theorem holds_add {W : RW} (hW : NoSlot W) (r : Tid) : Holds π (W.add r π) r π.slots := by
  intro r' t
  by_cases h : r' = r
  · subst h; simp [RdvView.add]
  · simp [RdvView.add, h, hW r' t]

/-- Holding no slot of `r` is holding none. -/
theorem noSlot_of_holds {W : RW} {r : Tid} (h : Holds π W r []) : NoSlot W := fun r' t => by
  rw [h]; simp

/-- A spawn passing slot `t` of `r`: the gift is part of the view, the parent keeps the others,
and the child holds `t` alone. -/
theorem holds_give {W : RW} {r t : Tid} {ts : List Tid} (hW : Holds π W r (t :: ts))
    (ht : t ∉ ts) :
    (RdvView.empty.set r t (some (π, 0))).Sub W ∧
      Holds π (W.without (RdvView.empty.set r t (some (π, 0)))) r ts ∧
      Solo π (RdvView.empty.set r t (some (π, 0))) r t 0 := by
  refine ⟨fun r' t' y hy => ?_, fun r' t' => ?_, by simp [RdvView.set], fun r' t' h => ?_⟩
  · simp only [RdvView.set, RdvView.empty] at hy
    split at hy
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hy; rw [hW]; simp
    · cases hy
  · simp only [RdvView.without, RdvView.set, RdvView.empty, hW r' t']
    by_cases h1 : r' = r <;> by_cases h2 : t' = t
    · subst h1 h2; simp [ht]
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]
  · show (if r' = r ∧ t' = t then _ else _) = none
    rw [ite_eq_right h]; rfl

/-- A slot alone, past the protocol's last meeting, has no meeting ahead. -/
theorem idle_of_solo {W : RW} {r t : Tid} (hS : Solo π W r t π.meetings) : W.Idle := by
  intro r' t' π' p h ⟨j, hpj, hj, _⟩
  by_cases he : r' = r ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := he
    rw [hS.1] at h; cases h
    omega
  · rw [hS.2 r' t' he] at h; cases h

/-- With a slot alone, the level rule holds at its arrivals. -/
theorem levelOk_of_solo {W : RW} {r t : Tid} {p : Nat} (hS : Solo π W r t p) (lv : Nat) :
    W.LevelOk r t lv :=
  fun r' t' _ _ hne h' _ => by rw [hS.2 r' t' hne] at h'; cases h'

/-- A slot alone, moved to position `p'`. -/
theorem solo_set {W : RW} {r t : Tid} {p : Nat} (hS : Solo π W r t p) (p' : Nat) :
    Solo π (W.set r t (some (π, p'))) r t p' :=
  ⟨by simp [RdvView.set], fun r' t' h => by
    simp only [RdvView.set, ite_eq_right h]; exact hS.2 r' t' h⟩

/-- A slot alone, given up at a quit: no slot left. -/
theorem noSlot_unset {W : RW} {r t : Tid} {p : Nat} (hS : Solo π W r t p) :
    NoSlot (W.set r t none) := fun r' t' => by
  unfold RdvView.set
  by_cases h : r' = r ∧ t' = t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact hS.2 r' t' h

end Views

/-! ## Two threads exchange their inputs -/

namespace Exchange

/-- Thread `A`, main's child `1`. -/
abbrev tA : Tid := ch 1

/-- Thread `B`, main's child `2`. -/
abbrev tB : Tid := ch 2

/-- `A` and `B` are distinct. -/
theorem tA_ne_tB : tA ≠ tB := by decide

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`); a
worker meets at `r` bringing `y` (`w r y`), then finishes with `y` (`wf y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- a worker meets at `r`, bringing `y` -/
  | w (r : Tid) (y : Nat)
  /-- a worker finishes with `y` -/
  | wf (y : Nat)

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a strict
rendezvous, spawns worker `n` (its child `n + 1`) with input `v n`, for `n < 2`, then finishes
with `0`; a worker meets with member list `[A, B]`, bringing its value, and resumes with the
partner's payload. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) true)))
  | _, .ms r n => if n < 2 then .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) else .done 0
  | i, .w r y => .block (.bar (.rdv (.meet r [] [tA, tB] [y] .sync fun g => .wf (other i g))))
  | _, .wf y => .done y

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-- Thread `t`'s input: `A` brings `v 0`, `B` brings `v 1`. -/
def vOf (v : Nat → Nat) (t : Tid) : Nat := if t = tA then v 0 else v 1

/-- What thread `t` ends with: `A` with `B`'s input, `B` with `A`'s, main with `0`. -/
def res (v : Nat → Nat) (t : Tid) : Nat := if t = tA then v 1 else if t = tB then v 0 else 0

/-- What the meeting gathers: each member's input, in member order. -/
def gath (v : Nat → Nat) : Gather := fixedGather [tA, tB] fun t => [vOf v t]

/-- **The exchange's protocol**: members `A` and `B`, one meeting of both, strict and keeping
exit order, each member bringing its input (the fact handed in) and taking out the fact that the
meeting gathered both inputs (`gath`). -/
def proto (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, tB]
  pre _ t w := pf (w = [vOf v t])
  post _ _ g := pf (g = gath v)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the meeting gathers each member's input, in member order; each reads the other's
#guard gath (fun n => n + 10) == [(tA, [10]), (tB, [11])]
#guard other tA (gath fun n => n + 10) == 11
#guard other tB (gath fun n => n + 10) == 10

/-- **What a member reads of the meeting**: its partner's input. -/
theorem other_gather (v : Nat → Nat) {i : Tid} (hi : i = tA ∨ i = tB) :
    other i (gath v) = res v i := by
  rcases hi with rfl | rfl
  · simp [other, gath, fixedGather, vOf, res, tA_ne_tB.symm]
  · simp [other, gath, fixedGather, vOf, res, tA_ne_tB, tA_ne_tB.symm]

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before the creation,
its count is `0` and it holds no slot; having spawned `n` workers, its count is `n + 1` and it
holds the slots of the workers not spawned yet. A worker: it is `A` or `B`, brings its input, and
holds its slot alone before the meeting; after it, its value is its result and no slot has a
meeting ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 2 ∧ V.2.2 = n + 1 ∧ Holds (proto v) V.2.1 r ([tA, tB].drop n)
  | .w r y => (i = tA ∨ i = tB) ∧ y = vOf v i ∧ Solo (proto v) V.2.1 r i 0
  | .wf y => y = res v i ∧ V.2.1.Idle

/-- A worker waits for the meeting, its slot moved past it, to resume with its partner's
payload. -/
def WtP (v : Nat → Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) =>
    (i = tA ∨ i = tB) ∧ Solo (proto v) V.2.1 r i 1 ∧ ∀ g, f g = .wf (other i g)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Each thread finishes with its result (`res`). -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y = res v i)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- Main's result: `0`. -/
theorem res_root (v : Nat → Nat) : res v Tid.root = 0 := by
  unfold res; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **Every step of the program** ends as its assertion says. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn2, hc, hW⟩ := hp
    by_cases hn : n < 2
    · have e : nxOf v Tid.root (.ms r n) = .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have htA : t = tA := ht
        subst htA
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by simp [tA_ne_tB])
        exact ⟨(), (Perms.empty, RdvView.empty.set r tA (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨Or.inl rfl, by simp [vOf], hS⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by simp)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tB (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨Or.inr rfl, by simp [vOf, tA_ne_tB.symm], hS⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨(res_root v).symm, ha⟩
  | w r y =>
    obtain ⟨hi, hy, hS⟩ := hp
    refine ⟨proto v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨hi, solo_set _ hS 1, fun _ => rfl⟩, ha⟩⟩
    rcases hi with h | h <;> simp [h, proto]
  | wf y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨hy, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : RV) (c : K) (h : IvP v i V c) :
    RdvEndOk V.2.1 (nxOf v i c) := by
  cases c with
  | m0 => trivial
  | ms r n =>
    obtain ⟨_, hn2, _, hW⟩ := h
    by_cases hn : n < 2
    · have e : nxOf v i (.ms r n) = .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 2 := by omega
      exact idle_of_noSlot (noSlot_of_holds _ hW)
  | w r y => trivial
  | wf y => exact h.2

/-- **The exchange's specification** with the meeting rule, for inputs `v`. -/
def spec (v : Nat → Nat) : RdvPSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n _ f π j g o s hs a hv _ ha := by
    obtain ⟨a₁, a₂, hj, ⟨⟨hi, hS, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨other_gather v hi, idle_of_solo (proto v) hS⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((KG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Each thread finishes with its result**, under every schedule: whenever a thread has
finished, unjoined, its result is `res v` of its id. -/
theorem result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {t : Tid} {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get t = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = res v t := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- **`A` ends with `B`'s input**, under every schedule. -/
theorem a_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tA = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = v 1 := by
  rw [result v po hr hth hd hj]; exact ite_eq_left rfl

/-- **`B` ends with `A`'s input**, under every schedule. -/
theorem b_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tB = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = v 0 := by
  rw [result v po hr hth hd hj]
  unfold res; rw [ite_eq_right tA_ne_tB.symm, ite_eq_left rfl]

/-- **No rendezvous fault, `stuck` included, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- two schedules: `A` ends with `B`'s input, `B` with `A`'s
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [] == [some 11, some 10]
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [2, 1, 0, 2, 1, 0, 1] == [some 11, some 10]

end Exchange

/-! ## A butterfly sum over four peers -/

namespace Butterfly

/-- Peer `l`, main's child `l + 1`. -/
abbrev peer (l : Nat) : Tid := ch (l + 1)

/-- The four peers, the members of every meeting: the full mask. -/
def peers : List Tid := [peer 0, peer 1, peer 2, peer 3]

/-- The peer index of thread `t`: `l` for `peer l`. -/
def idx (t : Tid) : Nat := t.headD 0 - 1

/-- The payload of peer `m` in the gather `g`, its first number. -/
def pick (m : Nat) (g : Gather) : Nat := ((g.lookup (peer m)).bind List.head?).getD 0

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` peers (`ms r n`);
peer `l` before round `k`, holding `x` (`ln r l k x`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` peers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- peer `l` of rendezvous `r` before round `k`, holding `x` -/
  | ln (r : Tid) (l k x : Nat)

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a strict
rendezvous, spawns peer `n` (its child `n + 1`) with input `v n`, for `n < 4`, then finishes with
`0`; in round `k < 2`, peer `l` meets with all four peers, bringing its value, and adds the
payload of peer `l xor 2^k` (the shape of a butterfly sum reduction); after round `1` it
finishes with its value. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) true)))
  | _, .ms r n => if n < 4 then .spawn (.ln r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) else .done 0
  | _, .ln r l k x =>
    if k < 2 then
      .block (.bar (.rdv (.meet r [] peers [x] .sync fun g =>
        .ln r l (k + 1) (x + pick (l ^^^ 2 ^ k) g))))
    else .done x

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-- The value of peer `l` before round `k`, for inputs `v`. -/
def sv (v : Nat → Nat) : Nat → Nat → Nat
  | 0, l => v l
  | k + 1, l => sv v k l + sv v k (l ^^^ 2 ^ k)

/-- The sum of the four inputs. -/
def total (v : Nat → Nat) : Nat := v 0 + v 1 + v 2 + v 3

/-- What thread `t` ends with: main with `0`, a peer with the sum. -/
def res (v : Nat → Nat) (t : Tid) : Nat := if t = Tid.root then 0 else total v

/-- What round `k`'s meeting gathers: each peer's value before round `k`, in peer order. -/
def gath (v : Nat → Nat) (k : Nat) : Gather := fixedGather peers fun t => [sv v k (idx t)]

/-- **The butterfly's protocol**: the four peers, two meetings of all four (round `k` is meeting
`k`), strict and keeping exit order, one key for both (`uniform` holds: their member lists are
the same); at meeting `k` each peer brings its value before round `k`; nothing handed in or taken
out but the facts that each peer brings that value and that the meeting gathers those values
(`gath`). -/
def proto (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := peers
  meetings := 2
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := peers
  pre k t w := pf (w = [sv v k (idx t)])
  post k _ g := pf (g = gath v k)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- inputs 1, 10, 100, 1000: round 0 gathers the inputs, round 1 the pairs' sums
#guard gath (fun n => 10 ^ n) 0 ==
  [(peer 0, [1]), (peer 1, [10]), (peer 2, [100]), (peer 3, [1000])]
#guard gath (fun n => 10 ^ n) 1 ==
  [(peer 0, [11]), (peer 1, [11]), (peer 2, [1100]), (peer 3, [1100])]
-- each peer reads its partner's payload: peer 1's in round 0 is peer 0's, in round 1 peer 3's
#guard pick (1 ^^^ 2 ^ 0) (gath (fun n => 10 ^ n) 0) == 1
#guard pick (1 ^^^ 2 ^ 1) (gath (fun n => 10 ^ n) 1) == 1100
-- after the two rounds, every peer holds the sum
#guard (List.range 4).all fun l => sv (fun n => 10 ^ n) 2 l == 1111

/-- Peer `l`'s index. -/
theorem idx_peer (l : Nat) : idx (peer l) = l := by simp [idx, Tid.child]

/-- The peers from `n` on, for `n < 4`: peer `n`, then those after it. -/
theorem drop_peers {n : Nat} (hn : n < 4) :
    peers.drop n = peer n :: peers.drop (n + 1) ∧ peer n ∉ peers.drop (n + 1) := by
  obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals exact ⟨rfl, by decide⟩

/-- Peer `l` is a member. -/
theorem peer_mem {l : Nat} (hl : l < 4) : peer l ∈ peers := by
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals decide

/-- A peer's partner is a peer. -/
theorem xor_lt {l k : Nat} (hl : l < 4) (hk : k < 2) : l ^^^ 2 ^ k < 4 := by
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals decide

/-- **What a peer reads of meeting `k`**: peer `m`'s value before round `k`. -/
theorem pick_gather (v : Nat → Nat) {m : Nat} (hm : m < 4) (k : Nat) :
    pick m (gath v k) = sv v k m := by
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  all_goals rfl

/-- **After the two rounds, every peer holds the sum.** -/
theorem sv_two (v : Nat → Nat) {l : Nat} (hl : l < 4) : sv v 2 l = total v := by
  unfold total
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  · show (v 0 + v 1) + (v 2 + v 3) = _; omega
  · show (v 1 + v 0) + (v 3 + v 2) = _; omega
  · show (v 2 + v 3) + (v 0 + v 1) = _; omega
  · show (v 3 + v 2) + (v 1 + v 0) = _; omega

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before the creation,
its count is `0` and it holds no slot; having spawned `n` peers, its count is `n + 1` and it
holds the slots of the peers not spawned yet. Peer `l` before round `k`: it is `peer l`, holds
its value before round `k`, and its slot alone, at position `k`. -/
def IvP (v : Nat → Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 4 ∧ V.2.2 = n + 1 ∧ Holds (proto v) V.2.1 r (peers.drop n)
  | .ln r l k x => l < 4 ∧ i = peer l ∧ k ≤ 2 ∧ x = sv v k l ∧ Solo (proto v) V.2.1 r i k

/-- Peer `l` waits for round `k`'s meeting, its slot moved past it, to resume adding its
partner's payload. -/
def WtP (v : Nat → Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => ∃ l k, l < 4 ∧ i = peer l ∧ k < 2 ∧
    Solo (proto v) V.2.1 r i (k + 1) ∧ ∀ g, f g = .ln r l (k + 1) (sv v k l + pick (l ^^^ 2 ^ k) g)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Each thread finishes with its result (`res`). -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y = res v i)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn4, hc, hW⟩ := hp
    by_cases hn : n < 4
    · have e : nxOf v Tid.root (.ms r n) = .spawn (.ln r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      have ht' : t = peer n := by rw [ht, hc]
      subst ht'
      obtain ⟨hd, hnm⟩ := drop_peers hn
      rw [hd] at hW
      obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW hnm
      exact ⟨(), (Perms.empty, RdvView.empty.set r (peer n) (some (proto v, 0))),
        ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
        ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
        ⟨⟨hn, rfl, Nat.zero_le _, rfl, hS⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨(ite_eq_left rfl).symm, ha⟩
  | ln r l k y =>
    obtain ⟨hl, rfl, hk2, hy, hS⟩ := hp
    by_cases hk : k < 2
    · have e : nxOf v (peer l) (.ln r l k y) = .block (.bar (.rdv (.meet r [] peers [y] .sync
          fun g => .ln r l (k + 1) (y + pick (l ^^^ 2 ^ k) g)))) := ite_eq_left hk
      rw [e]
      exact ⟨proto v, k, k, hS.1, Nat.le_refl _, hk, peer_mem hl,
        fun _ h₁ h₂ => absurd (Nat.lt_of_le_of_lt h₁ h₂) (Nat.lt_irrefl _), rfl, rfl,
        levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl,
        ⟨by rw [hy, idx_peer], rfl⟩,
        fun _ => ⟨⟨l, k, hl, rfl, hk, solo_set _ hS (k + 1), fun _ => by rw [hy]⟩, ha⟩⟩
    · have e : nxOf v (peer l) (.ln r l k y) = .done y := ite_eq_right hk
      rw [e]
      obtain rfl : k = 2 := by omega
      exact ⟨by rw [hy, sv_two v hl]; exact (ite_eq_right (Tid.child_ne_root _ _)).symm, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : RV) (c : K) (h : IvP v i V c) :
    RdvEndOk V.2.1 (nxOf v i c) := by
  cases c with
  | m0 => trivial
  | ms r n =>
    obtain ⟨_, hn4, _, hW⟩ := h
    by_cases hn : n < 4
    · have e : nxOf v i (.ms r n) = .spawn (.ln r n 0 (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 4 := by omega
      exact idle_of_noSlot (noSlot_of_holds _ hW)
  | ln r l k y =>
    obtain ⟨_, _, hk2, _, hS⟩ := h
    by_cases hk : k < 2
    · have e : nxOf v i (.ln r l k y) = .block (.bar (.rdv (.meet r [] peers [y] .sync
          fun g => .ln r l (k + 1) (y + pick (l ^^^ 2 ^ k) g)))) := ite_eq_left hk
      rw [e]; trivial
    · have e : nxOf v i (.ln r l k y) = .done y := ite_eq_right hk
      rw [e]
      obtain rfl : k = 2 := by omega
      exact idle_of_solo (proto v) hS

/-- **The butterfly's specification** with the meeting rule, for inputs `v`. -/
def spec (v : Nat → Nat) : RdvPSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n _ f π j g o s hs a hv _ ha := by
    obtain ⟨a₁, a₂, hj, ⟨⟨l, k, hl, rfl, hk, hS, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, hjk⟩ := hv
    obtain rfl : j = k := by omega
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨hl, rfl, hk, by rw [pick_gather v (xor_lt hl hk)]; rfl, hS⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((KG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Every peer ends with the sum of the four inputs**, under every schedule: whenever peer `l`
has finished, unjoined, its result is `v 0 + v 1 + v 2 + v 3`. -/
theorem peer_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog v) po k₀ l k) {ln : Nat}
    {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get (peer ln) = some th)
    (hd : th.status = .done y) (hj : th.joined = false) : y = v 0 + v 1 + v 2 + v 3 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  rw [own_elim hown fun _ h => h.1]
  exact ite_eq_right (Tid.child_ne_root _ _)

/-- **No rendezvous fault, `stuck` included, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- three schedules: every peer ends with 1 + 10 + 100 + 1000
#guard outs (prog fun n => 10 ^ n) k₀ peers [] == List.replicate 4 (some 1111)
#guard outs (prog fun n => 10 ^ n) k₀ peers [4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 2, 2, 1] ==
  List.replicate 4 (some 1111)
#guard outs (prog fun n => 10 ^ n) k₀ peers [1, 3, 0, 2, 4, 1, 1, 3, 0, 2, 4, 3] ==
  List.replicate 4 (some 1111)

end Butterfly

/-! ## Two threads exchange values they drew

The payloads depend on the run: each worker draws its value from its own oracle (`draw`, below
`10`) and meets with it. The protocol fixes no payload: `pre` says that the payload is one number
below `10`, `post` that the gather lists two such payloads, whatever they are. Each worker then
reads its own entry of the gather (`mine`): if it is the value it drew, it ends with the sum of the
gather, below `19`, and else with `99`. Every finished thread ends below `19`, since the leave of
the meeting tells each worker that its own entry is the payload it brought (`rdvObligation`),
which no protocol could say of a payload the run chooses. -/

namespace Draw

/-- Thread `A`, main's child `1`. -/
abbrev tA : Tid := ch 1

/-- Thread `B`, main's child `2`. -/
abbrev tB : Tid := ch 2

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`); a
worker draws its value and meets at `r` with it (`w r`), then finishes with `y` (`wf y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- a worker draws its value and meets at `r` with it -/
  | w (r : Tid)
  /-- a worker finishes with `y` -/
  | wf (y : Nat)

/-- **The value a thread draws**: its internal oracle's first answer, below `10`. -/
def draw (o : Orc) : Nat := o.int 0 % 10

/-- The sum of a gather's payloads, the first number of each. -/
def sumG (g : Gather) : Nat := (g.map fun p => p.2.headD 0).sum

/-- **Thread `i`'s own entry of a gather**: the first number of its payload there, `0` if none. -/
def mine (i : Tid) (g : Gather) : Nat := ((g.lookup i).bind List.head?).getD 0

/-- **What a step of thread `i` at a control ends in**, at its oracle `o`: main creates a strict
rendezvous, spawns two workers, then finishes with `0`; a worker meets with member list `[A, B]`,
bringing the value `d` it draws, and resumes with the sum of the gather if its own entry is `d`,
with `99` if not. -/
def nxOf (o : Orc) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) true)))
  | _, .ms r n => if n < 2 then .spawn (.w r) mem₀ fun _ => .ms r (n + 1) else .done 0
  | i, .w r => .block (.bar (.rdv (.meet r [] [tA, tB] [draw o] .sync fun g =>
      .wf (if mine i g = draw o then sumG g else 99))))
  | _, .wf y => .done y

/-- The program: each step reads the thread's oracle, then is pure. -/
def prog : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => (read : SemM TErr TM Nat Orc) >>= fun o => pure (nxOf o i c),
    kind := TErr.kind }

/-- A payload drawn: one number, below `10`. -/
def Small (w : List Nat) : Prop := ∃ y, w = [y] ∧ y < 10

/-- **The protocol of drawn values**: members `A` and `B`, one meeting of both, strict and keeping
exit order. No payload is fixed: each member hands in the fact that its payload is small, and
takes out the fact that the gather lists two small payloads. -/
def proto : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, tB]
  pre _ _ w := pf (Small w)
  post _ _ g := pf (g.length = 2 ∧ ∀ p ∈ g, Small p.2)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ a h := by
    obtain ⟨hv, he⟩ := (sepAll_pf _ _ a).1 h
    refine (sepAll_pf _ _ a).2 ⟨fun _ _ => ⟨by simp, fun p hp => ?_⟩, he⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    exact hv u hu

-- two draws, 3 and 7, gather to 10; the most two draws can sum to is 18
#guard sumG (proto.gatherOf 0 fun t => if t = tA then [3] else [7]) == 10
#guard sumG [(tA, [draw ⟨fun _ => 19, fun _ => 0⟩]), (tB, [draw ⟨fun _ => 9, fun _ => 0⟩])] == 18
-- in that gather `B`'s own entry is `7`
#guard mine tB (proto.gatherOf 0 fun t => if t = tA then [3] else [7]) == 7

/-- **Two small payloads sum below `19`.** -/
theorem sumG_lt {g : Gather} (hl : g.length = 2) (hs : ∀ p ∈ g, Small p.2) : sumG g < 19 := by
  match g, hl with
  | [p₁, p₂], _ =>
    obtain ⟨y₁, e₁, h₁⟩ := hs p₁ (by simp)
    obtain ⟨y₂, e₂, h₂⟩ := hs p₂ (by simp)
    simp only [sumG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e₁, e₂,
      List.headD_cons]
    omega

/-- **A member's own entry of a gather of the protocol** is the first number of its payload. -/
theorem mine_gatherOf {i : Tid} (hi : i = tA ∨ i = tB) (j : Nat) (vals : Tid → List Nat) :
    mine i (proto.gatherOf j vals) = (vals i).headD 0 := by
  have key : ∀ l : List Nat, ((some l).bind List.head?).getD 0 = l.headD 0 := fun l => by
    cases l <;> rfl
  rcases hi with rfl | rfl
  · exact key (vals tA)
  · exact key (vals tB)

/-- What thread `i` knows at a control, with view `V`: as in the exchange (`Exchange.IvP`), but a
worker knows nothing of its value before it draws it, and a finished thread's value is below
`19`. -/
def IvP (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 2 ∧ V.2.2 = n + 1 ∧ Holds proto V.2.1 r ([tA, tB].drop n)
  | .w r => (i = tA ∨ i = tB) ∧ Solo proto V.2.1 r i 0
  | .wf y => y < 19 ∧ V.2.1.Idle

/-- A worker waits for the meeting, its slot moved past it, having brought the value `d` it drew,
to resume with the gather's sum if its own entry is `d`. -/
def WtP (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ val f)) =>
    (i = tA ∨ i = tB) ∧ Solo proto V.2.1 r i 1 ∧
      ∃ d, val = [d] ∧ ∀ g, f g = .wf (if mine i g = d then sumG g else 99)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (i : Tid) (_ : Unit) (V : RV) (c : K) : SA := fun _ _ _ => pf (IvP i V c)

/-- Each thread finishes below `19`. -/
def Po (_ : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y < 19)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP i V w)

open Std.WP in
/-- **A step that reads its thread's oracle**, then returns what that gives: it meets a
postcondition that holds at the value for the oracle the step runs at. -/
theorem ltriple_read {α : Type} (f : Orc → α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → Q (f o) o s hi r) :
    LTriple L ((read : SemM TErr TM Nat Orc) >>= fun o => pure (f o)) P Q QE D := by
  intro R
  constructor; intro o s hi hp
  refine WPMonad.bind_le_wp_bind (m := SemM TErr TM Nat) read _ _ _ o s hi ?_
  show Wf (L.get s) ∧ own (R ∗ Q (f o) o s (hi ++ [] ++ [])) (L.get s)
  rw [List.append_nil, List.append_nil]
  exact ⟨hp.1, own_mono (fun r hr => sep_mono (fun b hb => h o s hi b hb) r hr) hp.2⟩

/-- **Every step of the program** ends as its assertion says, whatever the oracle. -/
theorem nx_ok (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM) (hi : List Nat)
    (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv i x V c o s hi a) :
    nxK (KG K) L Iv Po Wt' i x V (nxOf o i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add proto hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn2, hc, hW⟩ := hp
    by_cases hn : n < 2
    · have e : nxOf o Tid.root (.ms r n) = .spawn (.w r) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have htA : t = tA := ht
        subst htA
        obtain ⟨hq, hW', hS⟩ := holds_give proto hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tA (some (proto, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨Or.inl rfl, hS⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give proto hW (by simp)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tB (some (proto, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨Or.inr rfl, hS⟩, rfl⟩⟩
    · have e : nxOf o Tid.root (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨by decide, ha⟩
  | w r =>
    obtain ⟨hi, hS⟩ := hp
    refine ⟨proto, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl,
      ⟨⟨draw o, rfl, Nat.mod_lt _ (by decide)⟩, rfl⟩,
      fun _ => ⟨⟨hi, solo_set _ hS 1, draw o, rfl, fun _ => rfl⟩, ha⟩⟩
    rcases hi with h | h <;> simp [h, proto]
  | wf y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨hy, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (o : Orc) (i : Tid) (V : RV) (c : K) (h : IvP i V c) :
    RdvEndOk V.2.1 (nxOf o i c) := by
  cases c with
  | m0 => trivial
  | ms r n =>
    obtain ⟨_, hn2, _, hW⟩ := h
    by_cases hn : n < 2
    · have e : nxOf o i (.ms r n) = .spawn (.w r) mem₀ fun _ => .ms r (n + 1) := ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf o i (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 2 := by omega
      exact idle_of_noSlot (noSlot_of_holds _ hW)
  | w r => trivial
  | wf y => exact h.2

/-- **The specification of drawn values** with the meeting rule. -/
def spec : RdvPSpec prog Unit where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact ltriple_read (fun o => nxOf o i c) (nx_ok i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c o s _ _ nx _ _ hown hr := by
    have e : (prog.step i c).run o s = (pure (nxOf o i c) : SemM TErr TM Nat _).run o s := rfl
    rw [e] at hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok o i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n val f π j g o s hs a hv hg ha := by
    obtain ⟨a₁, a₂, hj, ⟨⟨hi, hS, d, rfl, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨⟨hl, hs'⟩, hp⟩ := hp
    -- the leave says the worker's own entry is the payload it brought, the value it drew
    obtain ⟨vals, rfl, hval⟩ := hg
    have hm : mine i (proto.gatherOf j vals) = d := by rw [mine_gatherOf hi, hval]; rfl
    rw [hf, hm, ite_eq_left rfl]
    refine ⟨⟨sumG_lt hl hs', idle_of_solo proto hS⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (po : POrc) : PInv spec po ((KG K).start ()) k₀ := by
  refine PInv.init spec po () mem₀_wf ?_
  show own (emp ∗ pf (IvP Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Every finished thread ends below `19`**, whatever the draws and the schedule: whenever a
thread has finished, unjoined, its result is below `19`. -/
theorem result_lt (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {t : Tid} {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get t = some th) (hd : th.status = .done y) (hj : th.joined = false) : y < 19 := by
  obtain ⟨_, _, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- **No rendezvous fault**, `stuck` included, whatever the draws and the schedule. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault spec (start_inv po) hr he

-- at the all-zero oracles both draw `0`: each worker ends with `0`
#guard outs prog k₀ [tA, tB] [] == [some 0, some 0]

end Draw

/-! ## A member quits before the last meeting

Three workers meet once, all three; then `C` quits, while `A` and `B` meet a second time with the
same member list, which still names `C`. The protocol says that `C` does not attend the second
meeting (`RdvProtocol.live`): the meeting completes once `A` and `B` have arrived and `C` has quit,
whichever comes last (the quit closes it when the two arrived first), and gathers `A`'s and `B`'s
payloads only. `C` may quit with that meeting ahead (`RdvProtocol.Quits`) since the rendezvous
keeps no exit order. -/

namespace Quit

open Draw (sumG)

/-- Thread `A`, main's child `1`. -/
abbrev tA : Tid := ch 1

/-- Thread `B`, main's child `2`. -/
abbrev tB : Tid := ch 2

/-- Thread `C`, main's child `3`. -/
abbrev tC : Tid := ch 3

/-- The three workers, the member list of both meetings. -/
def trio : List Tid := [tA, tB, tC]

/-- The attending members of meeting `j`: all three at meeting `0`, `A` and `B` after it. -/
def liveOf (j : Nat) : List Tid := if j = 0 then trio else [tA, tB]

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`); a
worker meets with all three at `r`, bringing `y` (`w r y`); `C` then quits `r`, holding `x`
(`q r x`), while `A` or `B` meets again bringing `y`, holding `x` (`w2 r y x`); a thread
finishes with `y` (`wf y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- a worker meets at `r` with all three, bringing `y` -/
  | w (r : Tid) (y : Nat)
  /-- `C` quits `r`, holding `x` -/
  | q (r : Tid) (x : Nat)
  /-- `A` or `B` meets at `r` again, bringing `y`, holding `x` -/
  | w2 (r : Tid) (y x : Nat)
  /-- a thread finishes with `y` -/
  | wf (y : Nat)

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a strict
rendezvous without exit order, spawns worker `n` (its child `n + 1`) with input `v n`, for
`n < 3`, then finishes with `0`; a worker meets with member list `trio`, bringing its value, and
keeps the gather's sum; then `C` quits and finishes with it, while `A` and `B` meet again with
member list `trio`, bringing their value, and finish with it plus the second gather's sum. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) false)))
  | _, .ms r n => if n < 3 then .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) else .done 0
  | i, .w r y => .block (.bar (.rdv (.meet r [] trio [y] .sync fun g =>
      if i = tC then .q r (sumG g) else .w2 r y (sumG g))))
  | _, .q r x => .block (.bar (.rdv (.quit r .sync (.wf x))))
  | _, .w2 r y x => .block (.bar (.rdv (.meet r [] trio [y] .sync fun g => .wf (x + sumG g))))
  | _, .wf y => .done y

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-- Thread `t`'s input: `A` brings `v 0`, `B` brings `v 1`, `C` brings `v 2`. -/
def vOf (v : Nat → Nat) (t : Tid) : Nat := if t = tA then v 0 else if t = tB then v 1 else v 2

/-- The sum of the three inputs, what the first meeting gathers. -/
def total (v : Nat → Nat) : Nat := v 0 + v 1 + v 2

/-- What thread `t` ends with: `C` with the first meeting's sum, `A` and `B` with it plus the
second's, `A`'s and `B`'s inputs only; main with `0`. -/
def res (v : Nat → Nat) (t : Tid) : Nat :=
  if t = tC then total v else if t = tA ∨ t = tB then total v + (v 0 + v 1) else 0

/-- What meeting `j` gathers: each attending member's input, in member order. -/
def gath (v : Nat → Nat) (j : Nat) : Gather := fixedGather (liveOf j) fun t => [vOf v t]

/-- **The protocol**: members `A`, `B`, `C`, two meetings, both of member list `trio`, strict and
without exit order; all three attend the first, `A` and `B` the second (`liveOf`). Each attending
member hands in the fact that its payload is its input, and takes out the fact that the meeting
gathered the attending members' inputs (`gath`). -/
def proto (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := trio
  meetings := 2
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem _ := trio
  live := liveOf
  pre _ t w := pf (w = [vOf v t])
  post j _ g := pf (g = gath v j)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  live_sub j _ := by
    unfold liveOf
    split
    · exact List.Sublist.refl _
    · exact List.sublist_append_left [tA, tB] [tC]
  uniform _ _ _ _ _ _ _ h := by
    unfold liveOf at h
    split at h
    · exact h
    · exact (List.sublist_append_left [tA, tB] [tC]).subset h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the first meeting gathers the three inputs, the second `A`'s and `B`'s only
#guard gath (fun n => n + 10) 0 == [(tA, [10]), (tB, [11]), (tC, [12])]
#guard gath (fun n => n + 10) 1 == [(tA, [10]), (tB, [11])]

/-- The workers are distinct. -/
theorem trio_ne : tA ≠ tB ∧ tA ≠ tC ∧ tB ≠ tC := by decide

/-- **What the first meeting's gather sums to**: the three inputs. -/
theorem sumG_gath0 (v : Nat → Nat) : sumG (gath v 0) = total v := by
  simp [sumG, gath, fixedGather, liveOf, trio, vOf, total, trio_ne.1.symm, trio_ne.2.1.symm,
    trio_ne.2.2.symm, Nat.add_assoc]

/-- **What the second meeting's gather sums to**: `A`'s and `B`'s inputs, `C` absent. -/
theorem sumG_gath1 (v : Nat → Nat) : sumG (gath v 1) = v 0 + v 1 := by
  simp [sumG, gath, fixedGather, liveOf, vOf, trio_ne.1.symm]

/-- What thread `i` knows at a control, with view `V`. Main: as in the exchange
(`Exchange.IvP`), with three workers. A worker before the first meeting: it is one of the three,
brings its input, and holds its slot alone at position `0`. After it, holding the first meeting's
sum and its slot at position `1`: `C` before its quit, `A` or `B` before the second meeting. A
finished thread: its value is its result and no slot has a meeting ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 3 ∧ V.2.2 = n + 1 ∧ Holds (proto v) V.2.1 r (trio.drop n)
  | .w r y => i ∈ trio ∧ y = vOf v i ∧ Solo (proto v) V.2.1 r i 0
  | .q r x => i = tC ∧ x = total v ∧ Solo (proto v) V.2.1 r i 1
  | .w2 r y x => (i = tA ∨ i = tB) ∧ y = vOf v i ∧ x = total v ∧ Solo (proto v) V.2.1 r i 1
  | .wf y => y = res v i ∧ V.2.1.Idle

/-- A worker waits at the first meeting, its slot at position `1`, to quit (`C`) or meet again
(`A`, `B`) with the gather's sum; or `A` or `B` waits at the second, its slot at position `2`, to
finish with the first sum plus the second. -/
def WtP (v : Nat → Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) =>
    (i ∈ trio ∧ Solo (proto v) V.2.1 r i 1 ∧
      ∀ g, f g = if i = tC then .q r (sumG g) else .w2 r (vOf v i) (sumG g)) ∨
    ((i = tA ∨ i = tB) ∧ Solo (proto v) V.2.1 r i 2 ∧ ∀ g, f g = .wf (total v + sumG g))
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Each thread finishes with its result (`res`). -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y = res v i)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- Main's result: `0`. -/
theorem res_root (v : Nat → Nat) : res v Tid.root = 0 := by
  unfold res; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- **Every step of the program** ends as its assertion says; `C`'s quit with the second meeting
ahead, which it does not attend, is allowed (`RdvProtocol.Quits`). -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn3, hc, hW⟩ := hp
    by_cases hn : n < 3
    · have e : nxOf v Tid.root (.ms r n) = .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · have htA : t = tA := ht
        subst htA
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tA (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨by decide, by simp [vOf], hS⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tB (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨by decide, by simp [vOf, trio_ne.1.symm], hS⟩, rfl⟩⟩
      · have htC : t = tC := ht
        subst htC
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tC (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨by decide, by simp [vOf, trio_ne.2.1.symm, trio_ne.2.2.symm], hS⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨(res_root v).symm, ha⟩
  | w r y =>
    obtain ⟨hi, hy, hS⟩ := hp
    refine ⟨proto v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_two, by simpa [proto, liveOf] using hi,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨.inl ⟨hi, solo_set _ hS 1, fun _ => by rw [hy]⟩, ha⟩⟩
  | q r x =>
    obtain ⟨rfl, hx, hS⟩ := hp
    -- `C` quits with the second meeting ahead, which it does not attend
    refine ⟨proto v, 1, hS.1, fun j hp hj _ => ?_, ⟨?_, idle_of_noSlot (noSlot_unset _ hS)⟩, ha⟩
    · obtain rfl : j = 1 := by
        have : j < 2 := hj
        omega
      exact ⟨by show tC ∉ liveOf 1; decide, rfl⟩
    · rw [hx]; unfold res; rw [ite_eq_left rfl]
  | w2 r y x =>
    obtain ⟨hi, hy, hx, hS⟩ := hp
    refine ⟨proto v, 1, 1, hS.1, Nat.le_refl _, Nat.one_lt_two, ?_,
      fun _ h h' => absurd h' (Nat.not_lt_of_le h), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨.inr ⟨hi, solo_set _ hS 2, fun _ => by rw [hx]⟩, ha⟩⟩
    show i ∈ liveOf 1
    rcases hi with rfl | rfl <;> decide
  | wf y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨hy, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : RV) (c : K) (h : IvP v i V c) :
    RdvEndOk V.2.1 (nxOf v i c) := by
  cases c with
  | m0 => trivial
  | ms r n =>
    obtain ⟨_, hn3, _, hW⟩ := h
    by_cases hn : n < 3
    · have e : nxOf v i (.ms r n) = .spawn (.w r (v n)) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 3 := by omega
      exact idle_of_noSlot (noSlot_of_holds _ hW)
  | w r y => trivial
  | q r x => trivial
  | w2 r y x => trivial
  | wf y => exact h.2

/-- **The specification** with the meeting rule, for inputs `v`. -/
def spec (v : Nat → Nat) : RdvPSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n _ f π j g o s hs a hv _ ha := by
    obtain ⟨a₁, a₂, hj, ⟨hw, he⟩, hp⟩ := ha
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    rcases hw with ⟨hi, hS, hf⟩ | ⟨hi, hS, hf⟩
    · -- the first meeting: its gather lists the three inputs
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj0⟩ := hv
      obtain rfl : j = 0 := by omega
      obtain ⟨rfl, hp⟩ := hp
      rw [hf, sumG_gath0]
      refine ⟨?_, hp⟩
      by_cases hC : i = tC
      · rw [ite_eq_left hC]; exact ⟨hC, rfl, hS⟩
      · rw [ite_eq_right hC]
        refine ⟨?_, rfl, rfl, hS⟩
        simp only [trio, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h hC
    · -- the second meeting: its gather lists `A`'s and `B`'s inputs only
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj1⟩ := hv
      obtain rfl : j = 1 := by omega
      obtain ⟨rfl, hp⟩ := hp
      rw [hf, sumG_gath1]
      refine ⟨⟨?_, idle_of_solo (proto v) hS⟩, hp⟩
      have hC : i ≠ tC := by rcases hi with rfl | rfl <;> decide
      unfold res; rw [ite_eq_right hC, ite_eq_left hi]

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((KG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Each thread finishes with its result**, under every schedule, whichever of `C`'s quit and
the second meeting's arrivals comes first: whenever a thread has finished, unjoined, its result is
`res v` of its id. -/
theorem result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {t : Tid} {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get t = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = res v t := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- **`A` ends with the three inputs plus its and `B`'s**, under every schedule: the second
meeting gathered `A`'s and `B`'s payloads only. -/
theorem a_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tA = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v + (v 0 + v 1) := by
  rw [result v po hr hth hd hj]; unfold res
  rw [ite_eq_right trio_ne.2.1, ite_eq_left (.inl rfl)]

/-- **`B` ends with the three inputs plus `A`'s and its own**, under every schedule. -/
theorem b_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tB = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v + (v 0 + v 1) := by
  rw [result v po hr hth hd hj]; unfold res
  rw [ite_eq_right trio_ne.2.2, ite_eq_left (.inr rfl)]

/-- **`C` ends with the three inputs**, under every schedule. -/
theorem c_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tC = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v := by
  rw [result v po hr hth hd hj]; unfold res; rw [ite_eq_left rfl]

/-- **No rendezvous fault, `stuck` included, under every schedule**: in particular none of the
arrivals at the second meeting, whose member list names `C`, faults once `C` has quit. -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- the first ready thread each time: `A` and `B` arrive at the second meeting before `C` quits,
-- and the quit closes it; `A` and `B` end with `33 + 21`, `C` with `33`
#guard outs (prog fun n => n + 10) k₀ [tA, tB, tC] [] == [some 54, some 54, some 33]
-- the last ready thread each time (`11` modulo one to four threads): `C` quits first, and `A`'s
-- arrival, the last, closes the second meeting; the same results
#guard outs (prog fun n => n + 10) k₀ [tA, tB, tC] (List.replicate 60 11) ==
  [some 54, some 54, some 33]

end Quit

end FVM.Tests.Concurrency.PoolLogic.RdvRule
