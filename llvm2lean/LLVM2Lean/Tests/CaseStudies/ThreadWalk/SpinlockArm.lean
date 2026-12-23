import LLVM2Lean.Tests.CaseStudies.F8.Spinlock
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Mix
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Xchg
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeepAll
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Ctl
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlKeep

/-!
# Spinlock's workers make no armed read (`armAuto`'s invariant by phase)

`armAuto` refuses a child's plain read of a byte some open window saw stored first. A Spinlock child
runs `@worker`, which calls `@lockit` and `@unlockit`; it reads only `@count` (`@worker`'s load) and
`@lk` (`@lockit`'s atomic load). A window's first access to a byte is a store only in `@unlockit`'s
own window, at its store to `@lk`: every older window saw `@lk` at `@lockit`'s `xchg` (an update,
recorded as no store), and `@worker`'s store to `@count` follows its load in the same window. So a
child's state is kept by phase (`SlPh`, read off its control by `slPhase`): which bytes every open
window has seen (`SlReq`), the windows' ids as the thread's `fwins` (`SlIds`, so a `ret`'s `winOut`
pops the top window). The moves' signatures and next phases (`SlTr`) come from the per-move views
and the control facts (`SlArmMoves`: `sig_*` and `ctl_*` applied per point, `slArmMoves`); the rest
is proved: `armAuto` reads every move (`sl_arm_follows_of`), from the start (`sl_arm_init_of`).

Layout of `slMod` (checked by `#guard` below): globals `@count` = 0, `@lk` = 1; functions
`@worker` = 0, `@lockit` = 1, `@unlockit` = 2, `@main` = 3; `@worker`'s block 3 is `for.body`
(`call @lockit`, `load @count`, `add`, `store @count`, `call @unlockit`); `@lockit`'s block 1 is
`while.cond` (`atomicrmw xchg @lk`, `icmp`); `@unlockit`'s one block stores `@lk` and returns.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  LLVM2Lean.IR.ThreadWalk

namespace CaseStudies.ThreadWalk.Spinlock

open CaseStudies.F8.Spinlock

#guard slMod.globals.toList.map (·.name) == ["count", "lk"]
#guard slMod.funcs.toList.map (·.name) == ["worker", "lockit", "unlockit", "main"]
#guard (slMod.funcs[0]!.blocks[3]!.insts.length, slMod.funcs[1]!.blocks[1]!.insts.length,
  slMod.funcs[2]!.blocks.size) == (5, 2, 1)

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-! ## `armAuto` through views -/

/-- A window as `armAuto` keeps it: its id, and the first access to each byte it saw. -/
abbrev Win := Nat × List (ByteLoc × Bool)

/-- **What `armAuto` reads of a label's view**: an entry pushes, an exit pops by id, a content
read is let through on a root or when no open window saw its byte stored first, and touches the
byte as no store; a store touches it as a store, an update as no store. -/
def armV (q : ArmQ) (v : LView) (q' : ArmQ) : Prop :=
  match v with
  | .winIn w _ => q' = { q with wins := (w, []) :: q.wins }
  | .winOut w => q' = { q with wins := q.wins.filter (·.1 ≠ w) }
  | .content c false _ _ _ =>
    (q.child = true → ∀ x ∈ q.wins, (c, true) ∉ x.2) ∧ q' = q.touch c false
  | .content c true upd _ _ => q' = q.touch c (!upd)
  | _ => q' = q

/-- `armAuto` over views. -/
def armAutoV : ThreadAuto LView ArmQ where
  init _ _ := True
  step := armV

theorem armAuto_of_armV {q q' : ArmQ} {l : BLab O} (h : armV q (LView.of l) q') :
    (armAuto (O := O)).step q l q' := by
  cases l with
  | rd md c v =>
    show (c.2 < recBase → q.child = true → ∀ x ∈ q.wins, (c, true) ∉ x.2) ∧
      q' = if c.2 < recBase then q.touch c false else q
    by_cases hc : c.2 < recBase
    · simp only [LView.of, hc, ↓reduceIte] at h
      exact ⟨fun _ => h.1, by simp only [hc, ↓reduceIte]; exact h.2⟩
    · simp only [LView.of, hc, ↓reduceIte] at h
      exact ⟨fun h' => absurd h' hc, by simp only [hc, ↓reduceIte]; exact h⟩
  | wr md c v =>
    show q' = if c.2 < recBase then q.touch c true else q
    by_cases hc : c.2 < recBase <;> simp only [LView.of, hc, ↓reduceIte] at h ⊢ <;> exact h
  | upd md c v v' =>
    show q' = if c.2 < recBase then q.touch c false else q
    by_cases hc : c.2 < recBase <;> simp only [LView.of, hc, ↓reduceIte] at h ⊢ <;> exact h
  | fence md =>
    rcases he : fnWinEntryOfLoc md.md md.acc with _ | ⟨w, f⟩ <;>
      rcases hx : fnWinExitOfLoc md.md md.acc with _ | w' <;>
      simp only [LView.of, he, hx] at h <;> simp only [armAuto, he, hx]
    · split at h <;> exact h
    all_goals exact h
  | _ => exact h

/-- **A move's events are read by `armAuto` when its signature is read by `armAutoV`.** -/
theorem liftA_arm {q q' : ArmQ} {l : List (Ev Event BAcc)}
    (h : armAutoV.Reads q (movSig sm race obs l) q') :
    ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Reads q (l.map Prod.snd) q' :=
  liftA_reads_of_movSig sm race obs (fun _ _ _ h => armAuto_of_armV h) (fun _ => rfl) h

/-! ## Windows touched one byte at a time -/

/-- `ArmQ.touch` on one window. -/
def touchW (c : ByteLoc) (wr : Bool) (x : Win) : Win :=
  if x.2.any (·.1 == c) then x else (x.1, (c, wr) :: x.2)

theorem touch_wins (q : ArmQ) (c : ByteLoc) (wr : Bool) :
    (q.touch c wr).wins = q.wins.map (touchW c wr) := rfl

theorem touchW_fst (c : ByteLoc) (wr : Bool) (x : Win) : (touchW c wr x).1 = x.1 := by
  unfold touchW; split <;> rfl

theorem touchW_mem {c : ByteLoc} {wr : Bool} {x : Win} {e : ByteLoc × Bool} (h : e ∈ x.2) :
    e ∈ (touchW c wr x).2 := by
  unfold touchW; split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem touchW_mem' {c : ByteLoc} {wr : Bool} {x : Win} {e : ByteLoc × Bool}
    (h : e ∈ (touchW c wr x).2) : e ∈ x.2 ∨ e = (c, wr) := by
  unfold touchW at h; split at h
  · exact .inl h
  · rcases List.mem_cons.mp h with h | h
    · exact .inr h
    · exact .inl h

theorem touchW_seen (c : ByteLoc) (wr : Bool) (x : Win) : c ∈ (touchW c wr x).2.map Prod.fst := by
  unfold touchW; split
  · rename_i h
    obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp h
    exact List.mem_map.2 ⟨y, hy, by simpa using hyc⟩
  · exact List.mem_map.2 ⟨(c, wr), List.mem_cons_self, rfl⟩

theorem touchW_of_seen {c : ByteLoc} {wr : Bool} {x : Win} (h : c ∈ x.2.map Prod.fst) :
    touchW c wr x = x := by
  have : x.2.any (·.1 == c) = true := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    exact List.any_eq_true.2 ⟨y, hy, by simp⟩
  unfold touchW; simp [this]

/-- A content view's touch of a window (an update and a read as no store). -/
def touchV : LView → Win → Win
  | .content c wr upd _ _ => touchW c (wr && !upd)
  | _ => id

/-- The touches of a list of views, on one window. -/
def foldW (ws : List LView) (x : Win) : Win := ws.foldl (fun x v => touchV v x) x

theorem foldW_cons (v : LView) (ws : List LView) (x : Win) :
    foldW (v :: ws) x = foldW ws (touchV v x) := rfl

theorem touchV_fst (v : LView) (x : Win) : (touchV v x).1 = x.1 := by
  cases v <;> simp [touchV, touchW_fst]

theorem touchV_mem {v : LView} {x : Win} {e : ByteLoc × Bool} (h : e ∈ x.2) :
    e ∈ (touchV v x).2 := by
  cases v <;> simp only [touchV, id] <;> first | exact touchW_mem h | exact h

theorem foldW_fst (ws : List LView) (x : Win) : (foldW ws x).1 = x.1 := by
  induction ws generalizing x with
  | nil => rfl
  | cons v ws ih => rw [foldW_cons, ih, touchV_fst]

theorem foldW_mem {ws : List LView} {x : Win} {e : ByteLoc × Bool} (h : e ∈ x.2) :
    e ∈ (foldW ws x).2 := by
  induction ws generalizing x with
  | nil => exact h
  | cons v ws ih => rw [foldW_cons]; exact ih (touchV_mem h)

theorem foldW_mem' {ws : List LView} {x : Win} {e : ByteLoc × Bool} (h : e ∈ (foldW ws x).2) :
    e ∈ x.2 ∨ ∃ c wr upd md g, LView.content c wr upd md g ∈ ws ∧ e = (c, wr && !upd) := by
  induction ws generalizing x with
  | nil => exact .inl h
  | cons v ws ih =>
    rw [foldW_cons] at h
    rcases ih h with h | ⟨c, wr, upd, md, g, hm, he⟩
    · cases v with
      | content c wr upd md g =>
        rcases touchW_mem' h with h | h
        · exact .inl h
        · exact .inr ⟨c, wr, upd, md, g, List.mem_cons_self, h⟩
      | _ => exact .inl h
    · exact .inr ⟨c, wr, upd, md, g, List.mem_cons_of_mem _ hm, he⟩

theorem foldW_seen {ws : List LView} {x : Win} {c : ByteLoc} {wr upd : Bool} {md : AccMode}
    {g : Nat} (h : LView.content c wr upd md g ∈ ws) : c ∈ (foldW ws x).2.map Prod.fst := by
  induction ws generalizing x with
  | nil => cases h
  | cons v ws ih =>
    rw [foldW_cons]
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨e, he, hec⟩ := List.mem_map.1 (touchW_seen c (wr && !upd) x)
      exact List.mem_map.2 ⟨e, foldW_mem he, hec⟩
    · exact ih h

theorem foldW_of_seen {ws : List LView} {x : Win}
    (h : ∀ c wr upd md g, LView.content c wr upd md g ∈ ws → c ∈ x.2.map Prod.fst) :
    foldW ws x = x := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    rw [foldW_cons]
    have hv : touchV v x = x := by
      cases v with
      | content c wr upd md g => exact touchW_of_seen (h c wr upd md g List.mem_cons_self)
      | _ => rfl
    rw [hv]; exact ih fun c wr upd md g hm => h c wr upd md g (List.mem_cons_of_mem _ hm)

theorem map_eq_self {F : Win → Win} : ∀ {W : List Win}, (∀ x ∈ W, F x = x) → W.map F = W
  | [], _ => rfl
  | x :: W, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      map_eq_self fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-! ## What every open window saw -/

/-- **No open window saw a byte stored first.** -/
def NoSt (W : List Win) : Prop := ∀ x ∈ W, ∀ c, (c, true) ∉ x.2

/-- **Every open window saw every byte of `B`.** -/
def Saw (B : List ByteLoc) (W : List Win) : Prop := ∀ x ∈ W, ∀ c ∈ B, c ∈ x.2.map Prod.fst

theorem noSt_cons {x : Win} {W : List Win} (h : NoSt (x :: W)) : NoSt W :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem saw_cons {B : List ByteLoc} {x : Win} {W : List Win} (h : Saw B (x :: W)) : Saw B W :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem saw_map {B : List ByteLoc} {W : List Win} {F : Win → Win} (h : Saw B W)
    (hF : ∀ x e, e ∈ x.2 → e ∈ (F x).2) : Saw B (W.map F) := by
  intro x hx c hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, he, hec⟩ := List.mem_map.1 (h y hy c hc)
  exact List.mem_map.2 ⟨e, hF y e he, hec⟩

/-- **Reads and updates touch every window as no store**: no new byte stored first. -/
theorem noSt_foldW {ws : List LView} {W : List Win} (h : NoSt W)
    (hws : ∀ c wr upd md g, LView.content c wr upd md g ∈ ws → (wr && !upd) = false) :
    NoSt (W.map (foldW ws)) := by
  intro x hx c hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rcases foldW_mem' hc with hc | ⟨c', wr, upd, md, g, hm, he⟩
  · exact h y hy c hc
  · simp only [Prod.mk.injEq] at he
    rw [hws c' wr upd md g hm] at he
    cases he.2

/-- **Views that are reads or updates**, from windows no byte was first stored in: read, every
window touched by each. -/
theorem arm_touchF {q : ArmQ} {ws : List LView}
    (hws : ∀ v ∈ ws, ∃ c wr upd md g, v = .content c wr upd md g ∧ (wr && !upd) = false)
    (hN : NoSt q.wins) :
    ∃ q', armAutoV.Reads q ws q' ∧ q'.child = q.child ∧ q'.wins = q.wins.map (foldW ws) := by
  induction ws generalizing q with
  | nil => exact ⟨q, .nil q, rfl, by rw [show foldW [] = id from rfl, List.map_id]⟩
  | cons v ws ih =>
    obtain ⟨c, wr, upd, md, g, rfl, hf⟩ := hws _ List.mem_cons_self
    have hst : armV q (.content c wr upd md g) (q.touch c false) := by
      cases wr
      · exact ⟨fun _ x hx => hN x hx c, rfl⟩
      · cases upd
        · simp at hf
        · rfl
    have hN₁ : NoSt (q.touch c false).wins := by
      rw [touch_wins]; intro x hx c' hc'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rcases touchW_mem' hc' with h | h
      · exact hN y hy c' h
      · simp at h
    obtain ⟨q', hr, h1, h2⟩ := ih (fun v hv => hws v (List.mem_cons_of_mem _ hv)) hN₁
    refine ⟨q', .cons hst hr, h1, ?_⟩
    rw [h2, touch_wins, List.map_map]
    congr 1; funext x; simp [foldW_cons, touchV, hf]

/-- **Stores**: read (no guard), every window touched by each. -/
theorem arm_stores {q : ArmQ} {ws : List LView}
    (hws : ∀ v ∈ ws, ∃ c md g, v = .content c true false md g) :
    ∃ q', armAutoV.Reads q ws q' ∧ q'.child = q.child ∧ q'.wins = q.wins.map (foldW ws) := by
  induction ws generalizing q with
  | nil => exact ⟨q, .nil q, rfl, by rw [show foldW [] = id from rfl, List.map_id]⟩
  | cons v ws ih =>
    obtain ⟨c, md, g, rfl⟩ := hws _ List.mem_cons_self
    obtain ⟨q', hr, h1, h2⟩ :=
      ih (q := q.touch c true) (fun v hv => hws v (List.mem_cons_of_mem _ hv))
    refine ⟨q', .cons (show armV q (.content c true false md g) (q.touch c true) from rfl) hr,
      h1, ?_⟩
    rw [h2, touch_wins, List.map_map]
    congr 1

/-- **Views that are no content read are read from every state.** -/
theorem arm_noread {q : ArmQ} {ws : List LView}
    (hws : ∀ v ∈ ws, ∀ c u md g, v ≠ .content c false u md g) : ∃ q', armAutoV.Reads q ws q' := by
  obtain ⟨q', hr, -⟩ := ThreadAuto.Reads.of_inv (A := armAutoV) (w := ws) (P := fun _ => True)
    (fun q₁ _ v hv => by
      cases v with
      | content c wr upd md g =>
        cases wr
        · exact absurd rfl (hws _ hv c upd md g)
        · exact ⟨_, rfl, trivial⟩
      | winIn w f => exact ⟨_, rfl, trivial⟩
      | winOut w => exact ⟨_, rfl, trivial⟩
      | _ => exact ⟨q₁, rfl, trivial⟩) (q := q) trivial
  exact ⟨q', hr⟩

/-- **The root reads every word** (`armAuto` refuses only a child's read). -/
theorem arm_root {q : ArmQ} (hc : q.child = false) (ws : List LView) :
    ∃ q', armAutoV.Reads q ws q' ∧ q'.child = false :=
  ThreadAuto.Reads.of_inv (A := armAutoV) (P := fun q => q.child = false)
    (fun q₁ h₁ v _ => by
      cases v with
      | content c wr upd md g =>
        cases wr
        · exact ⟨_, ⟨fun h => absurd (h₁.symm.trans h) (by simp), rfl⟩, h₁⟩
        · exact ⟨_, rfl, h₁⟩
      | winIn w f => exact ⟨_, rfl, h₁⟩
      | winOut w => exact ⟨_, rfl, h₁⟩
      | _ => exact ⟨q₁, rfl, h₁⟩) hc

/-! ## A child's phases -/

/-- **Where a child is, as `armAuto` needs it**: at its start; in `@worker` with nothing known
(`wA`), every window having seen `@lk` (`wL`), and `@count` (`wLC`); in `@lockit` before its
`xchg` (`lA`) or after (`lL`); returning into `@worker` (`wR`); in `@unlockit` before its store
(`u0`) or after (`u1`); ended (`fin`). -/
inductive SlPh where
  | start | wA | wL | wLC | lA | lL | wR | u0 | u1 | fin
  deriving DecidableEq

/-- The level of what every window saw: nothing, `@lk`, `@lk` and `@count`. -/
def SlPh.lvl : SlPh → Option Nat
  | .wA | .lA => some 0
  | .wL | .lL | .wR => some 1
  | .wLC => some 2
  | _ => none

/-- **What a phase asks of the open windows** (`K`: `@lk`'s bytes, `C`: `@count`'s). -/
def SlReq (K C : List ByteLoc) (W : List Win) : SlPh → Prop
  | .start => W = []
  | .wA | .lA => NoSt W
  | .wL | .lL | .wR => NoSt W ∧ Saw K W
  | .wLC => NoSt W ∧ Saw K W ∧ Saw C W
  | .u0 => ∃ x R, W = x :: R ∧ NoSt W ∧ Saw K R
  | .u1 => ∃ x R, W = x :: R ∧ NoSt R ∧ Saw K R
  | .fin => True

/-- A window entry: `@worker` at the start, `@lockit` from `@worker` knowing nothing, `@unlockit`
from `@worker` once every window saw `@lk`. -/
def SlPh.enter : SlPh → SlPh → Bool
  | .start, .wA | .wA, .lA | .wL, .u0 => true
  | _, _ => false

/-- A window exit: `@lockit`'s and `@unlockit`'s back into `@worker`, `@worker`'s at the end. -/
def SlPh.exit : SlPh → SlPh → Bool
  | .lL, .wR | .u1, .wR | .wA, .fin => true
  | _, _ => false

/-- A move with no view keeps the windows: to a phase that asks no more, and is no entry or exit. -/
def SlPh.quiet : SlPh → SlPh → Bool
  | .fin, .fin => true
  | p, p' => !(p.enter p') && !(p.exit p') && match p.lvl, p'.lvl with
    | some a, some b => decide (b ≤ a)
    | _, _ => false

/-- **A child's moves, by phase** (the views' signature, the next phase, the window fields `nwin`,
`fwins` before and after): a move with no view; a window entry (`nwin + 1` pushed); `ret`'s exit of
the top window; reads; `@count`'s load (every byte of `C`); `@lk`'s `xchg` (every byte of `K`,
updated); `@count`'s store (bytes of `C`); `@lk`'s store (bytes of `K`). -/
inductive SlTr (K C : List ByteLoc) : SlPh → SlPh → List LView → Nat → Nat → List Nat → List Nat →
    Prop where
  | quiet {p p' : SlPh} {n : Nat} {fw : List Nat} : p.quiet p' = true → SlTr K C p p' [] n n fw fw
  | enter {p p' : SlPh} {n : Nat} {fw : List Nat} {f : FnId} : p.enter p' = true →
      SlTr K C p p' [.winIn (n + 1) f] n (n + 1) fw ((n + 1) :: fw)
  | exit {p p' : SlPh} {n : Nat} {fw : List Nat} : p.exit p' = true →
      SlTr K C p p' (if fw.headD 0 = 0 then [] else [.winOut (fw.headD 0)]) n n fw fw.tail
  | read {p : SlPh} {vs : List LView} {n : Nat} {fw : List Nat} : p.lvl.isSome = true →
      (∀ v ∈ vs, ∃ c u md g, v = .content c false u md g) → SlTr K C p p vs n n fw fw
  | readC {vs : List LView} {n : Nat} {fw : List Nat} :
      (∀ v ∈ vs, ∃ c u md g, v = .content c false u md g) →
      (∀ c ∈ C, ∃ u md g, LView.content c false u md g ∈ vs) → SlTr K C .wL .wLC vs n n fw fw
  | updK {vs : List LView} {n : Nat} {fw : List Nat} :
      (∀ v ∈ vs, ∃ c md g, v = .content c true true md g) →
      (∀ c ∈ K, ∃ md g, LView.content c true true md g ∈ vs) → SlTr K C .lA .lL vs n n fw fw
  | writeC {vs : List LView} {n : Nat} {fw : List Nat} :
      (∀ v ∈ vs, ∃ c md g, v = .content c true false md g ∧ c ∈ C) → SlTr K C .wLC .wL vs n n fw fw
  | storeK {vs : List LView} {n : Nat} {fw : List Nat} :
      (∀ v ∈ vs, ∃ c md g, v = .content c true false md g ∧ c ∈ K) → SlTr K C .u0 .u1 vs n n fw fw

/-- **The windows' ids are the thread's `fwins`**, newest first, each between `1` and `nwin`. -/
def SlIds (W : List Win) (fw : List Nat) (n : Nat) : Prop :=
  W.map Prod.fst = fw ∧ (W.map Prod.fst).Pairwise (· > ·) ∧ ∀ x ∈ W, 0 < x.1 ∧ x.1 ≤ n

theorem req_noSt {K C : List ByteLoc} {W : List Win} {p : SlPh} (hp : p.lvl.isSome = true)
    (h : SlReq K C W p) : NoSt W := by
  cases p <;> simp_all [SlPh.lvl, SlReq]

theorem req_quiet {K C : List ByteLoc} {W : List Win} {p p' : SlPh} (hq : p.quiet p' = true)
    (h : SlReq K C W p) : SlReq K C W p' := by
  cases p <;> cases p' <;> simp_all [SlPh.quiet, SlPh.lvl, SlReq]

/-- **A normal phase's requirement survives touches that add no byte stored first.** -/
theorem req_map {K C : List ByteLoc} {W : List Win} {p : SlPh} {F : Win → Win}
    (hp : p.lvl.isSome = true) (h : SlReq K C W p) (hF : ∀ x e, e ∈ x.2 → e ∈ (F x).2)
    (hN : NoSt W → NoSt (W.map F)) : SlReq K C (W.map F) p := by
  cases p <;> simp only [SlPh.lvl, Option.isSome_none, Bool.false_eq_true] at hp <;>
    simp only [SlReq] at h ⊢
  · exact hN h
  · exact ⟨hN h.1, saw_map h.2 hF⟩
  · exact ⟨hN h.1, saw_map h.2.1 hF, saw_map h.2.2 hF⟩
  · exact hN h
  · exact ⟨hN h.1, saw_map h.2 hF⟩
  · exact ⟨hN h.1, saw_map h.2 hF⟩

theorem ids_map {W : List Win} {fw : List Nat} {n : Nat} {F : Win → Win} (hF : ∀ x, (F x).1 = x.1)
    (h : SlIds W fw n) : SlIds (W.map F) fw n := by
  have hm : (W.map F).map Prod.fst = W.map Prod.fst := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => hF x
  refine ⟨hm.trans h.1, hm ▸ h.2.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [hF]; exact h.2.2 y hy

/-- **A child's move `SlTr` allows is read by `armAuto`**, and the windows it leaves meet the next
phase's requirement and the next window fields. -/
theorem sl_tr_step {K C : List ByteLoc} {p p' : SlPh} {vs : List LView} {n n' : Nat}
    {fw fw' : List Nat} {q : ArmQ} (hR : SlReq K C q.wins p) (hI : SlIds q.wins fw n)
    (hT : SlTr K C p p' vs n n' fw fw') :
    ∃ q', armAutoV.Reads q vs q' ∧ q'.child = q.child ∧ SlReq K C q'.wins p' ∧
      SlIds q'.wins fw' n' := by
  cases hT with
  | quiet hq => exact ⟨q, .nil q, rfl, req_quiet hq hR, hI⟩
  | @enter _ _ _ _ f he =>
    refine ⟨{ q with wins := (n + 1, []) :: q.wins }, .cons rfl (.nil _), rfl, ?_, ?_⟩
    · cases p <;> cases p' <;> simp [SlPh.enter] at he <;> simp only [SlReq] at hR ⊢
      · intro x hx c hc
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hc
        · rw [hR] at hx; cases hx
      · intro x hx c hc
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hc
        · exact hR x hx c hc
      · refine ⟨_, _, rfl, fun x hx c hc => ?_, hR.2⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hc
        · exact hR.1 x hx c hc
    · obtain ⟨h1, h2, h3⟩ := hI
      refine ⟨by simp [h1], ?_, fun x hx => ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨fun a ha => ?_, h2⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact Nat.lt_succ_of_le (h3 y hy).2
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨Nat.succ_pos _, Nat.le_refl _⟩
        · exact ⟨(h3 x hx).1, Nat.le_succ_of_le (h3 x hx).2⟩
  | exit he =>
    obtain ⟨h1, h2, h3⟩ := hI
    cases hW : q.wins with
    | nil =>
      rw [hW] at h1; subst h1
      refine ⟨q, ?_, rfl, ?_, by rw [hW]; exact ⟨rfl, List.Pairwise.nil, fun _ h => (by cases h)⟩⟩
      · simp only [List.map_nil, List.headD_nil]; exact .nil q
      · rw [hW]; rw [hW] at hR
        cases p <;> cases p' <;> simp [SlPh.exit] at he <;> simp [SlReq, NoSt, Saw] at hR ⊢
    | cons x R =>
      rw [hW] at h1 h2 h3 hR; subst h1
      have hx0 : x.1 ≠ 0 := Nat.pos_iff_ne_zero.mp (h3 x List.mem_cons_self).1
      have hlt : ∀ y ∈ R, y.1 < x.1 := by
        intro y hy
        simp only [List.map_cons, List.pairwise_cons] at h2
        exact h2.1 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)
      have hR' : SlReq K C R p' := by
        cases p <;> cases p' <;> simp [SlPh.exit] at he <;> simp only [SlReq] at hR ⊢
        · exact ⟨noSt_cons hR.1, saw_cons hR.2⟩
        · obtain ⟨x', R', hW', hN, hS⟩ := hR
          cases hW'; exact ⟨hN, hS⟩
      refine ⟨{ q with wins := R }, ?_, rfl, hR', ?_⟩
      · simp only [List.map_cons, List.headD_cons, hx0, ↓reduceIte]
        refine .cons (show _ = _ from ?_) (.nil _)
        rw [hW]
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        congr 1
        exact (List.filter_eq_self.2 fun y hy => by simp [Nat.ne_of_lt (hlt y hy)]).symm
      · simp only [List.map_cons, List.pairwise_cons, List.tail_cons] at h2 ⊢
        exact ⟨rfl, h2.2, fun y hy => h3 y (List.mem_cons_of_mem _ hy)⟩
  | read hp hws =>
    have hN : ∀ c wr upd md g, LView.content c wr upd md g ∈ vs → (wr && !upd) = false := by
      intro c wr upd md g hm
      obtain ⟨c', u, md', g', he⟩ := hws _ hm
      cases he; rfl
    obtain ⟨q', hr, hc, hw⟩ := arm_touchF (fun v hv => by
      obtain ⟨c, u, md, g, rfl⟩ := hws v hv; exact ⟨c, false, u, md, g, rfl, rfl⟩) (req_noSt hp hR)
    refine ⟨q', hr, hc, ?_, ?_⟩
    · rw [hw]; exact req_map hp hR (fun _ _ he => foldW_mem he) (fun hN' => noSt_foldW hN' hN)
    · rw [hw]; exact ids_map (foldW_fst _) hI
  | readC hws hC =>
    have hN : ∀ c wr upd md g, LView.content c wr upd md g ∈ vs → (wr && !upd) = false := by
      intro c wr upd md g hm
      obtain ⟨c', u, md', g', he⟩ := hws _ hm
      cases he; rfl
    obtain ⟨q', hr, hc, hw⟩ := arm_touchF (fun v hv => by
      obtain ⟨c, u, md, g, rfl⟩ := hws v hv; exact ⟨c, false, u, md, g, rfl, rfl⟩) hR.1
    refine ⟨q', hr, hc, ?_, by rw [hw]; exact ids_map (foldW_fst _) hI⟩
    rw [hw]
    refine ⟨noSt_foldW hR.1 hN, saw_map hR.2 fun _ _ he => foldW_mem he, fun x hx c hc => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u, md, g, hm⟩ := hC c hc
    exact foldW_seen hm
  | updK hws hK =>
    have hN : ∀ c wr upd md g, LView.content c wr upd md g ∈ vs → (wr && !upd) = false := by
      intro c wr upd md g hm
      obtain ⟨c', md', g', he⟩ := hws _ hm
      cases he; rfl
    obtain ⟨q', hr, hc, hw⟩ := arm_touchF (fun v hv => by
      obtain ⟨c, md, g, rfl⟩ := hws v hv; exact ⟨c, true, true, md, g, rfl, rfl⟩) hR
    refine ⟨q', hr, hc, ?_, by rw [hw]; exact ids_map (foldW_fst _) hI⟩
    rw [hw]
    refine ⟨noSt_foldW hR hN, fun x hx c hc => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨md, g, hm⟩ := hK c hc
    exact foldW_seen hm
  | writeC hws =>
    obtain ⟨q', hr, hc, hw⟩ := arm_stores (fun v hv => by
      obtain ⟨c, md, g, rfl, -⟩ := hws v hv; exact ⟨c, md, g, rfl⟩)
    have hid : q.wins.map (foldW vs) = q.wins := map_eq_self fun x hx => foldW_of_seen
      fun c wr upd md g hm => by
        obtain ⟨c', md', g', he, hc'⟩ := hws _ hm
        cases he; exact hR.2.2 x hx c hc'
    rw [hid] at hw
    exact ⟨q', hr, hc, by rw [hw]; exact ⟨hR.1, hR.2.1⟩, by rw [hw]; exact hI⟩
  | storeK hws =>
    obtain ⟨x, R, hW, hN, hS⟩ := hR
    obtain ⟨q', hr, hc, hw⟩ := arm_stores (fun v hv => by
      obtain ⟨c, md, g, rfl, -⟩ := hws v hv; exact ⟨c, md, g, rfl⟩)
    have hid : R.map (foldW vs) = R := map_eq_self fun y hy => foldW_of_seen
      fun c wr upd md g hm => by
        obtain ⟨c', md', g', he, hc'⟩ := hws _ hm
        cases he; exact hS y hy c hc'
    have hI' := ids_map (F := foldW vs) (foldW_fst _) hI
    rw [hW, List.map_cons, hid] at hw hI'
    rw [hW] at hN
    exact ⟨q', hr, hc, by rw [hw]; exact ⟨_, R, rfl, noSt_cons hN, hS⟩, by rw [hw]; exact hI'⟩

/-- **Every sublist of a signature `SlTr` allows is read** (a faulting move's judged events). -/
theorem sl_tr_sub {K C : List ByteLoc} {p p' : SlPh} {vs ws : List LView} {n n' : Nat}
    {fw fw' : List Nat} {q : ArmQ} (hR : SlReq K C q.wins p) (hT : SlTr K C p p' vs n n' fw fw')
    (hws : List.Sublist ws vs) : ∃ q', armAutoV.Reads q ws q' := by
  have noread : (∀ v ∈ vs, ∀ c u md g, v ≠ .content c false u md g) →
      ∃ q', armAutoV.Reads q ws q' :=
    fun h => arm_noread fun v hv => h v (hws.subset hv)
  have touchF : (∀ v ∈ vs, ∃ c wr upd md g, v = .content c wr upd md g ∧ (wr && !upd) = false) →
      NoSt q.wins → ∃ q', armAutoV.Reads q ws q' := fun h hN => by
    obtain ⟨q', hr, -⟩ := arm_touchF (fun v hv => h v (hws.subset hv)) hN
    exact ⟨q', hr⟩
  cases hT with
  | quiet => exact noread fun v hv => by cases hv
  | enter => exact noread fun v hv c u md g he => by simp at hv; subst hv; cases he
  | exit => exact noread fun v hv c u md g he => by split at hv <;> simp at hv; subst hv; cases he
  | read hp h => exact touchF (fun v hv => by
      obtain ⟨c, u, md, g, rfl⟩ := h v hv; exact ⟨c, false, u, md, g, rfl, rfl⟩) (req_noSt hp hR)
  | readC h => exact touchF (fun v hv => by
      obtain ⟨c, u, md, g, rfl⟩ := h v hv; exact ⟨c, false, u, md, g, rfl, rfl⟩) hR.1
  | updK h => exact touchF (fun v hv => by
      obtain ⟨c, md, g, rfl⟩ := h v hv; exact ⟨c, true, true, md, g, rfl, rfl⟩) hR
  | writeC h => exact noread (fun v hv c u md g he => by
      obtain ⟨c', md', g', rfl, -⟩ := h v hv; cases he)
  | storeK h => exact noread (fun v hv c u md g he => by
      obtain ⟨c', md', g', rfl, -⟩ := h v hv; cases he)

/-! ## The phase of a child, read off its control -/

/-- `@worker`'s phases: in `for.body` (block 3) after `call @lockit` every window saw `@lk`, and
after `load @count` (pc 2, 3) also `@count`. -/
def slWorkerPh (blk pc : Nat) : SlPh :=
  if blk = 3 then (if pc = 0 then .wA else if pc = 1 then .wL else if pc ≤ 3 then .wLC else .wL)
  else .wA

/-- `@lockit`'s phases: before the `xchg` (its entry, `while.cond` at pc 0), or after. -/
def slLockPh (blk pc : Nat) : SlPh := if blk = 0 ∨ (blk = 1 ∧ pc = 0) then .lA else .lL

/-- `@unlockit`'s phases: before its store, or after. -/
def slUnlockPh (pc : Nat) : SlPh := if pc = 0 then .u0 else .u1

/-- **A Spinlock child's phase, read off a status**: at `@worker`'s call on an empty stack; in
`@worker` (also suspended at its call); in `@lockit` or `@unlockit` above `@worker`; returning into
`@worker`; at or past its end. -/
def slPhaseOf {pick : Pick} {μ : Type} (s : Status μ (TCtlG (GMem pick)) Ret) : Option SlPh :=
  match s with
  | .run (.mach (.call ct [])) => match ct.code with
    | .fn 0 => some .start
    | _ => none
  | .run (.mach (.call _ [.fn fr])) => if fr.fn = 0 then some (slWorkerPh fr.blk fr.pc) else none
  | .run (.mach (.exec (.fn fr) [])) => if fr.fn = 0 then some (slWorkerPh fr.blk fr.pc) else none
  | .run (.mach (.exec (.fn fr) [.fn fw])) =>
    if fw.fn = 0 then
      (if fr.fn = 1 then some (slLockPh fr.blk fr.pc)
       else if fr.fn = 2 then some (slUnlockPh fr.pc) else none)
    else none
  | .run (.mach (.ret _ [.fn fw])) => if fw.fn = 0 then some .wR else none
  | .run (.mach (.ret _ [])) => some .fin
  | .done _ => some .fin
  | _ => none

/-- **A thread entry's phase** (`slPhaseOf` its status). -/
abbrev slPhase {pick : Pick} (th : ThrG pick) : Option SlPh := slPhaseOf th.status

/-- `@lk`'s (global 1) or `@count`'s (global 0) four bytes, at the thread's address table. -/
def slBytes {pick : Pick} (th : ThrG pick) (g : Nat) : List ByteLoc :=
  match th.st.addrs.globals[g]? with
  | some q => (List.range 4).map fun j => (q.blk, q.off.toNat + j)
  | none => []

theorem slBytes_congr {pick : Pick} {th th' : ThrG pick}
    (h : th'.st.addrs.globals = th.st.addrs.globals) (g : Nat) : slBytes th' g = slBytes th g := by
  simp only [slBytes, h]

/-! ## The invariant, the moves, `Follows` -/

/-- **Spinlock's `armAuto` invariant**: a child is marked as one; a thread invariant `J`; a child is
at a phase (`slPhase`) whose requirement its windows meet, with their ids its `fwins`. -/
def SlArmInv (pick : Pick) (J : Tid → ThrG pick → Prop) (t : Tid) (th : ThrG pick) (q : ArmQ) :
    Prop :=
  (q.child = true ↔ t ≠ Tid.root) ∧ J t th ∧
    (t ≠ Tid.root → ∃ p, slPhase th = some p ∧ SlReq (slBytes th 1) (slBytes th 0) q.wins p ∧
      SlIds q.wins th.st.mem.mem.fwins th.st.mem.mem.nwin)

/-! ### A step's window fields -/

/-- **The window fields after a move from phase `p` to `p'`** (`nwin`, `fwins`): an entry pushes
`nwin + 1`, an exit pops the top, every other move keeps them. -/
def slFw (p p' : SlPh) (n : Nat) (fw : List Nat) : Nat × List Nat :=
  if p.enter p' then (n + 1, (n + 1) :: fw) else if p.exit p' then (n, fw.tail) else (n, fw)

/-- **`SlTr` fixes the window fields** to `slFw`. -/
theorem SlTr.fw_eq {K C : List ByteLoc} {p p' : SlPh} {vs : List LView} {n n' : Nat}
    {fw fw' : List Nat} (h : SlTr K C p p' vs n n' fw fw') : (n', fw') = slFw p p' n fw := by
  cases h with
  | quiet hq =>
    cases p <;> cases p' <;> simp_all [SlPh.quiet, SlPh.lvl, SlPh.enter, SlPh.exit, slFw]
  | enter he => simp [slFw, he]
  | exit hx => cases p <;> cases p' <;> simp_all [SlPh.enter, SlPh.exit, slFw]
  | read hp => cases p <;> simp [SlPh.enter, SlPh.exit, slFw]
  | readC => simp [SlPh.enter, SlPh.exit, slFw]
  | updK => simp [SlPh.enter, SlPh.exit, slFw]
  | writeC => simp [SlPh.enter, SlPh.exit, slFw]
  | storeK => simp [SlPh.enter, SlPh.exit, slFw]

/-- **`SlTr` with its window fields as `slFw` gives them.** -/
theorem SlTr.to_slFw {K C : List ByteLoc} {p p' : SlPh} {vs : List LView} {n n' : Nat}
    {fw fw' : List Nat} (h : SlTr K C p p' vs n n' fw fw') :
    SlTr K C p p' vs n (slFw p p' n fw).1 fw (slFw p p' n fw).2 := by
  rw [← h.fw_eq]; exact h

/-! ### What the moves must give -/

/-- **The views of a running child's move at phase `p`** (`sig_*` per point, at the move level): a
move without a fault has a signature `SlTr` allows to the phase `p'` of the entry it leaves, with
the window fields `slFw` gives; a faulting one, a prefix of such a signature. -/
def SlViews (pick : Pick) (i : Tid) (th : ThrG pick) (p : SlPh) : Prop :=
  (∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' → ∃ p',
    SlTr (slBytes th 1) (slBytes th 0) p p' (movSig sm race obs l) th.st.mem.mem.nwin
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).2 ∧
    ∀ th', k'.get i = some th' → slPhase th' = some p') ∧
  (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick slMod) po k i l f k' → ∃ vs p',
    movSig sm race obs l <+: vs ∧
    SlTr (slBytes th 1) (slBytes th 0) p p' vs th.st.mem.mem.nwin
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).2)

/-- **A step keeps the address table** (`StepCtl`, the form of `ctl_addrs`). -/
def SlAddrs (pick : Pick) (i : Tid) (c : TCtlG (GMem pick)) (th : ThrG pick) : Prop :=
  StepCtl pick slMod i c th.st fun _ s₁ => s₁.addrs.globals = th.st.addrs.globals

/-- **A step's window fields are `slFw`'s** (`StepCtl`): an entry of a defined function pushes
`nwin + 1` on `fwins`, a `ret` pops it, every other step keeps both. A hypothesis:
`sig_enter`/`sig_ret` and `ctl_*` say nothing of `nwin`, `fwins`. -/
def SlWinFields (pick : Pick) (i : Tid) (c : TCtlG (GMem pick)) (th : ThrG pick) (p : SlPh) :
    Prop :=
  StepCtl pick slMod i c th.st fun nx s₁ => ∀ p', slPhaseOf (nx.status th.next) = some p' →
    (s₁.mem.mem.nwin, s₁.mem.mem.fwins) = slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins

/-- **A child not running** (blocked, ended): its moves at the move level, as `SlTr` allows. -/
def SlStill (pick : Pick) (i : Tid) (th : ThrG pick) (p : SlPh) : Prop :=
  (∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' → ∃ p' n' fw',
    SlTr (slBytes th 1) (slBytes th 0) p p' (movSig sm race obs l) th.st.mem.mem.nwin n'
      th.st.mem.mem.fwins fw' ∧
    ∀ th', k'.get i = some th' → slPhase th' = some p' ∧
      th'.st.addrs.globals = th.st.addrs.globals ∧ th'.st.mem.mem.nwin = n' ∧
      th'.st.mem.mem.fwins = fw') ∧
  (∀ po k k' l f, k.get i = some th → MoveFault (Pg pick slMod) po k i l f k' →
    ∃ vs p' n' fw', movSig sm race obs l <+: vs ∧
      SlTr (slBytes th 1) (slBytes th 0) p p' vs th.st.mem.mem.nwin n' th.st.mem.mem.fwins fw')

/-- **What `sl_arm_follows_of` needs of the moves**: for an entry `J` holds of (a thread invariant),
every move without a fault keeps `J` and starts each thread it creates as a child at `@worker`'s
call with no window, under `J`; a running child at phase `p` steps as `SlViews` (the views),
`SlAddrs` (controls) and `SlWinFields` say; a child not running moves as `SlStill` says. -/
def SlArmMoves (pick : Pick) (J : Tid → ThrG pick → Prop) : Prop :=
  ∀ (i : Tid) (th : ThrG pick), J i th.own →
    (∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' →
      (∀ th', k'.get i = some th' → J i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u →
        t ≠ Tid.root ∧ J t u.own ∧ slPhase u = some .start ∧ u.st.mem.mem.fwins = []) ∧
    (i ≠ Tid.root → ∀ p, slPhase th = some p →
      (∀ c, th.status = .run c →
        SlViews sm race obs pick i th p ∧ SlAddrs pick i c th ∧ SlWinFields pick i c th p) ∧
      ((∀ c, th.status ≠ .run c) → SlStill sm race obs pick i th p))

/-- **Spinlock: `armAuto` follows the moves** with `SlArmInv`, from `SlArmMoves`. -/
theorem sl_arm_follows_of (pick : Pick) (J : Tid → ThrG pick → Prop)
    (h : SlArmMoves sm race obs pick J) (po : POrc) :
    ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows
      (JU pick slMod po) (Pg pick slMod) po
      (SlArmInv pick J) (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hk ⟨hch, hJ, hP⟩ hm
    obtain ⟨hok, hch'⟩ := h i th hJ
    obtain ⟨hJ', -⟩ := hok po k k' l hk hm
    by_cases hr : i = Tid.root
    · have hc : q.child = false := by cases hq : q.child <;> simp_all
      obtain ⟨q', hrd, hc'⟩ := arm_root hc (movSig sm race obs l)
      exact ⟨q', liftA_arm sm race obs hrd, fun th' hk' =>
        ⟨by simp [hc', hr], hJ' th' hk', fun h' => absurd hr h'⟩⟩
    obtain ⟨p, hp, hR, hI⟩ := hP hr
    obtain ⟨hrun, hstill⟩ := hch' hr p hp
    by_cases hc : ∃ c, th.status = .run c
    · obtain ⟨c, hat⟩ := hc
      obtain ⟨hV, hA, hW⟩ := hrun c hat
      have hAW : StepCtl pick slMod i c th.st fun nx s₁ => s₁.addrs.globals = th.st.addrs.globals ∧
          ∀ p', slPhaseOf (nx.status th.next) = some p' →
            (s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
              slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins :=
        fun o x l' nx s₁ hr' => ⟨hA o x l' nx s₁ hr', hW o x l' nx s₁ hr'⟩
      obtain ⟨p', hT, hph⟩ := hV.1 po k k' l hk hm
      obtain ⟨nx, s₁, ⟨ha, hw⟩, hpost⟩ := moveOk_ctl hat hAW hk hm
      obtain ⟨q', hrd, hc', hR', hI'⟩ := sl_tr_step hR hI hT
      refine ⟨q', liftA_arm sm race obs hrd, fun th' hk' => ⟨hc' ▸ hch, hJ' th' hk', fun _ => ?_⟩⟩
      obtain ⟨hst, hsts⟩ := hpost th' hk'
      have hph' := hph th' hk'
      have hfw := hw p' (by rw [← hsts]; exact hph')
      refine ⟨p', hph', ?_, ?_⟩
      · show SlReq (slBytes th' 1) (slBytes th' 0) q'.wins p'
        have ha' : th'.st.addrs.globals = th.st.addrs.globals := by rw [hst]; exact ha
        rw [slBytes_congr ha', slBytes_congr ha']; exact hR'
      · show SlIds q'.wins th'.st.mem.mem.fwins th'.st.mem.mem.nwin
        rw [hst, (Prod.mk.inj hfw).1, (Prod.mk.inj hfw).2]; exact hI'
    · obtain ⟨hmv, -⟩ := hstill fun c h' => hc ⟨c, h'⟩
      obtain ⟨p', n', fw', hT, hpost⟩ := hmv po k k' l hk hm
      obtain ⟨q', hrd, hc', hR', hI'⟩ := sl_tr_step hR hI hT
      refine ⟨q', liftA_arm sm race obs hrd, fun th' hk' => ⟨hc' ▸ hch, hJ' th' hk', fun _ => ?_⟩⟩
      obtain ⟨hp', ha, hn, hf⟩ := hpost th' hk'
      refine ⟨p', hp', ?_, ?_⟩
      · show SlReq (slBytes th' 1) (slBytes th' 0) q'.wins p'
        rw [slBytes_congr ha, slBytes_congr ha]; exact hR'
      · show SlIds q'.wins th'.st.mem.mem.fwins th'.st.mem.mem.nwin
        rw [hn, hf]; exact hI'
  spawn := by
    intro k k' i t th u q l hk hI hm hkt hku
    obtain ⟨ht, hJu, hpu, hfu⟩ := ((h i th hI.2.1).1 po k k' l hk hm).2 t u hkt hku
    refine ⟨{ child := true, wins := [] }, ⟨rfl, by simp [ht]⟩, ⟨by simp [ht], hJu, fun _ => ?_⟩⟩
    refine ⟨.start, hpu, rfl, ?_⟩
    show SlIds [] u.st.mem.mem.fwins u.st.mem.mem.nwin
    rw [hfu]; exact ⟨rfl, List.Pairwise.nil, fun _ h => (by cases h)⟩
  fault := by
    intro k k' i th q f l' l'' hk ⟨hch, hJ, hP⟩ hmf hj
    by_cases hr : i = Tid.root
    · have hc : q.child = false := by cases hq : q.child <;> simp_all
      obtain ⟨q', hrd, -⟩ := arm_root hc (movSig sm race obs l'')
      exact ⟨q', liftA_arm sm race obs hrd, trivial⟩
    obtain ⟨p, hp, hR, -⟩ := hP hr
    obtain ⟨hrun, hstill⟩ := (h i th hJ).2 hr p hp
    have hsub : ∀ {vs : List LView} {p' n' fw'}, movSig sm race obs l' <+: vs →
        SlTr (slBytes th 1) (slBytes th 0) p p' vs th.st.mem.mem.nwin n' th.st.mem.mem.fwins fw' →
        ∃ q', ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Reads
            q (l''.map Prod.snd) q' ∧ True :=
      fun hpre hT => by
        obtain ⟨q', hrd⟩ := sl_tr_sub hR hT
          ((movSig_sublist sm race obs (ju_sublist hj)).trans hpre.sublist)
        exact ⟨q', liftA_arm sm race obs hrd, trivial⟩
    by_cases hc : ∃ c, th.status = .run c
    · obtain ⟨c, hat⟩ := hc
      obtain ⟨vs, p', hpre, hT⟩ := ((hrun c hat).1).2 po k k' l' f hk hmf
      exact hsub hpre hT
    · obtain ⟨vs, p', n', fw', hpre, hT⟩ :=
        (hstill fun c h' => hc ⟨c, h'⟩).2 po k k' l' f hk hmf
      exact hsub hpre hT

/-- **Spinlock's `armAuto` start**: the root alone, as no child, with no window. -/
theorem sl_arm_init_of (pick : Pick) (J : Tid → ThrG pick → Prop)
    (hJ : ∀ t th, (K0 pick slMod 3 []).get t = some th → J t th.own) :
    ∀ t th, (K0 pick slMod 3 []).get t = some th →
      ∃ q₀, (armAuto (O := O)).init t q₀ ∧ SlArmInv pick J t th.own q₀ := by
  intro t th h
  obtain ⟨rfl, -⟩ := k0_get h
  exact ⟨{ child := false, wins := [] }, ⟨rfl, by simp⟩,
    ⟨by simp, hJ _ th h, fun h' => absurd rfl h'⟩⟩

/-! ## The link (`slArmMoves`)

`slMod`'s conditions; the thread invariant `SlJ` (`WinInv` for the armed-children route and
`MixJE`); `SlJ` kept (`slJ_keep`); a running child's moves at `@worker`'s phases (`sl_worker_moves`)
and at `@lockit`'s and `@unlockit`'s (`sl_lock_moves`): `sig_*` and `ctl_*` per point; the address
table (`sl_addrs`, `mix_ctl`); a child not running (`sl_still`). -/

theorem sl_frag : slMod.SumFrag = true := by decide +kernel
theorem sl_spawns : slMod.spawns = true := by decide +kernel
theorem sl_roots : slMod.rootsNoParam = true := by decide +kernel
theorem sl_entry : slMod.entryBlocks = true := by decide +kernel
theorem sl_apart : slMod.RootApart 3 = true := by decide +kernel
theorem sl_ptrs : slMod.PtrsFromAlloca 3 = true := by decide +kernel
theorem sl_main : (slMod.funcs[3]?).isSome = true := by decide +kernel
theorem sl_wf : slMod.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)
theorem sl_noErrno : slMod.noErrnoObj = true := by decide +kernel
theorem sl_noSingle : slMod.noSingleFlag = true := by decide +kernel

/-! ## Facts about calls and window counters -/

/-- **A `call` of a defined function in `slMod` suspends its frame at the call** (a control fact;
proved below, `sl_callSusp`). `ctl_exec`'s `FnNextC` (and `FnCtlK`) also let a frame at a `call`
step to its next point, as a call of an intrinsic does; a direct call of a definition never does:
every end of the step is the call of `g` above the frame, kept at its point. -/
def SlCallSusp (pick : Pick) : Prop :=
  ∀ (i : Tid) (st₀ : StG (GMem pick)) (fr : FnFrame) (st : List CallFrame) (c : Call) (g : FnId),
    InstAt slMod fr (.call c) → c.callee = .defined g →
    StepCtlN pick slMod i (.mach (.exec (.fn fr) st)) st₀ fun nx =>
      ∃ ct fr', nx = .cont (.mach (.call ct (.fn fr' :: st))) ∧ fr'.fn = fr.fn ∧
        fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧ ct.code = .fn g

/-- **A `call` instruction of `slMod` keeps the windows' counters** (`CtlKeep.lean`'s `ctl_kp_of`
and `ctl_win_of` leave a call instruction open as `hcall`; only `nwin` and `fwins` are asked
here). -/
def SlCallKeep (pick : Pick) : Prop :=
  ∀ (i : Tid) (st₀ : StG (GMem pick)) (fr : FnFrame) (st : List CallFrame) (c : Call),
    InstAt slMod fr (.call c) →
    StepCtl pick slMod i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins

/-- **A pending call is the call instruction of the frame below it** (a thread invariant:
`ctl_exec`'s `FnNextC` leaves the call so, and the callee's entry consumes it; neither `ThrWfS` nor
`WinInv` keeps it, `FrameWf` asking only a point before the terminator). -/
def SlPendCall (pick : Pick) (th : ThrG pick) : Prop :=
  ∀ ct fr st, th.status = .run (.mach (.call ct (.fn fr :: st))) →
    ∃ c, InstAt slMod fr (.call c) ∧ ∀ g, c.callee = .defined g → ct.code = .fn g

/-- **A return into a function frame returns to a frame suspended at a call instruction** (a thread
invariant: `FrameWf`'s docstring says so, its definition asks only a point before the
terminator). -/
def SlRetCall (pick : Pick) (th : ThrG pick) : Prop :=
  ∀ r fr st, th.status = .run (.mach (.ret r (.fn fr :: st))) → ∃ c, InstAt slMod fr (.call c)



/-- **The calls' facts of one control**: a pending call is the call instruction of the frame below
it, with the callee as its target; a return into a function frame goes into a frame at a call. -/
def CallsOkC {pick : Pick} (c : TCtlG (GMem pick)) : Prop :=
  (∀ ct fr st, c = .mach (.call ct (.fn fr :: st)) →
    ∃ cl, InstAt slMod fr (.call cl) ∧ ∀ g, cl.callee = .defined g → ct.code = .fn g) ∧
  (∀ r fr st, c = .mach (.ret r (.fn fr :: st)) → ∃ cl, InstAt slMod fr (.call cl))

/-- **No `errno` object, and only the root at a set-up, its entry set-up.** `slMod` declares no
`errno` object (`noErrnoObj`): the root's set-up records none (`ctl_init_errno`), and a created
thread starts with none (`child_addrs`), so at its start call (`childCtl`), not at a set-up. -/
def SlNoErrno (pick : Pick) (t : Tid) (th : ThrG pick) : Prop :=
  th.st.addrs.errno = none ∧
    ∀ su, th.status = .run (.init su) → t = Tid.root ∧ ∃ f args, su = entrySetup slMod f args

/-- **Spinlock's thread invariant for the link**: the window invariant of the armed-children route
(`WinInv`, for some reading: a child starts at a start routine, `@worker`), `MixJE` (a well-formed
thread, the globals' table), the calls' frames (`CallsOkC`, which gives `SlPendCall` and
`SlRetCall`), and no `errno` object (`SlNoErrno`, which keeps every child off a set-up). -/
def SlJ (pick : Pick) (t : Tid) (th : ThrG pick) : Prop :=
  (∃ q, WinInv pick slMod 3 false t th q) ∧ MixJE pick slMod t th ∧
    StatusAll CallsOkC th.status ∧ SlNoErrno pick t th

theorem slJ_init (pick : Pick) :
    ∀ t th, (K0 pick slMod 3 []).get t = some th → SlJ pick t th.own := fun t th h => by
  have hst : th.own.status = .run (.init (entrySetup slMod 3 [])) := (k0_get h).2.1
  have hJE := mixJE_init (pick := pick) (m := slMod) (f₀ := 3) sl_main [] (by simp)
  refine ⟨(winAuto_init_apart (O := Unit) (pick := pick) sl_apart [] hJE t th h).elim fun q hq =>
    ⟨q, hq.2.1⟩, hJE t th h, ?_, ?_⟩
  · show StatusAll CallsOkC th.own.status
    rw [hst]
    exact ⟨fun _ _ _ h' => (by cases h'), fun _ _ _ h' => (by cases h')⟩
  · obtain ⟨ht, -, hs⟩ := k0_get h
    refine ⟨by simp only [Thr.own, hs], fun su h' => ⟨ht, 3, [], ?_⟩⟩
    rw [hst] at h'
    cases h'
    rfl

/-- `CallsOkC` of every control a step's end resumes at (no wait but a join's); a created thread
is at no set-up. -/
def NxCallsOk {pick : Pick} : NxC pick → Prop
  | .cont c => CallsOkC c
  | .spawn c₀ _ k _ => (CallsOkC c₀ ∧ ∀ su, c₀ ≠ .init su) ∧ ∀ n, CallsOkC (k n)
  | .block (.join _ k) => ∀ r, CallsOkC (k r)
  | .block _ => False
  | .done _ => True

/-- A frame of a stack at a call instruction. -/
def FrameAtCall : CallFrame → Prop
  | .fn fr => ∃ cl, InstAt slMod fr (.call cl)
  | .env _ => True

theorem callsOk_status {pick : Pick} {th : ThrG pick} (h : StatusAll CallsOkC th.status) :
    SlPendCall pick th ∧ SlRetCall pick th := by
  refine ⟨fun ct fr st hs => ?_, fun r fr st hs => ?_⟩
  · have h' : CallsOkC (.mach (.call ct (.fn fr :: st)) : TCtlG (GMem pick)) := by
      rw [hs] at h; exact h
    exact h'.1 ct fr st rfl
  · have h' : CallsOkC (.mach (.ret r (.fn fr :: st)) : TCtlG (GMem pick)) := by
      rw [hs] at h; exact h
    exact h'.2 r fr st rfl

/-- **A suspended frame is at a call** (`NoPtrWait`; no `invoke` under `PtrsFromAlloca`). -/
theorem frameAtCall_of {f : CallFrame} (h : CallFrame.NoPtrWait slMod f) : FrameAtCall f := by
  cases f with
  | fn fr =>
    obtain ⟨fn, b, hf, hb, -, hc | ⟨-, n, u, ht, -⟩⟩ := h
    · exact ⟨fr.site, fn, b, hf, hb, hc.1⟩
    · exact absurd ht (no_invoke sl_wf sl_ptrs hf hb fr.site n u)
  | env e => trivial

theorem stack_wait {pick : Pick} {c : TCtlG (GMem pick)} (h : ctlNoPtr slMod c) {f : CallFrame}
    (hf : f ∈ ctlStack c) : CallFrame.NoPtrWait slMod f := by
  cases c with
  | mach ms =>
    cases ms with
    | call _ st => exact h.2.2.2 f hf
    | ret _ st => exact h.2.2 f hf
    | exec cf st =>
      cases cf with
      | fn fr => exact h.2.2.2 f hf
      | env e => exact h.2.2.2 f hf
  | answer _ _ st => exact h.2 f hf
  | init _ => simp [ctlStack] at hf
  | sync _ _ _ => simp [ctlStack] at hf
  | wait _ _ => simp [ctlStack] at hf

/-- **Where a well-formed control's step goes, as `CallsOkC` reads it** (`ctl_*` per kind,
`FnNextC`'s pending call; a return into a frame of the stack, each at a call). With no `errno`
object, a created thread starts at its start call (`childCtl`), not at a set-up. -/
theorem ctl_callsOk {pick : Pick} {i : Tid} {st₀ : StG (GMem pick)} {c : TCtlG (GMem pick)}
    (hc : CtlWfS slMod c) (hini : ∀ su, c = .init su → ∃ f args, su = entrySetup slMod f args)
    (hstk : ∀ f ∈ ctlStack c, FrameAtCall f) (hne : st₀.addrs.errno = none) :
    StepCtlN pick slMod i c st₀ NxCallsOk := by
  have hsp := sl_spawns
  have hcc : ∀ ct, childCtl st₀ ct = (.mach (.call ct []) : TCtlG (GMem pick)) := fun ct => by
    simp [childCtl, hne]
  obtain ⟨hw, -⟩ := hc
  cases c with
  | init su =>
    obtain ⟨f, args, rfl⟩ := hini su rfl
    intro o x l nx s₁ hr
    rw [ctl_init hsp o x l nx s₁ hr]
    by_cases hi : i = .root
    case neg =>
      rw [ite_eq_right hi]
      exact ⟨fun ct fr st h => (by cases h), fun r fr st h => (by cases h)⟩
    rw [ite_eq_left hi]
    exact ⟨fun ct fr st h => (by simp [rootStack] at h), fun r fr st h => (by cases h)⟩
  | answer a e st =>
    intro o x l nx s₁ hr
    obtain ⟨v, rfl⟩ := ctl_answer hsp o x l nx s₁ hr
    refine ⟨fun ct fr st' h => (by cases h), fun r fr st' h => ?_⟩
    cases h
    exact hstk (.fn fr) List.mem_cons_self
  | sync _ _ _ => exact hw.elim
  | wait _ _ => exact hw.elim
  | mach ms =>
    cases hn : threadCallAt? slMod ms with
    | some x =>
      obtain ⟨f, dc, e, st⟩ := x
      obtain ⟨rfl, hdc, hthr⟩ := threadCallAt?_some hn
      have hin := decl_inFrag sl_frag hdc
      cases f
      all_goals first
        | (intro o x l nx s₁ hr
           rcases ctl_create_fn hsp hn o x l nx s₁ hr with h | ⟨args, h | ⟨code, arg, s₀', -, h⟩⟩
           · subst h; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
           · subst h; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
           · subst h
             refine ⟨⟨?_, fun su h => ?_⟩,
               fun n => ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
             · rw [hcc]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
             · rw [hcc] at h; cases h)
        | (intro o x l nx s₁ hr
           obtain ⟨u, args, rfl⟩ := ctl_join hsp hn o x l nx s₁ hr
           exact fun r => ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩)
        | (intro o x l nx s₁ hr
           obtain ⟨r, rfl⟩ := ctl_exit hsp hn o x l nx s₁ hr
           trivial)
        | (simp [Decl.inFrag, hthr] at hin)
    | none =>
      cases ms with
      | call ct st =>
        obtain ⟨⟨f, fn, hcf, hfn⟩ | ⟨d, dc, hcd, hdc⟩, -⟩ := hw
        · intro o x l nx s₁ hr
          obtain ⟨fr, rfl, -⟩ := ctl_enter_fn hsp hcf o x l nx s₁ hr
          exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
        · intro o x l nx s₁ hr
          obtain ⟨e, rfl, -⟩ := ctl_enter_decl hsp hcd o x l nx s₁ hr
          exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
      | ret r st =>
        obtain ⟨v, rfl⟩ := hw
        cases st with
        | nil =>
          intro o x l nx s₁ hr
          obtain ⟨-, rfl⟩ := ctl_end hsp o x l nx s₁ hr
          trivial
        | cons f st =>
          cases f with
          | fn fr =>
            intro o x l nx s₁ hr
            rcases ctl_resume_any hsp o x l nx s₁ hr with ⟨fr', rfl, -⟩ | ⟨e, he, -⟩
            · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
            · cases he
          | env e =>
            intro o x l nx s₁ hr
            rcases ctl_resume_env hsp o x l nx s₁ hr with ⟨e', rfl, -⟩ | ⟨-, ⟨p, hp⟩, -⟩
            · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
            · cases hp
      | exec cf st =>
        cases cf with
        | fn fr =>
          intro o x l nx s₁ hr
          rcases ctl_exec hsp o x l nx s₁ hr with ⟨fr', rfl, -⟩ |
            ⟨ct, fr', cl, rfl, h1, h2, h3, hcall, hdef, -⟩ | ⟨r, rfl, -⟩
          · exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
          · refine ⟨fun ct' fr'' st' h => ?_, fun _ _ _ h => (by cases h)⟩
            cases h
            rcases hcall with ⟨fn, bk, hf, hb, hi⟩ | ⟨n, u, fn, bk, hf, hb, -, ht⟩
            · refine ⟨cl, ⟨fn, bk, ?_, ?_, ?_⟩, hdef⟩
              · rw [h1]; exact hf
              · rw [h2]; exact hb
              · rw [h3]; exact hi
            · exact absurd ht (no_invoke sl_wf sl_ptrs hf hb cl n u)
          · refine ⟨fun _ _ _ h => (by cases h), fun r' fr0 st' h => ?_⟩
            cases h
            exact hstk (.fn fr0) List.mem_cons_self
        | env e =>
          obtain ⟨⟨dc, hdc⟩, hs0, hx⟩ := hw
          have hin := decl_inFrag sl_frag hdc
          have ht : dc.threadFn? = none := by
            simp only [threadCallAt?, hx, hs0, hdc, Option.isNone_none, Bool.not_false,
              Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
            exact hn
          have hb : dc.builtin? = some .printf := by
            unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
          intro o x l nx s₁ hr
          exact (ctl_printf hsp hdc hb hs0 hx o x l nx s₁ hr).elim

/-- **The root's exit processing** goes to a return with nothing below, or never steps. -/
theorem ctl_callsOk_exit {pick : Pick} {i : Tid} {st₀ : StG (GMem pick)} {e : EnvFrame}
    (he : e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) (hat : st₀.atexit.handlers = []) :
    StepCtlN pick slMod i (.mach (.exec (.env e) [])) st₀ NxCallsOk := by
  rcases he with hm | ⟨v, hv⟩
  · intro o x l nx s₁ hr
    exact (ctl_exitMain' sl_spawns hm o x l nx s₁ hr).elim
  · intro o x l nx s₁ hr
    rw [ctl_exitRet sl_spawns hv hat o x l nx s₁ hr]
    exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

/-- **A `SlJ` thread's moves keep its calls' frames** (`CallsOkC` at every control it resumes at),
in it and in a thread it creates; a thread it creates is at no set-up (`ctl_callsOk`, with no
`errno` object). -/
theorem slCalls_keep (pick : Pick) {i : Tid} {th : ThrG pick} (hJ : SlJ pick i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick slMod) po k i l k') :
    ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) →
      StatusAll CallsOkC th'.status ∧ (k.get t = none → ∀ su, th'.status ≠ .run (.init su)) := by
  intro t th' ht hnew
  obtain ⟨-, hJE, hC, hne, hI⟩ := hJ
  cases hst : th.status with
  | run c =>
    have hQ : StepCtlN pick slMod i c th.st NxCallsOk := by
      rcases hJE with hJm | hE
      · have hwf : CtlWfS slMod c ∧ EntryOk slMod c := by
          have h := hJm.1
          unfold ThrWfS at h
          simp only [Thr.own, hst] at h
          exact h
        refine ctl_callsOk (hne := hne) hwf.1 (fun su h => (hI su (by rw [← h]; exact hst)).2)
          fun f hf => ?_
        by_cases hi : ∃ su, c = .init su
        · obtain ⟨su, rfl⟩ := hi
          simp [ctlStack] at hf
        · have hpost := hJm.2.2.2.2.1 (fun su h => hi ⟨su, by
            have h' : th.status = .run (.init su) := h
            rw [hst] at h'; cases h'; rfl⟩)
          have hnp : StatusAll (ctlNoPtr slMod) th.status := hpost.2.2.2
          rw [hst] at hnp
          exact frameAtCall_of (stack_wait hnp hf)
      · obtain ⟨hx, -, -, hat, -, hst0, -⟩ := hE
        have hx' : CtlExit slMod c := by
          unfold ThrExit at hx; simp only [Thr.own, hst] at hx; exact hx
        cases c with
        | mach ms =>
          cases ms with
          | exec cf st =>
            cases cf with
            | env e =>
              obtain ⟨hex, -⟩ := hx'
              have h0 : st = [] := hst0 e st hst
              subst h0
              exact ctl_callsOk_exit hex hat
            | fn _ => exact hx'.elim
          | call _ _ => exact hx'.elim
          | ret _ _ => exact hx'.elim
        | _ => exact hx'.elim
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    have hnx : NxCallsOk nx := hQ (po.thr i) k.mem l₀ nx s₁ hr
    rcases hnew with rfl | hn
    · refine ⟨?_, fun hn => by rw [hn] at hk; cases hk⟩
      have hst' : th'.status = nx.status th.next := by rw [cfgAfter_self hk] at ht; cases ht; rfl
      rw [hst']
      cases nx with
      | cont c' => exact hnx
      | done r => trivial
      | spawn c₀ s₀ kk kd => exact hnx.2 _
      | block w =>
        cases w with
        | join u kr => exact hnx
        | cond _ _ => exact hnx.elim
        | bar _ => exact hnx.elim
        | detach _ _ => exact hnx.elim
    · obtain ⟨c₀, s₀, kk, kd, rfl, hus⟩ := cfgAfter_new hk hn ht
      rw [hus]
      exact ⟨hnx.1.1, fun _ su h => hnx.1.2 su (by injection h)⟩
  | blocked w =>
    have h' : StatusAll CallsOkC th.status := hC
    rw [hst] at h'
    cases w with
    | join u kr =>
      obtain ⟨r, hr⟩ := ctl_wake_new hk hst hm
      refine ⟨by rw [hr t th' ht hnew]; exact h' r, fun hn => ?_⟩
      rw [wake_new hk hst hm t hn] at ht
      cases ht
    | cond _ _ => exact h'.elim
    | bar _ => exact h'.elim
    | detach _ _ => exact h'.elim
  | done r =>
    exfalso
    unfold MoveOk FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hst] at hm

/-- **A thread a move creates has no window**: `child_addrs` (the child's state is its parent's
after `StG.child`); the root's exit processing creates none (`exit_no_new`). -/
theorem spawn_child_fwins (pick : Pick) {i : Tid} {th : ThrG pick}
    (hJE : MixJE pick slMod i th.own) {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    (hk : k.get i = some th) (hm : MoveOk (Pg pick slMod) po k i l k') {t : Tid} {u : ThrG pick}
    (hn : k.get t = none) (hu : k'.get t = some u) : u.st.mem.mem.fwins = [] := by
  rcases hJE with hJ | hE
  · obtain ⟨_, -, -, h, -⟩ := child_addrs (th := th) sl_frag sl_spawns hJ.1 hk hm hn hu
    exact h
  · rw [exit_no_new (th := th) sl_spawns hE.1 hE.2.2.2.1 hk hm hn] at hu
    cases hu

/-! ### No `errno` object: the root's set-up records none -/

/-- **Module initialisation records no `errno` object** in a module that declares none
(`Module.errnoAddr_none`); a constant's evaluation and a global's initial store keep the address
table (`constEval_addrs`, `ht_fix`). -/
theorem ht_initModule_errno {pick : Pick} [Who] (m : Module) (hno : m.noErrnoObj = true) :
    HT (fun _ => True) (initModule (H := GMem pick) m) (fun _ s => s.addrs.errno = none) := by
  have hc : ∀ c : Const, HT (fun s : StG (GMem pick) => s.addrs.errno = none)
      (Const.eval (H := GMem pick) c) (fun _ s => s.addrs.errno = none) :=
    fun c o s l a s₁ hp hr => by
      show s₁.addrs.errno = none; rw [constEval_addrs c s.addrs o s l a s₁ rfl hr]; exact hp
  have hx : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      HT (fun s : StG (GMem pick) => s.addrs.errno = none) x (fun _ s => s.addrs.errno = none) :=
    fun hf o s l a s₁ hp hr => by
      show s₁.addrs.errno = none; rw [ht_fix hf s.addrs o s l a s₁ rfl hr]; exact hp
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind HT.any fun globals => ?_
    refine HT.bind HT.any fun funcs => ?_
    refine HT.bind HT.any fun decls => ?_
    refine HT.bind HT.any fun blocks => ?_
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s : StG (GMem pick) => s.addrs.errno = none) ?_ fun s ⟨s0, _, hs⟩ => by
      subst hs; exact Module.errnoAddr_none hno _
    refine HT.bind (ht_forIn_list (fun _ (s : StG (GMem pick)) => s.addrs.errno = none)
      (fun a b => ?_) _ _) fun _ => HT.pure' fun _ h => h
    obtain ⟨g, p⟩ := a
    dsimp only
    split
    · exact HT.bind (hc _) fun _ => HT.bind (hx (LHeapFrame.access _ _)) fun _ =>
        HT.pure' fun _ h => h
    · exact HT.bind (hx (fixes_chooseEnvs _)) fun _ => HT.bind (hx (LHeapFrame.access _ _))
        fun _ => HT.pure' fun _ h => h

/-- **The root's set-up records no `errno` object** in a module that declares none
(`ht_initModule_errno`). -/
theorem ctl_init_errno {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {f : FnId}
    {args : List Val} (hsp : m.spawns = true) (hi : i = .root) (hno : m.noErrnoObj = true) :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ => s₁.addrs.errno = none := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => s.addrs.errno = none) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]; unfold entrySetup
  refine HT.bind (Q := fun _ s => s.addrs.errno = none) ?_ fun _ => HT.pure' fun _ h => h
  exact HT.bind (@ht_initModule_errno pick Who.main m hno) fun _ => HT.pure' fun _ h => h

/-- **A move keeps `SlNoErrno`**, in the mover and in a thread it creates. The root's set-up
records no `errno` object (`ctl_init_errno`), every other step keeps the address table
(`ctl_addrs`, `ctl_exitFrame_addrs`), and a join's wake-up keeps the state (`ctl_wake`); a created
thread starts with none (`child_addrs`). No step ends at a set-up (`thr_after_noInit`), and a
created thread is at none (`slCalls_keep`). -/
theorem slNoErrno_keep (pick : Pick) {i : Tid} {th : ThrG pick} (hJ : SlJ pick i th.own)
    {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret}
    {l : List (Ev Event BAcc)} (hk : k.get i = some th) (hm : MoveOk (Pg pick slMod) po k i l k') :
    ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) → SlNoErrno pick t th'.own := by
  intro t th' ht hnew
  have hC := slCalls_keep pick hJ hk hm t th' ht hnew
  obtain ⟨-, hJE, hCO, hne, hI⟩ := hJ
  rcases hnew with rfl | hn
  · cases hst : th.status with
    | run c =>
      have hx : MixJ pick slMod t th.own ∨ CtlExit slMod c := by
        rcases hJE with hJm | hE
        · exact .inl hJm
        · have h := hE.1; unfold ThrExit at h; simp only [Thr.own, hst] at h; exact .inr h
      have hQ : StepCtlN pick slMod t c th.st (NxWf slMod) := by
        rcases hx with hJm | hx
        · obtain ⟨hwf, hen⟩ := mixJ_wf hJm hst
          exact ctlWfS_keep sl_spawns sl_frag sl_roots sl_entry hen hwf
        · rcases hJE with hJm | hE
          · exact ctlWfS_keep sl_spawns sl_frag sl_roots sl_entry (mixJ_wf hJm hst).2
              (mixJ_wf hJm hst).1
          · exact ctlExit_keep sl_spawns hx hE.2.2.2.1
      have hni := (thr_after_noInit hk hst hm hQ ht (.inl rfl)).1
      refine ⟨?_, fun su h => absurd h ((hni su).resolve_right fun h' => h'.1 rfl)⟩
      by_cases hi : ∃ su, c = .init su
      · obtain ⟨su, rfl⟩ := hi
        obtain ⟨hroot, f, args, rfl⟩ := hI su hst
        obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
        rw [cfgAfter_self hk] at ht
        cases ht
        exact ctl_init_errno sl_spawns hroot sl_noErrno _ _ l₀ nx s₁ hr
      · have hc : StepCtl pick slMod t c th.st fun _ s₁ => s₁.addrs = th.st.addrs := by
          rcases hx with hJm | hx
          · exact ctl_addrs sl_frag sl_spawns (mixJ_wf hJm hst).1.1 fun su h => hi ⟨su, h⟩
          · obtain ⟨e, st, rfl, he⟩ : ∃ e st, c = .mach (.exec (.env e) st) ∧
                (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) := by
              unfold CtlExit at hx
              split at hx
              · exact ⟨_, _, rfl, hx.1⟩
              · exact hx.elim
            have hat : th.st.atexit.handlers = [] := by
              rcases hJE with hJm | hE
              · exact hJm.2.2.2.2.2.1
              · exact hE.2.2.2.1
            exact StepCtl.mono (ctl_exitFrame_addrs sl_spawns he hat) fun _ _ h => h.1
        obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
        rw [cfgAfter_self hk] at ht
        cases ht
        show s₁.addrs.errno = none
        rw [hc _ _ l₀ nx s₁ hr]
        exact hne
    | blocked w =>
      have h' : StatusAll CallsOkC th.status := hCO
      rw [hst] at h'
      cases w with
      | join u kr =>
        obtain ⟨r, th'', hk'', hs'', hss⟩ := ctl_wake hk hst hm
        rw [ht] at hk''
        cases hk''
        refine ⟨by simp only [Thr.own, hss]; exact hne, fun su h => ?_⟩
        have hJm : MixJ pick slMod t th.own := hJE.resolve_right fun hE => by
          have h := hE.1; unfold ThrExit at h; simp only [Thr.own, hst] at h
        have h2 : th'.status = .run (.init su) := h
        rw [hs''] at h2
        exact absurd (by injection h2) (hJm.2.2.2.1 u kr hst r su)
      | cond _ _ => exact h'.elim
      | bar _ => exact h'.elim
      | detach _ _ => exact h'.elim
    | done r =>
      exfalso
      unfold MoveOk FVM.Concurrency.move at hm
      rw [hk] at hm
      simp [hst] at hm
  · refine ⟨?_, fun su h => absurd h (hC.2 hn su)⟩
    rcases hJE with hJm | hE
    · obtain ⟨_, -, hu, -⟩ := child_addrs (th := th) sl_frag sl_spawns hJm.1 hk hm hn ht
      show th'.st.addrs.errno = none
      rw [hu]
    · rw [exit_no_new (th := th) sl_spawns hE.1 hE.2.2.2.1 hk hm hn] at ht
      cases ht

/-- **A thread a move creates** is the mover's next child (`Next.find?_child`), so not the root,
and runs. -/
theorem after_new {pick : Pick} {m : Module} {i : Tid} {th : ThrG pick} {po : POrc}
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {l : List (Ev Event BAcc)}
    {P : TCtlG (GMem pick) → Prop} (hsa : StatusAll P th.status) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {u : ThrG pick} (hn : k.get t = none)
    (hu : k'.get t = some u) : t ≠ Tid.root ∧ ∃ c₀, u.status = .run c₀ := by
  have hti : t ≠ i := fun h => by rw [h, hk] at hn; cases hn
  cases hst : th.status with
  | run c =>
    obtain ⟨l₀, nx, s₁, -, rfl⟩ := moveOk_step hk hst hm
    obtain ⟨c₀, s₀, kk, kd, -, hus⟩ := cfgAfter_new hk hn hu
    rw [Cfg.get_after _ _ hk] at hu
    simp only [hti, ↓reduceIte, hn, Option.none_or] at hu
    rw [(Next.find?_child hu).1]
    exact ⟨Tid.child_ne_root _ _, c₀, hus⟩
  | blocked w =>
    rw [hst] at hsa
    cases w with
    | join u' kr => rw [wake_new hk hst hm t hn] at hu; cases hu
    | cond _ _ => exact hsa.elim
    | bar _ => exact hsa.elim
    | detach _ _ => exact hsa.elim
  | done r =>
    exfalso
    unfold MoveOk FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hst] at hm

theorem sl_startRoutines : slMod.startRoutines = [0, 0] := by decide +kernel

include sm race obs in
/-- **`SlJ` kept by a move, and the threads it creates**: children at `@worker`'s call with no
window (`winAuto_follows_apart`, `slCalls_keep`, `slNoErrno_keep`, `spawn_child_fwins`;
`mixJE_apartInv`). -/
theorem slJ_keep (pick : Pick) {i : Tid} {th : ThrG pick} (hJ : SlJ pick i th.own) :
    ∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' →
      (∀ th', k'.get i = some th' → SlJ pick i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u →
        t ≠ Tid.root ∧ SlJ pick t u.own ∧ slPhase u = some .start ∧ u.st.mem.mem.fwins = [] := by
  intro po k k' l hk hm
  have hC := slCalls_keep pick hJ hk hm
  have hN := slNoErrno_keep pick hJ hk hm
  obtain ⟨⟨q, hq⟩, hJE, -, -⟩ := hJ
  have hA := mixJE_apartInv (pick := pick) sl_wf sl_ptrs sl_frag sl_spawns sl_roots sl_entry
  have hF := winAuto_follows_apart (O := O) (pick := pick) sm race obs (f₀ := 3)
    (winSigs_of sl_frag)
    (noRootKeep_of sl_roots sl_frag sl_spawns sl_entry) hA sl_apart sl_frag sl_spawns sl_roots
    sl_entry po
  have hMix := hA.keep hk hJE hm
  obtain ⟨q', -, hq'⟩ := hF.step hk ⟨hq, hJE⟩ hm
  refine ⟨fun th' ht => ⟨⟨q', (hq' th' ht).1⟩, hMix.1 th' ht, (hC i th' ht (.inl rfl)).1,
    hN i th' ht (.inl rfl)⟩, fun t u hn hu => ?_⟩
  obtain ⟨hne, c₀, hus⟩ := after_new (th := th) hq.2.2.1 hk hm hn hu
  obtain ⟨q₀, hi0, hq0, -⟩ := hF.spawn hk ⟨hq, hJE⟩ hm hn hu
  have hJu : SlJ pick t u.own :=
    ⟨⟨q₀, hq0⟩, hMix.2 t u hn hu, (hC t u hu (.inr hn)).1, hN t u hu (.inr hn)⟩
  refine ⟨hne, hJu, ?_, spawn_child_fwins pick hJE hk hm hn hu⟩
  have hw : WinCtl slMod 3 false t q₀ u.st c₀ := by
    have h := hq0.2.2.1; simp only [Thr.own, hus] at h; exact h
  rcases hw.2.2.1 hi0.1 with ⟨su, rfl, -⟩ | ⟨ct, g, rfl, hg, hstart⟩
  · exact absurd hus ((hC t u hu (.inr hn)).2 hn su)
  · obtain ⟨s', hs', hss⟩ := hq0.1.2.2 hne
    rw [hstart] at hss; cases hss
    rw [sl_startRoutines] at hs'
    have hg0 : g = 0 := by simp at hs'; exact hs'
    show slPhaseOf u.status = some .start
    rw [hus]
    simp [botStack, hne, slPhaseOf, hg, hg0]



/-- A child's `MixJE` is `MixJ` (the exit processing is the root's). -/
theorem slJ_mix {pick : Pick} {i : Tid} {th : ThrG pick} (hJ : SlJ pick i th.own)
    (hi : i ≠ Tid.root) : MixJ pick slMod i th.own :=
  hJ.2.1.elim id fun hE => absurd hE.2.2.2.2.1 hi

/-- **A `call` instruction of `slMod` keeps the windows' counters** (`ctl_callKeep`,
`CtlKeepAll.lean`). -/
theorem slCallKeep_of (pick : Pick) : SlCallKeep pick := ctl_callKeep sl_spawns

/-! ## `SlCallSusp`, proved: a call of a definition suspends (`beginCall_defined`) -/

section CallSusp
variable {pick : Pick} {m : Module}

theorem fnStep_call_def {w : Who} {fr : FnFrame} {c : Call} {g : FnId}
    (hi : InstAt m fr (.call c)) (hcg : c.callee = .defined g) :
    Yields (fnStep (H := GMem pick) {} m fr) fun r => ∃ t fr', r = .inr (.inr (t, .fn fr')) ∧
      fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧ t.code = .fn g := by
  obtain ⟨fn, bk, hfn, hbk, hins⟩ := hi
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hbk, hins, pure_bind]
  refine Yields.bind (beginCall_defined {} m fn _ hcg) fun r hr => ?_
  obtain ⟨t, rfl, ht⟩ := hr
  try dsimp only
  refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  · exact Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.pure' ⟨t, _, rfl, rfl, rfl, rfl, ht⟩
  · exact Yields.bind_any fun _ => Yields.pure' ⟨t, _, rfl, rfl, rfl, rfl, ht⟩

theorem ctl_call_def {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame} {fr : FnFrame}
    {c : Call} {g : FnId} (hsp : m.spawns = true) (hi : InstAt m fr (.call c))
    (hcg : c.callee = .defined g) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx =>
      ∃ ct fr', nx = .cont (.mach (.call ct (.fn fr' :: st))) ∧ fr'.fn = fr.fn ∧
        fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧ ct.code = .fn g :=
  stepCtlN_mach hsp rfl (P := fun y => ∃ r, (∃ t fr', r = .inr (.inr (t, .fn fr')) ∧
      fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧ t.code = .fn g) ∧ y = execK st r)
    (fun _ => by
      rw [mstep_exec]
      exact Yields.map (fnStep_call_def hi hcg) fun r hr => ⟨r, hr, rfl⟩) fun nx h => by
    rcases h with ⟨s', rfl, r, ⟨t, fr', rfl, h1, h2, h3, h4⟩, hx⟩ |
      ⟨r', _, _, r, ⟨t, fr', rfl, -⟩, hx⟩
    · simp only [execK, Sum.inl.injEq] at hx; subst hx; exact ⟨t, fr', rfl, h1, h2, h3, h4⟩
    · simp [execK] at hx

theorem sl_callSusp : SlCallSusp pick :=
  fun _ _ _ _ _ _ hi hcg => ctl_call_def sl_spawns hi hcg

end CallSusp

/-! ## A frame's step, sharpened (`FnCtlK` instead of `FnNextC`'s `PcNext`) -/

section Exec
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- **At an instruction that is no call**, the frame goes to its next instruction. -/
theorem ctl_inst_k {fr : FnFrame} {ins : Inst} (hsp : m.spawns = true) (hi : InstAt m fr ins)
    (hc : ∀ c, ins ≠ .call c) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx =>
      ∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧
        fr'.pc = fr.pc + 1 :=
  stepCtlN_mach hsp rfl (fun _ => mstep_exec_ctlK fr st) fun nx h => by
    obtain ⟨fn₀, bk₀, hf₀, hb₀, hi₀⟩ := hi
    rcases h with ⟨s', rfl, r, ⟨fn, b, hf, hb, hr⟩, hx⟩ | ⟨r', _, _, r, -, hx⟩
    · rw [hf₀] at hf; cases hf; rw [hb₀] at hb; cases hb
      rcases r with (f' | e) | (r' | ⟨t, f' | e⟩)
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2⟩ := hr
        rcases h2 with ⟨_, _, h3, h4⟩ | ⟨hn, _⟩
        · exact ⟨f', rfl, h1, h3, h4⟩
        · rw [hi₀] at hn; cases hn
      · exact hr.elim
      · have h := hr.1; rw [hi₀] at h; cases h
      · obtain ⟨-, -, -, c, hc', -⟩ := hr
        rcases hc' with h | ⟨h, -⟩
        · rw [hi₀] at h; cases h; exact absurd rfl (hc c)
        · rw [hi₀] at h; cases h
      · exact hr.elim
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩) <;> simp [execK] at hx

/-- **At a `br` or a conditional `br`**, the frame goes to the entry of a block it jumps to. -/
theorem ctl_jump_k {fr : FnFrame} {tm : Term} (hsp : m.spawns = true) (ht : TermAt m fr tm)
    (hj : (∃ j, tm = .br j) ∨ ∃ c j₁ j₂, tm = .condBr c j₁ j₂) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx =>
      ∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ fr'.fn = fr.fn ∧ fr'.pc = 0 ∧
        ∃ j ∈ tm.jumps, fr'.blk = j.target :=
  stepCtlN_mach hsp rfl (fun _ => mstep_exec_ctlK fr st) fun nx h => by
    obtain ⟨fn₀, bk₀, hf₀, hb₀, hn₀, ht₀⟩ := ht
    rcases h with ⟨s', rfl, r, ⟨fn, b, hf, hb, hr⟩, hx⟩ | ⟨r', _, _, r, -, hx⟩
    · rw [hf₀] at hf; cases hf; rw [hb₀] at hb; cases hb
      rcases r with (f' | e) | (r' | ⟨t, f' | e⟩)
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2⟩ := hr
        rcases h2 with ⟨_, h, -⟩ | ⟨-, h3, j, hj', h4⟩
        · rw [hn₀] at h; cases h
        · rw [ht₀] at hj'; exact ⟨f', rfl, h1, h3, j, hj', h4⟩
      · exact hr.elim
      · obtain ⟨-, h⟩ := hr
        rw [ht₀] at h
        rcases hj with ⟨j, rfl⟩ | ⟨c, j₁, j₂, rfl⟩ <;>
          rcases h with ⟨o, h⟩ | ⟨e, h⟩ <;> cases h
      · obtain ⟨-, -, -, c, hc', -⟩ := hr
        rcases hc' with h | ⟨-, n, u, h⟩
        · rw [hn₀] at h; cases h
        · rw [ht₀] at h
          rcases hj with ⟨j, rfl⟩ | ⟨c, j₁, j₂, rfl⟩ <;> cases h
      · exact hr.elim
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩) <;> simp [execK] at hx

/-- **At a `ret`**, the frame returns. -/
theorem ctl_ret_k {fr : FnFrame} {o : Option Opd} (hsp : m.spawns = true)
    (ht : TermAt m fr (.ret o)) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx =>
      ∃ r, nx = .cont (.mach (.ret r st)) :=
  stepCtlN_mach hsp rfl (fun _ => mstep_exec_ctlK fr st) fun nx h => by
    obtain ⟨fn₀, bk₀, hf₀, hb₀, hn₀, ht₀⟩ := ht
    rcases h with ⟨s', rfl, r, ⟨fn, b, hf, hb, hr⟩, hx⟩ | ⟨r', _, _, r, -, hx⟩
    · rw [hf₀] at hf; cases hf; rw [hb₀] at hb; cases hb
      rcases r with (f' | e) | (r' | ⟨t, f' | e⟩)
      · obtain ⟨-, h2⟩ := hr
        rcases h2 with ⟨_, h, -⟩ | ⟨-, -, j, hj', -⟩
        · rw [hn₀] at h; cases h
        · rw [ht₀] at hj'; cases hj'
      · exact hr.elim
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        exact ⟨r', rfl⟩
      · obtain ⟨-, -, -, c, hc', -⟩ := hr
        rcases hc' with h | ⟨-, n, u, h⟩
        · rw [hn₀] at h; cases h
        · rw [ht₀] at h; cases h
      · exact hr.elim
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩) <;> simp [execK] at hx

end Exec

/-! ## From the signature, the next phase and the window fields to `SlViews`, `SlWinFields` -/

section Of
variable {pick : Pick}

/-- **One move kind**: its one signature (the views), the next entry's phase (the control lemmas),
its window fields (the state lemmas), and the `SlTr` they make. -/
theorem sl_of {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)} {p p' : SlPh} {vs : List LView}
    {n' : Nat} {fw' : List Nat} (hat : th.status = .run c)
    (hsig : MoveSig sm race obs pick slMod i th [vs])
    (hN : StepCtlN pick slMod i c th.st fun nx => slPhaseOf (nx.status th.next) = some p')
    (hK : StepCtl pick slMod i c th.st fun _ s₁ => s₁.mem.mem.nwin = n' ∧ s₁.mem.mem.fwins = fw')
    (hT : SlTr (slBytes th 1) (slBytes th 0) p p' vs th.st.mem.mem.nwin n' th.st.mem.mem.fwins
      fw') :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
  have hfw := hT.fw_eq
  refine ⟨⟨fun po k k' l hk hm => ?_, fun po k k' l f hk hm => ?_⟩,
    fun o x l nx s₁ hr p'' hp'' => ?_⟩
  · have hs : movSig sm race obs l ∈ [vs] := hsig.1 po k k' l hk hm
    rw [List.mem_singleton] at hs
    refine ⟨p', by rw [hs]; exact hT.to_slFw, fun th' hk' => ?_⟩
    obtain ⟨nx, s₁, hph, hpost⟩ := moveOk_ctl hat hN hk hm
    obtain ⟨-, hs'⟩ := hpost th' hk'
    show slPhaseOf th'.status = some p'
    rw [hs']; exact hph
  · obtain ⟨vs', hv, hpre⟩ := hsig.2 po k k' l f hk hm
    rw [List.mem_singleton] at hv; subst hv
    exact ⟨vs', p', hpre, hT.to_slFw⟩
  · have h1 := hN o x l nx s₁ hr
    obtain rfl := Option.some.inj (h1.symm.trans hp'')
    obtain ⟨h2, h3⟩ := hK o x l nx s₁ hr
    rw [h2, h3]; exact hfw

theorem stepCtl_keepNF {i : Tid} {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)}
    (h : StepCtl pick slMod i c st₀ fun _ s₁ => StateKeep st₀ s₁) :
    StepCtl pick slMod i c st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins :=
  StepCtl.mono h fun _ _ h => ⟨h.2.1, h.2.2.1⟩

theorem stepCtl_kpNF {i : Tid} {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)}
    (h : StepCtl pick slMod i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀) :
    StepCtl pick slMod i c st₀ fun _ s₁ =>
      s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins :=
  StepCtl.mono h fun _ s₁ h => by
    have e : (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
        (st₀.addrs, st₀.mem.mem.nwin, st₀.mem.mem.fwins) := h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.2.1, e.2.2⟩

end Of

/-! ## `@worker`'s points -/

theorem w_fn : slMod.funcs[0]? = some slMod.funcs[0]! := rfl

def isCallI : Option Inst → Bool
  | some (.call _) => true
  | _ => false

def calleeNum : Option Inst → Nat
  | some (.call c) => match c.callee with
    | .defined g => g + 1
    | _ => 0
  | _ => 0

/-- **`@worker`'s points**: a block of five. -/
theorem worker_pt {fr : FnFrame} {fn : Func} {bk : Block} (h0 : fr.fn = 0)
    (hfn : slMod.funcs[fr.fn]? = some fn) (hbk : fn.blocks[fr.blk]? = some bk) :
    fr.blk < 5 ∧ slMod.funcs[0]!.blocks[fr.blk]? = some bk := by
  rw [h0, w_fn] at hfn
  obtain rfl := Option.some.inj hfn
  have hs : slMod.funcs[0]!.blocks.size = 5 := by decide
  refine ⟨?_, hbk⟩
  rcases Nat.lt_or_ge fr.blk 5 with h | h
  · exact h
  · rw [Array.getElem?_eq_none (by rw [hs]; exact h)] at hbk; cases hbk

theorem wb0 : slMod.funcs[0]!.blocks[0]? = some slMod.funcs[0]!.blocks[0]! := rfl
theorem wb1 : slMod.funcs[0]!.blocks[1]? = some slMod.funcs[0]!.blocks[1]! := rfl
theorem wb2 : slMod.funcs[0]!.blocks[2]? = some slMod.funcs[0]!.blocks[2]! := rfl
theorem wb3 : slMod.funcs[0]!.blocks[3]? = some slMod.funcs[0]!.blocks[3]! := rfl
theorem wb4 : slMod.funcs[0]!.blocks[4]? = some slMod.funcs[0]!.blocks[4]! := rfl
theorem wl0 : (slMod.funcs[0]!.blocks[0]!).insts.length = 0 := by decide
theorem wl1 : (slMod.funcs[0]!.blocks[1]!).insts.length = 1 := by decide
theorem wl2 : (slMod.funcs[0]!.blocks[2]!).insts.length = 0 := by decide
theorem wl3 : (slMod.funcs[0]!.blocks[3]!).insts.length = 5 := by decide
theorem wl4 : (slMod.funcs[0]!.blocks[4]!).insts.length = 1 := by decide

theorem lt5 (n : Nat) (h : n < 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
theorem eqs1 (x y : Nat) (h : y + 1 = x + 1) : x = y := by omega

/-- **`@worker`'s calls**: `@lockit` at `for.body`'s first instruction, `@unlockit` at its
fifth. -/
theorem worker_call {fr : FnFrame} {c : Call} (h0 : fr.fn = 0) (hi : InstAt slMod fr (.call c)) :
    fr.blk = 3 ∧ ((fr.pc = 0 ∧ c.callee = .defined 1) ∨ (fr.pc = 4 ∧ c.callee = .defined 2)) := by
  obtain ⟨fn, bk, hfn, hbk, hins⟩ := hi
  obtain ⟨hlt, hbk⟩ := worker_pt h0 hfn hbk
  have hk : isCallI (bk.insts[fr.pc]?) = true := by rw [hins]; rfl
  have hn : calleeNum (bk.insts[fr.pc]?) =
      (match c.callee with | .defined g => g + 1 | _ => 0) := by rw [hins]; rfl
  have hpl := (List.getElem?_eq_some_iff.mp hins).1
  clear hins hfn
  rcases fr with ⟨f, b, pc, env, k, tl, site, cr, ca, cc, cl⟩
  simp only at hlt hbk hk hn hpl h0 ⊢
  obtain rfl | rfl | rfl | rfl | rfl := lt5 b hlt
  · rw [wb0] at hbk; obtain rfl := Option.some.inj hbk; have := wl0; omega
  · rw [wb1] at hbk; obtain rfl := Option.some.inj hbk; have := wl1
    obtain rfl : pc = 0 := by omega
    exact absurd hk (by decide)
  · rw [wb2] at hbk; obtain rfl := Option.some.inj hbk; have := wl2; omega
  · rw [wb3] at hbk; obtain rfl := Option.some.inj hbk; have := wl3
    obtain rfl | rfl | rfl | rfl | rfl : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 := by omega
    · have e : calleeNum ((slMod.funcs[0]!.blocks[3]!).insts[0]?) = 2 := by decide
      rw [e] at hn
      cases hcc : c.callee with
      | defined g =>
        rw [hcc] at hn; simp only at hn
        obtain rfl := eqs1 g 1 hn
        exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      | _ => rw [hcc] at hn; cases hn
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · have e : calleeNum ((slMod.funcs[0]!.blocks[3]!).insts[4]?) = 3 := by decide
      rw [e] at hn
      cases hcc : c.callee with
      | defined g =>
        rw [hcc] at hn; simp only at hn
        obtain rfl := eqs1 g 2 hn
        exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      | _ => rw [hcc] at hn; cases hn
  · rw [wb4] at hbk; obtain rfl := Option.some.inj hbk; have := wl4
    obtain rfl : pc = 0 := by omega
    exact absurd hk (by decide)

/-! ## The controls at `@worker`'s phases but its running frame -/

section Moves
variable {pick : Pick} {i : Tid} {th : ThrG pick}

theorem w_va (g : FnId) : ∀ fn, slMod.funcs[g]? = some fn → fn.ty.varargs = false :=
  fun _ h => SumFrag.varargs sl_frag h

/-- **`start`**: the call of `@worker` on the empty stack enters its window, to `wA`. -/
theorem w_start {ct : CallTarget} (hat : th.status = .run (.mach (.call ct [])))
    (hct : ct.code = .fn 0) (hks : ct.site.mem.splitsArgmem = false) (hea : CallApart th) :
    SlViews sm race obs pick i th .start ∧ SlWinFields pick i (.mach (.call ct [])) th .start := by
  refine sl_of sm race obs hat (sig_enter sm race obs sl_spawns sl_roots (w_va 0) hat hct hks
    (hea _ _ _ hat hct))
    (StepCtl.mono (ctl_enter_fn sl_spawns hct) fun nx _ h => ?_)
    (StepCtl.mono (ctl_enter_fn_state sl_spawns hct (w_va 0)) fun _ _ h => ⟨h.2.1, h.2.2.1⟩)
    (SlTr.enter (p := .start) (p' := .wA) (f := 0) rfl)
  obtain ⟨fr, rfl, h1, h2, h3⟩ := h
  simp [Next.status, slPhaseOf, h1, h2, slWorkerPh]

/-- **A pending call of `@worker`'s**: `@lockit`'s entry from `wA` to `lA`, `@unlockit`'s from
`wL` to `u0`. -/
theorem w_pend {ct : CallTarget} {fr : FnFrame} (hat : th.status = .run (.mach (.call ct [.fn fr])))
    (h0 : fr.fn = 0) (hks : ct.site.mem.splitsArgmem = false) (hea : CallApart th)
    (hPC : SlPendCall pick th) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.call ct [.fn fr])) th (slWorkerPh fr.blk fr.pc) := by
  obtain ⟨c, hi, hcd⟩ := hPC ct fr [] hat
  obtain ⟨hb, ⟨hpc, hc⟩ | ⟨hpc, hc⟩⟩ := worker_call h0 hi
  · have hct := hcd 1 hc
    rw [hb, hpc, show slWorkerPh 3 0 = .wA by decide]
    refine sl_of sm race obs hat (sig_enter sm race obs sl_spawns sl_roots (w_va 1) hat hct hks
      (hea _ _ _ hat hct))
      (StepCtl.mono (ctl_enter_fn sl_spawns hct) fun nx _ h => ?_)
      (StepCtl.mono (ctl_enter_fn_state sl_spawns hct (w_va 1)) fun _ _ h => ⟨h.2.1, h.2.2.1⟩)
      (SlTr.enter (p := .wA) (p' := .lA) (f := 1) rfl)
    obtain ⟨fr', rfl, h1, h2, h3⟩ := h
    simp [Next.status, slPhaseOf, h0, h1, h2, h3, slLockPh]
  · have hct := hcd 2 hc
    rw [hb, hpc, show slWorkerPh 3 4 = .wL by decide]
    refine sl_of sm race obs hat (sig_enter sm race obs sl_spawns sl_roots (w_va 2) hat hct hks
      (hea _ _ _ hat hct))
      (StepCtl.mono (ctl_enter_fn sl_spawns hct) fun nx _ h => ?_)
      (StepCtl.mono (ctl_enter_fn_state sl_spawns hct (w_va 2)) fun _ _ h => ⟨h.2.1, h.2.2.1⟩)
      (SlTr.enter (p := .wL) (p' := .u0) (f := 2) rfl)
    obtain ⟨fr', rfl, h1, h2, h3⟩ := h
    simp [Next.status, slPhaseOf, h0, h1, h3, slUnlockPh]

/-- **`wR`**: the return into `@worker`, past its call, to `wL`. -/
theorem w_resume {r : Ret} {fw : FnFrame} (hat : th.status = .run (.mach (.ret r [.fn fw])))
    (h0 : fw.fn = 0) (hr : ∃ v, r = .ret v) (hk : fw.k = .inst) (hRC : SlRetCall pick th) :
    SlViews sm race obs pick i th .wR ∧ SlWinFields pick i (.mach (.ret r [.fn fw])) th .wR := by
  obtain ⟨v, rfl⟩ := hr
  obtain ⟨c, hi⟩ := hRC _ fw [] hat
  obtain ⟨hb, hpc⟩ : fw.blk = 3 ∧ (fw.pc = 0 ∨ fw.pc = 4) := by
    obtain ⟨hb, ⟨hpc, -⟩ | ⟨hpc, -⟩⟩ := worker_call h0 hi
    · exact ⟨hb, .inl hpc⟩
    · exact ⟨hb, .inr hpc⟩
  refine sl_of sm race obs hat (sig_resume sm race obs sl_spawns hat (fun e h => by cases h))
    (StepCtl.mono (ctl_resume sl_spawns) fun nx _ h => ?_)
    (stepCtl_keepNF (ctl_keep_resume sl_spawns))
    (SlTr.quiet (p := .wR) (p' := .wL) rfl)
  obtain ⟨fr', rfl, h1, ⟨-, h2, h3⟩ | ⟨n, u, h4, -⟩⟩ := h
  · rcases hpc with h | h <;> simp [Next.status, slPhaseOf, h0, h1, h2, h3, hb, h, slWorkerPh]
  · rw [hk] at h4; cases h4

/-- **`fin`**: the end of the machine, to `fin`. -/
theorem w_end {r : Ret} (hat : th.status = .run (.mach (.ret r []))) (hr : ∃ v, r = .ret v) :
    SlViews sm race obs pick i th .fin ∧ SlWinFields pick i (.mach (.ret r [])) th .fin := by
  obtain ⟨v, rfl⟩ := hr
  refine sl_of sm race obs hat (sig_resume sm race obs sl_spawns hat (fun e h => by cases h))
    (StepCtl.mono (ctl_end sl_spawns) fun nx _ h => ?_)
    (stepCtl_keepNF (ctl_keep_end sl_spawns))
    (SlTr.quiet (p := .fin) (p' := .fin) rfl)
  obtain ⟨-, rfl⟩ := h
  simp [Next.status, slPhaseOf]

end Moves

/-! ## `@worker`'s running frame, per point -/

theorem sl_par : ∀ a, ((∃ fn ∈ slMod.funcs.toList, a ∈ fn.paramAttrs) ∨
    (∃ dc ∈ slMod.decls.toList, a ∈ dc.paramAttrs)) → a.byval = none ∧ a.writable = false := by
  have h := sl_frag
  unfold Module.SumFrag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hin : ∀ a : ParamAttrs, a.inFrag = true → a.byval = none ∧ a.writable = false := by
    intro a ha
    simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true']
      at ha
    exact ha
  rintro a (⟨fn, hfn, ha⟩ | ⟨dc, hdc, ha⟩)
  · exact hin a ((h.1 fn hfn).1.2 a ha)
  · exact hin a ((h.2 dc hdc).2 a ha)

section Exec2
variable {pick : Pick} {i : Tid} {th : ThrG pick}

theorem ph_next {fr fr' : FnFrame} (h0 : fr.fn = 0) (h1 : fr'.fn = fr.fn) :
    slPhaseOf ((Next.cont (.mach (.exec (.fn fr') [])) : NxC pick).status th.next) =
      some (slWorkerPh fr'.blk fr'.pc) := by
  simp [Next.status, slPhaseOf, h0, h1]

/-- An arithmetic instruction (`bin`, `icmp`): no view, to the next instruction. -/
theorem w_arith {fr : FnFrame} {ins : Inst} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (h0 : fr.fn = 0) (hi : InstAt slMod fr ins) (hc : ∀ c, ins ≠ .call c)
    (hsig : MoveSig sm race obs pick slMod i th [[]])
    (hK : StepCtl pick slMod i (.mach (.exec (.fn fr) [])) th.st fun _ s₁ => StateKeep th.st s₁)
    (hq : (slWorkerPh fr.blk fr.pc).quiet (slWorkerPh fr.blk (fr.pc + 1)) = true) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) :=
  sl_of sm race obs hat hsig
    (StepCtl.mono (ctl_inst_k sl_spawns hi hc) fun nx _ h => by
      obtain ⟨fr', rfl, h1, h2, h3⟩ := h
      rw [ph_next h0 h1, h2, h3])
    (stepCtl_keepNF hK) (SlTr.quiet hq)

/-- A `br` or a conditional `br`: no view, to a block's entry (`wA`). -/
theorem w_jump {fr : FnFrame} {tm : Term} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (h0 : fr.fn = 0) (ht : TermAt slMod fr tm)
    (hj : (∃ j, tm = .br j) ∨ ∃ c j₁ j₂, tm = .condBr c j₁ j₂)
    (hq : (slWorkerPh fr.blk fr.pc).quiet .wA = true) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  have hsig : MoveSig sm race obs pick slMod i th [[]] := by
    rcases hj with ⟨j, rfl⟩ | ⟨c, j₁, j₂, rfl⟩
    · exact sig_br sm race obs sl_spawns hat ht
    · exact sig_condBr sm race obs sl_spawns hat ht
  refine sl_of sm race obs hat hsig
    (StepCtl.mono (ctl_jump_k sl_spawns ht hj) fun nx _ h => ?_)
    (stepCtl_keepNF (ctl_keep_br sl_spawns ht hj)) (SlTr.quiet hq)
  obtain ⟨fr', rfl, h1, h2, -⟩ := h
  rw [ph_next h0 h1, h2]
  simp [slWorkerPh]

/-- `@worker`'s `ret`: its window's exit, to `fin`. -/
theorem w_ret {fr : FnFrame} {o : Option Opd} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (ht : TermAt slMod fr (.ret o)) (hw0 : th.st.mem.mem.wins.headD 0 = 0)
    (hp : slWorkerPh fr.blk fr.pc = .wA) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  rw [hp]
  refine sl_of sm race obs hat (sig_ret sm race obs sl_spawns hat ht sl_roots hw0)
    (StepCtl.mono (ctl_ret_k sl_spawns ht) fun nx _ h => ?_)
    (StepCtl.mono (ctl_ret_state sl_spawns ht) fun _ _ h => ⟨h.2.1, h.2.2.1⟩)
    (SlTr.exit (p := .wA) (p' := .fin) rfl)
  obtain ⟨r, rfl⟩ := h
  simp [Next.status, slPhaseOf]

/-- A call of `@lockit` or `@unlockit`: no view, suspended at the call (same phase). -/
theorem w_call {fr : FnFrame} {c : Call} {g : FnId}
    (hat : th.status = .run (.mach (.exec (.fn fr) []))) (h0 : fr.fn = 0)
    (hi : InstAt slMod fr (.call c)) (hcg : c.callee = .defined g) (hargs : c.args = [])
    (hq : (slWorkerPh fr.blk fr.pc).quiet (slWorkerPh fr.blk fr.pc) = true)
    (hCS : SlCallSusp pick) (hCK : SlCallKeep pick) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  refine sl_of sm race obs hat
    (sig_call sm race obs sl_spawns hat hi (by rw [hargs]; intro a ha; cases ha)
      (fun x h => by rw [hcg] at h; cases h) sl_par)
    (StepCtl.mono (hCS i th.st fr [] c g hi hcg) fun nx _ h => ?_)
    (hCK i th.st fr [] c hi) (SlTr.quiet hq)
  obtain ⟨ct, fr', rfl, h1, h2, h3, -⟩ := h
  simp [Next.status, slPhaseOf, h0, h1, h2, h3]

end Exec2

theorem inst_inFrag {fr : FnFrame} {ins : Inst} (hi : InstAt slMod fr ins) : ins.inFrag = true := by
  obtain ⟨fn, bk, hfn, hbk, hins⟩ := hi
  have h := sl_frag
  unfold Module.SumFrag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ((h.1 fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn))).2 bk
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hbk))).1 ins (List.mem_of_getElem? hins)

theorem w_sz : (Ty.int 32).storeSize = 4 := by decide

theorem w_bytes {pick : Pick} {th : ThrG pick} {q : Ptr} (hq0 : th.st.addrs.globals[0]? = some q) :
    slBytes th 0 = (List.range 4).map fun j => (q.blk, q.off.toNat + j) := by
  simp only [slBytes, hq0]

section Exec3
variable {pick : Pick} {i : Tid} {th : ThrG pick}

/-- `load @count` (`for.body`, pc 1): every byte of `@count` read, from `wL` to `wLC`. -/
theorem w_load {fr : FnFrame} {q : Ptr} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (h0 : fr.fn = 0) (hb : fr.blk = 3) (hp : fr.pc = 1) (hq0 : th.st.addrs.globals[0]? = some q) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  obtain ⟨al, md, sp, hi⟩ : ∃ al md sp,
      InstAt slMod fr (.load (.int 32) (.const (.global 0 0)) al false md none sp) := by
    unfold InstAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  rw [hb, hp, show slWorkerPh 3 1 = .wL by decide]
  refine sl_of sm race obs hat
    (sig_load sm race obs sl_spawns hat hi (by decide) (.inl ⟨0, 0, rfl, hq0⟩))
    (StepCtl.mono (ctl_inst_k sl_spawns hi (fun c h => by cases h)) fun nx _ h => ?_)
    (stepCtl_kpNF (CK.ctl_kp_inst sl_spawns hi (inst_inFrag hi) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h)))
    (SlTr.readC (fun v hv => ?_) (fun c hc => ?_))
  · obtain ⟨fr', rfl, h1, h2, h3⟩ := h
    rw [ph_next h0 h1, h2, h3, hb, hp]; decide
  · simp only [accViews, List.mem_map] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact ⟨_, _, _, _, rfl⟩
  · rw [w_bytes hq0] at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    refine ⟨false, AccMode.ofAtomic none, grpAt i th 1, ?_⟩
    simp only [accViews, w_sz]
    exact List.mem_map.2 ⟨j, hj, rfl⟩

/-- `store @count` (`for.body`, pc 3): bytes of `@count` written, from `wLC` to `wL`. -/
theorem w_store {fr : FnFrame} {q : Ptr} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (h0 : fr.fn = 0) (hb : fr.blk = 3) (hp : fr.pc = 3) (hq0 : th.st.addrs.globals[0]? = some q) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  obtain ⟨v, al, sp, hi⟩ : ∃ v al sp,
      InstAt slMod fr (.store (.int 32) v (.const (.global 0 0)) al false none sp) := by
    unfold InstAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  rw [hb, hp, show slWorkerPh 3 3 = .wLC by decide]
  refine sl_of sm race obs hat
    (sig_store sm race obs sl_spawns hat hi (by decide) (.inl ⟨0, 0, rfl, hq0⟩))
    (StepCtl.mono (ctl_inst_k sl_spawns hi (fun c h => by cases h)) fun nx _ h => ?_)
    (stepCtl_kpNF (CK.ctl_kp_inst sl_spawns hi (inst_inFrag hi) (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h)))
    (SlTr.writeC (fun v hv => ?_))
  · obtain ⟨fr', rfl, h1, h2, h3⟩ := h
    rw [ph_next h0 h1, h2, h3, hb, hp]; decide
  · simp only [accViews, List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    refine ⟨_, _, _, rfl, ?_⟩
    rw [w_bytes hq0]
    exact List.mem_map.2 ⟨j, by rw [w_sz] at hj; exact hj, rfl⟩

theorem lt6 (n : Nat) (h : n < 6) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega

/-- **`@worker`'s running frame on the empty stack**, at each of its twelve points. -/
theorem w_exec {fr : FnFrame} (hat : th.status = .run (.mach (.exec (.fn fr) [])))
    (h0 : fr.fn = 0)
    (hwf : ∃ fn bk, slMod.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧
      fr.pc ≤ bk.insts.length)
    (hw0 : th.st.mem.mem.wins.headD 0 = 0) (hq0 : ∃ q, th.st.addrs.globals[0]? = some q)
    (hCS : SlCallSusp pick) (hCK : SlCallKeep pick) :
    SlViews sm race obs pick i th (slWorkerPh fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [])) th (slWorkerPh fr.blk fr.pc) := by
  obtain ⟨fn, bk, hfn, hbk, hpc⟩ := hwf
  obtain ⟨hlt, hbk⟩ := worker_pt h0 hfn hbk
  obtain ⟨q, hq0⟩ := hq0
  rcases lt5 fr.blk hlt with hb | hb | hb | hb | hb
  · rw [hb, wb0] at hbk; obtain rfl := Option.some.inj hbk
    have hp : fr.pc = 0 := by have := wl0; omega
    obtain ⟨j, ht⟩ : ∃ j, TermAt slMod fr (.br j) := by
      unfold TermAt; rw [h0, hb, hp]; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    exact w_jump sm race obs hat h0 ht (.inl ⟨_, rfl⟩) (by rw [hb, hp]; decide)
  · rw [hb, wb1] at hbk; obtain rfl := Option.some.inj hbk
    have := wl1
    rcases (by omega : fr.pc = 0 ∨ fr.pc = 1) with hp | hp
    · obtain ⟨pr, ss, t, a, b, hi⟩ : ∃ pr ss t a b, InstAt slMod fr (.icmp pr ss t a b) := by
        unfold InstAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩
      exact w_arith sm race obs hat h0 hi (fun c h => by cases h)
        (sig_icmp sm race obs sl_spawns hat hi) (ctl_keep_icmp sl_spawns hi)
        (by rw [hb, hp]; decide)
    · obtain ⟨c, j₁, j₂, ht⟩ : ∃ c j₁ j₂, TermAt slMod fr (.condBr c j₁ j₂) := by
        unfold TermAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩
      exact w_jump sm race obs hat h0 ht (.inr ⟨_, _, _, rfl⟩) (by rw [hb, hp]; decide)
  · rw [hb, wb2] at hbk; obtain rfl := Option.some.inj hbk
    have hp : fr.pc = 0 := by have := wl2; omega
    obtain ⟨o, ht⟩ : ∃ o, TermAt slMod fr (.ret o) := by
      unfold TermAt; rw [h0, hb, hp]; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
    exact w_ret sm race obs hat ht hw0 (by rw [hb, hp]; decide)
  · rw [hb, wb3] at hbk; obtain rfl := Option.some.inj hbk
    have := wl3
    rcases lt6 fr.pc (by omega) with hp | hp | hp | hp | hp | hp
    · obtain ⟨c, hi, hcg, hargs⟩ : ∃ c, InstAt slMod fr (.call c) ∧ c.callee = .defined 1 ∧
          c.args = [] := by
        unfold InstAt; rw [h0, hb, hp]; exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl⟩
      exact w_call sm race obs hat h0 hi hcg hargs (by rw [hb, hp]; decide) hCS hCK
    · exact w_load sm race obs hat h0 hb hp hq0
    · obtain ⟨op, fl, w, a, b, ln, hi⟩ :
          ∃ op fl w a b ln, InstAt slMod fr (.bin op fl w a b ln) := by
        unfold InstAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl⟩
      exact w_arith sm race obs hat h0 hi (fun c h => by cases h)
        (sig_bin sm race obs sl_spawns hat hi) (ctl_keep_bin sl_spawns hi)
        (by rw [hb, hp]; decide)
    · exact w_store sm race obs hat h0 hb hp hq0
    · obtain ⟨c, hi, hcg, hargs⟩ : ∃ c, InstAt slMod fr (.call c) ∧ c.callee = .defined 2 ∧
          c.args = [] := by
        unfold InstAt; rw [h0, hb, hp]; exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, rfl, rfl⟩
      exact w_call sm race obs hat h0 hi hcg hargs (by rw [hb, hp]; decide) hCS hCK
    · obtain ⟨j, ht⟩ : ∃ j, TermAt slMod fr (.br j) := by
        unfold TermAt; rw [h0, hb, hp]; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
      exact w_jump sm race obs hat h0 ht (.inl ⟨_, rfl⟩) (by rw [hb, hp]; decide)
  · rw [hb, wb4] at hbk; obtain rfl := Option.some.inj hbk
    have := wl4
    rcases (by omega : fr.pc = 0 ∨ fr.pc = 1) with hp | hp
    · obtain ⟨op, fl, w, a, b, ln, hi⟩ :
          ∃ op fl w a b ln, InstAt slMod fr (.bin op fl w a b ln) := by
        unfold InstAt; rw [h0, hb, hp]; exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl⟩
      exact w_arith sm race obs hat h0 hi (fun c h => by cases h)
        (sig_bin sm race obs sl_spawns hat hi) (ctl_keep_bin sl_spawns hi)
        (by rw [hb, hp]; decide)
    · obtain ⟨j, ht⟩ : ∃ j, TermAt slMod fr (.br j) := by
        unfold TermAt; rw [h0, hb, hp]; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
      exact w_jump sm race obs hat h0 ht (.inl ⟨_, rfl⟩) (by rw [hb, hp]; decide)

end Exec3

/-! ## Phases read off the controls -/

section Ph
variable {pick : Pick} {μ : Type} {p : SlPh}

theorem ph_call_nil {ct : CallTarget}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.call ct []))) = some p) :
    p = .start ∧ ct.code = .fn 0 := by
  simp only [slPhaseOf] at hp
  split at hp <;> simp_all

theorem ph_call_one {ct : CallTarget} {fr : FnFrame}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.call ct [.fn fr]))) = some p) :
    fr.fn = 0 ∧ p = slWorkerPh fr.blk fr.pc := by
  simp only [slPhaseOf] at hp
  split at hp <;> simp_all

theorem ph_exec_nil {fr : FnFrame}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.exec (.fn fr) []))) = some p) :
    fr.fn = 0 ∧ p = slWorkerPh fr.blk fr.pc := by
  simp only [slPhaseOf] at hp
  split at hp <;> simp_all

theorem ph_exec_one {fr fw : FnFrame}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.exec (.fn fr) [.fn fw]))) = some p) :
    p = .lA ∨ p = .lL ∨ p = .u0 ∨ p = .u1 := by
  simp only [slPhaseOf] at hp
  split at hp
  · split at hp
    · cases hp; unfold slLockPh; split <;> simp
    · split at hp
      · cases hp; unfold slUnlockPh; split <;> simp
      · cases hp
  · cases hp

theorem ph_ret_one {r : Ret} {fw : FnFrame}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.ret r [.fn fw]))) = some p) :
    fw.fn = 0 ∧ p = .wR := by
  simp only [slPhaseOf] at hp
  split at hp <;> simp_all

theorem ph_ret_nil {r : Ret}
    (hp : slPhaseOf (pick := pick) (μ := μ) (.run (.mach (.ret r []))) = some p) : p = .fin := by
  simp only [slPhaseOf] at hp
  cases hp; rfl

end Ph

/-! ## The theorem -/

/-- **A running child at one of `@worker`'s phases** (`start`, `wA`, `wL`, `wLC`, `wR`, `fin`): its
moves as `SlTr` allows, with `slFw`'s window fields (`sig_*`, `ctl_*` and
`ctl_enter_fn_state`/`ctl_ret_state`/`CtlKeep` at each point of `@worker`), given three control
facts: `SlCallKeep`, `SlPendCall`, `SlRetCall` (`SlCallSusp` is proved here, `sl_callSusp`). -/
theorem sl_worker_moves (pick : Pick) {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    {p : SlPh} (hJ : SlJ pick i th.own) (hi : i ≠ Tid.root) (hp : slPhase th = some p)
    (hw : p = .start ∨ p = .wA ∨ p = .wL ∨ p = .wLC ∨ p = .wR ∨ p = .fin)
    (hat : th.status = .run c)
    (hCK : SlCallKeep pick) (hPC : SlPendCall pick th) (hRC : SlRetCall pick th) :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
  have hJ' := slJ_mix hJ hi
  have hea : CallApart th := callApart_of_mixJ hJ'
  have hwf : CtlWfS slMod c := (mixJ_wf hJ' hat).1
  have hpost : MixJPost pick slMod th.own :=
    hJ'.2.2.2.2.1 (fun su h => hi (hJ.2.2.2.2 su h).1)
  have hq0 : ∃ q, th.st.addrs.globals[0]? = some q :=
    Option.isSome_iff_exists.mp (hpost.2.1 0 (by decide))
  have hw0 : th.st.mem.mem.wins.headD 0 = 0 := by
    obtain ⟨q, -, hnr, -, -⟩ := hJ.1
    have hz : ∀ w ∈ th.st.mem.mem.wins, w = 0 := hnr.2
    cases h : th.st.mem.mem.wins with
    | nil => rfl
    | cons w ws => rw [h] at hz; exact hz w List.mem_cons_self
  change slPhaseOf th.status = some p at hp
  rw [hat] at hp
  cases c with
  | mach ms =>
    cases ms with
    | call ct st =>
      have hks : ct.site.mem.splitsArgmem = false := hwf.1.2
      rcases st with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · obtain ⟨rfl, hcode⟩ := ph_call_nil hp
        exact w_start sm race obs hat hcode hks hea
      · cases x with
        | fn fr =>
          obtain ⟨h0, rfl⟩ := ph_call_one hp
          exact w_pend sm race obs hat h0 hks hea hPC
        | env e => simp [slPhaseOf] at hp
      · cases x <;> cases y <;> simp [slPhaseOf] at hp
    | exec cf st =>
      cases cf with
      | fn fr =>
        rcases st with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · obtain ⟨h0, rfl⟩ := ph_exec_nil hp
          exact w_exec sm race obs hat h0 hwf.1 hw0 hq0 sl_callSusp hCK
        · cases x with
          | fn fw =>
            exfalso
            rcases ph_exec_one hp with rfl | rfl | rfl | rfl <;> simp at hw
          | env e => simp [slPhaseOf] at hp
        · cases x <;> cases y <;> simp [slPhaseOf] at hp
      | env e => simp [slPhaseOf] at hp
    | ret r st =>
      have hr : ∃ v, r = .ret v := hwf.1
      rcases st with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · obtain rfl := ph_ret_nil hp
        exact w_end sm race obs hat hr
      · cases x with
        | fn fw =>
          obtain ⟨h0, rfl⟩ := ph_ret_one hp
          exact w_resume sm race obs hat h0 hr (hwf.2 (.fn fw) (List.mem_singleton_self _)).1 hRC
        | env e => simp [slPhaseOf] at hp
      · cases x <;> cases y <;> simp [slPhaseOf] at hp
  | _ => simp [slPhaseOf] at hp

/-! ## Points of a function -/

theorem instAt_unique {m : Module} {fr : FnFrame} {a b : Inst} (ha : InstAt m fr a)
    (hb : InstAt m fr b) : a = b := by
  obtain ⟨fn, bk, h1, h2, h3⟩ := ha
  obtain ⟨fn', bk', h1', h2', h3'⟩ := hb
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'; rfl

theorem termAt_unique {m : Module} {fr : FnFrame} {a b : Term} (ha : TermAt m fr a)
    (hb : TermAt m fr b) : a = b := by
  obtain ⟨fn, bk, h1, h2, -, rfl⟩ := ha
  obtain ⟨fn', bk', h1', h2', -, rfl⟩ := hb
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rfl

theorem instAt_termAt {m : Module} {fr : FnFrame} {a : Inst} {b : Term} (ha : InstAt m fr a)
    (hb : TermAt m fr b) : False := by
  obtain ⟨fn, bk, h1, h2, h3⟩ := ha
  obtain ⟨fn', bk', h1', h2', h3', -⟩ := hb
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'; rw [h3] at h3'; cases h3'

/-- A `ret` has no next point in its function. -/
theorem no_pcnext_ret {m : Module} {fr fr' : FnFrame} {o : Option Opd}
    (ht : TermAt m fr (.ret o)) : ¬ PcNext m fr fr' := by
  rintro ⟨-, fn, bk, h1, h2, h | ⟨-, hs⟩⟩
  · obtain ⟨fn', bk', h1', h2', h3', -⟩ := ht
    rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
    obtain ⟨-, -, hlt⟩ := h
    rw [List.getElem?_eq_none_iff] at h3'; omega
  · obtain ⟨fn', bk', h1', h2', -, h4⟩ := ht
    rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
    simp [Func.succs, h2, h4, Term.jumps] at hs

/-! ## The table of `@lockit`'s and `@unlockit`'s points -/

/-- `@lk`, global 1. -/
def isLk : Opd → Bool
  | .const (.global g _) => g == 1
  | _ => false

theorem isLk_eq {p : Opd} (h : isLk p = true) : ∃ as, p = .const (.global 1 as) := by
  unfold isLk at h
  split at h
  · rename_i g as
    simp only [beq_iff_eq] at h
    subst h
    exact ⟨as, rfl⟩
  · cases h

def isXchg : RmwOp → Bool
  | .xchg => true
  | _ => false

theorem isXchg_eq {op : RmwOp} (h : isXchg op = true) : op = .xchg := by
  cases op <;> first | rfl | exact absurd h (by decide)

/-- **An instruction at phase `a`, the next point's phase `b`**: `@lk`'s `xchg` (`lA` to `lL`),
`@lk`'s atomic load (`lL`), `@lk`'s store (`u0` to `u1`), an `icmp` (quiet). -/
def insOk (a b : SlPh) : Inst → Bool
  | .atomicrmw op t p _ _ vol _ _ =>
    isXchg op && t.storeSize == 4 && isLk p && !vol && a == .lA && b == .lL
  | .load t p _ vol _ _ _ => t.storeSize == 4 && isLk p && !vol && a == .lL && b == .lL
  | .store t _ p _ vol _ _ => t.storeSize == 4 && isLk p && !vol && a == .u0 && b == .u1
  | .icmp .. => a.quiet b
  | _ => false

/-- **A terminator at phase `a`, the next point's phase `b`**: a jump (quiet), a `ret` (an exit
into `@worker`). -/
def termOk (a b : SlPh) : Term → Bool
  | .br _ => a.quiet b
  | .condBr .. => a.quiet b
  | .ret _ => a.exit .wR
  | _ => false

/-- **Every point of `fn`, with the phase `ph b j` at block `b`, point `j`, and `nxt b` at every
next point of block `b`.** -/
def ptTab (ph : Nat → Nat → SlPh) (nxt : Nat → SlPh) (fn : Func) : Bool :=
  (List.range fn.blocks.size).all fun b => match fn.blocks[b]? with
    | some bk =>
      (List.range bk.insts.length).all (fun j => (match bk.insts[j]? with
        | some ins => ins.inFrag && insOk (ph b j) (nxt b) ins
        | none => false) && ph b (j + 1) == nxt b) &&
      termOk (ph b bk.insts.length) (nxt b) bk.term &&
      (fn.succs b).all fun b' => ph b' 0 == nxt b
    | none => false

/-- `@lockit`'s next phases: `lA` after its entry block and after `while.end` (block 5, back to
the `xchg`), `lL` elsewhere. -/
def lockNext (b : Nat) : SlPh := if b = 0 ∨ b = 5 then .lA else .lL

theorem lock_tab : (slMod.funcs[1]?).all (ptTab slLockPh lockNext) = true := by decide +kernel

theorem unlock_tab :
    (slMod.funcs[2]?).all (ptTab (fun _ j => slUnlockPh j) (fun _ => .u1)) = true := by
  decide +kernel

theorem ptTab_at {ph : Nat → Nat → SlPh} {nxt : Nat → SlPh} {fn : Func} {b : Nat} {bk : Block}
    (h : ptTab ph nxt fn = true) (hb : fn.blocks[b]? = some bk) :
    (∀ j ins, bk.insts[j]? = some ins →
      ins.inFrag = true ∧ insOk (ph b j) (nxt b) ins = true ∧ ph b (j + 1) = nxt b) ∧
    termOk (ph b bk.insts.length) (nxt b) bk.term = true ∧ ∀ b' ∈ fn.succs b, ph b' 0 = nxt b := by
  have hlt : b < fn.blocks.size := by
    rcases Nat.lt_or_ge b fn.blocks.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at hb; cases hb
  have h1 := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
  rw [hb] at h1
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h1
  obtain ⟨⟨hI, hT⟩, hS⟩ := h1
  refine ⟨fun j ins hj => ?_, hT, hS⟩
  have hjl : j < bk.insts.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨h2, h3⟩ := hI j hjl
  rw [hj] at h2
  simp only [Bool.and_eq_true] at h2
  exact ⟨h2.1, h2.2, h3⟩

/-! ## The phase a step leads to -/

/-- The phase of a frame of `@lockit` or `@unlockit` (`slPhaseOf`'s, above `@worker`). -/
def lkPh (fr : FnFrame) : Option SlPh :=
  if fr.fn = 1 then some (slLockPh fr.blk fr.pc) else if fr.fn = 2 then some (slUnlockPh fr.pc)
  else none

section Steps
variable {pick : Pick} {i : Tid}

theorem ph_exec {st₀ : StG (GMem pick)} {fr fw : FnFrame} {p' : SlPh} (t : Tid) (hfw : fw.fn = 0)
    (hn : ∀ fr', PcNext slMod fr fr' → lkPh fr' = some p')
    (hc : ∀ c, ¬ CallAt slMod fr c)
    (hr : ((∃ o, TermAt slMod fr (.ret o)) ∨ ∃ e, TermAt slMod fr (.resume e)) → p' = .wR) :
    StepCtl pick slMod i (.mach (.exec (.fn fr) [.fn fw])) st₀
      fun nx _ => slPhaseOf (nx.status t) = some p' :=
  StepCtl.mono (ctl_exec sl_spawns) fun nx _ h => by
    rcases h with ⟨fr', rfl, hpc⟩ | ⟨ct, fr', c, rfl, -, -, -, hca, -⟩ | ⟨r, rfl, ht⟩
    · show (if fw.fn = 0 then lkPh fr' else none) = some p'
      simp [hfw, hn fr' hpc]
    · exact (hc c hca).elim
    · show (if fw.fn = 0 then some SlPh.wR else none) = some p'
      simp [hfw, hr ht]

theorem ph_inst {st₀ : StG (GMem pick)} {fr fw : FnFrame} {ins : Inst} {p' : SlPh} (t : Tid)
    (hfw : fw.fn = 0) (hI : InstAt slMod fr ins) (hcl : ∀ c, ins ≠ .call c)
    (hn : ∀ fr', PcNext slMod fr fr' → lkPh fr' = some p') :
    StepCtl pick slMod i (.mach (.exec (.fn fr) [.fn fw])) st₀
      fun nx _ => slPhaseOf (nx.status t) = some p' :=
  ph_exec t hfw hn
    (fun c hc => hc.elim (fun h => hcl c (instAt_unique hI h)) fun ⟨_, _, h⟩ => instAt_termAt hI h)
    (fun h => (h.elim (fun ⟨_, h⟩ => instAt_termAt hI h) fun ⟨_, h⟩ => instAt_termAt hI h).elim)

theorem ph_term {st₀ : StG (GMem pick)} {fr fw : FnFrame} {tm : Term} {p' : SlPh} (t : Tid)
    (hfw : fw.fn = 0) (hT : TermAt slMod fr tm) (hinv : ∀ c n u, tm ≠ .invoke c n u)
    (hr1 : ∀ o, tm ≠ .ret o) (hr2 : ∀ e, tm ≠ .resume e)
    (hn : ∀ fr', PcNext slMod fr fr' → lkPh fr' = some p') :
    StepCtl pick slMod i (.mach (.exec (.fn fr) [.fn fw])) st₀
      fun nx _ => slPhaseOf (nx.status t) = some p' :=
  ph_exec t hfw hn
    (fun c hc => hc.elim (fun h => instAt_termAt h hT) fun ⟨n, u, h⟩ =>
      hinv c n u (termAt_unique hT h))
    (fun h => (h.elim (fun ⟨o, h⟩ => hr1 o (termAt_unique hT h)) fun ⟨e, h⟩ =>
      hr2 e (termAt_unique hT h)).elim)

theorem ph_ret {st₀ : StG (GMem pick)} {fr fw : FnFrame} {o : Option Opd} (t : Tid)
    (hfw : fw.fn = 0) (hT : TermAt slMod fr (.ret o)) :
    StepCtl pick slMod i (.mach (.exec (.fn fr) [.fn fw])) st₀
      fun nx _ => slPhaseOf (nx.status t) = some .wR :=
  ph_exec t hfw (fun _ h => (no_pcnext_ret hT h).elim)
    (fun c hc => hc.elim (fun h => instAt_termAt h hT) fun ⟨n, u, h⟩ => by
      cases termAt_unique hT h)
    (fun _ => rfl)

/-! ## A point's `SlViews` and `SlWinFields`, by kind -/

/-- **A point's two facts** from its signatures, the phase after it and its window fields. -/
theorem pt_mk {th : ThrG pick} {c : TCtlG (GMem pick)} {p p' : SlPh} {P : List LView → Prop}
    (hat : th.status = .run c)
    (hok : ∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' →
      P (movSig sm race obs l))
    (hT : ∀ vs, P vs → SlTr (slBytes th 1) (slBytes th 0) p p' vs th.st.mem.mem.nwin
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).2)
    (hflt : ∀ po k k' l f, k.get i = some th → MoveFault (Pg pick slMod) po k i l f k' →
      ∃ vs p'', movSig sm race obs l <+: vs ∧
        SlTr (slBytes th 1) (slBytes th 0) p p'' vs th.st.mem.mem.nwin
          (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
          (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).2)
    (hph : StepCtl pick slMod i c th.st fun nx _ => slPhaseOf (nx.status th.next) = some p')
    (hkp : StepCtl pick slMod i c th.st fun _ s₁ =>
      (s₁.mem.mem.nwin, s₁.mem.mem.fwins) = slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins) :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
  refine ⟨⟨fun po k k' l hk hm => ⟨p', hT _ (hok po k k' l hk hm), fun th' hk' => ?_⟩, hflt⟩, ?_⟩
  · obtain ⟨nx, s₁, hq, hpost⟩ := moveOk_ctl hat hph hk hm
    obtain ⟨-, hs⟩ := hpost th' hk'
    show slPhaseOf th'.status = some p'
    rw [hs]; exact hq
  · intro o x l nx s₁ hr p'' hp''
    rw [hph o x l nx s₁ hr] at hp''
    cases hp''
    exact hkp o x l nx s₁ hr

/-- A faulting move's signature, from `MoveSigP`. -/
theorem flt_of {th : ThrG pick} {p : SlPh} {P : List LView → Prop}
    (hs : MoveSigP sm race obs pick slMod i th P)
    (hF : ∀ vs, P vs → ∃ p'', SlTr (slBytes th 1) (slBytes th 0) p p'' vs th.st.mem.mem.nwin
      (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
      (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).2) :
    ∀ po k k' l f, k.get i = some th → MoveFault (Pg pick slMod) po k i l f k' →
      ∃ vs p'', movSig sm race obs l <+: vs ∧
        SlTr (slBytes th 1) (slBytes th 0) p p'' vs th.st.mem.mem.nwin
          (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
          (slFw p p'' th.st.mem.mem.nwin th.st.mem.mem.fwins).2 :=
  fun po k k' l f hk hm => by
    obtain ⟨vs, hv, hpre⟩ := hs.2 po k k' l f hk hm
    obtain ⟨p'', hT⟩ := hF vs hv
    exact ⟨vs, p'', hpre, hT⟩

/-- The window fields of a step that keeps `CK.KP`. -/
theorem kp_win {st₀ : StG (GMem pick)} {c : TCtlG (GMem pick)} {p p' : SlPh}
    (h : StepCtl pick slMod i c st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀)
    (hfw : (st₀.mem.mem.nwin, st₀.mem.mem.fwins) =
      slFw p p' st₀.mem.mem.nwin st₀.mem.mem.fwins) :
    StepCtl pick slMod i c st₀ fun _ s₁ =>
      (s₁.mem.mem.nwin, s₁.mem.mem.fwins) = slFw p p' st₀.mem.mem.nwin st₀.mem.mem.fwins :=
  StepCtl.mono h fun _ s₁ e => by
    have e' : (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
        (st₀.addrs, st₀.mem.mem.nwin, st₀.mem.mem.fwins) := e
    simp only [Prod.mk.injEq] at e'
    rw [e'.2.1, e'.2.2]; exact hfw

/-- **A quiet point** (`icmp`, `br`, `condBr`): no view, the window fields kept. -/
theorem pt_quiet {th : ThrG pick} {c : TCtlG (GMem pick)} {p p' : SlPh}
    (hat : th.status = .run c) (hs : MoveSig sm race obs pick slMod i th [[]])
    (hq : p.quiet p' = true)
    (hph : StepCtl pick slMod i c th.st fun nx _ => slPhaseOf (nx.status th.next) = some p')
    (hkp : StepCtl pick slMod i c th.st fun _ s₁ => StateKeep th.st s₁) :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
  have hT : ∀ vs, vs ∈ [([] : List LView)] → SlTr (slBytes th 1) (slBytes th 0) p p' vs
      th.st.mem.mem.nwin (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
      (slFw p p' th.st.mem.mem.nwin th.st.mem.mem.fwins).2 := by
    intro vs hv; rw [List.mem_singleton] at hv; subst hv; exact (SlTr.quiet hq).to_slFw
  refine pt_mk sm race obs (P := (· ∈ [([] : List LView)])) hat hs.1 hT
    (flt_of sm race obs hs fun vs hv => ⟨p', hT vs hv⟩) hph ?_
  refine StepCtl.mono hkp fun _ s₁ h => ?_
  obtain ⟨-, h2, h3, -⟩ := h
  rw [h2, h3]; exact (SlTr.quiet (K := slBytes th 1) (C := slBytes th 0) hq).fw_eq

/-- **A `ret`** (from `lL` or `u1`): the exit of the frame's window, `fwins` popped. -/
theorem pt_ret {th : ThrG pick} {fr : FnFrame} {st : List CallFrame} {p : SlPh} {o : Option Opd}
    (hat : th.status = .run (.mach (.exec (.fn fr) st))) (ht : TermAt slMod fr (.ret o))
    (hw : th.st.mem.mem.wins.headD 0 = 0) (hx : p.exit .wR = true)
    (hph : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun nx _ => slPhaseOf (nx.status th.next) = some .wR) :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i (.mach (.exec (.fn fr) st)) th p := by
  have hs := sig_ret sm race obs (i := i) sl_spawns hat ht sl_roots hw
  have hT : ∀ vs, vs ∈ [if th.st.mem.mem.fwins.headD 0 = 0 then []
      else [LView.winOut (th.st.mem.mem.fwins.headD 0)]] →
      SlTr (slBytes th 1) (slBytes th 0) p .wR vs th.st.mem.mem.nwin
        (slFw p .wR th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
        (slFw p .wR th.st.mem.mem.nwin th.st.mem.mem.fwins).2 := by
    intro vs hv; rw [List.mem_singleton] at hv; subst hv; exact (SlTr.exit hx).to_slFw
  refine pt_mk sm race obs (P := (· ∈ [if th.st.mem.mem.fwins.headD 0 = 0 then []
      else [LView.winOut (th.st.mem.mem.fwins.headD 0)]])) hat hs.1 hT
    (flt_of sm race obs hs fun vs hv => ⟨.wR, hT vs hv⟩) hph ?_
  refine StepCtl.mono (ctl_ret_state sl_spawns ht) fun _ s₁ h => ?_
  rw [h.2.1, h.2.2.1]
  exact (SlTr.exit (K := slBytes th 1) (C := slBytes th 0) hx).fw_eq

/-- `@lk`'s bytes, at the address table's `q`. -/
theorem slBytes_lk {th : ThrG pick} {q : Ptr} (hq : th.st.addrs.globals[1]? = some q) :
    slBytes th 1 = (List.range 4).map fun j => (q.blk, q.off.toNat + j) := by
  simp only [slBytes, hq]

/-- **`@lockit`'s `xchg`** (`lA` to `lL`): `@lk`'s bytes updated; a faulting one a prefix of the
update's views or of the read's (`lA` kept). -/
theorem pt_rmw {th : ThrG pick} {fr : FnFrame} {st : List CallFrame} {op : RmwOp} {t : Ty}
    {p v : Opd} {al : Nat} {a : Atomic} {sp : AccSpace} {q : Ptr}
    (hat : th.status = .run (.mach (.exec (.fn fr) st)))
    (hi : InstAt slMod fr (.atomicrmw op t p v al false a sp)) (ht4 : t.storeSize = 4)
    (hq : OpdPtr th fr p q) (hK : th.st.addrs.globals[1]? = some q)
    (hok : ∀ po k k' l, k.get i = some th → MoveOk (Pg pick slMod) po k i l k' →
      movSig sm race obs l = accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1))
    (hph : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun nx _ => slPhaseOf (nx.status th.next) = some .lL)
    (hkp : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun _ s₁ => CK.KP s₁ = CK.KP th.st) :
    SlViews sm race obs pick i th .lA ∧ SlWinFields pick i (.mach (.exec (.fn fr) st)) th .lA := by
  have hs := sig_rmw sm race obs (i := i) sl_spawns hat hi (by rw [ht4]; decide) hq
  have hU : SlTr (slBytes th 1) (slBytes th 0) .lA .lL
      (accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1))
      th.st.mem.mem.nwin th.st.mem.mem.nwin th.st.mem.mem.fwins th.st.mem.mem.fwins := by
    refine .updK (fun v hv => ?_) (fun c hc => ?_)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; exact ⟨_, _, _, rfl⟩
    · rw [slBytes_lk hK] at hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, _, List.mem_map.2 ⟨j, by rw [ht4]; exact hj, rfl⟩⟩
  have hR : SlTr (slBytes th 1) (slBytes th 0) .lA .lA
      (accViews q t.storeSize false false (.atom a.ord a.scope) (grpAt i th 1))
      th.st.mem.mem.nwin th.st.mem.mem.nwin th.st.mem.mem.fwins th.st.mem.mem.fwins := by
    refine .read rfl (fun v hv => ?_)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; exact ⟨_, _, _, _, rfl⟩
  refine pt_mk sm race obs
    (P := (· = accViews q t.storeSize true true (.atom a.ord a.scope) (grpAt i th 1))) hat hok
    (fun vs hv => hv ▸ hU.to_slFw) (flt_of sm race obs hs fun vs hv => ?_) hph
    (kp_win hkp hU.fw_eq)
  rcases List.mem_cons.1 hv with rfl | hv
  · exact ⟨.lL, hU.to_slFw⟩
  · rw [List.mem_singleton] at hv; subst hv; exact ⟨.lA, hR.to_slFw⟩

/-- **`@lockit`'s atomic load** (`lL`): `@lk`'s bytes read. -/
theorem pt_load {th : ThrG pick} {fr : FnFrame} {st : List CallFrame} {t : Ty} {p : Opd}
    {al : Nat} {md : ValMd} {ao : Option Atomic} {sp : AccSpace} {q : Ptr}
    (hat : th.status = .run (.mach (.exec (.fn fr) st)))
    (hi : InstAt slMod fr (.load t p al false md ao sp)) (ht4 : t.storeSize = 4)
    (hq : OpdPtr th fr p q)
    (hph : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun nx _ => slPhaseOf (nx.status th.next) = some .lL)
    (hkp : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun _ s₁ => CK.KP s₁ = CK.KP th.st) :
    SlViews sm race obs pick i th .lL ∧ SlWinFields pick i (.mach (.exec (.fn fr) st)) th .lL := by
  have hs := sig_load sm race obs (i := i) sl_spawns hat hi (by rw [ht4]; decide) hq
  have hR : SlTr (slBytes th 1) (slBytes th 0) .lL .lL
      (accViews q t.storeSize false false (AccMode.ofAtomic ao) (grpAt i th 1))
      th.st.mem.mem.nwin th.st.mem.mem.nwin th.st.mem.mem.fwins th.st.mem.mem.fwins := by
    refine .read rfl (fun v hv => ?_)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv; exact ⟨_, _, _, _, rfl⟩
  have hT : ∀ vs, vs ∈ [accViews q t.storeSize false false (AccMode.ofAtomic ao) (grpAt i th 1)] →
      SlTr (slBytes th 1) (slBytes th 0) .lL .lL vs th.st.mem.mem.nwin
        (slFw .lL .lL th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
        (slFw .lL .lL th.st.mem.mem.nwin th.st.mem.mem.fwins).2 := by
    intro vs hv; rw [List.mem_singleton] at hv; subst hv; exact hR.to_slFw
  exact pt_mk sm race obs
    (P := (· ∈ [accViews q t.storeSize false false (AccMode.ofAtomic ao) (grpAt i th 1)])) hat
    hs.1 hT (flt_of sm race obs hs fun vs hv => ⟨.lL, hT vs hv⟩) hph (kp_win hkp hR.fw_eq)

/-- **`@unlockit`'s store** (`u0` to `u1`): `@lk`'s bytes written. -/
theorem pt_store {th : ThrG pick} {fr : FnFrame} {st : List CallFrame} {t : Ty} {v p : Opd}
    {al : Nat} {ao : Option Atomic} {sp : AccSpace} {q : Ptr}
    (hat : th.status = .run (.mach (.exec (.fn fr) st)))
    (hi : InstAt slMod fr (.store t v p al false ao sp)) (ht4 : t.storeSize = 4)
    (hq : OpdPtr th fr p q) (hK : th.st.addrs.globals[1]? = some q)
    (hph : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun nx _ => slPhaseOf (nx.status th.next) = some .u1)
    (hkp : StepCtl pick slMod i (.mach (.exec (.fn fr) st)) th.st
      fun _ s₁ => CK.KP s₁ = CK.KP th.st) :
    SlViews sm race obs pick i th .u0 ∧ SlWinFields pick i (.mach (.exec (.fn fr) st)) th .u0 := by
  have hs := sig_store sm race obs (i := i) sl_spawns hat hi (by rw [ht4]; decide) hq
  have hW : SlTr (slBytes th 1) (slBytes th 0) .u0 .u1
      (accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1))
      th.st.mem.mem.nwin th.st.mem.mem.nwin th.st.mem.mem.fwins th.st.mem.mem.fwins := by
    refine .storeK (fun v hv => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    refine ⟨_, _, _, rfl, ?_⟩
    rw [slBytes_lk hK]
    exact List.mem_map.2 ⟨j, by rw [← ht4]; exact hj, rfl⟩
  have hT : ∀ vs, vs ∈ [accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1)] →
      SlTr (slBytes th 1) (slBytes th 0) .u0 .u1 vs th.st.mem.mem.nwin
        (slFw .u0 .u1 th.st.mem.mem.nwin th.st.mem.mem.fwins).1 th.st.mem.mem.fwins
        (slFw .u0 .u1 th.st.mem.mem.nwin th.st.mem.mem.fwins).2 := by
    intro vs hv; rw [List.mem_singleton] at hv; subst hv; exact hW.to_slFw
  exact pt_mk sm race obs
    (P := (· ∈ [accViews q t.storeSize true false (AccMode.ofAtomic ao) (grpAt i th 1)])) hat
    hs.1 hT (flt_of sm race obs hs fun vs hv => ⟨.u1, hT vs hv⟩) hph (kp_win hkp hW.fw_eq)

end Steps

/-! ## The phase of a child at `@lockit` or `@unlockit` -/

/-- `slWorkerPh` names only `@worker`'s phases. -/
theorem slWorkerPh_ne {b j : Nat} {p : SlPh} (h : slWorkerPh b j = p)
    (hl : p = .lA ∨ p = .lL ∨ p = .u0 ∨ p = .u1) : False := by
  subst h
  unfold slWorkerPh at hl
  by_cases h1 : b = 3 <;> by_cases h2 : j = 0 <;> by_cases h3 : j = 1 <;> by_cases h4 : j ≤ 3 <;>
    simp [h1, h2, h3, h4] at hl

/-- **A child at `lA`, `lL`, `u0` or `u1` runs a frame of `@lockit` or `@unlockit` right above
`@worker`'s.** -/
theorem ph_inv {pick : Pick} {μ : Type} {s : Status μ (TCtlG (GMem pick)) Ret}
    {c : TCtlG (GMem pick)} {p : SlPh} (hs : s = .run c) (hp : slPhaseOf s = some p)
    (hl : p = .lA ∨ p = .lL ∨ p = .u0 ∨ p = .u1) :
    ∃ fr fw, c = .mach (.exec (.fn fr) [.fn fw]) ∧ fw.fn = 0 ∧ lkPh fr = some p := by
  subst hs
  unfold slPhaseOf at hp
  split at hp
  · exfalso
    split at hp
    · cases hp; simp at hl
    · cases hp
  · exfalso
    split at hp
    · exact slWorkerPh_ne (Option.some.inj hp) hl
    · cases hp
  · exfalso
    split at hp
    · exact slWorkerPh_ne (Option.some.inj hp) hl
    · cases hp
  · rename_i fr fw heq
    cases heq
    split at hp
    · exact ⟨fr, fw, rfl, by assumption, hp⟩
    · cases hp
  · exfalso
    split at hp
    · cases hp; simp at hl
    · cases hp
  · exfalso; cases hp; simp at hl
  · rename_i h; cases h
  · cases hp

/-! ## The link -/

/-- **A non-faulting `xchg` updates** (the views: `sig_rmw` lists the update's views and the read's
for every move, faulting or not; the read arises only when `gRmw`'s update function gives no bytes,
i.e. `rmwIn` fails, after which `gRmw` throws, or `rmwWrites` is false, which only a `cmpxchg`
result is). -/
def XchgUpd (pick : Pick) : Prop :=
  XchgUpdIn sm race obs slMod pick

section Main
variable {pick : Pick} {i : Tid}

/-- **A frame of `@lockit` or `@unlockit` above `@worker`'s, at a point of a table `ptTab ph
nxt`**: `SlViews` and `SlWinFields` at its phase `ph blk pc`. -/
theorem pt_main (hRmw : XchgUpd sm race obs pick) {th : ThrG pick} {fr fw : FnFrame} {fn : Func}
    {bk : Block} {q : Ptr} {ph : Nat → Nat → SlPh} {nxt : Nat → SlPh}
    (hat : th.status = .run (.mach (.exec (.fn fr) [.fn fw]))) (hfw : fw.fn = 0)
    (hf : slMod.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some bk)
    (hpc : fr.pc ≤ bk.insts.length) (htab : ptTab ph nxt fn = true)
    (hlk : ∀ fr', fr'.fn = fr.fn → lkPh fr' = some (ph fr'.blk fr'.pc))
    (hq : th.st.addrs.globals[1]? = some q) (hw : th.st.mem.mem.wins.headD 0 = 0) :
    SlViews sm race obs pick i th (ph fr.blk fr.pc) ∧
      SlWinFields pick i (.mach (.exec (.fn fr) [.fn fw])) th (ph fr.blk fr.pc) := by
  obtain ⟨hI, hT, hS⟩ := ptTab_at htab hb
  have hn : ∀ fr', PcNext slMod fr fr' → lkPh fr' = some (nxt fr.blk) := by
    rintro fr' ⟨hfn', fn', bk', hf', hb', h⟩
    rw [hf] at hf'; cases hf'; rw [hb] at hb'; cases hb'
    rw [hlk fr' hfn']
    rcases h with ⟨e1, e2, hlt'⟩ | ⟨e1, e2⟩
    · rw [e1, e2, (hI fr.pc _ (List.getElem?_eq_getElem hlt')).2.2]
    · rw [e1, hS _ e2]
  by_cases hlt : fr.pc < bk.insts.length
  · have hj : bk.insts[fr.pc]? = some bk.insts[fr.pc] := List.getElem?_eq_getElem hlt
    obtain ⟨hin, hok, -⟩ := hI fr.pc _ hj
    have hIn : InstAt slMod fr bk.insts[fr.pc] := ⟨fn, bk, hf, hb, hj⟩
    generalize bk.insts[fr.pc] = ins at hIn hok hin
    have hkp : (∀ op fl w a b ln, ins ≠ .bin op fl w a b ln) →
        (∀ pr ss t a b, ins ≠ .icmp pr ss t a b) → (∀ c, ins ≠ .call c) →
        StepCtl pick slMod i (.mach (.exec (.fn fr) [.fn fw])) th.st
          fun _ s₁ => CK.KP s₁ = CK.KP th.st :=
      fun h1 h2 h3 => CK.ctl_kp_inst sl_spawns hIn hin h1 h2 h3
    cases ins with
    | atomicrmw op t p v al vol a sp =>
      simp only [insOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hok
      obtain ⟨hx, h4, hp1, hvol, hpa, hpb⟩ := hok
      obtain rfl := isXchg_eq hx
      obtain ⟨as, rfl⟩ := isLk_eq hp1
      subst hvol
      rw [hpa]
      exact pt_rmw sm race obs hat hIn h4 (.inl ⟨1, as, rfl, hq⟩) hq
        (hRmw i th fr _ _ _ _ _ _ _ q hat hIn (by rw [h4]; decide) (.inl ⟨1, as, rfl, hq⟩))
        (by rw [← hpb]; exact ph_inst th.next hfw hIn (fun _ h => by cases h) hn)
        (hkp (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ h => by cases h))
    | load t p al vol md ao sp =>
      simp only [insOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hok
      obtain ⟨h4, hp1, hvol, hpa, hpb⟩ := hok
      obtain ⟨as, rfl⟩ := isLk_eq hp1
      subst hvol
      rw [hpa]
      exact pt_load sm race obs hat hIn h4 (.inl ⟨1, as, rfl, hq⟩)
        (by rw [← hpb]; exact ph_inst th.next hfw hIn (fun _ h => by cases h) hn)
        (hkp (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ h => by cases h))
    | store t v p al vol ao sp =>
      simp only [insOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hok
      obtain ⟨h4, hp1, hvol, hpa, hpb⟩ := hok
      obtain ⟨as, rfl⟩ := isLk_eq hp1
      subst hvol
      rw [hpa]
      exact pt_store sm race obs hat hIn h4 (.inl ⟨1, as, rfl, hq⟩) hq
        (by rw [← hpb]; exact ph_inst th.next hfw hIn (fun _ h => by cases h) hn)
        (hkp (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
          (fun _ h => by cases h))
    | icmp pr ss t a b =>
      simp only [insOk] at hok
      exact pt_quiet sm race obs hat (sig_icmp sm race obs sl_spawns hat hIn) hok
        (ph_inst th.next hfw hIn (fun _ h => by cases h) hn) (ctl_keep_icmp sl_spawns hIn)
    | _ => simp [insOk] at hok
  · have hle : bk.insts.length ≤ fr.pc := Nat.le_of_not_lt hlt
    have hpc' : fr.pc = bk.insts.length := Nat.le_antisymm hpc hle
    have hTm : TermAt slMod fr bk.term := ⟨fn, bk, hf, hb, List.getElem?_eq_none hle, rfl⟩
    rw [← hpc'] at hT
    generalize bk.term = tm at hTm hT
    cases tm with
    | br j =>
      simp only [termOk] at hT
      exact pt_quiet sm race obs hat (sig_br sm race obs sl_spawns hat hTm) hT
        (ph_term th.next hfw hTm (fun _ _ _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) hn)
        (ctl_keep_br sl_spawns hTm (.inl ⟨_, rfl⟩))
    | condBr cnd j₁ j₂ =>
      simp only [termOk] at hT
      exact pt_quiet sm race obs hat (sig_condBr sm race obs sl_spawns hat hTm) hT
        (ph_term th.next hfw hTm (fun _ _ _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) hn)
        (ctl_keep_br sl_spawns hTm (.inr ⟨_, _, _, rfl⟩))
    | ret o =>
      simp only [termOk] at hT
      exact pt_ret sm race obs hat hTm hw hT (ph_ret th.next hfw hTm)
    | _ => simp [termOk] at hT

end Main

/-- **A running child at one of `@lockit`'s or `@unlockit`'s phases** (`lA`, `lL`, `u0`,
`u1`): `sl_lock_moves`, with `XchgUpd` (`sl_xchgUpd`) as a hypothesis. -/
theorem sl_lock_moves (pick : Pick) {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    {p : SlPh} (hJ : SlJ pick i th.own) (hi : i ≠ Tid.root) (hp : slPhase th = some p)
    (hl : p = .lA ∨ p = .lL ∨ p = .u0 ∨ p = .u1) (hat : th.status = .run c)
    (hRmw : XchgUpd sm race obs pick) :
    SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
  obtain ⟨fr, fw, rfl, hfw, hlk⟩ := ph_inv hat hp hl
  have hJ' := slJ_mix hJ hi
  have hst : th.own.status = .run (.mach (.exec (.fn fr) [.fn fw])) := hat
  have hwfs : CtlWfS slMod (.mach (.exec (.fn fr) [.fn fw]) : TCtlG (GMem pick)) := by
    have h := hJ'.1; unfold ThrWfS at h; rw [hst] at h; exact h.1
  obtain ⟨fn, bk, hf, hb, hpc⟩ := hwfs.1
  have hpost := hJ'.2.2.2.2.1 (fun su h => by rw [hst] at h; cases h)
  obtain ⟨q, hq⟩ : ∃ q, th.st.addrs.globals[1]? = some q :=
    Option.isSome_iff_exists.mp (hpost.2.1 1 (by decide +kernel))
  have hw : th.st.mem.mem.wins.headD 0 = 0 := by
    cases h : th.st.mem.mem.wins with
    | nil => rfl
    | cons w ws =>
      exact hJ'.2.1.2 w (show w ∈ th.st.mem.mem.wins by rw [h]; exact List.mem_cons_self)
  by_cases h1 : fr.fn = 1
  · simp only [lkPh, h1, ↓reduceIte, Option.some.injEq] at hlk
    subst hlk
    have htab : ptTab slLockPh lockNext fn = true := by
      have h := lock_tab; rw [show slMod.funcs[1]? = some fn by rw [← h1]; exact hf] at h; exact h
    exact pt_main sm race obs (ph := slLockPh) (nxt := lockNext) hRmw hat hfw hf hb hpc htab
      (fun fr' h' => by simp only [lkPh, h', h1, ↓reduceIte]) hq hw
  · by_cases h2 : fr.fn = 2
    · simp only [lkPh, h1, ↓reduceIte] at hlk
      simp only [h2, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk
      have htab : ptTab (fun _ j => slUnlockPh j) (fun _ => .u1) fn = true := by
        have h := unlock_tab; rw [show slMod.funcs[2]? = some fn by rw [← h2]; exact hf] at h
        exact h
      exact pt_main sm race obs (ph := fun _ j => slUnlockPh j) (nxt := fun _ => .u1) hRmw hat
        hfw hf hb hpc htab (fun fr' h' => by simp only [lkPh, h', h2, ↓reduceIte]; rfl) hq hw
    · simp only [lkPh, h1, h2, ↓reduceIte] at hlk
      cases hlk


/-- **A non-faulting `xchg` updates** (`sig_rmw`'s read alternative arises only on a fault):
`xchgUpd_of` (`Bind/ThreadWalk/Xchg.lean`) at `slMod`. -/
theorem sl_xchgUpd (pick : Pick) : XchgUpd sm race obs pick :=
  LLVM2Lean.IR.ThreadWalk.xchgUpd_of sm race obs sl_spawns sl_wf pick


/-- **A running child keeps the address table** (`mix_ctl`'s `MixCtl`; a child is at no set-up,
`SlNoErrno`). -/
theorem sl_addrs (pick : Pick) {i : Tid} {th : ThrG pick} {c : TCtlG (GMem pick)}
    (hJ : SlJ pick i th.own) (hi : i ≠ Tid.root) (hat : th.status = .run c) :
    SlAddrs pick i c th := by
  have hJ' := slJ_mix hJ hi
  have hni : ∀ s, th.status ≠ .run (.init s) := fun s h => hi (hJ.2.2.2.2 s h).1
  exact StepCtl.mono (mix_ctl sl_frag sl_spawns sl_roots sl_entry hJ' hat) fun _ _ h => h.1 hni

/-- **A child not running** is done (`slPhase` names no blocked status): it makes no move. -/
theorem sl_still (pick : Pick) {i : Tid} {th : ThrG pick} {p : SlPh}
    (hp : slPhase th = some p) (hnr : ∀ c, th.status ≠ .run c) :
    SlStill sm race obs pick i th p := by
  have hdone : ∃ r, th.status = .done r := by
    cases hst : th.status with
    | run c => exact absurd hst (hnr c)
    | done r => exact ⟨r, rfl⟩
    | blocked w =>
      rw [slPhase, hst] at hp
      cases w <;> simp [slPhaseOf] at hp
  obtain ⟨r, hst⟩ := hdone
  refine ⟨fun po k k' l hk hm => ?_, fun po k k' l f hk hm => ?_⟩
  · exfalso
    unfold MoveOk FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hst] at hm
  · exfalso
    unfold MoveFault FVM.Concurrency.move at hm
    rw [hk] at hm
    simp [hst] at hm

/-- **The views' and the control facts' link for Spinlock**: `SlJ`, true at the start, under which
the moves are as `SlArmMoves` says. -/
theorem slArmMoves (pick : Pick) :
    ∃ J : Tid → ThrG pick → Prop, SlArmMoves sm race obs pick J ∧
      ∀ t th, (K0 pick slMod 3 []).get t = some th → J t th.own := by
  refine ⟨SlJ pick, fun i th hJ => ⟨slJ_keep sm race obs pick hJ, fun hi p hp => ⟨fun c hat => ?_,
    fun hnr => sl_still sm race obs pick hp hnr⟩⟩, slJ_init pick⟩
  have hCK := slCallKeep_of pick
  have hRmw := sl_xchgUpd sm race obs pick
  obtain ⟨hPC, hRC⟩ := callsOk_status (th := th) hJ.2.2.1
  have hVW : SlViews sm race obs pick i th p ∧ SlWinFields pick i c th p := by
    cases p
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inl rfl) hat hCK hPC hRC
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inr (.inl rfl)) hat hCK hPC hRC
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inr (.inr (.inl rfl))) hat hCK hPC
        hRC
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inr (.inr (.inr (.inl rfl)))) hat hCK
        hPC hRC
    · exact sl_lock_moves sm race obs pick hJ hi hp (.inl rfl) hat hRmw
    · exact sl_lock_moves sm race obs pick hJ hi hp (.inr (.inl rfl)) hat hRmw
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inr (.inr (.inr (.inr (.inl rfl))))) hat
        hCK hPC hRC
    · exact sl_lock_moves sm race obs pick hJ hi hp (.inr (.inr (.inl rfl))) hat hRmw
    · exact sl_lock_moves sm race obs pick hJ hi hp (.inr (.inr (.inr rfl))) hat hRmw
    · exact sl_worker_moves sm race obs pick hJ hi hp (.inr (.inr (.inr (.inr (.inr rfl))))) hat
        hCK hPC hRC
  exact ⟨hVW.1, sl_addrs pick hJ hi hat, hVW.2⟩

/-- **Spinlock: the workers make no armed read** (`armAuto` through `RunJ.accepts`), the invariant
and its start packed for `noLocLink_of_armedChildren`. -/
theorem sl_arm (pick : Pick) :
    ∃ ArmInv : Tid → ThrG pick → ArmQ → Prop,
      (∀ po, ((armAuto (O := O)).comap (llvmBinding sm race obs).plab).Follows
        (JU pick slMod po) (Pg pick slMod) po
        ArmInv (fun _ _ _ => True)) ∧
      ∀ t th, (K0 pick slMod 3 []).get t = some th →
        ∃ q₀, (armAuto (O := O)).init t q₀ ∧ ArmInv t th.own q₀ :=
  let ⟨J, hm, hJ⟩ := slArmMoves sm race obs pick
  ⟨SlArmInv pick J, sl_arm_follows_of sm race obs pick J hm, sl_arm_init_of pick J hJ⟩

end CaseStudies.ThreadWalk.Spinlock
