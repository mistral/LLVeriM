import FVM.Libraries.Concurrency.PoolLogic.Logic

/-!
# Agreed groups: the ghost state

The ghost state of the agreed rule (`PoolLogic.AgreedRule`; docs: pool logic, "Agreed groups"): cells
that several threads write, with no order between their writes, all with one value fixed when the
cells were handed over. Provisional: no language uses this module yet, so a release may change it
without an alias.

A thread holding cells `W` in full opens a group on them (`AgG.opn`): it hands the cells in at the
values `u₀` they hold, names the value `V` every member writes, and receives the group's `n`
tokens. The ghost state holds the cells (`AgG.held`) at the values they hold now (`AgGrp.u`), so the
holder follows the memory and stays part of its view. A thread holding a token is a member: its
step borrows the cells, as the shared resource is lent, and gives them back with each cell at its
old value or at `V`, the cells it wrote at `V` (`AgG.set`). The ghost state keeps, for each thread,
the cells it wrote (`AgGrp.ws`), and the agreement says that a cell some member wrote holds `V`
(`AgG.Ok.agreed`). A member passes some of its tokens to a thread it spawns (`AgG.give`); a thread
holding every token closes the group and takes the cells back, at the values they hold
(`AgG.cls`), knowing those it wrote hold `V`.

A token is not a fraction of the cells: the cells stay in full in the ghost state while the group is
open, so the memory layer's resources and views are unchanged. A thread's view of the groups
(`AgV`) is how many it opened, which names the next group it opens (`AgG.opn` at `(i, cnt)`), and,
for each group it holds a token of, the cells, the value, the number of tokens, how many it holds
and the cells it wrote (`AgTok`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

/-- **An agreed group's name**: the thread that opened it and how many groups it had opened
before. -/
abbrev AgId := Tid × Nat

/-- **An open agreed group**, as the ghost state keeps it: its cells `W`, the value `V` its members
write to them, the values `u` the cells hold now, the holders of its tokens (`own`, one entry per
token) and the cells each thread wrote (`ws`). -/
structure AgGrp (Loc Cell : Type) where
  /-- the group's cells -/
  W : Loc → Prop
  /-- the value its members write to each cell -/
  V : Loc → Cell
  /-- the value each cell holds now -/
  u : Loc → Cell
  /-- the holder of each token -/
  own : List Tid
  /-- the cells each thread wrote -/
  ws : Tid → Loc → Prop

/-- **What a thread sees of a group it holds a token of**: the cells, the value its members write,
the number of tokens, how many it holds and the cells it wrote. -/
structure AgTok (Loc Cell : Type) where
  /-- the group's cells -/
  W : Loc → Prop
  /-- the value its members write to each cell -/
  V : Loc → Cell
  /-- the number of the group's tokens -/
  n : Nat
  /-- how many the thread holds -/
  c : Nat
  /-- the cells the thread wrote -/
  ws : Loc → Prop

/-- **A thread's view of the agreed groups**: how many groups it opened, and what it sees of each
group it holds a token of (`none` for the others). -/
structure AgV (Loc Cell : Type) where
  /-- how many groups the thread opened -/
  cnt : Nat
  /-- what the thread sees of each group -/
  tok : AgId → Option (AgTok Loc Cell)

/-- **The agreed groups' ghost state**: the open groups by name, a list holding every open group's
name, and how many groups each thread opened. -/
structure AgG (Loc Cell : Type) where
  /-- the open groups -/
  grp : AgId → Option (AgGrp Loc Cell)
  /-- a list holding the name of every open group -/
  ids : List AgId
  /-- how many groups each thread opened -/
  cnt : Tid → Nat

variable {Loc Cell : Type}

namespace AgGrp

/-- **Passing tokens**: the first `c` tokens of `i` become `n`'s. -/
def pass (i n : Tid) : Nat → List Tid → List Tid
  | 0, l => l
  | _ + 1, [] => []
  | c + 1, x :: l => if x = i then n :: pass i n c l else x :: pass i n (c + 1) l

/-- The cells each thread wrote, thread `i`'s now `w`. -/
def wsAt (ws : Tid → Loc → Prop) (i : Tid) (w : Loc → Prop) : Tid → Loc → Prop :=
  fun t => if t = i then w else ws t

/-- What thread `t` sees of the group: something when it holds a token. -/
def tokOf (gr : AgGrp Loc Cell) (t : Tid) : Option (AgTok Loc Cell) :=
  if 0 < gr.own.count t then some ⟨gr.W, gr.V, gr.own.length, gr.own.count t, gr.ws t⟩ else none

/-- The group's cells, in full, at the values they hold now. -/
def cells {Blk Info : Type} (gr : AgGrp Loc Cell) : MProp Blk Loc Cell Info :=
  ownPt gr.W (fun _ => Perm.full) gr.u

/-- Passing no token changes nothing. -/
@[simp] theorem pass_zero (i n : Tid) (l : List Tid) : pass i n 0 l = l := by cases l <;> rfl

/-- No token to pass. -/
@[simp] theorem pass_nil (i n : Tid) (c : Nat) : pass i n c [] = [] := by cases c <;> rfl

/-- Passing tokens, one holder at a time. -/
theorem pass_cons (i n : Tid) (c : Nat) (x : Tid) (l : List Tid) :
    pass i n (c + 1) (x :: l) = if x = i then n :: pass i n c l else x :: pass i n (c + 1) l :=
  rfl

/-- Passing tokens keeps their number. -/
theorem pass_length (i n : Tid) (c : Nat) (l : List Tid) : (pass i n c l).length = l.length := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    cases c with
    | zero => simp
    | succ c => rw [pass_cons]; split <;> simp [ih]

/-- A third thread's tokens stay. -/
theorem pass_count_other {i n t : Tid} (hi : t ≠ i) (hn : t ≠ n) (c : Nat) (l : List Tid) :
    (pass i n c l).count t = l.count t := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    cases c with
    | zero => simp
    | succ c =>
      by_cases hx : x = i
      · simp [pass_cons, hx, ih, Ne.symm hi, Ne.symm hn]
      · simp [pass_cons, hx, List.count_cons, ih]

/-- The giver loses the tokens it passes. -/
theorem pass_count_self {i n : Tid} (hin : i ≠ n) (c : Nat) (l : List Tid) :
    (pass i n c l).count i = l.count i - c := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    cases c with
    | zero => simp
    | succ c =>
      by_cases hx : x = i
      · have e := ih c
        simp only [pass_cons, hx, ite_true, List.count_cons, beq_self_eq_true, e]
        simp [Ne.symm hin]
      · have e := ih (c + 1)
        simp only [pass_cons, hx, ite_false, List.count_cons, e]
        simp [hx]

/-- The receiver gets the tokens passed, when the giver had them. -/
theorem pass_count_to {i n : Tid} (hin : i ≠ n) (c : Nat) (l : List Tid) (h : c ≤ l.count i) :
    (pass i n c l).count n = l.count n + c := by
  induction l generalizing c with
  | nil => simp at h; simp [h]
  | cons x l ih =>
    cases c with
    | zero => simp
    | succ c =>
      by_cases hx : x = i
      · have h' : c ≤ l.count i := by simp [hx] at h; omega
        have e := ih c h'
        simp only [pass_cons, hx, ite_true, List.count_cons, e]
        simp [hin]
        omega
      · have h' : c + 1 ≤ l.count i := by simp [hx] at h; omega
        have e := ih (c + 1) h'
        simp only [pass_cons, hx, ite_false, List.count_cons, e]
        omega

end AgGrp

namespace AgV

/-- The view of a thread that opened nothing and holds no token. -/
def empty : AgV Loc Cell := ⟨0, fun _ => none⟩

/-- The view after thread `i` opened a group on cells `W`, of value `V`, with `n` tokens. -/
def opn (a : AgV Loc Cell) (i : Tid) (W : Loc → Prop) (V : Loc → Cell) (n : Nat) : AgV Loc Cell :=
  ⟨a.cnt + 1, fun δ => if δ = (i, a.cnt) then some ⟨W, V, n, n, fun _ => False⟩ else a.tok δ⟩

/-- The view after the thread wrote, the cells it wrote of group `γ` now `ws`. -/
def setWs (a : AgV Loc Cell) (γ : AgId) (ws : Loc → Prop) : AgV Loc Cell :=
  ⟨a.cnt, fun δ => if δ = γ then (a.tok γ).map fun tk => { tk with ws := ws } else a.tok δ⟩

/-- The view after the thread closed group `γ`. -/
def cls (a : AgV Loc Cell) (γ : AgId) : AgV Loc Cell :=
  ⟨a.cnt, fun δ => if δ = γ then none else a.tok δ⟩

/-- How many tokens of group `γ` a gift passes. -/
def giftC (q : AgId → Option (AgTok Loc Cell)) (γ : AgId) : Nat :=
  match q γ with
  | some tk => tk.c
  | none => 0

/-- **A gift a spawn may pass**: for each group, some of the thread's tokens of it, at least one,
with the group's cells, value and number of tokens, and no cell written. -/
def GiftOk (a : AgV Loc Cell) (q : AgId → Option (AgTok Loc Cell)) : Prop :=
  ∀ γ g, q γ = some g → ∃ tk, a.tok γ = some tk ∧ g.W = tk.W ∧ g.V = tk.V ∧ g.n = tk.n ∧
    0 < g.c ∧ g.c ≤ tk.c ∧ g.ws = fun _ => False

/-- The parent's view after a spawn passing the gift `q`. -/
def give (a : AgV Loc Cell) (q : AgId → Option (AgTok Loc Cell)) : AgV Loc Cell :=
  ⟨a.cnt, fun δ => match a.tok δ with
    | some tk => if giftC q δ < tk.c then some { tk with c := tk.c - giftC q δ } else none
    | none => none⟩

/-- The child's view after a spawn passing the gift `q`. -/
def ofGift (q : AgId → Option (AgTok Loc Cell)) : AgV Loc Cell := ⟨0, q⟩

end AgV

namespace AgG

/-- The ghost state with no group, no thread having opened one. -/
def empty : AgG Loc Cell := ⟨fun _ => none, [], fun _ => 0⟩

/-- **Thread `t`'s view**: how many groups it opened, what it sees of each group. -/
def view (G : AgG Loc Cell) (t : Tid) : AgV Loc Cell :=
  ⟨G.cnt t, fun γ => (G.grp γ).bind (·.tokOf t)⟩

/-- What the ghost state holds of group `γ`: its cells while it is open, nothing otherwise. -/
def part {Blk Info : Type} (G : AgG Loc Cell) (γ : AgId) : MProp Blk Loc Cell Info :=
  match G.grp γ with
  | some gr => gr.cells
  | none => emp

/-- **What the ghost state holds**: the cells of every open group, in full, at the values they
hold now. -/
def held {Blk Info : Type} (G : AgG Loc Cell) : MProp Blk Loc Cell Info :=
  sepAll G.ids G.part

/-- What the ghost state holds but group `γ`'s cells. -/
def rest {Blk Info : Type} (G : AgG Loc Cell) (γ : AgId) : MProp Blk Loc Cell Info :=
  sepAll G.ids (upd G.part γ emp)

/-- **Thread `i` opens a group** on cells `W` at values `u₀`, of value `V`, with `n` tokens, all
`i`'s; its name is `(i, cnt)`, `cnt` the number of groups `i` opened before. -/
def opn (G : AgG Loc Cell) (i : Tid) (W : Loc → Prop) (V u₀ : Loc → Cell) (n : Nat) :
    AgG Loc Cell where
  grp γ := if γ = (i, G.cnt i) then some ⟨W, V, u₀, List.replicate n i, fun _ _ => False⟩
    else G.grp γ
  ids := (i, G.cnt i) :: G.ids
  cnt t := if t = i then G.cnt i + 1 else G.cnt t

/-- Group `γ` now `gr` (a member's write). -/
def set (G : AgG Loc Cell) (γ : AgId) (gr : AgGrp Loc Cell) : AgG Loc Cell :=
  { G with grp := fun δ => if δ = γ then some gr else G.grp δ }

/-- **Group `γ` closed**: the ghost state no longer holds it. -/
def cls (G : AgG Loc Cell) (γ : AgId) : AgG Loc Cell :=
  { G with grp := fun δ => if δ = γ then none else G.grp δ }

/-- **Thread `i` passes thread `n` some of its tokens**, as many of each group as the gift `q`
says. -/
def give (G : AgG Loc Cell) (i n : Tid) (q : AgId → Option (AgTok Loc Cell)) : AgG Loc Cell :=
  { G with grp := fun γ => (G.grp γ).map fun gr =>
      { gr with own := AgGrp.pass i n (AgV.giftC q γ) gr.own } }

/-- **The agreed groups agree with a configuration**: the list of names has no repetition and holds
every open group, whose name its opener's count has passed; **a cell some thread wrote is one of
the group's and holds its value**; a thread that does not exist opened nothing, holds no token and
wrote no cell. -/
structure Ok {σ μ E C R : Type} (G : AgG Loc Cell) (k : Cfg σ μ E C R) : Prop where
  /-- the list of names has no repetition -/
  nodup : G.ids.Nodup
  /-- every open group is listed -/
  listed : ∀ γ gr, G.grp γ = some gr → γ ∈ G.ids
  /-- a listed name is below its opener's count -/
  below : ∀ γ ∈ G.ids, γ.2 < G.cnt γ.1
  /-- **a cell some thread wrote is the group's, at its value** -/
  agreed : ∀ γ gr t l, G.grp γ = some gr → gr.ws t l → gr.W l ∧ gr.u l = gr.V l
  /-- a thread that does not exist opened nothing, holds no token and wrote no cell -/
  absent : ∀ t, k.get t = none → G.cnt t = 0 ∧
    ∀ γ gr, G.grp γ = some gr → gr.own.count t = 0 ∧ ∀ l, ¬ gr.ws t l

/-! ## The moves' effect on the views, on what the ghost state holds, and on its agreement -/

section Lemmas

variable {σ μ E C R Blk Info : Type} {G : AgG Loc Cell} {k k' : Cfg σ μ E C R}

/-- A thread's view of the ghost state with no group. -/
theorem view_empty (t : Tid) : (AgG.empty : AgG Loc Cell).view t = AgV.empty := rfl

/-- The ghost state with no group holds nothing. -/
theorem held_empty : ((AgG.empty : AgG Loc Cell).held : MProp Blk Loc Cell Info) = emp := rfl

/-- The ghost state with no group agrees with every configuration. -/
theorem empty_ok (k : Cfg σ μ E C R) : (AgG.empty : AgG Loc Cell).Ok k :=
  ⟨List.nodup_nil, fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun _ _ _ _ h => (by cases h), fun _ _ => ⟨rfl, fun _ _ h => (by cases h)⟩⟩

/-- The agreement holds of a configuration that keeps every thread. -/
theorem Ok.mono (h : G.Ok k) (hk : ∀ t, k.has t = true → k'.has t = true) : G.Ok k' :=
  ⟨h.nodup, h.listed, h.below, h.agreed, fun t ht => h.absent t (by
    cases hg : k.get t with
    | none => rfl
    | some th =>
      have := hk t (Cfg.has_of_get hg)
      simp [Cfg.has, ht] at this)⟩

/-- The agreement holds of a configuration with the same threads. -/
theorem Ok.of_ids (h : G.Ok k) (he : k'.thr.map Thr.id = k.thr.map Thr.id) : G.Ok k' :=
  h.mono fun t ht => by
    obtain ⟨th, hth⟩ := Cfg.has_iff.mp ht
    have hm := Cfg.mem_ids_of_get hth
    rw [← he] at hm
    obtain ⟨th', hth', rfl⟩ := List.mem_map.mp hm
    exact Cfg.get_isSome_of_mem hth'

/-- **The next name is unused**: the name a thread's next opening takes, the thread and its count,
is not listed, and no group has it. -/
theorem Ok.fresh (h : G.Ok k) (i : Tid) : (i, G.cnt i) ∉ G.ids ∧ G.grp (i, G.cnt i) = none := by
  have hn : (i, G.cnt i) ∉ G.ids := fun hm => Nat.lt_irrefl _ (h.below _ hm)
  refine ⟨hn, ?_⟩
  cases hg : G.grp (i, G.cnt i) with
  | none => rfl
  | some gr => exact absurd (h.listed _ _ hg) hn

/-- **An open group's cells**, out of what the ghost state holds. -/
theorem held_pick (h : G.Ok k) {γ : AgId} {gr : AgGrp Loc Cell} (hγ : G.grp γ = some gr) :
    (G.held : MProp Blk Loc Cell Info) = (gr.cells ∗ G.rest γ) := by
  unfold held rest
  rw [sepAll_pick _ (h.listed _ _ hγ) h.nodup]
  simp only [part, hγ]

/-- After a write to group `γ`, the ghost state holds the group's new cells beside the rest. -/
theorem held_set (h : G.Ok k) {γ : AgId} {gr gr' : AgGrp Loc Cell} (hγ : G.grp γ = some gr) :
    ((G.set γ gr').held : MProp Blk Loc Cell Info) = (gr'.cells ∗ G.rest γ) := by
  unfold held rest
  rw [show (G.set γ gr').ids = G.ids from rfl, sepAll_pick _ (h.listed _ _ hγ) h.nodup]
  congr 1
  · simp [part, set]
  · refine sepAll_congr fun δ _ => ?_
    by_cases hδ : δ = γ
    · subst hδ; simp
    · simp [upd, hδ, part, set]

/-- After group `γ` closed, the ghost state holds the rest. -/
theorem held_cls {γ : AgId} : ((G.cls γ).held : MProp Blk Loc Cell Info) = G.rest γ := by
  unfold held rest
  refine sepAll_congr fun δ _ => ?_
  by_cases hδ : δ = γ
  · subst hδ; simp [part, cls]
  · simp [upd, hδ, part, cls]

/-- After thread `i` opened a group, the ghost state holds its cells beside what it held. -/
theorem held_opn (h : G.Ok k) (i : Tid) (W : Loc → Prop) (V u₀ : Loc → Cell) (n : Nat) :
    ((G.opn i W V u₀ n).held : MProp Blk Loc Cell Info) =
      (ownPt W (fun _ => Perm.full) u₀ ∗ G.held) := by
  unfold held
  simp only [opn, sepAll]
  congr 1
  · simp [part, AgGrp.cells]
  · refine sepAll_congr fun δ hδ => ?_
    have : δ ≠ (i, G.cnt i) := fun e => (h.fresh i).1 (e ▸ hδ)
    simp [part, this]

/-- A spawn's gift changes no group's cells. -/
theorem held_give (i n : Tid) (q : AgId → Option (AgTok Loc Cell)) :
    ((G.give i n q).held : MProp Blk Loc Cell Info) = G.held := by
  unfold held
  refine sepAll_congr fun δ _ => ?_
  simp only [part, give]
  cases G.grp δ <;> rfl

/-- The opener's view after it opened a group with at least one token. -/
theorem view_opn_self (i : Tid) (W : Loc → Prop) (V u₀ : Loc → Cell) {n : Nat}
    (hn : 0 < n) : (G.opn i W V u₀ n).view i = (G.view i).opn i W V n := by
  simp only [view, opn, AgV.opn, ite_true]
  congr 1
  funext δ
  by_cases hδ : δ = (i, G.cnt i)
  · simp [hδ, AgGrp.tokOf, Nat.pos_iff_ne_zero.mp hn]
  · simp [hδ]

/-- Another thread's view after an opening stays. -/
theorem view_opn_other (h : G.Ok k) {i t : Tid} (hti : t ≠ i) (W : Loc → Prop) (V u₀ : Loc → Cell)
    (n : Nat) : (G.opn i W V u₀ n).view t = G.view t := by
  simp only [view, opn, hti, ite_false]
  congr 1
  funext δ
  by_cases hδ : δ = (i, G.cnt i)
  · subst hδ
    simp [AgGrp.tokOf, hti, (h.fresh i).2]
  · simp [hδ]

/-- Thread `t`'s view of a group whose tokens thread `i` all holds is nothing, for `t ≠ i`. -/
theorem tokOf_all {gr : AgGrp Loc Cell} {i t : Tid} (hall : gr.own.count i = gr.own.length)
    (hti : t ≠ i) : gr.tokOf t = none := by
  have hc : gr.own.count t = 0 := by
    rw [List.count_eq_zero]
    intro ht
    exact hti ((List.count_eq_length.mp hall t ht).symm)
  simp [AgGrp.tokOf, hc]

/-- The writer's view after its write: the cells it wrote. -/
theorem view_set_self {γ : AgId} {gr : AgGrp Loc Cell} (hγ : G.grp γ = some gr) (i : Tid)
    (u' : Loc → Cell) (ws : Loc → Prop) :
    (G.set γ { gr with u := u', ws := AgGrp.wsAt gr.ws i ws }).view i =
      (G.view i).setWs γ ws := by
  simp only [view, set, AgV.setWs]
  congr 1
  funext δ
  by_cases hδ : δ = γ
  · subst hδ
    simp only [ite_true, hγ, Option.bind_some, AgGrp.tokOf]
    split <;> simp [AgGrp.wsAt]
  · simp [hδ]

/-- Another thread's view after a write stays. -/
theorem view_set_other {γ : AgId} {gr : AgGrp Loc Cell} (hγ : G.grp γ = some gr) {i t : Tid}
    (hti : t ≠ i) (u' : Loc → Cell) (ws : Loc → Prop) :
    (G.set γ { gr with u := u', ws := AgGrp.wsAt gr.ws i ws }).view t = G.view t := by
  simp only [view, set]
  congr 1
  funext δ
  by_cases hδ : δ = γ
  · subst hδ
    simp [hγ, AgGrp.tokOf, AgGrp.wsAt, hti]
  · simp [hδ]

/-- The closer's view after it closed group `γ`. -/
theorem view_cls_self (γ : AgId) (i : Tid) : (G.cls γ).view i = (G.view i).cls γ := by
  simp only [view, cls, AgV.cls]
  congr 1
  funext δ
  by_cases hδ : δ = γ <;> simp [hδ]

/-- Another thread's view after a closing by the holder of every token stays. -/
theorem view_cls_other {γ : AgId} {gr : AgGrp Loc Cell} (hγ : G.grp γ = some gr) {i t : Tid}
    (hall : gr.own.count i = gr.own.length) (hti : t ≠ i) : (G.cls γ).view t = G.view t := by
  simp only [view, cls]
  congr 1
  funext δ
  by_cases hδ : δ = γ
  · subst hδ; simp [hγ, tokOf_all hall hti]
  · simp [hδ]

/-- The tokens of group `γ` a gift passes are at most the giver's. -/
theorem giftC_le {a : AgV Loc Cell} {q : AgId → Option (AgTok Loc Cell)} (hq : a.GiftOk q)
    (γ : AgId) : AgV.giftC q γ ≤ match a.tok γ with | some tk => tk.c | none => 0 := by
  unfold AgV.giftC
  cases hg : q γ with
  | none => exact Nat.zero_le _
  | some g =>
    obtain ⟨tk, htk, -, -, -, -, hle, -⟩ := hq γ g hg
    simp [htk, hle]

/-- The giver's view after a spawn's gift. -/
theorem view_give_self {i n : Tid} (hin : i ≠ n) {q : AgId → Option (AgTok Loc Cell)}
    (hq : (G.view i).GiftOk q) : (G.give i n q).view i = (G.view i).give q := by
  simp only [view, give, AgV.give]
  congr 1
  funext δ
  have hle := giftC_le hq δ
  cases hg : G.grp δ with
  | none => rfl
  | some gr =>
    simp only [view, hg, Option.bind_some, Option.map_some] at hle ⊢
    simp only [AgGrp.tokOf, AgGrp.pass_count_self hin, AgGrp.pass_length] at hle ⊢
    by_cases hc : 0 < gr.own.count i
    · simp only [hc, ite_true] at hle ⊢
      by_cases hlt : AgV.giftC q δ < gr.own.count i
      · simp [hlt, Nat.sub_pos_of_lt hlt]
      · have : ¬ 0 < gr.own.count i - AgV.giftC q δ := by omega
        simp [hlt, this]
    · simp only [hc, ite_false] at hle ⊢
      have : ¬ 0 < gr.own.count i - AgV.giftC q δ := by omega
      simp [this]

/-- The child's view after a spawn's gift: the gift. -/
theorem view_give_child (h : G.Ok k) {i n : Tid} (hin : i ≠ n) (hn : k.get n = none)
    {q : AgId → Option (AgTok Loc Cell)} (hq : (G.view i).GiftOk q) :
    (G.give i n q).view n = AgV.ofGift q := by
  obtain ⟨hcnt, habs⟩ := h.absent n hn
  simp only [view, give, AgV.ofGift, hcnt]
  congr 1
  funext δ
  cases hg : G.grp δ with
  | none =>
    cases hqd : q δ with
    | none => rfl
    | some g =>
      obtain ⟨tk, htk, -⟩ := hq δ g hqd
      simp [view, hg] at htk
  | some gr =>
    obtain ⟨hc0, hws⟩ := habs δ gr hg
    have hle' : AgV.giftC q δ ≤ gr.own.count i := by
      unfold AgV.giftC
      cases hqd : q δ with
      | none => exact Nat.zero_le _
      | some g =>
        obtain ⟨tk, htk, -, -, -, -, hle, -⟩ := hq δ g hqd
        simp only [view, hg, Option.bind_some, AgGrp.tokOf] at htk
        split at htk
        · cases htk; exact hle
        · cases htk
    simp only [Option.map_some, Option.bind_some, AgGrp.tokOf, AgGrp.pass_count_to hin _ _ hle',
      hc0, Nat.zero_add, AgGrp.pass_length]
    cases hqd : q δ with
    | none => simp [AgV.giftC, hqd]
    | some g =>
      obtain ⟨tk, htk, hW, hV, hN, hpos, -, hgws⟩ := hq δ g hqd
      simp only [view, hg, Option.bind_some, AgGrp.tokOf] at htk
      split at htk
      · cases htk
        simp only [AgV.giftC, hqd, hpos, ite_true]
        cases g
        simp_all only
        congr
        funext l
        exact propext ⟨fun h' => hws l h', False.elim⟩
      · cases htk

/-- A third thread's view after a spawn's gift stays. -/
theorem view_give_other {i n t : Tid} (hti : t ≠ i) (htn : t ≠ n)
    (q : AgId → Option (AgTok Loc Cell)) : (G.give i n q).view t = G.view t := by
  simp only [view, give]
  congr 1
  funext δ
  cases G.grp δ with
  | none => rfl
  | some gr => simp only [Option.map_some, Option.bind_some, AgGrp.tokOf, AgGrp.pass_count_other hti htn, AgGrp.pass_length]

/-- **Opening keeps the agreement**, for an existing thread. -/
theorem Ok.opn (h : G.Ok k) {i : Tid} (hi : k.has i = true) (W : Loc → Prop) (V u₀ : Loc → Cell)
    (n : Nat) : (G.opn i W V u₀ n).Ok k := by
  obtain ⟨hn, hg⟩ := h.fresh i
  refine ⟨List.nodup_cons.2 ⟨hn, h.nodup⟩, fun γ gr hγ => ?_, fun γ hγ => ?_,
    fun γ gr t l hγ hw => ?_, fun t ht => ?_⟩
  · simp only [AgG.opn] at hγ ⊢
    split at hγ
    · rename_i e; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (h.listed _ _ hγ)
  · simp only [AgG.opn] at hγ ⊢
    rcases List.mem_cons.1 hγ with e | hm
    · subst e; simp
    · have := h.below γ hm
      split
      · rename_i e; rw [e] at this; omega
      · omega
  · simp only [AgG.opn] at hγ
    split at hγ
    · cases hγ; exact hw.elim
    · exact h.agreed γ gr t l hγ hw
  · have hti : t ≠ i := fun e => by subst e; simp [Cfg.has, ht] at hi
    obtain ⟨hc, ha⟩ := h.absent t ht
    refine ⟨by simp [AgG.opn, hti, hc], fun γ gr hγ => ?_⟩
    simp only [AgG.opn] at hγ
    split at hγ
    · cases hγ; simp [List.count_replicate, Ne.symm hti]
    · exact ha γ gr hγ

/-- **A member's write keeps the agreement**: every cell keeps its value or takes the group's, and
the cells the writer says it wrote hold the group's value. -/
theorem Ok.set (h : G.Ok k) {γ : AgId} {gr : AgGrp Loc Cell} (hγ : G.grp γ = some gr) {i : Tid}
    (hi : k.has i = true) {u' : Loc → Cell} {ws : Loc → Prop}
    (hu : ∀ l, gr.W l → u' l = gr.u l ∨ u' l = gr.V l) (hws : ∀ l, ws l → gr.W l ∧ u' l = gr.V l) :
    (G.set γ { gr with u := u', ws := AgGrp.wsAt gr.ws i ws }).Ok k := by
  refine ⟨h.nodup, fun δ gr' hδ => ?_, h.below, fun δ gr' t l hδ hw => ?_, fun t ht => ?_⟩
  · simp only [AgG.set] at hδ
    split at hδ
    · rename_i e; subst e; exact h.listed _ _ hγ
    · exact h.listed _ _ hδ
  · simp only [AgG.set] at hδ
    split at hδ
    · cases hδ
      by_cases hti : t = i
      · subst hti; simp only [AgGrp.wsAt, ite_true] at hw; exact hws l hw
      · simp only [AgGrp.wsAt, hti] at hw
        obtain ⟨hW, hV⟩ := h.agreed γ gr t l hγ hw
        refine ⟨hW, ?_⟩
        rcases hu l hW with e | e
        · exact e.trans hV
        · exact e
    · exact h.agreed δ gr' t l hδ hw
  · have hti : t ≠ i := fun e => by subst e; simp [Cfg.has, ht] at hi
    obtain ⟨hc, ha⟩ := h.absent t ht
    refine ⟨hc, fun δ gr' hδ => ?_⟩
    simp only [AgG.set] at hδ
    split at hδ
    · cases hδ
      obtain ⟨h0, hw⟩ := ha γ gr hγ
      exact ⟨h0, fun l => by simpa [AgGrp.wsAt, hti] using hw l⟩
    · exact ha δ gr' hδ

/-- **Closing keeps the agreement.** -/
theorem Ok.cls (h : G.Ok k) (γ : AgId) : (G.cls γ).Ok k := by
  refine ⟨h.nodup, fun δ gr hδ => ?_, h.below, fun δ gr t l hδ hw => ?_, fun t ht => ?_⟩
  · simp only [AgG.cls] at hδ; split at hδ
    · cases hδ
    · exact h.listed _ _ hδ
  · simp only [AgG.cls] at hδ; split at hδ
    · cases hδ
    · exact h.agreed δ gr t l hδ hw
  · obtain ⟨hc, ha⟩ := h.absent t ht
    refine ⟨hc, fun δ gr hδ => ?_⟩
    simp only [AgG.cls] at hδ; split at hδ
    · cases hδ
    · exact ha δ gr hδ

/-- **A spawn's gift keeps the agreement**, at the configuration with the child. -/
theorem Ok.give (h : G.Ok k) {i n : Tid} (hi : k.has i = true) (q : AgId → Option (AgTok Loc Cell))
    (hn : k'.has n = true) (hk : ∀ t, k.has t = true → k'.has t = true) :
    (G.give i n q).Ok k' := by
  refine ⟨h.nodup, fun δ gr hδ => ?_, h.below, fun δ gr t l hδ hw => ?_, fun t ht => ?_⟩
  · simp only [AgG.give] at hδ
    cases hg : G.grp δ with
    | none => rw [hg] at hδ; cases hδ
    | some gr₀ => exact h.listed _ _ hg
  · simp only [AgG.give] at hδ
    cases hg : G.grp δ with
    | none => rw [hg] at hδ; cases hδ
    | some gr₀ =>
      rw [hg] at hδ; cases hδ
      exact h.agreed δ gr₀ t l hg hw
  · have htn : t ≠ n := fun e => by subst e; simp [Cfg.has, ht] at hn
    have ht' : k.get t = none := by
      cases hg : k.get t with
      | none => rfl
      | some th => have := hk t (Cfg.has_of_get hg); simp [Cfg.has, ht] at this
    have hti : t ≠ i := fun e => by subst e; simp [Cfg.has, ht'] at hi
    obtain ⟨hc, ha⟩ := h.absent t ht'
    refine ⟨hc, fun δ gr hδ => ?_⟩
    simp only [AgG.give] at hδ
    cases hg : G.grp δ with
    | none => rw [hg] at hδ; cases hδ
    | some gr₀ =>
      rw [hg] at hδ; cases hδ
      obtain ⟨h0, hw⟩ := ha δ gr₀ hg
      exact ⟨by simp [AgGrp.pass_count_other hti htn, h0], hw⟩

end Lemmas

end AgG

end FVM.Concurrency
