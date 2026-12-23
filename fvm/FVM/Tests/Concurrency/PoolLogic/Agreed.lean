import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.AgreedRule

/-!
# Tests of the agreed rule

Two threads write `5` into the cell (0,0) with no order between their writes, then each reads the
cell and finishes with what it read (`Two`). `main` owns the cell at the start; its first step opens
a group on it, of value `5`, with two tokens (`AgAct.opn`), and its second spawns the child, passing
it one token (`AgV.GiftOk`). Each then writes `5`, borrowing the cell (`AgAct.stay`), and reads it,
knowing from the cells it wrote that the cell holds `5`. The specification is an `AgPSpec` at the join
permissions; adequacy gives every finished thread's result, `5`, in every interleaving
(`Two.result`).

A thread that holds every token closes the group and gets the cell back (`One`): `main` opens a group
on the cell with one token, writes `5`, closes the group (`AgAct.cls`) and finishes owning the cell,
which holds `5` (`One.main_result`).

What the rule checks of a member's step: a step that stores `7` and then `5` is accepted, the values
being checked at the step's end (`stay_checks_end`); a step that leaves `7` in the cell gives
nothing back unless the cell held `7` already (`stay_other_value`); a closing by a thread holding
one of two tokens gives nothing back (`cls_one_of_two`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.Agreed

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA store_fr load_fr mem₀_wf own_ownPt
  triple_of_false)

/-! ## The group's data, and the facts about it the steps use -/

/-- The group's cells: the cell (0,0). -/
def W₀ : Nat × Nat → Prop := (· = (0, 0))

/-- The group's value: `5`. -/
def V₀ : Nat × Nat → Nat := fun _ => 5

/-- No cell written. -/
def none' : Nat × Nat → Prop := fun _ => False

/-- The first group `main` (the root) opens. -/
def γ₀ : AgId := (.root, 0)

/-- What a thread sees of the group with `n` tokens: it holds `c`, wrote `ws`. -/
def tk (n c : Nat) (ws : Nat × Nat → Prop) : AgTok (Nat × Nat) Nat := ⟨W₀, V₀, n, c, ws⟩

/-- The group's cells at values `u` are the cell (0,0) at `u (0, 0)`. -/
theorem ownPt_W₀ (u : Nat × Nat → Nat) :
    (ownPt W₀ (fun _ => Perm.full) u : MP) = cellPt (0, 0) Perm.full (u (0, 0)) := by
  rw [cellPt_eq_ownPt]
  funext r
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun l hl => by subst hl; exact h1 _ rfl, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun l hl => by cases hl; exact h1 _ rfl, h2, h3⟩

/-- What a member borrows: the cell, and the fact that the cells it wrote hold `5`. -/
theorem lent_eq {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) (u : Nat × Nat → Nat) :
    (v.lent (some γ₀) (some u) : MP) =
      fun r => cellPt (0, 0) Perm.full (u (0, 0)) r ∧ ∀ l, ws l → u l = 5 := by
  funext r; simp only [AgV.lent, Option.bind_some, hv, tk, ownPt_W₀, V₀]

/-- A member borrows nothing at no values. -/
theorem lent_none {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) : (v.lent (some γ₀) none : MP) = fun _ => False := by
  funext r; simp only [AgV.lent, Option.bind_some, hv]

/-- What a member gives back after a write or a read. -/
theorem back_stay {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) (u u' : Nat × Nat → Nat) (ws' : Nat × Nat → Prop) :
    (AgAct.back v (some γ₀) (some u) (.stay u' ws') : MP) = fun r =>
      cellPt (0, 0) Perm.full (u' (0, 0)) r ∧ (∀ l, W₀ l → u' l = u l ∨ u' l = 5) ∧
        ∀ l, ws' l → W₀ l ∧ u' l = 5 := by
  funext r; simp only [AgAct.back, Option.bind_some, hv, tk, ownPt_W₀, V₀]

/-- The member's view after it says which cells it wrote. -/
theorem setWs_tok {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) (ws' : Nat × Nat → Prop) :
    (v.setWs γ₀ ws').tok γ₀ = some (tk n c ws') := by
  simp [AgV.setWs, hv, tk]

/-- A resource of `emp ∗ (A ∗ (P ∧ emp))` is one of `A`, and `P` holds. -/
theorem emp_split {A : MP} {P : Prop} {r : Res Nat (Nat × Nat) Nat Nat}
    (h : ((emp : MP) ∗ (A ∗ fun r => P ∧ emp r)) r) : A r ∧ P := by
  obtain ⟨a, b, hab, rfl, b₁, b₂, h12, hA, hP, rfl⟩ := h
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12.comm]
  exact ⟨hA, hP⟩

/-- A resource of `A` is one of `emp ∗ (A ∗ emp)`, inside an existential. -/
theorem emp_build {Y : Type} {A B : Y → MP} {r : Res Nat (Nat × Nat) Nat Nat} (y : Y)
    (hA : A y r) (hB : B y Res.emp) : ((emp : MP) ∗ fun r => ∃ y, (A y ∗ B y) r) r :=
  ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, y, r, Res.emp,
    (Res.Join.emp_left_iff.2 rfl).comm, hA, hB⟩

/-- A resource of `A ∗ emp` is one of `A`. -/
theorem sep_emp_r {A : MP} {r : Res Nat (Nat × Nat) Nat Nat} (h : (A ∗ emp) r) : A r := by
  obtain ⟨a, b, hab, ha, rfl⟩ := h
  rw [Res.Join.emp_left_iff.1 hab.comm]; exact ha

/-- A resource of `A` is one of `A ∗ emp`. -/
theorem sep_emp_r' {A : MP} {r : Res Nat (Nat × Nat) Nat Nat} (h : A r) : (A ∗ emp) r :=
  ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, h, rfl⟩

/-! ## Two members -/

namespace Two

/-- `main`: `m0` opens the group, `m1` spawns the child with one token, `m2` writes `5`, `m3`
reads the cell and finishes with it; the child: `c0` writes `5`, `c1` reads the cell and finishes
with it. -/
inductive K where
  | m0
  | m1
  | m2
  | m3
  | c0
  | c1

/-- The steps. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.cont .m1)
  | _, .m1 => pure (.spawn .c0 mem₀ fun _ => .m2)
  | _, .m2 => acc (.store (0, 0) 5) >>= fun _ => pure (.cont .m3)
  | _, .m3 => acc (.load (0, 0)) >>= fun v => pure (.done v)
  | _, .c0 => acc (.store (0, 0) 5) >>= fun _ => pure (.cont .c1)
  | _, .c1 => acc (.load (0, 0)) >>= fun v => pure (.done v)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-- The specification indices: the threads' roles. -/
inductive Role where
  | main
  | child

/-- A view: the join permissions and the view of the groups. -/
abbrev V' := Perms Role × AgV (Nat × Nat) Nat

/-- The threads' assertions. -/
def Iv : Tid → Role → V' → K → SA
  | i, .main, v, .m0 => fun _ _ _ r => i = .root ∧ v.2.cnt = 0 ∧ ∃ x, cellPt (0, 0) Perm.full x r
  | _, .main, v, .m1 => fun _ _ _ r => v.2.tok γ₀ = some (tk 2 2 none') ∧ emp r
  | _, .main, v, .m2 => fun _ _ _ r => v.2.tok γ₀ = some (tk 2 1 none') ∧ emp r
  | _, .main, v, .m3 => fun _ _ _ r => v.2.tok γ₀ = some (tk 2 1 W₀) ∧ emp r
  | _, .child, v, .c0 => fun _ _ _ r => v.2.tok γ₀ = some (tk 2 1 none') ∧ emp r
  | _, .child, v, .c1 => fun _ _ _ r => v.2.tok γ₀ = some (tk 2 1 W₀) ∧ emp r
  | _, _, _, _ => fun _ _ _ _ => False

/-- Both finish with `5`, owning nothing: the cell stays with the group. -/
def Po : Tid → Role → Nat → SA := fun _ _ v _ _ _ r => v = 5 ∧ emp r

/-- No thread waits. -/
def Wt' : Tid → Role → V' → Wait TM K Nat → SA := fun _ _ _ _ _ _ _ _ => False

/-- The steps that write or read the cell use the group. -/
def Us : Tid → Role → V' → K → Option AgId
  | _, .main, _, .m2 => some γ₀
  | _, .main, _, .m3 => some γ₀
  | _, .child, _, .c0 => some γ₀
  | _, .child, _, .c1 => some γ₀
  | _, _, _, _ => none

/-- The postcondition of a step under the agreed rule, for this specification. -/
abbrev PostA (i : Tid) (x : Role) (v : V') (γ? : Option AgId) (u : Option (Nat × Nat → Nat)) :
    Next TM TM K Nat → SA := fun nx o s h => (emp : MP) ∗ fun r => ∃ e : AgAct (Nat × Nat) Nat,
      (AgAct.back v.2 γ? u e ∗ nxK (agGhost (joinGhost Role)) L Iv Po Wt' i x
        (v.1, AgAct.view v.2 i γ? e) nx o s h) r

/-- A member's write of `5`, from its token with no cell written: it gives the cell back at `5`,
having written it. -/
theorem write_triple {x : Role} {v : V'} {c' : K} (i : Tid) (u : Option (Nat × Nat → Nat))
    (hv : v.2.tok γ₀ = some (tk 2 1 none'))
    (hI : ∀ o s h, Iv i x (v.1, v.2.setWs γ₀ W₀) c' o s h Res.emp)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.store (0, 0) 5) >>= fun _ => pure (.cont c'))
      (fun _ _ _ => (emp : MP) ∗ (v.2.lent (some γ₀) u ∗ fun r =>
        v.2.tok γ₀ = some (tk 2 1 none') ∧ emp r))
      (PostA i x v (some γ₀) u) QE D := by
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    rw [lent_none hv] at hr
    exact (emp_split hr).1
  | some u =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 0) Perm.full 5 ∗ emp) r)
      ((store_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := PostA i x v (some γ₀) (some u)) (Next.cont c')).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h r hr
      rw [lent_eq hv] at hr
      exact ⟨u (0, 0), sep_emp_r' (emp_split hr).1.1⟩
    · intro o s h r hr
      refine emp_build (A := fun e => AgAct.back v.2 (some γ₀) (some u) e)
        (B := fun e => nxK (agGhost (joinGhost Role)) L Iv Po Wt' i x
          (v.1, AgAct.view v.2 i (some γ₀) e) (Next.cont c') o s h) (.stay (fun _ => 5) W₀) ?_ ?_
      · rw [back_stay hv]
        exact ⟨sep_emp_r hr, fun _ _ => .inr rfl, fun l hl => ⟨hl, rfl⟩⟩
      · exact hI o s h

/-- A member's read, from its token having written the cell: the cell holds `5`, the step
finishes with it and gives the cell back unchanged. -/
theorem read_triple {x : Role} {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (hv : v.2.tok γ₀ = some (tk 2 1 W₀))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.load (0, 0)) >>= fun v => pure (.done v))
      (fun _ _ _ => (emp : MP) ∗ (v.2.lent (some γ₀) u ∗ fun r =>
        v.2.tok γ₀ = some (tk 2 1 W₀) ∧ emp r))
      (PostA i x v (some γ₀) u) QE D := by
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    rw [lent_none hv] at hr
    exact (emp_split hr).1
  | some u =>
    refine LTriple.bind (Q := fun w _ _ _ r => w = 5 ∧
        (cellPt (0, 0) Perm.full 5 ∗ fun r => u (0, 0) = 5 ∧ emp r) r)
      ((load_fr (0, 0) 5 (fun r => u (0, 0) = 5 ∧ emp r) _ _).conseq ?_ (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h))
      fun w => (LTriple.pure (Q := PostA i x v (some γ₀) (some u)) (Next.done w)).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h r hr
      rw [lent_eq hv] at hr
      obtain ⟨⟨hc, hu⟩, -⟩ := emp_split hr
      have h5 : u (0, 0) = 5 := hu _ rfl
      rw [h5] at hc
      exact ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hc, h5, rfl⟩
    · rintro o s h r ⟨rfl, a, b, hab, ha, h5, rfl⟩
      have hr : cellPt (0, 0) Perm.full 5 r := by rw [Res.Join.emp_left_iff.1 hab.comm]; exact ha
      refine emp_build (A := fun e => AgAct.back v.2 (some γ₀) (some u) e)
        (B := fun e => nxK (agGhost (joinGhost Role)) L Iv Po Wt' i x
          (v.1, AgAct.view v.2 i (some γ₀) e) (Next.done 5) o s h) (.stay u W₀) ?_ ?_
      · rw [back_stay hv]
        exact ⟨by rw [h5]; exact hr, fun _ _ => .inl rfl, fun l hl => ⟨hl, by cases hl; exact h5⟩⟩
      · exact ⟨rfl, rfl⟩

/-- `main` opens the group on the cell it owns, with two tokens. -/
theorem open_triple {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (pure (.cont .m1) : SemM TErr TM Nat (Next TM TM K Nat))
      (fun o s h => (emp : MP) ∗ (v.2.lent none u ∗ Iv i .main v .m0 o s h))
      (PostA i .main v none u) QE D := by
  refine (LTriple.pure (Q := PostA i .main v none u) (Next.cont K.m1)).conseq ?_
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rintro o s h r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, ⟨rfl, hc, x, hx⟩⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  refine emp_build (A := fun e => AgAct.back v.2 none u e)
    (B := fun e => nxK (agGhost (joinGhost Role)) L Iv Po Wt' .root .main
      (v.1, AgAct.view v.2 .root none e) (Next.cont K.m1) o s h)
    (.opn W₀ V₀ (fun _ => x) 2) ?_ ?_
  · refine ⟨Res.emp, b₂, Res.Join.emp_left_iff.2 rfl, rfl, ?_, by decide⟩
    rw [ownPt_W₀]; exact hx
  · refine ⟨?_, rfl⟩
    show (if γ₀ = (.root, v.2.cnt) then _ else _) = _
    simp only [γ₀, hc, ite_true, tk]
    rfl

/-- The child's share: one token, no cell written. -/
def gift : AgId → Option (AgTok (Nat × Nat) Nat) := fun γ => if γ = γ₀ then some (tk 2 1 none') else none

/-- `main` spawns the child, passing it one of its two tokens. -/
theorem spawn_triple {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (pure (.spawn .c0 mem₀ fun _ => .m2) : SemM TErr TM Nat (Next TM TM K Nat))
      (fun o s h => (emp : MP) ∗ (v.2.lent none u ∗ Iv i .main v .m1 o s h))
      (PostA i .main v none u) QE D := by
  refine (LTriple.pure (Q := PostA i .main v none u) (Next.spawn K.c0 mem₀ fun _ => K.m2)).conseq
    ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rintro o s h r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, ⟨hv, rfl⟩⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  refine emp_build (A := fun e => AgAct.back v.2 none u e)
    (B := fun e => nxK (agGhost (joinGhost Role)) L Iv Po Wt' i .main
      (v.1, AgAct.view v.2 i none e) (Next.spawn K.c0 mem₀ fun _ => K.m2) o s h)
    (.stay (fun _ => 0) none') rfl ?_
  intro n o' _ _
  refine ⟨.child, (Perms.empty, gift), ⟨Perms.empty_sub _, fun γ g hg => ?_⟩, Res.emp, Res.emp,
    Res.Join.emp_left_iff.2 rfl, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · simp only [gift] at hg
    split at hg
    · rename_i e; subst e; cases hg
      exact ⟨tk 2 2 none', hv, rfl, rfl, rfl, by decide, by decide, rfl⟩
    · cases hg
  · show (v.2.give gift).tok γ₀ = _
    simp [AgV.give, hv, AgV.giftC, gift, tk]
  · rfl

/-- The specification of the agreed rule. -/
def spec : AgPSpec prog Role where
  S _ := emp
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  uses := Us
  triple i x v c u := by
    cases x <;> cases c
    case main.m0 => exact open_triple i u _ _
    case main.m1 => exact spawn_triple i u _ _
    case main.m2 =>
      by_cases hv : v.2.tok γ₀ = some (tk 2 1 none')
      · exact write_triple (x := .main) (c' := .m3) i u hv (fun _ _ _ => ⟨setWs_tok hv W₀, rfl⟩) _ _
      · exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
    case main.m3 =>
      by_cases hv : v.2.tok γ₀ = some (tk 2 1 W₀)
      · exact read_triple i u hv _ _
      · exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
    case child.c0 =>
      by_cases hv : v.2.tok γ₀ = some (tk 2 1 none')
      · exact write_triple (x := .child) (c' := .c1) i u hv (fun _ _ _ => ⟨setWs_tok hv W₀, rfl⟩) _
          _
      · exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
    case child.c1 =>
      by_cases hv : v.2.tok γ₀ = some (tk 2 1 W₀)
      · exact read_triple i u hv _ _
      · exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
    all_goals exact triple_of_false fun _ _ _ _ hr =>
      sep_elim_right hr fun _ h => sep_elim_right h fun _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := (sep_elim_left h fun _ h => h).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.elim

/-- The start: `main` alone, at `m0`. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- The ghost component: the join permissions with the agreed groups beside them. -/
abbrev KG : PGhost Role TM TM Nat K Nat Nat (Nat × Nat) Nat Nat := agGhost (joinGhost Role)

/-- `main` is the one thread of the start, with no group. -/
def g₀ : KG.St := KG.start .main

/-- The invariant at the start. -/
theorem start_inv (po : POrc) : AgPInv spec po g₀ k₀ :=
  AgPInv.init spec po .main mem₀_wf (own_mono (fun r h => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl,
    rfl, rfl, rfl, 0, by rw [cellPt_eq_ownPt]; exact h⟩)
    (own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (fun _ h => by subst h; rfl)))

/-- **Each thread finishes with `5`**, in every interleaving: both wrote `5` into the cell with no
order between their writes, and each read the cell back, knowing from the cells it wrote that it
holds `5`. -/
theorem result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {j : Tid} {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get j = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 5 := by
  obtain ⟨x, -, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- No barrier fault is reached: the logic's guarantee holds with the groups beside the join
permissions. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i b : Tid} {why : BarFail}
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

/-- No join fault is reached, under the agreed rule. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i t : Tid} {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') : False :=
  spec.no_join_fault (start_inv po) hr he

/-- A thread error reached satisfies its error assertion, `False` here: no thread error is
reached. -/
theorem no_err (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i : Tid} {e : TErr} (he : MoveFault prog po k i l' (.err e) k') :
    False := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := spec.safety (start_inv po) hr he
  exact h

end Two

/-! ## A group closed by the holder of every token -/

namespace One

/-- `main` alone: `m0` opens a group on its cell with one token, `m1` writes `5`, `m2` closes the
group, `m3` reads the cell it owns again and finishes with it. -/
inductive K where
  | m0
  | m1
  | m2
  | m3

/-- The steps. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.cont .m1)
  | _, .m1 => acc (.store (0, 0) 5) >>= fun _ => pure (.cont .m2)
  | _, .m2 => pure (.cont .m3)
  | _, .m3 => acc (.load (0, 0)) >>= fun v => pure (.done v)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-- A view: the join permissions and the view of the groups. -/
abbrev V' := Perms Unit × AgV (Nat × Nat) Nat

/-- The assertions: after the closing, `main` owns the cell again, holding `5`. -/
def Iv : Tid → Unit → V' → K → SA
  | i, _, v, .m0 => fun _ _ _ r => i = .root ∧ v.2.cnt = 0 ∧ ∃ x, cellPt (0, 0) Perm.full x r
  | _, _, v, .m1 => fun _ _ _ r => v.2.tok γ₀ = some (tk 1 1 none') ∧ emp r
  | _, _, v, .m2 => fun _ _ _ r => v.2.tok γ₀ = some (tk 1 1 W₀) ∧ emp r
  | _, _, _, .m3 => fun _ _ _ => cellPt (0, 0) Perm.full 5

/-- `main` finishes with `5`, owning the cell, which holds `5`. -/
def Po : Tid → Unit → Nat → SA := fun _ _ v _ _ _ r => v = 5 ∧ cellPt (0, 0) Perm.full 5 r

/-- No thread waits. -/
def Wt' : Tid → Unit → V' → Wait TM K Nat → SA := fun _ _ _ _ _ _ _ _ => False

/-- The write and the closing use the group. -/
def Us : Tid → Unit → V' → K → Option AgId
  | _, _, _, .m1 => some γ₀
  | _, _, _, .m2 => some γ₀
  | _, _, _, _ => none

/-- The postcondition of a step under the agreed rule, for this specification. -/
abbrev PostA (i : Tid) (v : V') (γ? : Option AgId) (u : Option (Nat × Nat → Nat)) :
    Next TM TM K Nat → SA := fun nx o s h => (emp : MP) ∗ fun r => ∃ e : AgAct (Nat × Nat) Nat,
      (AgAct.back v.2 γ? u e ∗ nxK (agGhost (joinGhost Unit)) L Iv Po Wt' i ()
        (v.1, AgAct.view v.2 i γ? e) nx o s h) r

/-- What a step that uses no group borrows: nothing. -/
theorem lent_no (a : AgV (Nat × Nat) Nat) (u : Option (Nat × Nat → Nat)) :
    (a.lent none u : MP) = emp := rfl

/-- What the closing gives back: nothing, its thread holding every token. -/
theorem back_cls {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) (u : Option (Nat × Nat → Nat)) :
    (AgAct.back v (some γ₀) u .cls : MP) = fun r => r = Res.emp ∧ c = n := by
  funext r; simp only [AgAct.back, Option.bind_some, hv, tk]

theorem triple_m0 {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (step i .m0) (fun o s h => (emp : MP) ∗ (v.2.lent (Us i () v .m0) u ∗ Iv i () v .m0 o s h))
      (PostA i v (Us i () v .m0) u) QE D := by
  refine (LTriple.pure (Q := PostA i v none u) (Next.cont K.m1)).conseq ?_
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rintro o s h r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, ⟨rfl, hc, x, hx⟩⟩
  rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
  refine emp_build (A := fun e => AgAct.back v.2 none u e)
    (B := fun e => nxK (agGhost (joinGhost Unit)) L Iv Po Wt' .root ()
      (v.1, AgAct.view v.2 .root none e) (Next.cont K.m1) o s h)
    (.opn W₀ V₀ (fun _ => x) 1) ?_ ?_
  · refine ⟨Res.emp, b₂, Res.Join.emp_left_iff.2 rfl, rfl, ?_, by decide⟩
    rw [ownPt_W₀]; exact hx
  · refine ⟨?_, rfl⟩
    show (if γ₀ = (.root, v.2.cnt) then _ else _) = _
    simp only [γ₀, hc, ite_true, tk]
    rfl

theorem triple_m1 {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (step i .m1) (fun o s h => (emp : MP) ∗ (v.2.lent (Us i () v .m1) u ∗ Iv i () v .m1 o s h))
      (PostA i v (Us i () v .m1) u) QE D := by
  by_cases hv : v.2.tok γ₀ = some (tk 1 1 none')
  case neg => exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    rw [show Us i () v .m1 = some γ₀ from rfl, lent_none hv] at hr
    exact (emp_split hr).1
  | some u =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 0) Perm.full 5 ∗ emp) r)
      ((store_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := PostA i v (some γ₀) (some u)) (Next.cont K.m2)).conseq ?_
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h r hr
      rw [show Us i () v .m1 = some γ₀ from rfl, lent_eq hv] at hr
      exact ⟨u (0, 0), sep_emp_r' (emp_split hr).1.1⟩
    · intro o s h r hr
      refine emp_build (A := fun e => AgAct.back v.2 (some γ₀) (some u) e)
        (B := fun e => nxK (agGhost (joinGhost Unit)) L Iv Po Wt' i ()
          (v.1, AgAct.view v.2 i (some γ₀) e) (Next.cont K.m2) o s h) (.stay (fun _ => 5) W₀) ?_ ?_
      · rw [back_stay hv]
        exact ⟨sep_emp_r hr, fun _ _ => .inr rfl, fun l hl => ⟨hl, rfl⟩⟩
      · exact ⟨setWs_tok hv W₀, rfl⟩

theorem triple_m2 {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (step i .m2) (fun o s h => (emp : MP) ∗ (v.2.lent (Us i () v .m2) u ∗ Iv i () v .m2 o s h))
      (PostA i v (Us i () v .m2) u) QE D := by
  by_cases hv : v.2.tok γ₀ = some (tk 1 1 W₀)
  case neg => exact triple_of_false fun _ _ _ _ hr => hv (emp_split hr).2
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    rw [show Us i () v .m2 = some γ₀ from rfl, lent_none hv] at hr
    exact (emp_split hr).1
  | some u =>
    refine (LTriple.pure (Q := PostA i v (some γ₀) (some u)) (Next.cont K.m3)).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    intro o s h r hr
    rw [show Us i () v .m2 = some γ₀ from rfl, lent_eq hv] at hr
    obtain ⟨⟨hc, hu⟩, -⟩ := emp_split hr
    rw [hu _ rfl] at hc
    refine ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, .cls, Res.emp, r,
      Res.Join.emp_left_iff.2 rfl, ?_, hc⟩
    rw [back_cls hv]
    exact ⟨rfl, rfl⟩

theorem triple_m3 {v : V'} (i : Tid) (u : Option (Nat × Nat → Nat))
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (step i .m3) (fun o s h => (emp : MP) ∗ (v.2.lent (Us i () v .m3) u ∗ Iv i () v .m3 o s h))
      (PostA i v (Us i () v .m3) u) QE D := by
  refine LTriple.bind (Q := fun w _ _ _ r => w = 5 ∧ (cellPt (0, 0) Perm.full 5 ∗ emp) r)
    ((load_fr (0, 0) 5 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun w => (LTriple.pure (Q := PostA i v none u) (Next.done w)).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s h r ⟨a, b, hab, rfl, b₁, b₂, h12, rfl, hc⟩
    rw [Res.Join.emp_left_iff.1 hab, Res.Join.emp_left_iff.1 h12]
    exact sep_emp_r' hc
  · rintro o s h r ⟨rfl, hc⟩
    exact ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, .stay (fun _ => 0) none', Res.emp, r,
      Res.Join.emp_left_iff.2 rfl, rfl, rfl, sep_emp_r hc⟩

/-- The specification of the agreed rule. -/
def spec : AgPSpec prog Unit where
  S _ := emp
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  uses := Us
  triple i x v c u := by
    cases x; cases c
    · exact triple_m0 i u _ _
    · exact triple_m1 i u _ _
    · exact triple_m2 i u _ _
    · exact triple_m3 i u _ _
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := (sep_elim_left h fun _ h => h).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.elim

/-- The start: `main` alone, at `m0`. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- The ghost component: the join permissions with the agreed groups beside them. -/
abbrev KG : PGhost Unit TM TM Nat K Nat Nat (Nat × Nat) Nat Nat := agGhost (joinGhost Unit)

/-- The invariant at the start. -/
theorem start_inv (po : POrc) : AgPInv spec po (KG.start ()) k₀ :=
  AgPInv.init spec po () mem₀_wf (own_mono (fun r h => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl,
    rfl, rfl, rfl, 0, by rw [cellPt_eq_ownPt]; exact h⟩)
    (own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (fun _ h => by subst h; rfl)))

/-- **`main` gets its cell back holding `5`**, in every interleaving: it wrote `5` as the group's
only member, closed the group holding its one token, and reads the cell it owns again. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 5 ∧ TM.cell k.mem (0, 0) = some 5 := by
  obtain ⟨x, -, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain ⟨b, c, hjn, hv, hb⟩ := hown
  exact ⟨hv, Res.cell_of_join hjn hb.1⟩

end One

/-! ## What the rule checks of a member's step -/

/-- **A member's step that stores `7`, then `5`, is accepted**: `.stay` checks the cells' values at
the step's end only, a deviation from the exact form (every write carries the group's value) that
the agreed rule's module doc names. -/
theorem stay_checks_end {x : Two.Role} {v : Two.V'} {c' : Two.K} (i : Tid)
    (u : Option (Nat × Nat → Nat))
    (hv : v.2.tok γ₀ = some (tk 2 1 none'))
    (hI : ∀ o s h, Two.Iv i x (v.1, v.2.setWs γ₀ W₀) c' o s h Res.emp)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat) (D : DivPost Nat) :
    LTriple L (acc (.store (0, 0) 7) >>= fun _ => acc (.store (0, 0) 5) >>= fun _ =>
        pure (.cont c'))
      (fun _ _ _ => (emp : MP) ∗ (v.2.lent (some γ₀) u ∗ fun r =>
        v.2.tok γ₀ = some (tk 2 1 none') ∧ emp r))
      (Two.PostA i x v (some γ₀) u) QE D := by
  cases u with
  | none =>
    refine triple_of_false fun _ _ _ _ hr => ?_
    rw [lent_none hv] at hr
    exact (emp_split hr).1
  | some u =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 0) Perm.full 7 ∗ emp) r)
      ((store_fr (0, 0) 7 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 0) Perm.full 5 ∗ emp) r)
        ((store_fr (0, 0) 5 emp _ _).conseq (fun _ _ _ r hr => ⟨7, hr⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
        fun _ => (LTriple.pure (Q := Two.PostA i x v (some γ₀) (some u)) (Next.cont c')).conseq ?_
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · intro o s h r hr
      rw [lent_eq hv] at hr
      exact ⟨u (0, 0), sep_emp_r' (emp_split hr).1.1⟩
    · intro o s h r hr
      refine emp_build (A := fun e => AgAct.back v.2 (some γ₀) (some u) e)
        (B := fun e => nxK (agGhost (joinGhost Two.Role)) L Two.Iv Two.Po Two.Wt' i x
          (v.1, AgAct.view v.2 i (some γ₀) e) (Next.cont c') o s h) (.stay (fun _ => 5) W₀) ?_ ?_
      · rw [back_stay hv]
        exact ⟨sep_emp_r hr, fun _ _ => .inr rfl, fun l hl => ⟨hl, rfl⟩⟩
      · exact hI o s h

/-- **A member's step that leaves `7`, not the group's value `5`, gives nothing back** unless the
cell held `7` already. -/
theorem stay_other_value {v : AgV (Nat × Nat) Nat} {n c : Nat} {ws ws' : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk n c ws)) (u : Nat × Nat → Nat) (r : Res Nat (Nat × Nat) Nat Nat)
    (h : (AgAct.back v (some γ₀) (some u) (.stay (fun _ => 7) ws') : MP) r) : u (0, 0) = 7 := by
  rw [back_stay hv] at h
  rcases h.2.1 (0, 0) rfl with e | e
  · exact e.symm
  · simp at e

/-- **A closing by a thread holding one of two tokens gives nothing back.** -/
theorem cls_one_of_two {v : AgV (Nat × Nat) Nat} {ws : Nat × Nat → Prop}
    (hv : v.tok γ₀ = some (tk 2 1 ws)) (u : Option (Nat × Nat → Nat))
    (r : Res Nat (Nat × Nat) Nat Nat)
    (h : (AgAct.back v (some γ₀) u .cls : MP) r) : False := by
  rw [One.back_cls hv] at h
  exact absurd h.2 (by decide)

end FVM.Tests.Concurrency.PoolLogic.Agreed
