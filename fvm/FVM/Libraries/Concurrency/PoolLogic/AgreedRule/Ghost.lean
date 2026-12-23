import FVM.Libraries.Concurrency.PoolLogic.AgreedRule.Defs

/-!
# Agreed groups: the ghost component

Any ghost component `K` of the pool logic, with the agreed groups beside it (`agGhost K`; docs: pool
logic, "Agreed groups"): its ghost state pairs `K`'s with the groups' (`AgG`), a thread's view pairs
its view at `K` with its view of the groups (`AgV`), and the resources held are `K`'s next to the
cells of every open group (`AgG.held`). A spawn passes the child some of the parent's tokens beside
`K`'s gift (`AgV.GiftOk`, `AgG.give`); the other moves of the pool leave the groups as they are, and
`K` answers the requests, the thread's assertions read at its view of the groups (`agFix`).
Provisional: no language uses this module yet, so a release may change it without an alias.

The groups change at running steps only, under the agreed rule's own specification
(`AgPSpec`, `PoolLogic.AgreedRule`): a step that opens a group, writes to one or closes one.
-/

namespace FVM.Concurrency

open FVM FVM.Memory MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-- A family of assertions over views paired with a view of the groups, read at the view of the
groups `a`. -/
def agFix {V Y : Type} (A : Tid → X → V × AgV Loc Cell → Y → SAssn Blk Loc Cell Info σ E)
    (a : AgV Loc Cell) : Tid → X → V → Y → SAssn Blk Loc Cell Info σ E :=
  fun j x v y => A j x (v, a) y

/-- **The component `K` with the agreed groups beside it**: views and ghost states paired with the
groups', the cells of the open groups held beside `K`'s resources, a spawn's gift passing tokens,
every other move of the pool `K`'s. -/
def agGhost (K : PGhost X σ μ E C R Blk Loc Cell Info) :
    PGhost X σ μ E C R Blk Loc Cell Info where
  St := K.St × AgG Loc Cell
  V := K.V × AgV Loc Cell
  Gift := K.Gift × (AgId → Option (AgTok Loc Cell))
  ix g := K.ix g.1
  view g t := (K.view g.1 t, g.2.view t)
  start x₀ := (K.start x₀, AgG.empty)
  empty := (K.empty, AgV.empty)
  Ok g k := K.Ok g.1 k ∧ g.2.Ok k
  Hold g k := K.Hold g.1 k ∗ g.2.held
  Fresh i v n := K.Fresh i v.1 n
  GiftOk v q := K.GiftOk v.1 q.1 ∧ v.2.GiftOk q.2
  parent v n x q := (K.parent v.1 n x q.1, v.2.give q.2)
  child q := (K.child q.1, AgV.ofGift q.2)
  spawn g i n x q := (K.spawn g.1 i n x q.1, g.2.give i n q.2)
  Joins v t xt := K.Joins v.1 t xt
  joined v t := (K.joined v.1 t, v.2)
  join g i t := (K.join g.1 i t, g.2)
  detached v t := (K.detached v.1 t, v.2)
  detach g i t := (K.detach g.1 i t, g.2)
  EndOk x v nx := K.EndOk x v.1 nx
  ReqA Inv Wt i x v r := K.ReqA (agFix Inv v.2) (agFix Wt v.2) i x v.1 r
  Ob Inv Wt := ∀ a, K.Ob (agFix Inv a) (agFix Wt a)
  start_ok x₀ m s₀ c₀ := ⟨K.start_ok x₀ m s₀ c₀, AgG.empty_ok _⟩
  start_ix := K.start_ix
  start_view x₀ := by rw [K.start_view x₀, AgG.view_empty]
  start_hold x₀ m s₀ c₀ := by rw [K.start_hold, AgG.held_empty, sep_emp]
  hold_bars g k k' h := by rw [K.hold_bars g.1 k k' h]
  fresh g k i th c hok hth hst hn := K.fresh g.1 k i th c hok.1 hth hst hn
  ok_step p po g k i th c l nx s' hok hjd hids hth hst hr hf hch hend :=
    ⟨K.ok_step p po g.1 k i th c l nx s' hok.1 hjd hids hth hst hr hf hch hend,
      hok.2.mono fun _ ht => (StepCase.step hth hst hr hf).has_mono ht⟩
  ok_spawn p po g k i th c l c₀ s₀ f s' x q kd hok hjd hids hth hst hr hq := by
    have hcase := StepCase.step (po := po) hth hst hr rfl
    have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
    have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
    refine ⟨K.ok_spawn p po g.1 k i th c l c₀ s₀ f s' x q.1 kd hok.1 hjd hids hth hst hr hq.1,
      hok.2.give (Cfg.has_of_get hth) q.2 ?_ fun _ ht => hcase.has_mono ht⟩
    have hget : (k.after p i th l s' (.spawn c₀ s₀ f kd)).get th.next =
        some { id := th.next, st := s₀, status := .run c₀ } := by
      rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
      simp [Next.child]
    exact Cfg.has_of_get hget
  view_spawn g k i th c x q hok hth hst hn hq := by
    have hin : i ≠ th.next := fun e => by rw [← e, hth] at hn; cases hn
    obtain ⟨h1, h2, h3⟩ := K.view_spawn g.1 k i th c x q.1 hok.1 hth hst hn hq.1
    refine ⟨?_, ?_, fun j hji hjn => ?_⟩
    · show (_, _) = (_, _)
      rw [h1, AgG.view_give_self hin hq.2]
    · show (_, _) = (_, _)
      rw [h2, AgG.view_give_child hok.2 hin hn hq.2]
    · show (_, _) = (_, _)
      rw [h3 j hji hjn, AgG.view_give_other hji hjn]
  ix_spawn g i n x q j := K.ix_spawn g.1 i n x q.1 j
  hold_spawn g i n x q k := by
    show (K.Hold _ k ∗ AgG.held _) = (K.Hold _ k ∗ AgG.held _)
    rw [K.hold_spawn, AgG.held_give]
  join_ix g k i t xt hok hJ := K.join_ix g.1 k i t xt hok.1 hJ
  join_live g k i t xt hok hi hJ := K.join_live g.1 k i t xt hok.1 hi hJ
  join_one g k i j t xi xj hok hi hj := K.join_one g.1 k i j t xi xj hok.1 hi hj
  ok_join g k i th u t f r xt hok hjd hids hth hst hu hus huj hJ := by
    refine ⟨K.ok_join g.1 k i th u t f r xt hok.1 hjd hids hth hst hu hus huj hJ,
      hok.2.of_ids ?_⟩
    have hit : i ≠ t := fun e => by subst e; rw [hth] at hu; cases hu; rw [hst] at hus; cases hus
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
  view_join g k i t xt u r hok hu hus huj hJ := by
    obtain ⟨h1, h2⟩ := K.view_join g.1 k i t xt u r hok.1 hu hus huj hJ
    refine ⟨?_, fun j hji hjt => ?_⟩
    · show (_, _) = (_, _)
      rw [h1]
    · show (_, _) = (_, _)
      rw [h2 j hji hjt]
  ix_join g i t := K.ix_join g.1 i t
  hold_join g i t k := by
    show (K.Hold _ k ∗ AgG.held _) = (K.Hold _ k ∗ AgG.held _)
    rw [K.hold_join]
  ok_wake g k i th q c hok hjd hids hth hst hq :=
    ⟨K.ok_wake g.1 k i th q c hok.1 hjd hids hth hst hq,
      hok.2.of_ids (Cfg.ids_upd _ (by simpa using Cfg.get_id hth))⟩
  ok_detach g k i th u t c xt hok hjd hids hth hst hu huj hud hJ :=
    ⟨K.ok_detach g.1 k i th u t c xt hok.1 hjd hids hth hst hu huj hud hJ,
      hok.2.of_ids (Cfg.ids_detachT _ _ hth hu)⟩
  view_detach g k i t xt hok hJ := by
    obtain ⟨h1, h2⟩ := K.view_detach g.1 k i t xt hok.1 hJ
    refine ⟨?_, fun j hji => ?_⟩
    · show (_, _) = (_, _)
      rw [h1]
    · show (_, _) = (_, _)
      rw [h2 j hji]
  ix_detach g i t := K.ix_detach g.1 i t
  hold_detach g i t k := by
    show (K.Hold _ k ∗ AgG.held _) = (K.Hold _ k ∗ AgG.held _)
    rw [K.hold_detach]
  bar_step Inv Post Wt hob g k k' i th r l hok hjd hids hth hst hb th' hth' o s h a ha := by
    obtain ⟨-, hidsk, -⟩ := Cfg.barMove_keeps hth hb
    rw [← sep_assoc] at ha
    obtain ⟨a₁, a₂, h₁₂, hA, hG⟩ := ha
    obtain ⟨g₁, hok₁, hix, hvo, hA'⟩ := K.bar_step (agFix Inv (g.2.view i)) Post
      (agFix Wt (g.2.view i)) (hob _) g.1 k k' i th r l hok.1 hjd hids hth hst hb th' hth' o s h
      a₁ hA
    refine ⟨(g₁, g.2), ⟨hok₁, hok.2.of_ids hidsk⟩, hix, fun j hji => ?_, ?_⟩
    · show (_, _) = (_, _)
      rw [hvo j hji]
    · rw [← sep_assoc]
      refine ⟨a₁, a₂, h₁₂, ?_, hG⟩
      have e : stOf (K.Joins) (K.detached) (K.ReqA) (agFix Inv (g.2.view i)) Post
          (agFix Wt (g.2.view i)) i (K.ix g.1 i) (K.view g₁ i) th'.status =
          stOf (X := X) (V := K.V × AgV Loc Cell) (fun v t xt => K.Joins v.1 t xt)
            (fun v t => (K.detached v.1 t, v.2))
            (fun Inv Wt i x v r => K.ReqA (agFix Inv v.2) (agFix Wt v.2) i x v.1 r) Inv Post Wt i
            (K.ix g.1 i) (K.view g₁ i, g.2.view i) th'.status := by
        cases th'.status with
        | run c => rfl
        | done r => rfl
        | blocked w => cases w <;> rfl
      rw [← e]
      exact hA'
  bar_fault Inv Wt hob g k k' i th r l b why o s h hok hjd hids hth hst ha hb :=
    K.bar_fault (agFix Inv (g.2.view i)) (agFix Wt (g.2.view i)) (hob _) g.1 k k' i th r l b why o s
      h hok.1 hjd hids hth hst ha hb

end FVM.Concurrency
